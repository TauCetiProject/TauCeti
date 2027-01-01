/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.DedekindDomain
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.HeckeCorrespondence
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal

/-!
# Examples of Hecke correspondences

* For `SLₙ` over a number field, a neat compact open level `U` and a compact archimedean level, both
  maps of a Hecke correspondence from `X_U` to itself are finite coverings. The fibres of the first
  have `[U : U ∩ gUg⁻¹]` points and those of the second `[U : U ∩ g⁻¹Ug]` points.
* For `GL₂` over a number field `K`, `U = GL₂(Ô)` and `g = diag(1, t)`, where `t` is an integral
  finite idele with ideal `N`, the level `U ∩ gUg⁻¹` is `K₀(N)`. If `N = 𝔭` is a maximal ideal, the
  double coset `UgU` has degree `N(𝔭) + 1`; over `ℚ` this is the degree `p + 1` of the Hecke
  operator `T_p`. The correspondence of `diag(t, 1)` is the same, as the permutation matrix lies in
  `U`.
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix TauCeti
open TauCeti.AdelicPoints

namespace TauCeti.Examples.HeckeCorrespondence

section SpecialLinear

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {U : Subgroup (FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n))}
  {Kinf : Subgroup (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n))}

/-- **`SLₙ`**: at a neat compact open level and a compact archimedean level, both maps of a Hecke
correspondence are finite coverings, of degrees `[U : U ∩ gUg⁻¹]` and `[U : U ∩ g⁻¹Ug]`. -/
example {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L] (hn : IsNeatLevel L U)
    (hU : IsCompact
      (U : Set (FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hK : IsCompact (Kinf : Set (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n))))
    (g : FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n)) :
    (IsFiniteCover (LevelQuotient.heckeFst U U Kinf g) ∧
      ∀ q, Nat.card (LevelQuotient.heckeFst U U Kinf g ⁻¹' {q}) =
        (mackeySubgroup g U U).relIndex U) ∧
    (IsFiniteCover (LevelQuotient.heckeSnd U U Kinf g) ∧
      ∀ q, Nat.card (LevelQuotient.heckeSnd U U Kinf g ⁻¹' {q}) =
        (mackeySubgroup g⁻¹ U U).relIndex U) :=
  have hK' := isCompact_levelSubgroup_bot_inf_normOne hK
  have hKH := levelSubgroup_bot_sup_normOne_eq_top Kinf
  ⟨⟨LevelQuotient.isFiniteCover_heckeFst hn.isMulTorsionFree hU hUo hK.isClosed hK' hKH g,
      LevelQuotient.natCard_preimage_heckeFst hn.isMulTorsionFree hU hK' g⟩,
    LevelQuotient.isFiniteCover_heckeSnd hn.isMulTorsionFree hU hUo hK.isClosed hK' hKH g,
      LevelQuotient.natCard_preimage_heckeSnd hn.isMulTorsionFree hU hK' g⟩

end SpecialLinear

section GeneralLinear

variable {K : Type*} [Field K] [NumberField K]

/-- The entries of `g⁻¹ u g` for `g = diag(1, t)`. -/
private theorem coe_diagonal_inv_mul_mul_diagonal {A : Type*} [CommRing A] (t : Aˣ)
    (u : GL (Fin 2) A) :
    (↑((GeneralLinearGroup.diagonal ![1, t])⁻¹ * u * GeneralLinearGroup.diagonal ![1, t]) :
      Matrix (Fin 2) (Fin 2) A) = !![u 0 0, u 0 1 * t; ↑t⁻¹ * u 1 0, u 1 1] := by
  rw [← map_inv, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_right_comm]

/-- **`GL₂`**: for an integral finite idele `t` with ideal `N` and `g = diag(1, t)`, the level
`GL₂(Ô) ∩ g GL₂(Ô) g⁻¹` is `K₀(N)`. -/
theorem mackeySubgroup_diagonal_range_integralGL (t : integralFiniteIdeles (𝓞 K) K) :
    mackeySubgroup (GeneralLinearGroup.diagonal ![1, (t : (FiniteAdeleRing (𝓞 K) K)ˣ)])
      (integralGL K (Fin 2)).range (integralGL K (Fin 2)).range =
        level0 K (toIntegralIdeal t : Ideal (𝓞 K)) := by
  have hint (d : FiniteAdeleRing (𝓞 K) K) (hd : d ∈ integralAdeles (𝓞 K) K) :
      (⟨d, hd⟩ : integralAdeles (𝓞 K) K) ∈ completedIdeal K (toIntegralIdeal t : Ideal (𝓞 K)) ↔
        ↑(t : (FiniteAdeleRing (𝓞 K) K)ˣ)⁻¹ * d ∈ integralAdeles (𝓞 K) K := by
    rw [completedIdeal_toIntegralIdeal, Ideal.mem_span_singleton']
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨⟨_, h⟩, Subtype.ext ?_⟩⟩
    · have hd : (a : FiniteAdeleRing (𝓞 K) K) * (t : (FiniteAdeleRing (𝓞 K) K)ˣ) = d :=
        congrArg Subtype.val ha
      rw [← hd, mul_comm, Units.mul_inv_cancel_right]
      exact a.property
    · exact (mul_comm _ _).trans (Units.mul_inv_cancel_left _ _)
  have hsub {u : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
      (hu : u ∈ level0 K (toIntegralIdeal t : Ideal (𝓞 K))) (i j : Fin 2) :
      ((GeneralLinearGroup.diagonal ![1, (t : (FiniteAdeleRing (𝓞 K) K)ˣ)])⁻¹ * u *
        GeneralLinearGroup.diagonal ![1, (t : (FiniteAdeleRing (𝓞 K) K)ˣ)]) i j ∈
          integralAdeles (𝓞 K) K := by
    obtain ⟨hu, -, h⟩ := mem_level0_iff.1 hu
    rw [coe_diagonal_inv_mul_mul_diagonal]
    fin_cases i <;> fin_cases j
    · exact hu 0 0
    · exact mul_mem (hu 0 1) (mem_integralFiniteIdeles.1 t.property)
    · exact (hint _ (hu 1 0)).1 h
    · exact hu 1 1
  ext u
  rw [mem_mackeySubgroup_iff]
  refine ⟨fun ⟨hu, hg⟩ ↦ ?_, fun hu ↦ ⟨level0_le_range_integralGL K _ hu,
    mem_range_integralGL_iff.2 ⟨hsub hu, ?_⟩⟩⟩
  · rw [mem_range_integralGL_iff] at hu hg
    have h := hg.1 1 0
    rw [coe_diagonal_inv_mul_mul_diagonal] at h
    exact mem_level0_iff.2 ⟨hu.1, hu.2, (hint _ _).2 h⟩
  · simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using hsub (inv_mem hu)

/-- **`GL₂`**: for `g = diag(1, t)`, where the integral finite idele `t` has ideal a maximal ideal
`𝔭`, the double coset of `g` for `GL₂(Ô)` has degree `N(𝔭) + 1`. -/
example (v : HeightOneSpectrum (𝓞 K)) (t : integralFiniteIdeles (𝓞 K) K)
    (ht : (toIntegralIdeal t : Ideal (𝓞 K)) = v.asIdeal) :
    (mackeySubgroup (GeneralLinearGroup.diagonal ![1, (t : (FiniteAdeleRing (𝓞 K) K)ˣ)])
      (integralGL K (Fin 2)).range (integralGL K (Fin 2)).range).relIndex
        (integralGL K (Fin 2)).range = Ideal.absNorm v.asIdeal + 1 := by
  classical
  rw [mackeySubgroup_diagonal_range_integralGL, ht, level0_def, MonoidHom.range_eq_map,
    Subgroup.relIndex_map_map_of_injective _ _ (integralGL_injective K (Fin 2)),
    Subgroup.relIndex_top_right, GL2K0.index_eq_prod_of_quotientEquivPi _ (fun _ : Unit ↦ v.asIdeal)
      ((quotientEquivQuotientCompletedIdeal K v.ne_bot).symm.trans
        (RingEquiv.piUnique fun _ : Unit ↦ 𝓞 K ⧸ v.asIdeal).symm),
    Fintype.prod_unique, GL2K0.index_eq_prod_absNorm_pow_mul _ v.ne_bot,
    UniqueFactorizationMonoid.factors_eq_normalizedFactors,
    UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible]
  simp

end GeneralLinear

end TauCeti.Examples.HeckeCorrespondence
