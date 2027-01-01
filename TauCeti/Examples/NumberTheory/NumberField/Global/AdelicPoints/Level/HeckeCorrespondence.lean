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
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Examples of Hecke correspondences

* For `SLₙ` over a number field, a neat compact open level `U` and a compact archimedean level, both
  maps of a Hecke correspondence from `X_U` to itself are finite coverings. The fibres of the first
  have `[U : U ∩ gUg⁻¹]` points and those of the second `[U : U ∩ g⁻¹Ug]` points.
* For `GL₂` over a number field `K`, `U = GL₂(Ô)` and `g = diag(1, t)`, where `t` is an integral
  finite idele with ideal `N`, the level `U ∩ gUg⁻¹` is `K₀(N)`
  (`IsDedekindDomain.FiniteAdeleRing.mackeySubgroup_diagonal_level0`). If `N = 𝔭` is a
  maximal ideal, the double coset `UgU` has degree `N(𝔭) + 1`; over `ℚ` this is the degree `p + 1`
  of the Hecke operator `T_p`. The correspondence of `diag(t, 1)` is the same, as the permutation
  matrix lies in `U`.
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

/-- **`GL₂`**: for `g = diag(1, t)`, where the integral finite idele `t` has ideal a maximal ideal
`𝔭`, the double coset of `g` for `GL₂(Ô)` has degree `N(𝔭) + 1`. -/
example (v : HeightOneSpectrum (𝓞 K)) (t : integralFiniteIdeles (𝓞 K) K)
    (ht : (toIntegralIdeal t : Ideal (𝓞 K)) = v.asIdeal) :
    (mackeySubgroup (GeneralLinearGroup.diagonal ![1, (t : (FiniteAdeleRing (𝓞 K) K)ˣ)])
      (integralGL K (Fin 2)).range (integralGL K (Fin 2)).range).relIndex
        (integralGL K (Fin 2)).range = Ideal.absNorm v.asIdeal + 1 := by
  classical
  calc
    _ = (level0 K v.asIdeal).relIndex (integralGL K (Fin 2)).range := by
      rw [← level0_top, mackeySubgroup_diagonal_level0, ht, Ideal.mul_top]
    _ = (GL2K0 (completedIdeal K v.asIdeal)).index := by
      rw [level0_def, MonoidHom.range_eq_map,
        Subgroup.relIndex_map_map_of_injective _ _ (integralGL_injective K (Fin 2)),
        Subgroup.relIndex_top_right]
    _ = (GL2K0 v.asIdeal).index := by
      -- The index depends only on the quotient ring `Ô ⧸ 𝔭Ô ≃ 𝓞 K ⧸ 𝔭`.
      simpa using GL2K0.index_eq_prod_of_quotientEquivPi _ (fun _ : Unit ↦ v.asIdeal)
        ((quotientEquivQuotientCompletedIdeal K v.ne_bot).symm.trans
          (RingEquiv.piUnique fun _ : Unit ↦ 𝓞 K ⧸ v.asIdeal).symm)
    _ = Ideal.absNorm v.asIdeal + 1 := by
      simp [GL2K0.index_eq_prod_absNorm_pow_mul _ v.ne_bot,
        UniqueFactorizationMonoid.factors_eq_normalizedFactors,
        UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible]

end GeneralLinear

end TauCeti.Examples.HeckeCorrespondence
