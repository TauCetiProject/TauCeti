/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Differential of the central isogeny `SLₙ → PGLₙ`

The differential of `SLₙ → PGLₙ` sends a trace-zero matrix to its class modulo scalar matrices. On
tangent vectors with values in `B` it is injective when `n` is not a zero divisor in `B`, and
bijective when `n` is invertible in `B`.

A lift to `SLₙ` of a connection on the trivial `PGLₙ`-torsor is an object of the homotopy fibre of
the change-of-group functor `Derivation.GaugeGroupoid.mapDomain`. If `n` is not a zero divisor, two
lifts whose gauge transformations are the classes of the matrices `g` and `h` are isomorphic exactly
when `det g⁻¹ * det h` is an `n`-th power. So over a local ring all of whose units are `n`-th
powers, a connection has at most one lift up to isomorphism.

This file also records the effect of the differential of `SL₂ ⟶ PGL₂`
(`TauCeti.SpecialLinear.conjugationMap 2 R`) on the standard `sl₂` triple in `Lie(SL₂)`.
When `2 ≠ 0` in the base ring, the Cartan element `E₀₀ - E₁₁` maps non-trivially into
`Lie(PGL₂)`, so the standard `sl₂` triple pushes forward to an `sl₂` triple in `Lie(PGL₂)`
(`TauCeti.SpecialLinear.isSl2Triple_derivationCompLieHom_conjugationMap`).

## Main declarations

* `TauCeti.SpecialLinear.derivationComp_conjugationMap`: the differential of `SLₙ → PGLₙ` in terms
  of matrices.
* `TauCeti.SpecialLinear.derivationComp_conjugationMap_injective`,
  `TauCeti.SpecialLinear.derivationComp_conjugationMap_bijective`: it is injective when `n` is not a
  zero divisor, and bijective when `n` is invertible.
* `TauCeti.SpecialLinear.isIsomorphic_mapDomainFiber_conjugationMap_iff`: when two lifts of a
  connection from `PGLₙ` to `SLₙ` are isomorphic.
* `TauCeti.SpecialLinear.isIsomorphic_mapDomainFiber_conjugationMap_of_forall_exists_pow_eq`:
  uniqueness of the lift over a local ring all of whose units are `n`-th powers.
* `TauCeti.SpecialLinear.derivationCompLieHom_conjugationMap_two_ne_zero`: the differential of
  `SL₂ ⟶ PGL₂` does not annihilate `E₀₀ - E₁₁` when `2 ≠ 0`.
* `TauCeti.SpecialLinear.isSl2Triple_derivationCompLieHom_conjugationMap`: the standard `sl₂`
  triple in `Lie(PGL₂)`, pushed forward along `SL₂ ⟶ PGL₂`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§10 and 21.
-/

public section

open CategoryTheory Derivation LieAlgebra

namespace TauCeti.SpecialLinear

universe u v

section Matrix

variable (n : ℕ) {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- The differential of `SLₙ → PGLₙ` sends a trace-zero matrix to its class modulo scalars. -/
theorem derivationComp_conjugationMap
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    derivationComp (B := B) (conjugationMap n R).hom d =
      ProjectiveGeneralLinear.tangentOfMatrix n
        (tangentLieEquivSl n d : Matrix (Fin n) (Fin n) B) := by
  rw [tangentLieEquivSl_apply, tangentMatrix_apply_coe,
    ProjectiveGeneralLinear.tangentOfMatrix_tangentMatrix, HopfIdeal.quotientLieHom_apply,
    ← CommHopfAlgCat.hom_mkQuotient, ← coordinateMap, conjugationMap_def, CommHopfAlgCat.hom_comp,
    derivationComp_comp, LinearMap.comp_apply]

/-- **The differential of `SLₙ → PGLₙ` is injective** on `B`-valued tangent vectors when `n` is not
a zero divisor in `B`: a scalar matrix of trace zero is then zero. -/
theorem derivationComp_conjugationMap_injective (hn : (n : B) ∈ nonZeroDivisors B) :
    Function.Injective (derivationComp (B := B) (conjugationMap n R).hom) := by
  refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
  rw [derivationComp_conjugationMap, ← map_zero (ProjectiveGeneralLinear.tangentOfMatrix n),
    ProjectiveGeneralLinear.tangentOfMatrix_eq_iff] at hd
  obtain ⟨c, hc⟩ := hd
  rw [zero_add, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hc
  have htr := LieAlgebra.SpecialLinear.mem_sl_iff.mp (tangentLieEquivSl n d).property
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_right_mem_nonZeroDivisors_eq_zero_iff hn] at htr
  apply (EmbeddingLike.map_eq_zero_iff (f := tangentLieEquivSl n)).mp
  exact Subtype.ext (by rw [hc, htr, zero_smul, ZeroMemClass.coe_zero])

/-- **The differential of `SLₙ → PGLₙ` is bijective** on `B`-valued tangent vectors when `n` is
invertible in `B`: every matrix differs by a unique scalar from a matrix of trace zero. -/
theorem derivationComp_conjugationMap_bijective (hn : IsUnit (n : B)) :
    Function.Bijective (derivationComp (B := B) (conjugationMap n R).hom) := by
  refine ⟨derivationComp_conjugationMap_injective n hn.mem_nonZeroDivisors, fun d ↦ ?_⟩
  obtain ⟨A, rfl⟩ := ProjectiveGeneralLinear.tangentOfMatrix_surjective n d
  obtain ⟨X, c, rfl⟩ := exists_sl_add_smul_one_eq (fun _ ↦ by rwa [Fintype.card_fin]) A
  refine ⟨(tangentLieEquivSl n).symm X, ?_⟩
  rw [derivationComp_conjugationMap, LieEquiv.apply_symm_apply, eq_comm,
    ProjectiveGeneralLinear.tangentOfMatrix_eq_iff]
  exact ⟨c, by rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

variable {n} {D : Derivation R B B}
  {c : D.GaugeGroupoid (ProjectiveGeneralLinear.coordinateHopfAlgebra n R)}

/-- **Two lifts to `SLₙ` of a connection on the trivial `PGLₙ`-torsor**, with gauge transformations
the classes of the matrices `g` and `h`, are isomorphic exactly when `det g⁻¹ * det h` is an `n`-th
power, if `n` is not a zero divisor. -/
theorem isIsomorphic_mapDomainFiber_conjugationMap_iff (hn : (n : B) ∈ nonZeroDivisors B)
    {a b : CostructuredArrow (GaugeGroupoid.mapDomain D (conjugationMap n R).hom) c}
    {g h : Matrix.GeneralLinearGroup (Fin n) B}
    (hg : ProjectiveGeneralLinear.pointOfMatrix n g = GaugeGroupoid.gauge a.hom)
    (hh : ProjectiveGeneralLinear.pointOfMatrix n h = GaugeGroupoid.gauge b.hom) :
    IsIsomorphic a b ↔ ∃ z : Bˣ, z ^ n =
      (Matrix.GeneralLinearGroup.det g)⁻¹ * Matrix.GeneralLinearGroup.det h := by
  rw [GaugeGroupoid.isIsomorphic_mapDomainFiber_iff (derivationComp_conjugationMap_injective n hn),
    QuotientGroup.eq, ← hg, ← hh, ← map_inv, ← map_mul,
    pointOfMatrix_mem_range_mapDomain_conjugationMap_iff, map_mul, map_inv]

/-- **Uniqueness of the lift to `SLₙ`**: over a local ring all of whose units are `n`-th powers, and
in which `n` is not a zero divisor, any two lifts to `SLₙ` of a connection on the trivial
`PGLₙ`-torsor are isomorphic. -/
theorem isIsomorphic_mapDomainFiber_conjugationMap_of_forall_exists_pow_eq [IsLocalRing B]
    (hn : (n : B) ∈ nonZeroDivisors B) (hB : ∀ u : Bˣ, ∃ z : Bˣ, z ^ n = u)
    (a b : CostructuredArrow (GaugeGroupoid.mapDomain D (conjugationMap n R).hom) c) :
    IsIsomorphic a b := by
  obtain ⟨g, hg⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective n (GaugeGroupoid.gauge a.hom)
  obtain ⟨h, hh⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective n (GaugeGroupoid.gauge b.hom)
  exact (isIsomorphic_mapDomainFiber_conjugationMap_iff hn hg hh).mpr (hB _)

end Matrix

variable (R : Type u) [CommRing R] [NeZero (2 : R)]

/-- The differential of `SL₂ ⟶ PGL₂` does not annihilate the standard Cartan element
`E₀₀ - E₁₁` when `2 ≠ 0` in `R`. -/
theorem derivationCompLieHom_conjugationMap_two_ne_zero :
    derivationCompLieHom (B := R) (conjugationMap 2 R).hom ((tangentLieEquivSl (R := R)
      (B := R) 2).symm (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)) ≠ 0 := by
  intro h0
  have hd := congrArg (ProjectiveGeneralLinear.tangentEnd 2) h0
  rw [map_zero, derivationCompLieHom_apply, derivationComp_conjugationMap,
    LieEquiv.apply_symm_apply, ProjectiveGeneralLinear.tangentEnd_tangentOfMatrix] at hd
  have heval : (2 : R) = 0 := by
    simpa [LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mul_apply, Fin.sum_univ_two,
      sub_neg_eq_add, one_add_one_eq_two] using
      congr_fun (congr_fun (LinearMap.congr_fun hd (Matrix.single (0 : Fin 2) 1 (1 : R))) 0) 1
  exact NeZero.ne (2 : R) heval

/-- **The standard `sl₂` triple in `Lie(PGL₂)`**, pushed forward along `SL₂ ⟶ PGL₂`. -/
theorem isSl2Triple_derivationCompLieHom_conjugationMap :
    IsSl2Triple
      (derivationCompLieHom (B := R) (conjugationMap 2 R).hom
        ((tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)))
      (derivationCompLieHom (B := R) (conjugationMap 2 R).hom
        ((tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)))
      (derivationCompLieHom (B := R) (conjugationMap 2 R).hom
        ((tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1))) :=
  have : Nontrivial R := ⟨⟨2, 0, NeZero.ne (2 : R)⟩⟩
  (isSl2Triple_tangentLieEquivSl_symm_single R).map _
    (derivationCompLieHom_conjugationMap_two_ne_zero R)

end TauCeti.SpecialLinear
