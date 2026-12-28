/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.QuadraticForm.ExtendScalars
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Isotropy of quadratic forms over henselian valuation rings

Let `Q` be a quadratic form on `ι → R` over a local ring `R`, with residue field `κ`. Its reduction
is the coordinate scalar extension `QuadraticForm.extendScalars κ Q`. This file compares isotropy
of `Q` over the residue field with isotropy over an `R`-algebra, in every characteristic.

Over a henselian local ring, a zero `ξ` of the reduction at which the polar form does not vanish
identically lifts to a zero of `Q`. Lift `ξ` to `x`, so that `Q x` lies in the maximal ideal, and
choose `y` with `b_Q(x, y)` a unit. The polynomial
`Q (x + s y) = Q(y) s² + b_Q(x, y) s + Q(x)` has the simple residual root `s = 0`, and Hensel's
lemma for arbitrary, not necessarily monic, polynomials lifts it to a root `s` in the maximal
ideal. Such a `y` exists for every nonzero zero `ξ` exactly when the quadratic radical of the
reduction is trivial; this holds in particular when the reduction is nonsingular, that is its
polar form is nondegenerate. Hence, if the reduction has trivial radical, isotropy of the
reduction implies isotropy of `Q` over every nontrivial `R`-algebra. No assumption is made on `2`,
and odd-dimensional reductions in residue characteristic two, whose polar form is always
degenerate, are included.

Conversely, over the fraction field `K` of a valuation ring, a nonzero zero of `Q` is rescaled by
its coordinate of greatest value to an integral zero with a coordinate equal to `1`, whose
reduction is a nonzero zero of the reduction of `Q`. This direction needs neither henselianity nor
any condition on the radical. Together: over the fraction field of a henselian valuation ring, of
arbitrary rank, a form whose reduction has trivial radical is anisotropic exactly when its
reduction is.

The same rescaling computes the values of `Q` over `K` when the reduction is anisotropic: for a
nonzero `x`, the rescaled vector `(x j)⁻¹ • x` is integral with a coordinate equal to `1`, so its
reduction is a nonzero vector and its value is a unit of `R`. Hence `Q(x)` is `(x j)²` times a unit,
and its valuation is the square of the greatest valuation of a coordinate of `x`. In particular the
values of `Q` at nonzero vectors have square valuations; this is the input to the independent-value
criterion for quadratic Pfister forms.

## Main results

* `QuadraticMap.exists_mem_maximalIdeal_apply_add_smul_eq_zero`: over a henselian local ring, if
  `Q x` lies in the maximal ideal and `b_Q(x, y)` is a unit, then `Q (x + s • y) = 0` for some `s`
  in the maximal ideal.
* `QuadraticForm.exists_residue_comp_eq_and_apply_eq_zero`: a zero of the reduction at which the
  polar form does not vanish identically lifts to a zero of `Q`.
* `QuadraticForm.not_anisotropic_extendScalars_of_not_anisotropic_residueField`: an isotropic
  reduction with trivial radical makes `Q` isotropic over every nontrivial `R`-algebra.
* `QuadraticForm.exists_eq_one_and_apply_eq_zero_of_extendScalars`: over a valuation ring, a nonzero
  zero over the fraction field rescales to an integral zero with a coordinate equal to `1`.
* `QuadraticForm.not_anisotropic_extendScalars_residueField_of_not_anisotropic`: over a valuation
  ring, isotropy over the fraction field implies isotropy of the reduction.
* `QuadraticForm.anisotropic_extendScalars_iff_residueField`: over the fraction field of a
  henselian valuation ring, a form whose reduction has trivial radical is anisotropic exactly when
  its reduction is.
* `QuadraticForm.exists_extendScalars_apply_eq_sq_mul_unit`: over the fraction field of a
  valuation ring, if the reduction of `Q` is anisotropic, the value of `Q` at a nonzero `x` is the
  square of a coordinate `x j` dividing every coordinate, times a unit of the valuation ring.
* `QuadraticForm.exists_valuation_extendScalars_apply_eq_sq`: for a valuation subring `O` of `K`
  and `Q` over `O` with anisotropic reduction, the valuation of the value of `Q` at `x` is the
  square of the greatest valuation of a coordinate of `x`.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  §3, proof of Proposition 3.2, assertion (∗).
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*, American Mathematical Society Colloquium Publications 56 (2008), Lemma 19.4, for the
  lifting argument with `2` invertible.
-/

public section

open IsLocalRing Polynomial

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Hensel lifting along a line.** Over a henselian local ring, if `Q x` lies in the maximal
ideal and the polar pairing `b_Q(x, y)` is a unit, then `Q (x + s • y) = 0` for some `s` in the
maximal ideal. No assumption is made on `2`. -/
theorem exists_mem_maximalIdeal_apply_add_smul_eq_zero [HenselianLocalRing R]
    (Q : QuadraticMap R M R) {x y : M} (hx : Q x ∈ maximalIdeal R)
    (hxy : IsUnit (polar Q x y)) :
    ∃ s ∈ maximalIdeal R, Q (x + s • y) = 0 := by
  -- `Q (x + s • y)` is the value at `s` of `Q(y) X² + b_Q(x, y) X + Q(x)`.
  have hQ (s : R) : Q (x + s • y) = (C (Q y) * X ^ 2 + C (polar Q x y) * X + C (Q x)).eval s := by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
    ring
  obtain ⟨s, hs, hs0⟩ := HenselianLocalRing.exists_isRoot (a₀ := 0)
    (f := C (Q y) * X ^ 2 + C (polar Q x y) * X + C (Q x)) (by simpa using hx) (by simpa using hxy)
  exact ⟨s, by simpa using hs0, by rw [hQ]; exact hs⟩

end QuadraticMap

namespace QuadraticForm

open QuadraticMap

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lifting a nonsingular residual zero.** Over a henselian local ring `R`, let `x` be a zero of
the reduction `QuadraticForm.extendScalars (ResidueField R) Q` at which the polar form does not
vanish identically. Then `x` is the reduction of a zero of `Q`. -/
theorem exists_residue_comp_eq_and_apply_eq_zero [HenselianLocalRing R]
    (Q : QuadraticForm R (ι → R)) {x y : ι → ResidueField R}
    (hx : extendScalars (ResidueField R) Q x = 0)
    (hxy : polar (extendScalars (ResidueField R) Q) x y ≠ 0) :
    ∃ z : ι → R, residue R ∘ z = x ∧ Q z = 0 := by
  obtain ⟨x', rfl⟩ := (residue_surjective (R := R)).comp_left x
  obtain ⟨y', rfl⟩ := (residue_surjective (R := R)).comp_left y
  rw [← ResidueField.algebraMap_eq] at hx hxy ⊢
  rw [extendScalars_apply_algebraMap_comp, ResidueField.algebraMap_eq, residue_eq_zero_iff] at hx
  rw [polar_extendScalars_algebraMap_comp, ResidueField.algebraMap_eq,
    residue_ne_zero_iff_isUnit] at hxy
  obtain ⟨s, hs, hzero⟩ := exists_mem_maximalIdeal_apply_add_smul_eq_zero Q hx hxy
  refine ⟨x' + s • y', funext fun i ↦ ?_, hzero⟩
  simp [(residue_eq_zero_iff s).mpr hs]

/-- **An isotropic reduction with trivial radical makes the form isotropic.** Over a henselian
local ring `R`, if the reduction of `Q` to the residue field is isotropic and its quadratic radical
`QuadraticMap.radical` is trivial, then `Q` is isotropic over every nontrivial `R`-algebra `L`.
The radical is trivial in particular when the polar form of the reduction is nondegenerate. -/
theorem not_anisotropic_extendScalars_of_not_anisotropic_residueField [HenselianLocalRing R]
    {L : Type*} [CommRing L] [Nontrivial L] [Algebra R L] (Q : QuadraticForm R (ι → R))
    (hQ : (extendScalars (ResidueField R) Q).radical = ⊥)
    (h : ¬(extendScalars (ResidueField R) Q).Anisotropic) :
    ¬(extendScalars L Q).Anisotropic := by
  obtain ⟨x, hx0, hx⟩ := (not_anisotropic_iff_exists _).mp h
  -- A zero orthogonal to every vector lies in the radical, so it is `0`.
  obtain ⟨y, hxy⟩ : ∃ y, polar (extendScalars (ResidueField R) Q) x y ≠ 0 := by
    by_contra! hpolar
    refine hx0 ((Submodule.mem_bot (ResidueField R)).mp (hQ ▸ ⟨hx, ?_⟩))
    exact LinearMap.ext hpolar
  obtain ⟨z, rfl, hz⟩ := exists_residue_comp_eq_and_apply_eq_zero Q hx hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  have hzi : IsUnit (z i) := (residue_ne_zero_iff_isUnit _).mp hi
  refine (not_anisotropic_iff_exists _).mpr ⟨algebraMap R L ∘ z, Function.ne_iff.mpr ⟨i, ?_⟩, ?_⟩
  · exact (hzi.map (algebraMap R L)).ne_zero
  · rw [extendScalars_apply_algebraMap_comp, hz, map_zero]

/-- **Rescaling a zero to a primitive integral zero.** Over the fraction field `K` of a valuation
ring `R`, divide a nonzero zero `x` of `Q` by a coordinate `x j` of greatest value. The result is
the image of an integral zero `z` of `Q` with the coordinate `z j = 1`. -/
theorem exists_eq_one_and_apply_eq_zero_of_extendScalars [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (Q : QuadraticForm R (ι → R))
    {x : ι → K} (hx0 : x ≠ 0) (hx : extendScalars K Q x = 0) :
    ∃ (z : ι → R) (j : ι), z j = 1 ∧ Q z = 0 ∧ algebraMap R K ∘ z = (x j)⁻¹ • x := by
  obtain ⟨j, hj, hint⟩ := TauCeti.ValuationRing.exists_ne_zero_forall_isInteger_div (R := R) hx0
  choose z hz using fun i ↦ RingHom.mem_rangeS.mp (hint i)
  have hzx : algebraMap R K ∘ z = (x j)⁻¹ • x :=
    funext fun i ↦ by rw [Function.comp_apply, hz, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
  refine ⟨z, j, IsFractionRing.injective R K (by rw [hz, div_self hj, map_one]),
    IsFractionRing.injective R K ?_, hzx⟩
  rw [← extendScalars_apply_algebraMap_comp, hzx, QuadraticMap.map_smul, hx, smul_zero, map_zero]

/-- **Reduction of an isotropic vector.** Over the fraction field `K` of a valuation ring `R`, if
`Q` is isotropic over `K`, then its reduction to the residue field is isotropic. Neither
henselianity nor nonsingularity of the reduction is needed. -/
theorem not_anisotropic_extendScalars_residueField_of_not_anisotropic [IsDomain R]
    [ValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (Q : QuadraticForm R (ι → R)) (h : ¬(extendScalars K Q).Anisotropic) :
    ¬(extendScalars (ResidueField R) Q).Anisotropic := by
  obtain ⟨x, hx0, hx⟩ := (not_anisotropic_iff_exists _).mp h
  obtain ⟨z, j, hzj, hQz, -⟩ := exists_eq_one_and_apply_eq_zero_of_extendScalars Q hx0 hx
  refine (not_anisotropic_iff_exists _).mpr
    ⟨algebraMap R (ResidueField R) ∘ z, Function.ne_iff.mpr ⟨j, ?_⟩, ?_⟩
  · simp [hzj]
  · rw [extendScalars_apply_algebraMap_comp, hQz, map_zero]

/-- **Isotropy over a henselian valued field is decided by the reduction.** Let `R` be a henselian
valuation ring, of arbitrary rank, with fraction field `K`, and let `Q` be a quadratic form over
`R` whose reduction to the residue field has trivial quadratic radical, for instance a nonsingular
reduction. Then `Q` is anisotropic over `K` exactly when its reduction is anisotropic. This holds
in every characteristic, including residue characteristic two. -/
theorem anisotropic_extendScalars_iff_residueField [IsDomain R] [ValuationRing R]
    [HenselianLocalRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (Q : QuadraticForm R (ι → R)) (hQ : (extendScalars (ResidueField R) Q).radical = ⊥) :
    (extendScalars K Q).Anisotropic ↔ (extendScalars (ResidueField R) Q).Anisotropic :=
  ⟨fun h ↦ by_contra fun h' ↦
      not_anisotropic_extendScalars_of_not_anisotropic_residueField Q hQ h' h,
    fun h ↦ by_contra fun h' ↦ not_anisotropic_extendScalars_residueField_of_not_anisotropic Q h' h⟩

/-- **Values of a form with anisotropic reduction.** Over the fraction field `K` of a valuation
ring `R`, let `Q` be a quadratic form over `R` whose reduction to the residue field is anisotropic.
For a nonzero `x`, there is a nonzero coordinate `x j` such that every quotient `x i / x j` is
integral, and `Q(x)` is `(x j)²` times a unit of `R`. -/
theorem exists_extendScalars_apply_eq_sq_mul_unit [IsDomain R] [ValuationRing R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (Q : QuadraticForm R (ι → R))
    (hQ : (extendScalars (ResidueField R) Q).Anisotropic) {x : ι → K} (hx0 : x ≠ 0) :
    ∃ j, x j ≠ 0 ∧ (∀ i, IsLocalization.IsInteger R (x i / x j)) ∧
      ∃ u : Rˣ, extendScalars K Q x = x j ^ 2 * algebraMap R K u := by
  obtain ⟨j, hj, hint⟩ := TauCeti.ValuationRing.exists_ne_zero_forall_isInteger_div (R := R) hx0
  choose z hz using fun i ↦ RingHom.mem_rangeS.mp (hint i)
  have hzx : algebraMap R K ∘ z = (x j)⁻¹ • x :=
    funext fun i ↦ by rw [Function.comp_apply, hz, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
  have hzj : z j = 1 := IsFractionRing.injective R K (by rw [hz, div_self hj, map_one])
  -- The reduction of `z` is nonzero, its `j`-th coordinate being `1`, so `Q z` is a unit.
  have hu : IsUnit (Q z) := by
    rw [← residue_ne_zero_iff_isUnit, ← ResidueField.algebraMap_eq,
      ← extendScalars_apply_algebraMap_comp]
    exact fun h ↦ by simpa [hzj] using congrFun (hQ _ h) j
  refine ⟨j, hj, hint, hu.unit, ?_⟩
  rw [IsUnit.unit_spec, ← extendScalars_apply_algebraMap_comp, hzx, QuadraticMap.map_smul,
    smul_eq_mul]
  field_simp

/-- **Valuations of the values of a form with anisotropic reduction.** Let `O` be a valuation
subring of a field `K` and `Q` a quadratic form over `O` whose reduction to the residue field is
anisotropic. For every nonzero `x`, the valuation of `Q(x)` is the square of the greatest valuation
of a coordinate of `x`. -/
theorem exists_valuation_extendScalars_apply_eq_sq {K : Type*} [Field K] {O : ValuationSubring K}
    (Q : QuadraticForm O (ι → O)) (hQ : (extendScalars (ResidueField O) Q).Anisotropic)
    {x : ι → K} (hx0 : x ≠ 0) :
    ∃ j, (∀ i, O.valuation (x i) ≤ O.valuation (x j)) ∧
      O.valuation (extendScalars K Q x) = O.valuation (x j) ^ 2 := by
  obtain ⟨j, hj, hint, u, hu⟩ := exists_extendScalars_apply_eq_sq_mul_unit Q hQ hx0
  refine ⟨j, fun i ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hint i
    rw [← div_mul_cancel₀ (x i) hj, ← hr, map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one r)
  · rw [hu, map_mul, map_pow, ValuationSubring.algebraMap_apply, O.valuation_unit, mul_one]

end QuadraticForm
