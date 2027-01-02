/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

/-!
# Scalar and conjugation bounds for the continuous-functional-calculus square root

In a unital algebra with a continuous functional calculus for self-adjoint elements, the order
between a self-adjoint element `a` and a scalar `algebraMap ℝ A r` is read off the spectrum of `a`.
Since the real square root is monotone, the square root `CFC.sqrt a` then satisfies the same bound
with `√r` in place of `r`:

* `a ≤ r` gives `√a ≤ √r`,
* `r ≤ a` gives `√r ≤ √a`.

These are the two scalar cases of the operator monotonicity of the square root
(`CFC.monotone_sqrt`), which Mathlib proves only in C⋆-algebras. The scalar cases need no
C⋆-structure, so they apply, for instance, to real matrices with the Loewner order, which are not a
complex C⋆-algebra. They are the estimates that keep a map built from square roots of congruences
inside an order interval `[α, β]` of scalars.

For self-adjoint `R`, any positive `T` satisfying `T² = R (c - R)` is the real continuous
functional calculus of `x ↦ √(x (c - x))` at `R`. When `R` is the sum of two orthogonal
projections, taking `c = 2` gives the modulus of their difference as a function of `R`.
See Rieffel and van Daele, *A bounded operator approach to Tomita–Takesaki theory*, §3.

The square root is positively homogeneous, `√(c • a) = √c • √a` for real `c ≥ 0`
(`CFC.sqrt_smul`); here nonnegative elements are closed under nonnegative real scalars because
`c • a` is computed by the functional calculus of `a` (`CFC.smul_nonneg`), with no `StarModule`
hypothesis. The same homogeneity holds for the real functional calculus `cfc Real.sqrt`, in an
algebra with no order (`TauCeti.cfc_sqrt_smul`).

In a non-unital algebra with a continuous functional calculus, the square root is self-adjoint
(`CFC.star_sqrt`) and is preserved, on nonnegative elements, by homomorphisms of star rings
(`CFC.map_sqrt`). It also commutes with passing to the opposite algebra `Aᵐᵒᵖ`, which has the same
order and the same squares, and `CFC.sqrt x` commutes with every element commuting with `x`
(`Commute.cfcSqrt`). In a unital algebra the same holds for `√(1 - x)` and `√(1 - x²)`.

For a strictly positive element `c`, conjugation by the square root `CFC.conjSqrt c` is an order
isomorphism with inverse `CFC.conjSqrt c⁻¹ʳ` (`CFC.conjSqrt_le_conjSqrt_iff`). Consequently,
conjugation by `√c` or `√(c⁻¹)` moves across `≤` to its inverse on the opposite side, and scalar
bounds on `CFC.conjSqrt c⁻¹ʳ a` are equivalent to `a ≤ r • c` and `r • c ≤ a`.

## Main statements

* `CFC.sqrt_le_algebraMap`: if `a ≤ algebraMap ℝ A r`, then
  `CFC.sqrt a ≤ algebraMap ℝ A √r`.
* `CFC.algebraMap_le_sqrt`: if `algebraMap ℝ A r ≤ a`, then
  `algebraMap ℝ A √r ≤ CFC.sqrt a`.
* `IsSelfAdjoint.eq_cfc_sqrt_of_sq_eq_mul_algebraMap_sub`: if `R` is self-adjoint and
  `T ≥ 0` satisfies `T² = R (c - R)`, then `T = cfc (fun x ↦ √(x * (c - x))) R`.
* `CFC.smul_nonneg`: `0 ≤ c • a` for real `c ≥ 0` and `0 ≤ a`.
* `CFC.sqrt_smul`: `√(c • a) = √c • √a` for real `c ≥ 0`.
* `TauCeti.cfc_sqrt_smul`: `cfc Real.sqrt (c • a) = √c • cfc Real.sqrt a` for real `c ≥ 0`.
* `CFC.star_sqrt`: the square root is self-adjoint.
* `CFC.map_sqrt`: homomorphisms of star rings preserve square roots of nonnegative elements.
* `CFC.unop_sqrt`, `CFC.op_sqrt`: the square root may be computed in `A` or in `Aᵐᵒᵖ`.
* `Commute.cfcSqrt`: `CFC.sqrt x` commutes with every element commuting with `x`.
* `CFC.isSelfAdjoint_conjSqrt`: conjugation by a square root preserves self-adjointness.
* `CFC.conjSqrt_algebraMap`: `CFC.conjSqrt c (algebraMap ℝ A r) = r • c` for `0 ≤ c`.
* `CFC.conjSqrt_le_conjSqrt_iff`: for strictly positive `c`, `CFC.conjSqrt c` reflects order.
* `CFC.conjSqrt_le_iff`, `CFC.le_conjSqrt_iff`, `CFC.conjSqrt_ringInverse_le_iff`,
  `CFC.le_conjSqrt_ringInverse_iff`: moving `CFC.conjSqrt c` or `CFC.conjSqrt c⁻¹ʳ` across `≤`.
* `CFC.conjSqrt_ringInverse_le_algebraMap_iff`, `CFC.algebraMap_le_conjSqrt_ringInverse_iff`:
  scalar bounds on `CFC.conjSqrt c⁻¹ʳ a` are equivalent to `a ≤ r • c` and `r • c ≤ a`.
* `CFC.isStrictlyPositive_conjSqrt_ringInverse`, `CFC.spectrum_conjSqrt_ringInverse_subset_Ioi`:
  `√a⁻¹ * b * √a⁻¹` is strictly positive, with spectrum in `(0, ∞)`, for strictly positive `a`
  and `b`; `CFC.ringInverse_conjSqrt_ringInverse`: its inverse is `√a * b⁻¹ * √a`;
  `CFC.eq_of_spectrum_conjSqrt_ringInverse_subset_one`: if its spectrum is contained in `{1}`,
  then `a = b`.
-/

public section

open MulOpposite

/-- If `R` is self-adjoint and `T ≥ 0` satisfies `T² = R (c - R)`, then `T` equals
the real continuous functional calculus of `x ↦ √(x (c - x))` at `R`. -/
theorem IsSelfAdjoint.eq_cfc_sqrt_of_sq_eq_mul_algebraMap_sub {A : Type*} [Ring A]
    [PartialOrder A] [StarRing A] [StarOrderedRing A] [TopologicalSpace A] [Algebra ℝ A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [IsSemitopologicalRing A] [T2Space A]
    {R T : A} {c : ℝ} (hR : IsSelfAdjoint R) (hT : 0 ≤ T)
    (hsq : T ^ 2 = R * (algebraMap ℝ A c - R)) :
    T = cfc (fun x : ℝ ↦ √(x * (c - x))) R := by
  have h : cfc (fun x : ℝ ↦ x * (c - x)) R = T ^ 2 := by
    rw [cfc_mul .., cfc_sub .., cfc_const c R hR, cfc_id' ℝ R hR, hsq]
  refine (CFC.sqrt_sq T hT).symm.trans ?_
  rw [CFC.sqrt_eq_real_sqrt _ hT.isSelfAdjoint.sq_nonneg, cfcₙ_eq_cfc, ← h]
  exact (cfc_comp Real.sqrt (fun x ↦ x * (c - x)) R hR).symm

section Commute

/-- The square root `CFC.sqrt x` commutes with every element that commutes with `x`. -/
protected theorem Commute.cfcSqrt {A : Type*} [PartialOrder A] [NonUnitalRing A]
    [TopologicalSpace A] [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
    [StarOrderedRing A] [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [IsTopologicalRing A] [T2Space A] {x b : A} (h : Commute x b) :
    Commute (CFC.sqrt x) b :=
  h.cfcₙ_nnreal NNReal.sqrt

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [IsTopologicalRing A] [T2Space A]

/-- The square root `√(1 - x)` commutes with every element that commutes with `x`. -/
theorem Commute.cfcSqrt_one_sub {x b : A} (h : Commute x b) : Commute (CFC.sqrt (1 - x)) b :=
  ((Commute.one_left b).sub_left h).cfcSqrt

/-- The square root `√(1 - x²)` commutes with every element that commutes with `x`. -/
theorem Commute.cfcSqrt_one_sub_mul_self {x b : A} (h : Commute x b) :
    Commute (CFC.sqrt (1 - x * x)) b :=
  (h.mul_left h).cfcSqrt_one_sub

end Commute

/-- The real continuous functional calculus of the square root is positively homogeneous:
`cfc Real.sqrt (c • a) = √c • cfc Real.sqrt a` for every real `c ≥ 0`. No hypothesis on `a` is
needed: for `c > 0`, the element `c • a` is self-adjoint exactly when `a` is, and otherwise both
sides are `0`. Unlike `CFC.sqrt_smul`, this needs no order on `A`, and it needs no `StarModule`
hypothesis either. -/
theorem TauCeti.cfc_sqrt_smul {A : Type*} [Ring A] [StarRing A] [TopologicalSpace A] [T2Space A]
    [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {c : ℝ} (hc : 0 ≤ c) (a : A) :
    cfc Real.sqrt (c • a) = √c • cfc Real.sqrt a := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  by_cases ha : IsSelfAdjoint a
  · rw [← cfc_comp_smul c Real.sqrt a, ← cfc_const_mul √c Real.sqrt a]
    exact cfc_congr fun x _ ↦ Real.sqrt_mul hc.le x
  · have hca : ¬ IsSelfAdjoint (c • a) := fun h ↦ ha <| by
      simpa [cfc_const_mul_id c⁻¹ (c • a) h, smul_smul, hc.ne'] using
        cfc_predicate (fun x ↦ c⁻¹ * x) (c • a)
    rw [cfc_apply_of_not_predicate a ha, cfc_apply_of_not_predicate _ hca, smul_zero]

namespace CFC

section Star

variable {A : Type*} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A] [StarRing A]
  [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [StarOrderedRing A]
  [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- The square root is self-adjoint. -/
@[simp]
theorem star_sqrt (a : A) : star (sqrt a) = sqrt a :=
  (sqrt_nonneg a).isSelfAdjoint.star_eq

/-- A homomorphism of star rings preserves square roots of nonnegative elements. -/
theorem map_sqrt [IsSemitopologicalRing A] [T2Space A] {B F : Type*} [PartialOrder B]
    [NonUnitalRing B] [TopologicalSpace B] [StarRing B] [Module ℝ B] [SMulCommClass ℝ B B]
    [IsScalarTower ℝ B B] [StarOrderedRing B]
    [NonUnitalContinuousFunctionalCalculus ℝ B IsSelfAdjoint] [IsSemitopologicalRing B]
    [T2Space B] [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) {a : A} (ha : 0 ≤ a) : φ (sqrt a) = sqrt (φ a) := by
  refine (sqrt_unique ?_ (map_nonneg φ (sqrt_nonneg a))).symm
  rw [← map_mul, sqrt_mul_sqrt_self a ha]

end Star

section MulOpposite

variable {A : Type*} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A] [StarRing A]
  [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [StarOrderedRing A]
  [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonUnitalContinuousFunctionalCalculus ℝ Aᵐᵒᵖ IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A] [NonnegSpectrumClass ℝ Aᵐᵒᵖ] [IsSemitopologicalRing A] [T2Space A]

omit [NonnegSpectrumClass ℝ A] [NonnegSpectrumClass ℝ Aᵐᵒᵖ] in
/-- The square root in the opposite algebra `Aᵐᵒᵖ` is the square root in `A`. -/
@[simp]
theorem unop_sqrt (a : Aᵐᵒᵖ) : unop (sqrt a) = sqrt (unop a) := by
  by_cases ha : 0 ≤ a
  · refine (sqrt_unique ?_ (unop_nonneg.mpr (sqrt_nonneg a))).symm
    rw [← unop_mul, sqrt_mul_sqrt_self a ha]
  · rw [sqrt_of_not_nonneg ha, sqrt_of_not_nonneg (unop_nonneg.not.mpr ha), unop_zero]

omit [NonnegSpectrumClass ℝ A] [NonnegSpectrumClass ℝ Aᵐᵒᵖ] in
/-- The square root in `A` is the square root in the opposite algebra `Aᵐᵒᵖ`. -/
@[simp]
theorem op_sqrt (a : A) : op (sqrt a) = sqrt (op a) := by
  rw [← unop_inj, unop_sqrt, unop_op, unop_op]

end MulOpposite

section Smul

variable {A : Type*} [PartialOrder A] [NonUnitalRing A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
  [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]

/-- Nonnegative elements are closed under multiplication by nonnegative real scalars. Unlike
`smul_nonneg`, this needs no `StarModule ℝ A`, since `c • a` is computed by the continuous
functional calculus of `a`. -/
protected theorem smul_nonneg {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : 0 ≤ a) : 0 ≤ c • a := by
  rw [← cfcₙ_const_mul_id c a ha.isSelfAdjoint]
  exact cfcₙ_nonneg fun x hx ↦ mul_nonneg hc (quasispectrum_nonneg_of_nonneg a ha x hx)

/-- The square root is positively homogeneous: `√(c • a) = √c • √a` for every real `c ≥ 0`. No
nonnegativity hypothesis on `a` is needed: for `c > 0`, the element `c • a` is nonnegative exactly
when `a` is, and otherwise both sides are `0`. -/
theorem sqrt_smul [IsSemitopologicalRing A] [T2Space A] {c : ℝ} (hc : 0 ≤ c) (a : A) :
    sqrt (c • a) = √c • sqrt a := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  by_cases ha : 0 ≤ a
  · refine sqrt_unique ?_ (CFC.smul_nonneg (Real.sqrt_nonneg c) (sqrt_nonneg a))
    rw [smul_mul_smul_comm, Real.mul_self_sqrt hc.le, sqrt_mul_sqrt_self a ha]
  · have hca : ¬0 ≤ c • a := fun h ↦ ha <| by
      simpa [smul_smul, hc.ne'] using CFC.smul_nonneg (_root_.inv_nonneg.2 hc.le) h
    rw [sqrt_of_not_nonneg ha, sqrt_of_not_nonneg hca, smul_zero]

end Smul

section Scalar

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [StarModule ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
  [IsSemitopologicalRing A] [T2Space A]

/-- An element bounded above by the scalar `r` has square root bounded above by the scalar `√r`.
No nonnegativity hypothesis is needed: the square root of an element that is not nonnegative is
`0`. -/
theorem sqrt_le_algebraMap {a : A} {r : ℝ} (h : a ≤ algebraMap ℝ A r) :
    sqrt a ≤ algebraMap ℝ A √r := by
  by_cases ha : 0 ≤ a
  · rw [sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]
    exact cfc_le_algebraMap _ _ a fun x hx ↦
      Real.sqrt_le_sqrt ((le_algebraMap_iff_spectrum_le (ha := ha.isSelfAdjoint)).1 h x hx)
  · rw [sqrt_eq_cfc, cfc_apply_of_not_predicate a ha]
    exact algebraMap_nonneg A (Real.sqrt_nonneg r)

/-- An element bounded below by the scalar `r` has square root bounded below by the scalar `√r`.
No nonnegativity hypothesis is needed: `√r = 0` for `r ≤ 0`. -/
theorem algebraMap_le_sqrt {a : A} {r : ℝ} (h : algebraMap ℝ A r ≤ a) :
    algebraMap ℝ A √r ≤ sqrt a := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Real.sqrt_eq_zero'.2 hr]
  have ha : 0 ≤ a := (algebraMap_nonneg A hr.le).trans h
  rw [sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]
  exact algebraMap_le_cfc _ _ a fun x hx ↦
    Real.sqrt_le_sqrt ((algebraMap_le_iff_le_spectrum (ha := ha.isSelfAdjoint)).1 h x hx)

end Scalar

section ConjSqrt

open scoped Ring

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Conjugation by a square root preserves self-adjointness. -/
theorem isSelfAdjoint_conjSqrt [SeparatelyContinuousMul A] {b : A} (c : A)
    (hb : IsSelfAdjoint b := by cfc_tac) : IsSelfAdjoint (conjSqrt c b) := by
  rw [conjSqrt_apply]
  exact hb.conjugate_self (sqrt_nonneg c).isSelfAdjoint

variable [NonnegSpectrumClass ℝ A] [IsSemitopologicalRing A] [T2Space A]

omit [NonnegSpectrumClass ℝ A] in
/-- For nonnegative `c`, conjugating a real scalar `algebraMap ℝ A r` by `√c` yields `r • c`. -/
theorem conjSqrt_algebraMap {c : A} {r : ℝ} (hc : 0 ≤ c := by cfc_tac) :
    conjSqrt c (algebraMap ℝ A r) = r • c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, conjSqrt_one c hc]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `c`, conjugation by `√c` is order-reflecting as well as monotone:
`√c * a * √c ≤ √c * b * √c` holds iff `a ≤ b`. -/
theorem conjSqrt_le_conjSqrt_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c a ≤ conjSqrt c b ↔ a ≤ b :=
  ⟨fun h ↦ by
    simpa only [conjSqrt_ringInverse_conjSqrt c _ hc] using conjSqrt_le_conjSqrt (c := c⁻¹ʳ) h,
   conjSqrt_le_conjSqrt⟩

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `c`, moving conjugation by `√c` to the right turns it into
conjugation by `√(c⁻¹)`: `√c * a * √c ≤ b` iff `a ≤ √(c⁻¹) * b * √(c⁻¹)`. -/
theorem conjSqrt_le_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c a ≤ b ↔ a ≤ conjSqrt c⁻¹ʳ b := by
  rw [← conjSqrt_le_conjSqrt_iff hc.ringInverse, conjSqrt_ringInverse_conjSqrt c a hc]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `c`, moving conjugation by `√(c⁻¹)` to the right turns it into
conjugation by `√c`: `√(c⁻¹) * a * √(c⁻¹) ≤ b` iff `a ≤ √c * b * √c`. -/
theorem conjSqrt_ringInverse_le_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c⁻¹ʳ a ≤ b ↔ a ≤ conjSqrt c b := by
  rw [← conjSqrt_le_conjSqrt_iff hc, conjSqrt_conjSqrt_ringInverse c a hc]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `c`, moving conjugation by `√c` to the left turns it into
conjugation by `√(c⁻¹)`: `a ≤ √c * b * √c` iff `√(c⁻¹) * a * √(c⁻¹) ≤ b`. -/
theorem le_conjSqrt_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    a ≤ conjSqrt c b ↔ conjSqrt c⁻¹ʳ a ≤ b :=
  (conjSqrt_ringInverse_le_iff hc).symm

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `c`, moving conjugation by `√(c⁻¹)` to the left turns it into
conjugation by `√c`: `a ≤ √(c⁻¹) * b * √(c⁻¹)` iff `√c * a * √c ≤ b`. -/
theorem le_conjSqrt_ringInverse_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    a ≤ conjSqrt c⁻¹ʳ b ↔ conjSqrt c a ≤ b :=
  (conjSqrt_le_iff hc).symm

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `c`, conjugating `a` by `√(c⁻¹)` is bounded above by the real scalar
`r` iff `a ≤ r • c`. -/
theorem conjSqrt_ringInverse_le_algebraMap_iff {c a : A} {r : ℝ}
    (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c⁻¹ʳ a ≤ algebraMap ℝ A r ↔ a ≤ r • c := by
  rw [conjSqrt_ringInverse_le_iff hc, conjSqrt_algebraMap hc.nonneg]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `c`, conjugating `a` by `√(c⁻¹)` is bounded below by the real scalar
`r` iff `r • c ≤ a`. -/
theorem algebraMap_le_conjSqrt_ringInverse_iff {c a : A} {r : ℝ}
    (hc : IsStrictlyPositive c := by cfc_tac) :
    algebraMap ℝ A r ≤ conjSqrt c⁻¹ʳ a ↔ r • c ≤ a := by
  rw [le_conjSqrt_ringInverse_iff hc, conjSqrt_algebraMap hc.nonneg]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `a` and `b`, the congruence `√a⁻¹ * b * √a⁻¹` is strictly positive. -/
theorem isStrictlyPositive_conjSqrt_ringInverse {a b : A}
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    IsStrictlyPositive (conjSqrt a⁻¹ʳ b) :=
  (isStrictlyPositive_conjSqrt_iff _ _ ha.ringInverse).2 hb

/-- The spectrum of `√a⁻¹ * b * √a⁻¹` lies in `(0, ∞)` for strictly positive `a` and `b`. -/
theorem spectrum_conjSqrt_ringInverse_subset_Ioi {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ Set.Ioi 0 :=
  fun _ ↦ (isStrictlyPositive_conjSqrt_ringInverse ha hb).spectrum_pos

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `a`, the inverse of `√a⁻¹ * b * √a⁻¹` is `√a * b⁻¹ * √a`. -/
theorem ringInverse_conjSqrt_ringInverse {a : A} (b : A)
    (ha : IsStrictlyPositive a := by cfc_tac) : (conjSqrt a⁻¹ʳ b)⁻¹ʳ = conjSqrt a b⁻¹ʳ := by
  rw [ringInverse_conjSqrt _ _ ha.ringInverse, Ring.inverse_inverse ha.isUnit]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive `a` and self-adjoint `b`, if the spectrum of `√a⁻¹ * b * √a⁻¹` is
contained in `{1}`, then `a = b`. -/
theorem eq_of_spectrum_conjSqrt_ringInverse_subset_one {a b : A}
    (h : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ {1}) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsSelfAdjoint b := by cfc_tac) : a = b := by
  rw [← conjSqrt_conjSqrt_ringInverse a b ha,
    eq_one_of_spectrum_subset_one _ h (isSelfAdjoint_conjSqrt a⁻¹ʳ hb),
    conjSqrt_one a ha.nonneg]

end ConjSqrt

end CFC
