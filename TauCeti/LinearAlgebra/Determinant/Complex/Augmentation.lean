/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import TauCeti.LinearAlgebra.Determinant.Augmentation
public import TauCeti.LinearAlgebra.Determinant.Complex.Orientation
import TauCeti.LinearAlgebra.Ray

/-!
# The complex sign of an orientation of an augmented map

Let `f : M → N` be a real-linear map and `g : M → V` finitely many linear conditions with values in
a finite-dimensional complex vector space `V`. When the augmented map `f.prod g : M → N × V` is
bijective, the determinant line of `f` is identified with the real determinant line of `V`
(`LinearMap.detLineEquivOfBijectiveProd`), which carries the complex orientation
(`TauCeti.IsComplexPositive`). An orientation `o` of the determinant line of `f` then has a sign
relative to the conditions (`Module.Ray.complexAugmentationSign`): `1` if `o` is carried to the
complex orientation of `V`, `-1` if it is carried to the opposite one. When `f.prod g` is not
bijective the sign is set to `0`.

For a Cauchy–Riemann operator `f` augmented by the evaluation `g` of its sections at finitely many
points, this is the sign with which a curve through the points is counted.

## Main definitions

* `Module.Ray.complexAugmentationSign`: the sign of an orientation of the determinant line of `f`
  against the complex orientation of `V`, through the conditions `g`.

## Main results

* `Module.Ray.complexAugmentationSign_eq_zero_iff`: the sign vanishes exactly when `f.prod g` is
  not bijective.
* `Module.Ray.complexAugmentationSign_rayOfNeZero_eq_one_iff`,
  `Module.Ray.complexAugmentationSign_rayOfNeZero_eq_neg_one_iff`: the sign is read off any vector
  of the orientation.
* `Module.Ray.complexAugmentationSign_neg`: the opposite orientation has the opposite sign.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix A.2 (determinant lines).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (curves through fixed points and their signs).
-/

public section

noncomputable section

open TauCeti

namespace Module.Ray

variable {M N V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup V] [Module ℝ V] [Module ℂ V] [FiniteDimensional ℝ V]
  {f : M →ₗ[ℝ] N}

/-- The **complex sign of an orientation** `o` of the determinant line of `f` relative to
conditions `g : M → V` with values in a finite-dimensional complex vector space. If the augmented
map `f.prod g` is bijective, it is `1` when the identification `det f ≃ det V`
(`LinearMap.detLineEquivOfBijectiveProd`) sends a vector of `o` to a complex positive element of
`det V` (`TauCeti.IsComplexPositive`) and `-1` otherwise; if `f.prod g` is not bijective, it is
`0`. -/
def complexAugmentationSign (o : Module.Ray ℝ f.detLine) (g : M →ₗ[ℝ] V) : SignType :=
  open Classical in
  if h : Function.Bijective (f.prod g) then
    if IsComplexPositive (f.detLineEquivOfBijectiveProd g h o.someVector) then 1 else -1
  else 0

/-- The complex sign of an orientation is `0` when the augmented map is not bijective. -/
theorem complexAugmentationSign_of_not_bijective {g : M →ₗ[ℝ] V}
    (h : ¬ Function.Bijective (f.prod g)) (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g = 0 := by
  rw [complexAugmentationSign, dite_eq_right h]

/-- When the augmented map is bijective, the complex sign of an orientation is `1` or `-1`
according to whether the chosen vector of the orientation is sent to a complex positive
element. -/
theorem complexAugmentationSign_of_bijective {g : M →ₗ[ℝ] V} (h : Function.Bijective (f.prod g))
    (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g =
      open Classical in
      if IsComplexPositive (f.detLineEquivOfBijectiveProd g h o.someVector) then 1 else -1 := by
  rw [complexAugmentationSign, dite_eq_left h]

/-- When the augmented map is bijective, the complex sign of an orientation is `1` or `-1`. -/
theorem complexAugmentationSign_eq_one_or_eq_neg_one {g : M →ₗ[ℝ] V}
    (h : Function.Bijective (f.prod g)) (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g = 1 ∨ o.complexAugmentationSign g = -1 := by
  rw [complexAugmentationSign_of_bijective h]
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- **The complex sign vanishes exactly at degenerate augmented maps**: it is `0` if and only if
`f.prod g` is not bijective. -/
theorem complexAugmentationSign_eq_zero_iff {g : M →ₗ[ℝ] V} (o : Module.Ray ℝ f.detLine) :
    o.complexAugmentationSign g = 0 ↔ ¬ Function.Bijective (f.prod g) := by
  refine ⟨fun hs h ↦ ?_, fun h ↦ complexAugmentationSign_of_not_bijective h o⟩
  rcases complexAugmentationSign_eq_one_or_eq_neg_one h o with h' | h' <;>
    exact absurd (h'.symm.trans hs) (by decide)

/-- **The complex sign is read off any vector of the orientation.** If `f.prod g` is bijective, the
complex sign of the orientation of a nonzero `z` is `1` exactly when the identification
`det f ≃ det V` sends `z` to a complex positive element. -/
theorem complexAugmentationSign_rayOfNeZero_eq_one_iff {g : M →ₗ[ℝ] V}
    (h : Function.Bijective (f.prod g)) {z : f.detLine} (hz : z ≠ 0) :
    (rayOfNeZero ℝ z hz).complexAugmentationSign g = 1 ↔
      IsComplexPositive (f.detLineEquivOfBijectiveProd g h z) := by
  -- The chosen vector of the ray of `z` is a positive multiple of `z`. The ray is taken for the
  -- additive group structure of the tensor product, which instance search reaches only through
  -- nested unification (as for `LinearMap.instNegRayDetLine`), so it is named here.
  let : AddCommGroup f.detLine := TensorProduct.addCommGroup
  obtain ⟨r, hr, hrz⟩ := exists_pos_someVector_eq_smul (R := ℝ) hz rfl
  rw [complexAugmentationSign_of_bijective h, hrz, LinearEquiv.map_smul]
  generalize f.detLineEquivOfBijectiveProd g h z = y
  by_cases hpos : IsComplexPositive y
  · rw [ite_eq_left (hpos.smul hr)]
    exact iff_of_true rfl hpos
  · refine iff_of_false ?_ hpos
    rw [ite_eq_right fun h' ↦ hpos (by
      simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using h'.smul (inv_pos.2 hr))]
    decide

/-- If `f.prod g` is bijective, the complex sign of the orientation of a nonzero `z` is `-1`
exactly when the identification `det f ≃ det V` sends `z` to the negative of a complex positive
element. -/
theorem complexAugmentationSign_rayOfNeZero_eq_neg_one_iff [IsScalarTower ℝ ℂ V] {g : M →ₗ[ℝ] V}
    (h : Function.Bijective (f.prod g)) {z : f.detLine} (hz : z ≠ 0) :
    (rayOfNeZero ℝ z hz).complexAugmentationSign g = -1 ↔
      IsComplexPositive (-f.detLineEquivOfBijectiveProd g h z) := by
  have := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hone := complexAugmentationSign_rayOfNeZero_eq_one_iff h hz
  have hne : f.detLineEquivOfBijectiveProd g h z ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hz
  generalize f.detLineEquivOfBijectiveProd g h z = y at hone hne
  rcases complexAugmentationSign_eq_one_or_eq_neg_one h (rayOfNeZero ℝ z hz) with hs | hs <;>
    rw [hs] at hone ⊢
  · exact iff_of_false (by decide) (hone.1 rfl).not_neg
  · refine iff_of_true rfl ((isComplexPositive_or_isComplexPositive_neg hne).resolve_left ?_)
    exact fun hpos ↦ absurd (hone.2 hpos) (by decide)

/-- **The opposite orientation has the opposite complex sign.** -/
@[simp]
theorem complexAugmentationSign_neg [IsScalarTower ℝ ℂ V] {g : M →ₗ[ℝ] V}
    (o : Module.Ray ℝ f.detLine) :
    (-o).complexAugmentationSign g = -o.complexAugmentationSign g := by
  by_cases h : Function.Bijective (f.prod g)
  · induction o using Module.Ray.ind with | h x hx => ?_
    -- Negation of orientations of determinant lines is negation of representatives
    -- (`LinearMap.instNegRayDetLine`).
    let : AddCommGroup f.detLine := TensorProduct.addCommGroup
    have key : (rayOfNeZero ℝ (-x) (neg_ne_zero.2 hx)).complexAugmentationSign g = 1 ↔
        (rayOfNeZero ℝ x hx).complexAugmentationSign g = -1 := by
      rw [complexAugmentationSign_rayOfNeZero_eq_one_iff h,
        complexAugmentationSign_rayOfNeZero_eq_neg_one_iff h, map_neg]
    rw [neg_rayOfNeZero]
    rcases complexAugmentationSign_eq_one_or_eq_neg_one h (rayOfNeZero ℝ x hx) with hs | hs
    · rw [hs]
      refine (complexAugmentationSign_eq_one_or_eq_neg_one h _).resolve_left fun ht ↦ ?_
      exact absurd (hs.symm.trans (key.1 ht)) (by decide)
    · rw [hs, key.2 hs]
      rfl
  · rw [complexAugmentationSign_of_not_bijective h, complexAugmentationSign_of_not_bijective h,
      neg_zero]

end Module.Ray
