/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import TauCeti.LinearAlgebra.Determinant.Line
public import TauCeti.LinearAlgebra.Ray

/-!
# The sign of an orientation of the determinant line of a linear map

The determinant line `det (ker f) ⊗ (det (coker f))^*` of a bijective linear map `f` over an
ordered field is identified with the scalars (`LinearMap.detLineEquivOfBijective`), and so carries
a preferred orientation, that of the element `1`. An orientation `o` of the determinant line of
`f`, for instance one transported along a path of Fredholm operators from a complex-linear
reference, then has a sign: `1` if it is the orientation given by bijectivity, `-1` if it is the
opposite one. This is the determinant sign of `f` relative to `o`, entering signed counts of
solutions of nonlinear Fredholm problems. When `f` is not bijective the sign is set to `0`, as the
sign of a degenerate determinant.

## Main definitions

* `Module.Ray.detLineSign`: the sign of an orientation of the determinant line of a map.

## Main results

* `Module.Ray.detLineSign_rayOfNeZero`: the sign of the orientation of `x` is the sign of `x` under
  the identification of the determinant line of a bijective map with the scalars.
* `Module.Ray.detLineSign_eq_zero_iff`: the sign vanishes exactly when the map is not bijective.
* `Module.Ray.detLineSign_eq_one_iff`, `Module.Ray.detLineSign_eq_neg_one_iff`: the sign is `1`
  for the orientation given by bijectivity and `-1` for the opposite one.
* `Module.Ray.detLineSign_neg`: the opposite orientation has the opposite sign.
* `Module.Ray.detLineSign_map_detLineCongrOfEq`: the sign does not change under the identification
  of the determinant lines of equal maps.
* `Module.Ray.detLineSign_map_detLineCongrKerCoker`: the sign does not change under the
  identification of determinant lines induced by isomorphisms of kernels and cokernels.
* `LinearMap.bijective_iff_subsingleton_ker_and_subsingleton_quotient_range`: a linear map is
  bijective exactly when its kernel and its cokernel are trivial.
* `LinearMap.bijective_iff_of_kerCokerEquiv`: bijectivity is read off the kernel and the cokernel,
  so it is invariant under isomorphisms of kernels and cokernels.
-/

public section

noncomputable section

namespace LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A linear map is bijective exactly when its kernel and its cokernel are trivial.** -/
theorem bijective_iff_subsingleton_ker_and_subsingleton_quotient_range {f : M →ₗ[R] N} :
    Function.Bijective f ↔ Subsingleton (ker f) ∧ Subsingleton (N ⧸ range f) :=
  (Submodule.subsingleton_iff_eq_bot.trans ker_eq_bot).symm.and
    (Submodule.Quotient.subsingleton_iff.trans range_eq_top).symm

/-- **Bijectivity is read off the kernel and the cokernel.** Given isomorphisms of the kernels and
of the cokernels of `f` and `g`, the map `f` is bijective exactly when `g` is. -/
theorem bijective_iff_of_kerCokerEquiv {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} (eK : ker f ≃ₗ[R] ker g)
    (eC : (N ⧸ range f) ≃ₗ[R] N' ⧸ range g) :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [bijective_iff_subsingleton_ker_and_subsingleton_quotient_range,
    bijective_iff_subsingleton_ker_and_subsingleton_quotient_range,
    eK.toEquiv.subsingleton_congr, eC.toEquiv.subsingleton_congr]

end LinearMap

namespace Module.Ray

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M N : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {f : M →ₗ[K] N}

/-- The **sign of an orientation** `o` of the determinant line of a linear map `f`: if `f` is
bijective, the sign of any vector of `o` under the identification of the determinant line with
the scalars given by bijectivity (`LinearMap.detLineEquivOfBijective`), so `1` when `o` is the
orientation of the element `1` and `-1` when it is the opposite one; if `f` is not bijective,
`0`. -/
def detLineSign (o : Module.Ray K f.detLine) : SignType :=
  open Classical in
  if hf : Function.Bijective f then SignType.sign (f.detLineEquivOfBijective hf o.someVector)
  else 0

/-- **The sign of the orientation of a vector.** For a bijective map, the sign of the orientation
of a nonzero vector `x` of its determinant line is the sign of `x` under the identification of the
determinant line with the scalars. -/
theorem detLineSign_rayOfNeZero (hf : Function.Bijective f) {x : f.detLine} (hx : x ≠ 0) :
    (rayOfNeZero K x hx).detLineSign = SignType.sign (f.detLineEquivOfBijective hf x) := by
  let : AddCommGroup f.detLine := TensorProduct.addCommGroup
  rw [detLineSign, dite_eq_left hf]
  -- The chosen vector of the ray of `x` is a positive multiple of `x`.
  obtain ⟨r, hr, hrx⟩ := exists_pos_someVector_eq_smul (R := K) hx rfl
  rw [hrx, LinearEquiv.map_smul, smul_eq_mul, sign_mul, sign_pos hr, one_mul]

/-- The sign of an orientation of the determinant line of a map that is not bijective is `0`. -/
theorem detLineSign_of_not_bijective (hf : ¬ Function.Bijective f)
    (o : Module.Ray K f.detLine) : o.detLineSign = 0 := by
  rw [detLineSign, dite_eq_right hf]

/-- **The sign vanishes exactly at degenerate maps**: the sign of an orientation of the
determinant line of `f` is `0` if and only if `f` is not bijective. -/
theorem detLineSign_eq_zero_iff (o : Module.Ray K f.detLine) :
    o.detLineSign = 0 ↔ ¬ Function.Bijective f := by
  refine ⟨fun h hf ↦ ?_, fun hf ↦ detLineSign_of_not_bijective hf o⟩
  rw [← someVector_ray o, detLineSign_rayOfNeZero hf, sign_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff] at h
  exact someVector_ne_zero o h

/-- **The opposite orientation has the opposite sign.** -/
@[simp]
theorem detLineSign_neg (o : Module.Ray K f.detLine) : (-o).detLineSign = -o.detLineSign := by
  by_cases hf : Function.Bijective f
  · induction o using Module.Ray.ind with | h x hx => ?_
    -- Negation of orientations of determinant lines is negation of representatives
    -- (`LinearMap.instNegRayDetLine`).
    let : AddCommGroup f.detLine := TensorProduct.addCommGroup
    rw [neg_rayOfNeZero, detLineSign_rayOfNeZero hf, detLineSign_rayOfNeZero hf, map_neg,
      Left.sign_neg]
  · rw [detLineSign_of_not_bijective hf, detLineSign_of_not_bijective hf, neg_zero]

/-- The sign of an orientation is unchanged when the orientation is carried to the determinant
line of an equal map (`LinearMap.detLineCongrOfEq`). -/
@[simp]
theorem detLineSign_map_detLineCongrOfEq {g : M →ₗ[K] N} (h : f = g) (o : Module.Ray K f.detLine) :
    (Module.Ray.map (LinearMap.detLineCongrOfEq h) o).detLineSign = o.detLineSign := by
  subst h
  simp only [LinearMap.detLineCongrOfEq_rfl, Module.Ray.map_refl, Equiv.refl_apply]

/-- **The sign is invariant under isomorphisms of kernels and cokernels.** Carrying an orientation
of the determinant line of `f` to that of `g` along isomorphisms of their kernels and of their
cokernels (`LinearMap.detLineCongrKerCoker`) does not change its sign. -/
@[simp]
theorem detLineSign_map_detLineCongrKerCoker {M' N' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] {g : M' →ₗ[K] N'} (eK : LinearMap.ker f ≃ₗ[K] LinearMap.ker g)
    (eC : (N ⧸ LinearMap.range f) ≃ₗ[K] N' ⧸ LinearMap.range g) (o : Module.Ray K f.detLine) :
    (Module.Ray.map (LinearMap.detLineCongrKerCoker eK eC) o).detLineSign = o.detLineSign := by
  have hfg := LinearMap.bijective_iff_of_kerCokerEquiv eK eC
  by_cases hf : Function.Bijective f
  · have hg := hfg.1 hf
    induction o using Module.Ray.ind with | h x hx => ?_
    rw [Module.Ray.map_apply, detLineSign_rayOfNeZero hg, detLineSign_rayOfNeZero hf,
      LinearMap.detLineEquivOfBijective_detLineCongrKerCoker hf hg]
  · have hg : ¬ Function.Bijective g := fun hg ↦ hf (hfg.2 hg)
    rw [detLineSign_of_not_bijective hf, detLineSign_of_not_bijective hg]

/-- **The sign is `1` exactly for the orientation of bijectivity**: for a bijective map, an
orientation of its determinant line has sign `1` if and only if it is the orientation of the
element `1` under `LinearMap.detLineEquivOfBijective`. -/
theorem detLineSign_eq_one_iff (hf : Function.Bijective f) (o : Module.Ray K f.detLine) :
    o.detLineSign = 1 ↔ o = rayOfNeZero K ((f.detLineEquivOfBijective hf).symm 1) (by simp) := by
  induction o using Module.Ray.ind with | h x hx => ?_
  let : AddCommGroup f.detLine := TensorProduct.addCommGroup
  set e := f.detLineEquivOfBijective hf
  -- Read both sides in the scalars, where the ray of `1` consists of the positive scalars.
  rw [detLineSign_rayOfNeZero hf, sign_eq_one_iff, ray_eq_iff, ← SameRay.sameRay_map_iff e,
    LinearEquiv.apply_symm_apply]
  refine ⟨fun h ↦ by simpa using SameRay.sameRay_pos_smul_left (1 : K) h, fun h ↦ ?_⟩
  obtain ⟨r, hr, hr1⟩ := h.exists_pos_left (e.map_ne_zero_iff.2 hx) one_ne_zero
  rw [smul_eq_mul] at hr1
  exact pos_of_mul_pos_right (hr1 ▸ one_pos) hr.le

/-- **The sign is `-1` exactly for the opposite orientation**: for a bijective map, an orientation
of its determinant line has sign `-1` if and only if it is opposite to the orientation of the
element `1` under `LinearMap.detLineEquivOfBijective`. -/
theorem detLineSign_eq_neg_one_iff (hf : Function.Bijective f) (o : Module.Ray K f.detLine) :
    o.detLineSign = -1 ↔
      o = -rayOfNeZero K ((f.detLineEquivOfBijective hf).symm 1) (by simp) := by
  have h := detLineSign_eq_one_iff hf (-o)
  rwa [detLineSign_neg, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg] at h

end Module.Ray
