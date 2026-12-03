/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Elementary diffeomorphisms of a normed space

The map `x ↦ a - x` of a normed space `E` is a diffeomorphism of `E`, of any smoothness, which is
its own inverse (`Diffeomorph.subLeft`, the smooth counterpart of `Equiv.subLeft`). On the real
line, `Diffeomorph.subLeft 1` is the reflection `t ↦ 1 - t` exchanging `0` and `1`.

A continuous linear equivalence of normed spaces is a diffeomorphism of every smoothness
(`ContinuousLinearEquiv.toContDiffDiffeomorph`). Mathlib's `ContinuousLinearEquiv.toDiffeomorph`
provides only the `C^∞` one. Its manifold derivative is `L` at every point, and that of its
inverse is `L.symm` (`ContinuousLinearEquiv.mfderiv_toContDiffDiffeomorph`,
`ContinuousLinearEquiv.mfderiv_toContDiffDiffeomorph_symm`).

For a nonzero scalar `a`, the affine map `x ↦ a • x + b` is a diffeomorphism of `E`, of any
smoothness, with inverse `y ↦ a⁻¹ • (y - b)` (`Diffeomorph.smulAdd`). On the real line these are
the affine changes of time `t ↦ a * t + b`.

A diffeomorphism between normed spaces of nonzero smoothness is differentiable
(`Diffeomorph.differentiable`), and its Fréchet derivative composed with that of its inverse,
in either order, is the identity (`Diffeomorph.fderiv_apply_fderiv_symm_apply`,
`Diffeomorph.fderiv_comp_fderiv_symm`, `Diffeomorph.fderiv_symm_comp_fderiv`), so it is bijective
at every point (`Diffeomorph.fderiv_bijective`). The derivative of a composition of
diffeomorphisms is given by the chain rule (`Diffeomorph.fderiv_trans`), and so is the derivative
of a vector-valued map on a manifold followed by a diffeomorphism, with no differentiability
hypothesis on the map (`Diffeomorph.mvfderiv_diffeomorph_comp`). For a
`C^n` diffeomorphism `h` and `m + 1 ≤ n`, the derivative `y ↦ Dh(h⁻¹ y)` is `C^m` in the image
point (`Diffeomorph.contDiff_fderiv_comp_symm`).
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A diffeomorphism between normed spaces of nonzero smoothness is differentiable. -/
protected theorem differentiable (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) :
    Differentiable 𝕜 h :=
  (h.mdifferentiable hn).differentiable

/-- The derivatives of a normed-space diffeomorphism and its inverse compose to the identity. -/
@[simp]
theorem fderiv_apply_fderiv_symm_apply (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0)
    (x v : F) : fderiv 𝕜 h (h.symm x) (fderiv 𝕜 h.symm x v) = v := by
  have hid := h.mfderiv_apply_mfderiv_symm_apply hn (h.symm x) v
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hid
  -- Reduce the canonical tangent-space identifications, which act as the identity.
  change fderiv 𝕜 h (h.symm x) (fderiv 𝕜 h.symm (h (h.symm x)) v) = v at hid
  simpa only [h.apply_symm_apply] using hid

/-- The derivative of the inverse of a normed-space diffeomorphism is a right inverse of its
derivative. -/
theorem fderiv_comp_fderiv_symm (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) (y : F) :
    (fderiv 𝕜 h (h.symm y)).comp (fderiv 𝕜 h.symm y) = ContinuousLinearMap.id 𝕜 F :=
  ContinuousLinearMap.ext (h.fderiv_apply_fderiv_symm_apply hn y)

/-- The derivative of the inverse of a normed-space diffeomorphism is a left inverse of its
derivative. -/
theorem fderiv_symm_comp_fderiv (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) (x : E) :
    (fderiv 𝕜 h.symm (h x)).comp (fderiv 𝕜 h x) = ContinuousLinearMap.id 𝕜 E :=
  h.symm.fderiv_comp_fderiv_symm hn x

/-- The derivative of a normed-space diffeomorphism is bijective at every point. -/
theorem fderiv_bijective (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) (x : E) :
    Function.Bijective (fderiv 𝕜 h x) := by
  refine ⟨Function.LeftInverse.injective (g := fderiv 𝕜 h.symm (h x)) fun v ↦ ?_,
    Function.RightInverse.surjective (g := fderiv 𝕜 h.symm (h x)) fun v ↦ ?_⟩
  · simpa using congr($(h.fderiv_symm_comp_fderiv hn x) v)
  · simpa using h.fderiv_apply_fderiv_symm_apply hn (h x) v

/-- **Chain rule for postcomposition with a normed-space diffeomorphism.** For a map `f` from a
manifold to `E`, the derivative of `h ∘ f` at `x`, read in `F`, is `Dh(f x) ∘ df`. No
differentiability of `f` is assumed: when `f` is not differentiable at `x`, neither is `h ∘ f`,
and both sides vanish. -/
theorem mvfderiv_diffeomorph_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E' H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) (f : M → E) (x : M) :
    mvfderiv I (h ∘ f) x = (fderiv 𝕜 h (f x)).comp (mvfderiv I f x) := by
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, E) f x
  · ext v
    exact TauCeti.mvfderiv_comp_apply_of_differentiableAt (h.differentiable hn (f x)) hf v
  · have hhf : ¬MDifferentiableAt I 𝓘(𝕜, F) (h ∘ f) x :=
      (h.mdifferentiableAt_diffeomorph_comp_iff hn).not.mpr hf
    rw [TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hf),
      TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hhf),
      ContinuousLinearMap.comp_zero]

/-- The chain rule for the composition of two normed-space diffeomorphisms. -/
theorem fderiv_trans {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (h₁ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (h₂ : F ≃ₘ^n⟮𝓘(𝕜, F), 𝓘(𝕜, G)⟯ G) (hn : n ≠ 0) (x : E) :
    fderiv 𝕜 (h₁.trans h₂) x = (fderiv 𝕜 h₂ (h₁ x)).comp (fderiv 𝕜 h₁ x) := by
  rw [coe_trans]
  exact fderiv_comp x (h₂.differentiable hn _) (h₁.differentiable hn x)

/-- The derivative `y ↦ Dh(h⁻¹ y)` of a `C^n` diffeomorphism `h`, as a function of the image point
`y`, is `C^m` for `m + 1 ≤ n`. -/
theorem contDiff_fderiv_comp_symm {m : ℕ∞ω} (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m fun y ↦ fderiv 𝕜 h (h.symm y) :=
  (h.contDiff.fderiv_right hmn).comp (h.symm.contDiff.of_le (le_self_add.trans hmn))

variable (𝕜 n) in
/-- The map `x ↦ a - x` of a normed space, as a diffeomorphism. It is its own inverse
(`Diffeomorph.symm_subLeft`). -/
def subLeft (a : E) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E where
  toFun x := a - x
  invFun x := a - x
  left_inv x := sub_sub_cancel a x
  right_inv x := sub_sub_cancel a x
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff

/-- `Diffeomorph.subLeft 𝕜 n a` sends `x` to `a - x`. -/
@[simp]
theorem subLeft_apply (a x : E) : subLeft 𝕜 n a x = a - x :=
  (rfl)

/-- `Diffeomorph.subLeft 𝕜 n a` is its own inverse. -/
@[simp]
theorem symm_subLeft (a : E) : (subLeft 𝕜 n a).symm = subLeft 𝕜 n a :=
  (rfl)

variable (n) in
/-- The affine map `x ↦ a • x + b` of a normed space, for a nonzero scalar `a`, as a
diffeomorphism. -/
def smulAdd (a : 𝕜) (b : E) (ha : a ≠ 0) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E where
  toFun x := a • x + b
  invFun y := a⁻¹ • (y - b)
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ ha]
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ ha]
  contMDiff_toFun := ((contDiff_const_smul a).add contDiff_const).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul a⁻¹).contMDiff

/-- `Diffeomorph.smulAdd n a b ha` sends `x` to `a • x + b`. -/
@[simp]
theorem smulAdd_apply (a : 𝕜) (b : E) (ha : a ≠ 0) (x : E) : smulAdd n a b ha x = a • x + b :=
  (rfl)

/-- The inverse of `Diffeomorph.smulAdd n a b ha` sends `y` to `a⁻¹ • (y - b)`. -/
@[simp]
theorem smulAdd_symm_apply (a : 𝕜) (b : E) (ha : a ≠ 0) (y : E) :
    (smulAdd n a b ha).symm y = a⁻¹ • (y - b) :=
  (rfl)

end Diffeomorph

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear equivalence of normed spaces, as a `C^n` diffeomorphism for any
smoothness exponent `n`. Mathlib's `ContinuousLinearEquiv.toDiffeomorph` is the `C^∞` one. -/
def toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F where
  toEquiv := L.toEquiv
  contMDiff_toFun := L.contDiff.contMDiff
  contMDiff_invFun := L.symm.contDiff.contMDiff

/-- `L.toContDiffDiffeomorph n` is `L`. -/
@[simp]
theorem coe_toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) :
    ⇑(L.toContDiffDiffeomorph n) = L :=
  (rfl)

/-- The diffeomorphism of `L.symm` is the inverse of the diffeomorphism of `L`. -/
@[simp]
theorem symm_toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) :
    L.symm.toContDiffDiffeomorph n = (L.toContDiffDiffeomorph n).symm :=
  (rfl)

/-- The inverse of `L.toContDiffDiffeomorph n` is `L.symm`. -/
@[simp]
theorem coe_toContDiffDiffeomorph_symm (L : E ≃L[𝕜] F) (n : ℕ∞ω) :
    ⇑(L.toContDiffDiffeomorph n).symm = L.symm :=
  (rfl)

/-- The derivative of the diffeomorphism of a continuous linear equivalence `L` is `L`. -/
theorem mfderiv_toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) (L.toContDiffDiffeomorph n) x = (L : E →L[𝕜] F) := by
  rw [coe_toContDiffDiffeomorph]
  exact L.mfderiv_eq

/-- The derivative of the inverse of the diffeomorphism of a continuous linear equivalence `L` is
`L.symm`. -/
theorem mfderiv_toContDiffDiffeomorph_symm (L : E ≃L[𝕜] F) (n : ℕ∞ω) (y : F) :
    mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) (L.toContDiffDiffeomorph n).symm y = (L.symm : F →L[𝕜] E) := by
  rw [coe_toContDiffDiffeomorph_symm]
  exact L.symm.mfderiv_eq

end ContinuousLinearEquiv
