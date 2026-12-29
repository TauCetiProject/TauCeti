/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace
import TauCeti.Analysis.Normed.Module.Dual.Separable

/-!
# A coercive form gives an equivalent inner product

Let `B` be a bounded sesquilinear form on a normed space `V` over `ℝ` or `ℂ`. If `B` is coercive,
`C ‖v‖² ≤ re (B v v)` for some `C > 0`, then its Hermitian part `(B x y + star (B y x)) / 2` is a
coercive Hermitian form (`TauCeti.CoerciveHermitianForm.ofCoercive`; for a bilinear form over `ℝ`,
`IsCoercive.coerciveHermitianForm`). It is an inner product on `V`, and the
norm it defines is equivalent to the given one, so `V` is linearly homeomorphic to its energy space
(`TauCeti.CoerciveHermitianForm.toEnergySpace`). If `V` is a separable Banach space, the energy
space is a separable Hilbert space (`IsCoercive.exists_hilbert_continuousLinearEquiv`), so the dual
of `V` is separable (`IsCoercive.separableSpace_strongDual`).

Sobolev spaces are often given an equivalent norm that does not come from an inner product, for
example when their derivatives are measured in operator norm. This result lets theorems about
Hilbert spaces apply to them.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §5.3, where
  the equivalent inner product appears in the symmetric case of the Lax–Milgram theorem.
-/

public section

open TauCeti TopologicalSpace

universe u

/-- The Hermitian part `(p x y + star (p y x)) / 2` of a coercive bounded sesquilinear form `p`, as
a coercive Hermitian form. It has the same real diagonal values as `p`. -/
noncomputable def TauCeti.CoerciveHermitianForm.ofCoercive {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (p : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hp : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (p u u)) : CoerciveHermitianForm 𝕜 V where
  form := (2⁻¹ : 𝕜) • (p + LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (RingHom.id 𝕜) (fun x y ↦ star (p y x))
      (fun x y z ↦ by simp) (fun r x y ↦ by simp) (fun x y z ↦ by simp) (fun r x y ↦ by simp))
    ‖p‖ fun x y ↦ by
      simpa [mul_right_comm] using p.le_opNorm₂ y x)
  form_apply_eq_star x y := by simp [add_comm]
  exists_coercive := by
    obtain ⟨c, hc, h⟩ := hp
    refine ⟨c, hc, fun u ↦ (h u).trans_eq ?_⟩
    rw [smul_apply, smul_apply, add_apply, add_apply, LinearMap.mkContinuous₂_apply,
      LinearMap.mk₂'ₛₗ_apply, smul_eq_mul, RCLike.star_def, RCLike.add_conj,
      inv_mul_cancel_left₀ two_ne_zero, RCLike.ofReal_re]

/-- The form of `CoerciveHermitianForm.ofCoercive p hp` is the Hermitian part of `p`. -/
@[simp]
theorem TauCeti.CoerciveHermitianForm.ofCoercive_form_apply {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (p : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hp : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (p u u)) (x y : V) :
    (ofCoercive p hp).form x y = (p x y + star (p y x)) / 2 := by
  simp [ofCoercive, div_eq_inv_mul, mul_add]

/-- The Hermitian part of a coercive form `p` has the real diagonal values of `p`. -/
theorem TauCeti.CoerciveHermitianForm.re_ofCoercive_form_self {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (p : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hp : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (p u u)) (x : V) :
    RCLike.re ((ofCoercive p hp).form x x) = RCLike.re (p x x) := by
  rw [ofCoercive_form_apply, RCLike.star_def, RCLike.add_conj, mul_div_cancel_left₀ _ two_ne_zero,
    RCLike.ofReal_re]

/-- The symmetric part `(B x y + B y x) / 2` of a coercive bounded bilinear form `B` on a real
normed space, as a coercive Hermitian form. Its energy space is an inner product space, and
`hB.coerciveHermitianForm.toEnergySpace` is a linear homeomorphism from `V` onto it. If `B` is
symmetric, the inner product corresponds to `B` itself. -/
noncomputable def IsCoercive.coerciveHermitianForm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) : CoerciveHermitianForm ℝ V :=
  .ofCoercive (𝕜 := ℝ) B <| by
    obtain ⟨C, hC, hB⟩ := hB
    exact ⟨C, hC, fun x ↦ by simpa [pow_two, mul_assoc] using hB x⟩

/-- The form of `hB.coerciveHermitianForm` is the symmetric part of `B`. -/
@[simp]
theorem IsCoercive.coerciveHermitianForm_form_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (x y : V) :
    hB.coerciveHermitianForm.form x y = (B x y + B y x) / 2 := by
  simp [coerciveHermitianForm]

/-- A separable Banach space with a coercive bounded bilinear form is linearly homeomorphic to a
separable Hilbert space. -/
theorem IsCoercive.exists_hilbert_continuousLinearEquiv {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W),
      CompleteSpace W ∧ SeparableSpace W ∧ Nonempty (W ≃L[ℝ] V) :=
  let e := hB.coerciveHermitianForm.toEnergySpace
  ⟨hB.coerciveHermitianForm.EnergySpace, inferInstance, inferInstance, inferInstance,
    e.surjective.denseRange.separableSpace e.continuous, ⟨e.symm⟩⟩

/-- If a separable Banach space carries a coercive bounded bilinear form, then its dual is
separable. -/
theorem IsCoercive.separableSpace_strongDual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    SeparableSpace (StrongDual ℝ V) := by
  obtain ⟨W, _, _, _, _, ⟨e⟩⟩ := hB.exists_hilbert_continuousLinearEquiv
  refine Function.Surjective.denseRange (fun φ ↦ ⟨φ.comp (e : W →L[ℝ] V), ?_⟩) |>.separableSpace
    (ContinuousLinearMap.precomp ℝ (e.symm : V →L[ℝ] W)).continuous
  ext v
  simp
