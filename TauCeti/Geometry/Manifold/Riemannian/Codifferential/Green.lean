/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Green's formulas, formal adjointness, and positivity of the Hodge Laplacian

On an oriented Riemannian manifold `M` of dimension `m = k + l + 1`, the exterior derivative and
codifferential satisfy the pointwise Green's formula

`d (α ∧ ⋆β) = ⟨dα, β⟩ vol - ⟨α, d*β⟩ vol`

(`TauCeti.SmoothForm.mextDeriv_wedge_hodgeStar`), proved from the Leibniz rule,
`α ∧ ⋆γ = ⟨α, γ⟩ vol`, and `⋆d*β = (-1) ^ (k + 1) d⋆β`. On a boundaryless T2 sigma-compact
manifold, Stokes' theorem turns this into the formal-adjoint identity

`∫_M ⟨dα, β⟩ vol = ∫_M ⟨α, d*β⟩ vol`

whenever `α` or `β` is compactly supported
(`TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential`).

More generally, for any pair `(D, δ)` of operators on smooth forms such that `δ` is a formal
adjoint of `D` and both preserve compact support, Green's formulas
`∫_M ⟨δDα, β⟩ vol = ∫_M ⟨Dα, Dβ⟩ vol` and `∫_M ⟨Dδα, β⟩ vol = ∫_M ⟨δα, δβ⟩ vol` show that the
Laplacian `Δ = δD + Dδ` (`TauCeti.SmoothForm.laplacian`) is formally self-adjoint and nonnegative,
and a compactly supported form lies in its kernel exactly when `D` and, in positive degree, `δ`
annihilate it. Specializing to `(d, d*)` gives formal self-adjointness and nonnegativity of the
Hodge Laplacian and shows that a compactly supported form is harmonic exactly when it is closed
and coclosed.

## Main results

* `TauCeti.SmoothForm.mextDeriv_wedge_hodgeStar`: Green's formula
  `d (α ∧ ⋆β) = ⟨dα, β⟩ vol - ⟨α, d*β⟩ vol`.
* `TauCeti.SmoothForm.integralTopForm_inner_codiff_diff`,
  `TauCeti.SmoothForm.integralTopForm_inner_diff_codiff`: Green's formulas for `δD` and `Dδ` when
  `δ` is a formal adjoint of `D`.
* `TauCeti.SmoothForm.integralTopForm_inner_laplacian_add_one_add_one`,
  `TauCeti.SmoothForm.integralTopForm_inner_laplacian_eq_inner_laplacian`,
  `TauCeti.SmoothForm.integralTopForm_inner_laplacian_self_nonneg`,
  `TauCeti.SmoothForm.laplacian_eq_zero_iff_apply_eq_zero`,
  `TauCeti.SmoothForm.laplacian_eq_zero_iff`: if `δ` is a formal adjoint of `D` and both preserve
  compact support, then `δD + Dδ` is formally self-adjoint and nonnegative, and a compactly
  supported form lies in its kernel exactly when `D` and, in positive degree, `δ` annihilate it.
* `TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential`: `d*` is the
  formal adjoint of `d`, `∫_M ⟨dα, β⟩ vol = ∫_M ⟨α, d*β⟩ vol`.
* `TauCeti.SmoothForm.integralTopForm_inner_codifferential_mextDeriv`,
  `TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_codifferential`: Green's formulas for `d*d`
  and `dd*`.
* `TauCeti.SmoothForm.integralTopForm_inner_hodgeLaplacian_add_one_add_one`,
  `TauCeti.SmoothForm.integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian`: `Δ` is
  formally self-adjoint, `∫_M ⟨Δα, β⟩ vol = ∫_M ⟨α, Δβ⟩ vol`.
* `TauCeti.SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg`: `0 ≤ ∫_M ⟨Δα, α⟩ vol`.
* `TauCeti.SmoothForm.hodgeLaplacian_eq_zero_iff_mextDeriv_eq_zero`,
  `TauCeti.SmoothForm.hodgeLaplacian_eq_zero_iff`: a compactly supported form is harmonic exactly
  when it is closed and coclosed.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace SmoothForm

section PointwiseGreen

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k l : ℕ}

/-- **Green's formula for the codifferential**: for smooth forms `α` of degree `k` and `β` of
degree `k + 1` on an oriented Riemannian manifold of dimension `k + l + 1`,
`d (α ∧ ⋆β) = ⟨dα, β⟩ vol - ⟨α, d*β⟩ vol`, where `⟨·, ·⟩` is the pointwise inner product of forms
and `vol` the Riemannian volume form. -/
theorem mextDeriv_wedge_hodgeStar (o : Manifold.Orientation I M (Fin (k + l + 1)))
    (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ (k + 1)) :
    mextDeriv (RoughForm.wedge α.val (hodgeStar o (add_right_comm k 1 l) β).val) =
      (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1) ((mextDerivₗ I k α).val x)
          (β.val x) •
        riemannianVolumeForm o x) -
      fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
        ((codifferential o (add_right_comm k 1 l) β).val x) • riemannianVolumeForm o x := by
  have hkl' : k + (l + 1) = k + l + 1 := (add_assoc k l 1).symm
  -- `d⋆β = (-1) ^ (k + 1) ⋆d*β`, and the Leibniz sign is `(-1) ^ k`.
  have hdβ : mextDerivₗ I l (hodgeStar o (add_right_comm k 1 l) β) =
      (-1 : ℝ) ^ (k + 1) • hodgeStar o hkl' (codifferential o (add_right_comm k 1 l) β) := by
    rw [hodgeStar_codifferential o _ hkl', smul_smul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul]
  have hsign : (-1 : ℝ) ^ k * (-1) ^ (k + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨k, by ring⟩
  rw [inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hkl']
  funext x
  ext v
  rw [Pi.sub_apply, _root_.sub_apply, cast_apply, coe_wedge,
    SmoothForm.mextDeriv_wedge_apply,
    ← mextDerivₗ_apply I l (hodgeStar o _ β), hdβ, Submodule.coe_smul,
    RoughForm.wedge_smul_right, ← mextDerivₗ_apply I k α]
  simp only [coe_hodgeStar, Pi.smul_apply, _root_.smul_apply,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    RoughForm.wedge_hodgeStar_apply, smul_eq_mul, Function.comp_def,
    finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  linear_combination (alternatingFormInner (TangentSpace I x) k (α.val x)
    ((codifferential o _ β).val x) * riemannianVolumeForm o x v) * hsign

end PointwiseGreen

/-! ### Green's formulas and positivity of a Laplacian -/

section GreenCodiffDiff

variable {m k l : ℕ} (o : Manifold.Orientation I M (Fin m))
  {D : ∀ k, SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 1)}
  {δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k}
  (hD : ∀ {k : ℕ} {α : SmoothForm I M ℝ k},
    α ∈ compactlySupportedForms I M k → D k α ∈ compactlySupportedForms I M (k + 1))
  (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) {β : SmoothForm I M ℝ (k + 1)},
    β ∈ compactlySupportedForms I M (k + 1) → δ hkl β ∈ compactlySupportedForms I M k)
  (hadj : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ k)
    (β : SmoothForm I M ℝ (k + 1)),
    α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M (k + 1) →
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
          ((D k α).val x) (β.val x) • riemannianVolumeForm o x) =
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          (α.val x) ((δ hkl β).val x) • riemannianVolumeForm o x))
include hadj

include hD in
/-- Green's formula `∫_M ⟨δDα, β⟩ vol = ∫_M ⟨Dα, Dβ⟩ vol` for a formal adjoint `δ` of `D`. -/
theorem integralTopForm_inner_codiff_diff (hkl : k + 1 + l = m)
    (α β : SmoothForm I M ℝ k)
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((δ hkl (D k α)).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((D k α).val x) ((D k β).val x) • riemannianVolumeForm o x) := by
  rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm,
    ← hadj hkl β _ (h.symm.imp_right fun hα ↦ hD hα),
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm]

include hδ in
/-- Green's formula `∫_M ⟨Dδα, β⟩ vol = ∫_M ⟨δα, δβ⟩ vol` for a formal adjoint `δ` of `D`. -/
theorem integralTopForm_inner_diff_codiff (hkl : k + 1 + l = m)
    (α β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M (k + 1) ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((D k (δ hkl α)).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((δ hkl α).val x) ((δ hkl β).val x) • riemannianVolumeForm o x) :=
  hadj hkl _ β (h.imp_left (hδ hkl))

end GreenCodiffDiff

section GreenLaplacian

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} (o : Manifold.Orientation I M (Fin m))
  {D : ∀ k, SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 1)}
  {δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k}
  (hD : ∀ {k : ℕ} {α : SmoothForm I M ℝ k},
    α ∈ compactlySupportedForms I M k → D k α ∈ compactlySupportedForms I M (k + 1))
  (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) {β : SmoothForm I M ℝ (k + 1)},
    β ∈ compactlySupportedForms I M (k + 1) → δ hkl β ∈ compactlySupportedForms I M k)
  (hadj : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ k)
    (β : SmoothForm I M ℝ (k + 1)),
    α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M (k + 1) →
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
          ((D k α).val x) (β.val x) • riemannianVolumeForm o x) =
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          (α.val x) ((δ hkl β).val x) • riemannianVolumeForm o x))
include hadj

include hD hδ in
/-- **The Dirichlet pairing of a Laplacian**: if `δ` is a formal adjoint of `D` and both preserve
compact support, then strictly between degree `0` and the top degree
`∫_M ⟨Δα, β⟩ vol = ∫_M ⟨Dα, Dβ⟩ vol + ∫_M ⟨δα, δβ⟩ vol` for `Δ = δD + Dδ` and smooth forms `α`
and `β`, one of them compactly supported. -/
theorem integralTopForm_inner_laplacian_add_one_add_one (hkl : k + 1 + (l + 1) = m)
    (α β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M (k + 1) ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((laplacian D δ hkl α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1 + 1)
        ((D (k + 1) α).val x) ((D (k + 1) β).val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((δ hkl α).val x) ((δ hkl β).val x) • riemannianVolumeForm o x) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  rw [laplacian_add_one_add_one D δ hkl hkl', integralTopForm_inner_add_left o hkl _ _ _
      (h.imp_left fun hα ↦ ⟨hδ hkl' (hD hα), hD (hδ hkl hα)⟩),
    integralTopForm_inner_codiff_diff o hD hadj hkl' α β h,
    integralTopForm_inner_diff_codiff o hδ hadj hkl α β h]

include hD hδ in
/-- **A Laplacian is formally self-adjoint**: if `δ` is a formal adjoint of `D` and both preserve
compact support, then `∫_M ⟨Δα, β⟩ vol = ∫_M ⟨α, Δβ⟩ vol` for `Δ = δD + Dδ` and smooth `k`-forms
`α` and `β`, one of them compactly supported. -/
theorem integralTopForm_inner_laplacian_eq_inner_laplacian (hkl : k + l = m)
    (α β : SmoothForm I M ℝ k)
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((laplacian D δ hkl α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((laplacian D δ hkl β).val x) • riemannianVolumeForm o x) := by
  -- Both sides are the symmetric Dirichlet pairing `∫ ⟨Dα, Dβ⟩ vol + ∫ ⟨δα, δβ⟩ vol`.
  rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm
    (β := (laplacian D δ hkl β).val)]
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · rw [laplacian_zero_add_one D δ hkl (by omega), laplacian_zero_add_one D δ hkl (by omega),
      integralTopForm_inner_codiff_diff o hD hadj _ α β h,
      integralTopForm_inner_codiff_diff o hD hadj _ β α h.symm,
      RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm]
  · rw [laplacian_add_one_zero, laplacian_add_one_zero,
      integralTopForm_inner_diff_codiff o hδ hadj hkl α β h,
      integralTopForm_inner_diff_codiff o hδ hadj hkl β α h.symm,
      RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm]
  · rw [integralTopForm_inner_laplacian_add_one_add_one o hD hδ hadj hkl α β h,
      integralTopForm_inner_laplacian_add_one_add_one o hD hδ hadj hkl β α h.symm,
      RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm (β := (D _ α).val),
      RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm (β := (δ hkl α).val)]

/-- **A Laplacian is nonnegative**: if `δ` is a formal adjoint of `D`, then `0 ≤ ∫_M ⟨Δα, α⟩ vol`
for `Δ = δD + Dδ` and every compactly supported smooth form `α`. -/
theorem integralTopForm_inner_laplacian_self_nonneg (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((laplacian D δ hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  -- Since `α` is compactly supported, `∫ ⟨δDα, α⟩ vol = ∫ |Dα|² vol` and
  -- `∫ ⟨Dδα, α⟩ vol = ∫ |δα|² vol`.
  have hup {l : ℕ} (hkl : k + 1 + l = m) : integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace I x) k ((δ hkl (D k α)).val x) (α.val x) •
        riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((D k α).val x) ((D k α).val x) • riemannianVolumeForm o x) := by
    rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm, hadj hkl α _ (.inl hα)]
  rcases k with _ | k <;> rcases l with _ | l
  · rw [laplacian_zero_zero, integralTopForm_inner_zero_left]
  · have : NeZero m := ⟨by omega⟩
    rw [laplacian_zero_add_one D δ hkl (by omega), hup]
    exact RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _
  · have : NeZero m := ⟨by omega⟩
    rw [laplacian_add_one_zero, hadj hkl _ α (.inr hα)]
    exact RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _
  · have : NeZero m := ⟨by omega⟩
    rw [laplacian_add_one_add_one D δ hkl (by omega),
      integralTopForm_inner_add_left o hkl _ _ α (.inr hα), hup, hadj hkl _ α (.inr hα)]
    exact add_nonneg (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)
      (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)

include hD in
/-- **The kernel of a Laplacian on functions**: if `δ` is a formal adjoint of `D` and `D`
preserves compact support, then a compactly supported smooth function `f` satisfies `Δf = 0`
for `Δ = δD` exactly when `Df = 0`. -/
theorem laplacian_eq_zero_iff_apply_eq_zero (hl : 0 + l = m) {f : SmoothForm I M ℝ 0}
    (hf : f ∈ compactlySupportedForms I M 0) : laplacian D δ hl f = 0 ↔ D 0 f = 0 := by
  rcases l with _ | l
  · simpa using (D 0 f).eq_zero_of_finrank_lt (by rw [← o.card_eq, Fintype.card_fin]; omega)
  have : NeZero m := ⟨by omega⟩
  have hl' : 0 + 1 + l = m := by omega
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [laplacian_zero_add_one D δ hl hl', h, map_zero]⟩
  -- `0 = ∫ ⟨Δf, f⟩ vol = ∫ |Df|² vol`, and the pairing is definite.
  have hint := integralTopForm_inner_codiff_diff o hD hadj hl' f f (.inl hf)
  rw [← laplacian_zero_add_one D δ hl hl', h, integralTopForm_inner_zero_left] at hint
  exact (integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hl' (hD hf)).1
    hint.symm

include hD hδ in
/-- **The kernel of a Laplacian in positive degree**: if `δ` is a formal adjoint of `D` and both
preserve compact support, then a compactly supported smooth `(k + 1)`-form `α` satisfies `Δα = 0`
for `Δ = δD + Dδ` exactly when `Dα = 0` and `δα = 0`. -/
theorem laplacian_eq_zero_iff (hkl : k + 1 + l = m) {α : SmoothForm I M ℝ (k + 1)}
    (hα : α ∈ compactlySupportedForms I M (k + 1)) :
    laplacian D δ hkl α = 0 ↔ D (k + 1) α = 0 ∧ δ hkl α = 0 := by
  have : NeZero m := ⟨by omega⟩
  -- The pairing `∫ |δα|² vol` is definite.
  have hdown : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((δ hkl α).val x) ((δ hkl α).val x) • riemannianVolumeForm o x) = 0 ↔ δ hkl α = 0 :=
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o
      (show k + (l + 1) = m by omega) (hδ hkl hα)
  rcases l with _ | l
  · have hd : D (k + 1) α = 0 :=
      SmoothForm.eq_zero_of_finrank_lt (by rw [← o.card_eq, Fintype.card_fin]; omega) _
    refine ⟨fun h ↦ ⟨hd, hdown.1 ?_⟩, fun h ↦ ?_⟩
    · rw [← integralTopForm_inner_diff_codiff o hδ hadj hkl α α (.inl hα),
        ← laplacian_add_one_zero, h, integralTopForm_inner_zero_left]
    · rw [laplacian_add_one_zero, h.2, map_zero]
  · have hkl' : k + 1 + 1 + l = m := by omega
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · -- `0 = ∫ ⟨Δα, α⟩ vol = ∫ |Dα|² vol + ∫ |δα|² vol`, a sum of nonnegative terms.
      have hint := integralTopForm_inner_laplacian_add_one_add_one o hD hδ hadj hkl α α (.inl hα)
      rw [h, integralTopForm_inner_zero_left, eq_comm, add_eq_zero_iff_of_nonneg_left
        (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)
        (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)] at hint
      exact ⟨(integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl'
        (hD hα)).1 hint.1, hdown.1 hint.2⟩
    · rw [laplacian_add_one_add_one D δ hkl hkl', h.1, h.2, map_zero, map_zero, add_zero]

end GreenLaplacian

section Boundaryless

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The codifferential is the formal adjoint of the exterior derivative**: on an oriented
boundaryless Riemannian manifold, for smooth forms `α` of degree `k` and `β` of degree `k + 1`,
one of them compactly supported, `∫_M ⟨dα, β⟩ vol = ∫_M ⟨α, d*β⟩ vol`, where `⟨·, ·⟩` is the
pointwise inner product of forms and `vol` the Riemannian volume form. -/
theorem integralTopForm_inner_mextDeriv_eq_inner_codifferential
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ k)
    (β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((codifferential o hkl β).val x) • riemannianVolumeForm o x) := by
  obtain rfl : m = k + l + 1 := by omega
  rw [mem_compactlySupportedForms, mem_compactlySupportedForms] at h
  have hkl' : k + (l + 1) = k + l + 1 := (add_assoc k l 1).symm
  -- Both `α ∧ ⋆β` and `α ∧ ⋆d*β` are compactly supported.
  have hγ := RoughForm.isCompact_tsupport_wedge_hodgeStar o hkl α.val β.val h
  have hδ : wedge α (hodgeStar o hkl' (codifferential o hkl β)) ∈
      compactlySupportedForms I M (k + (l + 1)) := by
    rw [mem_compactlySupportedForms, coe_wedge, coe_hodgeStar]
    exact RoughForm.isCompact_tsupport_wedge_hodgeStar o hkl' α.val _
      (h.imp_right fun hβ ↦ hβ.of_isClosed_subset (_root_.isClosed_tsupport _)
        (tsupport_codifferential_subset o hkl β))
  -- By Green's formula `⟨dα, β⟩ vol = ⟨α, d*β⟩ vol + d (α ∧ ⋆β)`, and Stokes kills the last term.
  have hdγ : IsSmoothForm I 0 (mextDeriv (RoughForm.wedge α.val (hodgeStar o hkl β).val)) := by
    simpa only [mextDerivₗ_apply, coe_wedge] using
      (mextDerivₗ I (k + l) (wedge α (hodgeStar o hkl β))).isSmoothForm.of_le (by simp)
  rw [sub_eq_iff_eq_add.mp (mextDeriv_wedge_hodgeStar o α β).symm,
    integralTopForm_add o hdγ _ (RoughForm.isCompact_tsupport_mextDeriv (by rwa [coe_hodgeStar])),
    integralTopForm_mextDeriv_eq_zero o
      (by simpa only [coe_wedge] using (wedge α (hodgeStar o hkl β)).isSmoothForm.of_le (by simp))
      (by rwa [coe_hodgeStar]), zero_add]
  all_goals rw [inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hkl']
  · exact (mem_compactlySupportedForms I).mp ((cast_mem_compactlySupportedForms_iff I hkl').mpr hδ)
  · exact (isSmoothForm _).of_le bot_le

/-! ### Green's formulas and positivity of the Hodge Laplacian -/

/-- **Green's formula for `d*d`**: on an oriented boundaryless Riemannian manifold,
`∫_M ⟨d*dα, β⟩ vol = ∫_M ⟨dα, dβ⟩ vol` for smooth `k`-forms `α` and `β`, one of them compactly
supported. -/
theorem integralTopForm_inner_codifferential_mextDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α β : SmoothForm I M ℝ k)
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((codifferential o hkl (mextDerivₗ I k α)).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).val x) ((mextDerivₗ I k β).val x) • riemannianVolumeForm o x) :=
  integralTopForm_inner_codiff_diff o (mextDerivₗ_mem_compactlySupportedForms I)
    (integralTopForm_inner_mextDeriv_eq_inner_codifferential o) hkl α β h

/-- **Green's formula for `dd*`**: on an oriented boundaryless Riemannian manifold,
`∫_M ⟨dd*α, β⟩ vol = ∫_M ⟨d*α, d*β⟩ vol` for smooth `(k + 1)`-forms `α` and `β`, one of them
compactly supported. -/
theorem integralTopForm_inner_mextDeriv_codifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M (k + 1) ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k (codifferential o hkl α)).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((codifferential o hkl α).val x) ((codifferential o hkl β).val x) •
          riemannianVolumeForm o x) :=
  integralTopForm_inner_diff_codiff o (codifferential_mem_compactlySupportedForms o)
    (integralTopForm_inner_mextDeriv_eq_inner_codifferential o) hkl α β h

/-- **The Dirichlet pairing of the Hodge Laplacian**: on an oriented boundaryless Riemannian
manifold, strictly between degree `0` and the top degree,
`∫_M ⟨Δα, β⟩ vol = ∫_M ⟨dα, dβ⟩ vol + ∫_M ⟨d*α, d*β⟩ vol` for smooth forms `α` and `β`, one of
them compactly supported. -/
theorem integralTopForm_inner_hodgeLaplacian_add_one_add_one
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m)
    (α β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M (k + 1) ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((hodgeLaplacian o hkl α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1 + 1)
        ((mextDerivₗ I (k + 1) α).val x) ((mextDerivₗ I (k + 1) β).val x) •
          riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((codifferential o hkl α).val x) ((codifferential o hkl β).val x) •
          riemannianVolumeForm o x) := by
  rw [hodgeLaplacian_def]
  exact integralTopForm_inner_laplacian_add_one_add_one o
    (mextDerivₗ_mem_compactlySupportedForms I)
    (codifferential_mem_compactlySupportedForms o)
    (integralTopForm_inner_mextDeriv_eq_inner_codifferential o) hkl α β h

/-- **The Hodge Laplacian is formally self-adjoint**: on an oriented boundaryless Riemannian
manifold, `∫_M ⟨Δα, β⟩ vol = ∫_M ⟨α, Δβ⟩ vol` for smooth `k`-forms `α` and `β`, one of them
compactly supported. -/
theorem integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : SmoothForm I M ℝ k)
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((hodgeLaplacian o hkl α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((hodgeLaplacian o hkl β).val x) • riemannianVolumeForm o x) := by
  rw [hodgeLaplacian_def]
  exact integralTopForm_inner_laplacian_eq_inner_laplacian o
    (mextDerivₗ_mem_compactlySupportedForms I)
    (codifferential_mem_compactlySupportedForms o)
    (integralTopForm_inner_mextDeriv_eq_inner_codifferential o) hkl α β h

/-- **The Hodge Laplacian is nonnegative**: on an oriented boundaryless Riemannian manifold,
`0 ≤ ∫_M ⟨Δα, α⟩ vol` for every compactly supported smooth form `α`. -/
theorem integralTopForm_inner_hodgeLaplacian_self_nonneg (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((hodgeLaplacian o hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  rw [hodgeLaplacian_def]
  exact integralTopForm_inner_laplacian_self_nonneg o
    (integralTopForm_inner_mextDeriv_eq_inner_codifferential o) hkl hα

/-- **The kernel of the Hodge Laplacian on functions**: on an oriented boundaryless Riemannian
manifold, a compactly supported smooth function `f` satisfies `Δf = 0` exactly when `df = 0`. -/
theorem hodgeLaplacian_eq_zero_iff_mextDeriv_eq_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) {f : SmoothForm I M ℝ 0} (hf : f ∈ compactlySupportedForms I M 0) :
    hodgeLaplacian o hl f = 0 ↔ mextDerivₗ I 0 f = 0 := by
  rw [hodgeLaplacian_def]
  exact laplacian_eq_zero_iff_apply_eq_zero o (mextDerivₗ_mem_compactlySupportedForms I)
    (integralTopForm_inner_mextDeriv_eq_inner_codifferential o) hl hf

/-- **Harmonic forms are closed and coclosed**: on an oriented boundaryless Riemannian manifold,
a compactly supported smooth `(k + 1)`-form `α` satisfies `Δα = 0` exactly when `dα = 0` and
`d*α = 0`. -/
theorem hodgeLaplacian_eq_zero_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    {α : SmoothForm I M ℝ (k + 1)} (hα : α ∈ compactlySupportedForms I M (k + 1)) :
    hodgeLaplacian o hkl α = 0 ↔ mextDerivₗ I (k + 1) α = 0 ∧ codifferential o hkl α = 0 := by
  rw [hodgeLaplacian_def]
  exact laplacian_eq_zero_iff o (mextDerivₗ_mem_compactlySupportedForms I)
    (codifferential_mem_compactlySupportedForms o)
    (integralTopForm_inner_mextDeriv_eq_inner_codifferential o) hkl hα

end Boundaryless

end SmoothForm

end TauCeti
