/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Topology

/-!
# Harmonic forms and de Rham cohomology

On an oriented Riemannian manifold `M` of dimension `m`, the harmonic `k`-forms are the kernel of
the Hodge Laplacian `Δ = d*d + dd*`, and the coexact `k`-forms are the image of the
codifferential `d*` of `(k + 1)`-forms (zero in the top degree).

This file proves the orthogonality half of the Hodge decomposition, which uses only that `d*` is
the formal adjoint of `d`. On a boundaryless manifold a closed form `α` is `L²`-orthogonal to a
coexact form `d*β`, and a coclosed form `β` to an exact form `dα`, for the pairing
`∫_M ⟨α, β⟩ vol`, provided `α` or `β` is compactly supported. Consequently, if `a - dα` is
coclosed then the coclosed summand of `a = dα + (a - dα)` is unique and
`∫_M |a|² vol = ∫_M |a - dα|² vol + ∫_M |dα|² vol`; pairing with `d1 = 0` also gives
`∫_M d*a vol = 0` for a compactly supported one-form `a`. On a compact
boundaryless manifold, where harmonic forms are exactly the closed and coclosed forms,
definiteness of the pairing gives:

* closed forms meet coexact forms only in `0`, and harmonic forms meet exact forms only in `0`;
* the harmonic, exact and coexact forms are independent: `ℋ ⊔ B` is disjoint from `B*`;
* the closed forms in `ℋ ⊔ B ⊔ B*` are exactly `ℋ ⊔ B`;
* harmonic forms are closed, and sending a harmonic form to its de Rham class is injective, so
  each de Rham class has at most one harmonic representative.

Since the Hodge star commutes with the Hodge Laplacian, it maps harmonic `k`-forms isomorphically
onto harmonic `(m - k)`-forms. In the two extreme degrees this gives the Hodge theorem without any
elliptic theory. Harmonic functions are the closed `0`-forms, that is the locally constant
functions, so every degree-zero class has exactly one harmonic representative. Harmonic `m`-forms
are the stars `f vol` of locally constant functions `f`. Each connected component `V` is clopen
and preconnected, so integration is injective on the compactly supported top classes on `V`, and
the class of the harmonic form `1_V vol` spans them. These classes span the top-degree cohomology,
so every top-degree class has exactly one harmonic representative; on a connected manifold the
harmonic top forms form a line.

The remaining analytic half of the Hodge theorem in the intermediate degrees is that
`ℋ ⊔ B ⊔ B*` is every smooth form; by the identity for closed forms above it makes every closed
form harmonic plus exact, so that the map from harmonic forms to de Rham cohomology is also
surjective. On manifolds modelled on `ℝⁿ` this is proved by elliptic theory in
`TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem`.

## Main definitions

* `TauCeti.harmonicForms`: the harmonic `k`-forms, the kernel of the Hodge Laplacian.
* `TauCeti.coexactForms`: the coexact `k`-forms, the image of the codifferential.
* `TauCeti.harmonicForms.toDeRhamCohomology`: on a compact boundaryless manifold, the de Rham
  class of a harmonic form.
* `TauCeti.harmonicForms.hodgeStar`: the Hodge star as an isomorphism of harmonic forms.
* `TauCeti.harmonicFormsZeroEquiv`, `TauCeti.harmonicFormsTopEquiv`: on a compact boundaryless
  manifold, harmonic functions and harmonic top forms are the locally constant functions.

## Main results

* `TauCeti.SmoothForm.integralTopForm_inner_codifferential_eq_zero_of_mextDeriv_eq_zero`,
  `TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero`: closed
  forms are orthogonal to coexact forms, and exact forms to coclosed forms, when one of the forms
  or the chosen primitive is compactly supported.
* `TauCeti.SmoothForm.mextDerivₗ_eq_of_codifferential_sub_eq_zero`: in a decomposition
  `a = dα + (a - dα)` with `a - dα` coclosed, the coclosed summand is unique.
* `TauCeti.SmoothForm.integralTopForm_inner_self_eq_add_of_codifferential_sub_eq_zero`: the
  Pythagorean identity `‖a‖² = ‖a - dα‖² + ‖dα‖²` in `L²` for such a decomposition, with its
  consequences `TauCeti.SmoothForm.integralTopForm_inner_self_sub_le_of_codifferential_sub_eq_zero`
  and `TauCeti.SmoothForm.integralTopForm_inner_self_mextDerivₗ_le_of_codifferential_sub_eq_zero`.
* `TauCeti.SmoothForm.integralTopForm_codifferential_smul_riemannianVolumeForm_eq_zero`: the
  codifferential of a compactly supported one-form has integral zero.
* `TauCeti.mem_harmonicForms_add_one_iff`: on a compact boundaryless manifold a form is harmonic
  exactly when it is closed and coclosed.
  `TauCeti.ofContMDiffSection_mem_harmonicForms_iff` states this for the exterior derivative and
  codifferential of smooth sections of `Λᵏ⁺¹ T*M`, and
  `TauCeti.ofContMDiffSection_mem_harmonicForms_zero_iff` and
  `TauCeti.ofContMDiffSection_mem_harmonicForms_top_iff` for sections in degree `0`, which
  are harmonic when closed, and in the top degree, which are harmonic when coclosed.
* `TauCeti.disjoint_closedForms_coexactForms`, `TauCeti.disjoint_harmonicForms_exactForms`,
  `TauCeti.disjoint_harmonicForms_sup_exactForms_coexactForms`: the Hodge summands are
  independent.
* `TauCeti.closedForms_inf_sup_coexactForms`: `Z ⊓ (ℋ ⊔ B ⊔ B*) = ℋ ⊔ B`.
* `TauCeti.harmonicForms.toDeRhamCohomology_injective`: a harmonic form with exact de Rham class
  vanishes.
* `TauCeti.hodgeStar_mem_harmonicForms_iff`: a form is harmonic exactly when its Hodge star is.
* `TauCeti.harmonicForms.toDeRhamCohomology_bijective_zero`: the Hodge theorem in degree zero.
* `TauCeti.mem_harmonicForms_top_iff`, `TauCeti.mem_harmonicForms_top_iff_of_preconnectedSpace`:
  harmonic top forms are the locally constant multiples of the volume form.
* `TauCeti.harmonicForms.toDeRhamCohomology_bijective_top`: the Hodge theorem in the top degree.
* `TauCeti.finrank_harmonicForms_top`: on a compact connected manifold the harmonic top forms
  form a line.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6.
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
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-! ### Harmonic and coexact forms -/

/-- The harmonic `k`-forms on an oriented Riemannian manifold of dimension `m = k + l`: the
kernel of the Hodge Laplacian `Δ = d*d + dd*`. -/
def harmonicForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Submodule ℝ (SmoothForm I M ℝ k) :=
  LinearMap.ker (SmoothForm.hodgeLaplacian o hkl)

-- Instance search for the additive group of this submodule of forms can time out, so it is
-- declared directly.
/-- The additive group of harmonic forms, as a submodule. -/
instance instAddCommGroupHarmonicForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    AddCommGroup (harmonicForms o hkl) :=
  Submodule.addCommGroup _

/-- A form is harmonic precisely when its Hodge Laplacian vanishes. -/
@[simp]
theorem mem_harmonicForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    α ∈ harmonicForms o hkl ↔ SmoothForm.hodgeLaplacian o hkl α = 0 :=
  LinearMap.mem_ker

/-- A smooth section of `Λᵏ T*M` is killed by the Hodge Laplacian of sections exactly when it is a
harmonic form. -/
theorem mem_ker_hodgeLaplacianSection_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m)
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯) :
    s ∈ LinearMap.ker (hodgeLaplacianSection o hkl) ↔
      SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hkl := by
  rw [mem_harmonicForms, ← ofContMDiffSection_hodgeLaplacianSection, LinearMap.mem_ker]
  simp only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.map_eq_zero_iff]

/-- The harmonic forms do not depend on the orientation. -/
@[simp]
theorem harmonicForms_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms (-o) hkl = harmonicForms o hkl := by
  ext α
  simp

/-- **The Hodge star preserves harmonic forms**: since `⋆Δ = Δ⋆`, the Hodge star of a harmonic
`k`-form on an oriented Riemannian manifold of dimension `m = k + l` is a harmonic `l`-form. -/
theorem hodgeStar_mem_harmonicForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) {α : SmoothForm I M ℝ k} (hα : α ∈ harmonicForms o hkl) :
    SmoothForm.hodgeStar o hkl α ∈ harmonicForms o hlk := by
  rw [mem_harmonicForms] at hα ⊢
  rw [← SmoothForm.hodgeStar_hodgeLaplacian, hα, map_zero]

/-- A form is harmonic exactly when its Hodge star is harmonic. -/
theorem hodgeStar_mem_harmonicForms_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    SmoothForm.hodgeStar o hkl α ∈ harmonicForms o hlk ↔ α ∈ harmonicForms o hkl := by
  refine ⟨fun h ↦ ?_, hodgeStar_mem_harmonicForms o hkl hlk⟩
  -- `α = (-1) ^ (k l) ⋆⋆α`.
  have h' := (harmonicForms o hkl).smul_mem ((-1 : ℝ) ^ (k * l))
    (hodgeStar_mem_harmonicForms o hlk hkl h)
  rwa [SmoothForm.hodgeStar_hodgeStar, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul] at h'

/-- **The Hodge star on harmonic forms**: on an oriented Riemannian manifold of dimension
`m = k + l`, the Hodge star is a linear isomorphism from the harmonic `k`-forms onto the harmonic
`l`-forms, with inverse `(-1) ^ (k l) ⋆`. -/
def harmonicForms.hodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) : harmonicForms o hkl ≃ₗ[ℝ] harmonicForms o hlk where
  toFun α := ⟨SmoothForm.hodgeStar o hkl α, hodgeStar_mem_harmonicForms o hkl hlk α.property⟩
  map_add' α β := Subtype.ext (map_add _ α.val β.val)
  map_smul' c α := Subtype.ext (map_smul _ c α.val)
  invFun β := (-1 : ℝ) ^ (k * l) •
    ⟨SmoothForm.hodgeStar o hlk β, hodgeStar_mem_harmonicForms o hlk hkl β.property⟩
  left_inv α := Subtype.ext <| by
    simp only [SetLike.val_smul, SmoothForm.hodgeStar_hodgeStar, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
  right_inv β := Subtype.ext <| by
    simp only [SetLike.val_smul, map_smul, SmoothForm.hodgeStar_hodgeStar, smul_smul, ← mul_pow,
      mul_comm l k, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The Hodge star of a harmonic form is the Hodge star of the underlying form. -/
@[simp]
theorem harmonicForms.coe_hodgeStar_apply (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (α : harmonicForms o hkl) :
    (harmonicForms.hodgeStar o hkl hlk α : SmoothForm I M ℝ l) = SmoothForm.hodgeStar o hkl α :=
  (rfl)

/-- The inverse of the Hodge star on harmonic forms is `(-1) ^ (k l) ⋆`. -/
@[simp]
theorem harmonicForms.coe_hodgeStar_symm_apply (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (β : harmonicForms o hlk) :
    ((harmonicForms.hodgeStar o hkl hlk).symm β : SmoothForm I M ℝ k) =
      (-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β :=
  (rfl)

/-- The coexact `k`-forms on an oriented Riemannian manifold of dimension `m = k + l`: the image
of the codifferential `d*` of `(k + 1)`-forms. They are zero in the top degree `k = m`. -/
def coexactForms (o : Manifold.Orientation I M (Fin m)) :
    ∀ {k l : ℕ}, k + l = m → Submodule ℝ (SmoothForm I M ℝ k)
  | _, 0, _ => ⊥
  | k, l + 1, hkl => LinearMap.range (SmoothForm.codifferential o (show k + 1 + l = m by omega))

/-- There are no nonzero coexact forms in the top degree. -/
@[simp]
theorem coexactForms_zero (o : Manifold.Orientation I M (Fin m)) (hkl : k + 0 = m) :
    coexactForms o hkl = ⊥ :=
  (rfl)

/-- Below the top degree, coexact forms are the range of the codifferential. -/
@[simp]
theorem coexactForms_add_one (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m) :
    coexactForms o hkl =
      LinearMap.range (SmoothForm.codifferential o (by omega : k + 1 + l = m)) :=
  (rfl)

/-- Below the top degree, a form is coexact precisely when it is the codifferential of a
form. -/
theorem mem_coexactForms_add_one (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m)
    (α : SmoothForm I M ℝ k) :
    α ∈ coexactForms o hkl ↔
      ∃ β, SmoothForm.codifferential o (by omega : k + 1 + l = m) β = α := by
  rw [coexactForms_add_one o hkl, LinearMap.mem_range]

/-- The coexact forms do not depend on the orientation. -/
@[simp]
theorem coexactForms_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    coexactForms (-o) hkl = coexactForms o hkl := by
  rcases l with _ | l
  · simp
  · ext α
    simp

/-- **Coexact forms are coclosed**: since `d* ∘ d* = 0`, the codifferential of a coexact form
vanishes. -/
theorem codifferential_eq_zero_of_mem_coexactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) {φ : SmoothForm I M ℝ (k + 1)} (hφ : φ ∈ coexactForms o hkl) :
    SmoothForm.codifferential o hkl φ = 0 := by
  rcases l with _ | l
  · simp_all
  · obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hkl φ).1 hφ
    exact SmoothForm.codifferential_codifferential o hkl _ β

/-! ### Orthogonality -/

namespace SmoothForm

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Closed forms are orthogonal to coexact forms**: on an oriented boundaryless Riemannian
manifold, if `dα = 0` then `∫_M ⟨α, d*β⟩ vol = 0`, when `α` or `β` is compactly supported. -/
theorem integralTopForm_inner_codifferential_eq_zero_of_mextDeriv_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) {α : SmoothForm I M ℝ k}
    (hα : mextDerivₗ I k α = 0) (β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      (α.val x) ((codifferential o hkl β).val x) • riemannianVolumeForm o x) = 0 := by
  rw [← integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl α β h, hα]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.map_zero₂, zero_smul]
  exact integralTopForm_zero o

/-- **Coclosed forms are orthogonal to exact forms**: on an oriented boundaryless Riemannian
manifold, if `d*β = 0` then `∫_M ⟨dα, β⟩ vol = 0`, when `α` or `β` is compactly supported. -/
theorem integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ k)
    {β : SmoothForm I M ℝ (k + 1)} (hβ : codifferential o hkl β = 0)
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
      ((mextDerivₗ I k α).val x) (β.val x) • riemannianVolumeForm o x) = 0 := by
  rw [integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl α β h, hβ]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, zero_smul]
  exact integralTopForm_zero o

/-- **The coclosed summand is unique**: on an oriented boundaryless Riemannian manifold, if both
`a - dα` and `a - dβ` are coclosed and `α - β` is compactly supported, then `dα = dβ`, so the two
coclosed forms agree. -/
theorem mextDerivₗ_eq_of_codifferential_sub_eq_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) {a : SmoothForm I M ℝ (k + 1)} {α β : SmoothForm I M ℝ k}
    (hα : codifferential o hkl (a - mextDerivₗ I k α) = 0)
    (hβ : codifferential o hkl (a - mextDerivₗ I k β) = 0)
    (hαβ : α - β ∈ compactlySupportedForms I M k) :
    mextDerivₗ I k α = mextDerivₗ I k β := by
  have : NeZero m := ⟨by omega⟩
  -- `d*d(α - β) = d*((a - dβ) - (a - dα)) = 0`, so `∫_M |d(α - β)|² vol = 0` by Green's formula.
  have hdd : codifferential o hkl (mextDerivₗ I k (α - β)) = 0 := by
    rw [map_sub, show mextDerivₗ I k α - mextDerivₗ I k β =
      (a - mextDerivₗ I k β) - (a - mextDerivₗ I k α) by abel, map_sub, hα, hβ, sub_zero]
  have h := integralTopForm_inner_codifferential_mextDeriv o hkl (α - β) (α - β) (.inl hαβ)
  rw [hdd, integralTopForm_inner_zero_left, eq_comm,
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
      (mextDerivₗ_mem_compactlySupportedForms I hαβ), map_sub, sub_eq_zero] at h
  exact h

/-- **The Pythagorean identity of the decomposition `a = dα + (a - dα)`**: on an oriented
boundaryless Riemannian manifold, if `a - dα` is coclosed, with `a` and `α` compactly supported,
then `∫_M |a|² vol = ∫_M |a - dα|² vol + ∫_M |dα|² vol`. -/
theorem integralTopForm_inner_self_eq_add_of_codifferential_sub_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    {a : SmoothForm I M ℝ (k + 1)} {α : SmoothForm I M ℝ k}
    (hα : codifferential o hkl (a - mextDerivₗ I k α) = 0)
    (ha : a ∈ compactlySupportedForms I M (k + 1)) (hαc : α ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1) (a.val x)
        (a.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
          ((a - mextDerivₗ I k α).val x) ((a - mextDerivₗ I k α).val x) •
        riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
          ((mextDerivₗ I k α).val x) ((mextDerivₗ I k α).val x) • riemannianVolumeForm o x) := by
  set b := a - mextDerivₗ I k α
  set c := mextDerivₗ I k α
  have hc : c ∈ compactlySupportedForms I M (k + 1) := mextDerivₗ_mem_compactlySupportedForms I hαc
  have hab : a = c + b := (add_sub_cancel c a).symm
  -- The cross term vanishes by orthogonality of exact and coclosed forms.
  rw [hab, integralTopForm_inner_add_add_self o hkl hc (Submodule.sub_mem _ ha hc),
    integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero o hkl α hα (.inl hαc),
    mul_zero, add_zero, add_comm]

/-- **The coclosed summand has smaller `L²` norm**: on an oriented boundaryless Riemannian
manifold, if `a - dα` is coclosed, with `a` and `α` compactly supported, then
`∫_M |a - dα|² vol ≤ ∫_M |a|² vol`. -/
theorem integralTopForm_inner_self_sub_le_of_codifferential_sub_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    {a : SmoothForm I M ℝ (k + 1)} {α : SmoothForm I M ℝ k}
    (hα : codifferential o hkl (a - mextDerivₗ I k α) = 0)
    (ha : a ∈ compactlySupportedForms I M (k + 1)) (hαc : α ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((a - mextDerivₗ I k α).val x) ((a - mextDerivₗ I k α).val x) •
      riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1) (a.val x)
        (a.val x) • riemannianVolumeForm o x) := by
  have : NeZero m := ⟨by omega⟩
  rw [integralTopForm_inner_self_eq_add_of_codifferential_sub_eq_zero o hkl hα ha hαc]
  exact le_add_of_nonneg_right
    (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)

/-- **The exact summand has smaller `L²` norm**: on an oriented boundaryless Riemannian manifold,
if `a - dα` is coclosed, with `a` and `α` compactly supported, then
`∫_M |dα|² vol ≤ ∫_M |a|² vol`. -/
theorem integralTopForm_inner_self_mextDerivₗ_le_of_codifferential_sub_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    {a : SmoothForm I M ℝ (k + 1)} {α : SmoothForm I M ℝ k}
    (hα : codifferential o hkl (a - mextDerivₗ I k α) = 0)
    (ha : a ∈ compactlySupportedForms I M (k + 1)) (hαc : α ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).val x) ((mextDerivₗ I k α).val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1) (a.val x)
        (a.val x) • riemannianVolumeForm o x) := by
  have : NeZero m := ⟨by omega⟩
  rw [integralTopForm_inner_self_eq_add_of_codifferential_sub_eq_zero o hkl hα ha hαc]
  exact le_add_of_nonneg_left
    (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)

/-- **The codifferential of a one-form has integral zero**: on an oriented boundaryless Riemannian
manifold, `∫_M d*a vol = 0` for every compactly supported smooth one-form `a`. It is the adjoint
identity `∫_M ⟨dα, a⟩ vol = ∫_M ⟨α, d*a⟩ vol` for the constant function `α = 1`. -/
theorem integralTopForm_codifferential_smul_riemannianVolumeForm_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m) {a : SmoothForm I M ℝ 1}
    (ha : a ∈ compactlySupportedForms I M 1) :
    integralTopForm o (fun x ↦ (codifferential o hkl a).val x 0 • riemannianVolumeForm o x) =
      0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  -- Pair `a` with the exterior derivative of the constant function `1`.
  have h := integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl
    (ofFunction (ContMDiffMap.const 1 : C^∞⟮I, M; ℝ⟯)) a (.inr ha)
  rw [mextDerivₗ_ofFunction_const, integralTopForm_inner_zero_left] at h
  rw [h]
  congr 1
  funext x
  rw [alternatingFormInner_zero_apply _ _ 0, coe_ofFunction, RoughForm.ofFunction_apply,
    ContMDiffMap.const_apply, one_mul]

end SmoothForm

/-! ### The Hodge summands on a compact manifold -/

section Compact

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Harmonic forms are closed and coclosed**: on a compact oriented boundaryless Riemannian
manifold, a `(k + 1)`-form is harmonic exactly when `dα = 0` and `d*α = 0`. -/
theorem mem_harmonicForms_add_one_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ (k + 1)) :
    α ∈ harmonicForms o hkl ↔
      mextDerivₗ I (k + 1) α = 0 ∧ SmoothForm.codifferential o hkl α = 0 := by
  rw [mem_harmonicForms, SmoothForm.hodgeLaplacian_eq_zero_iff o hkl
    (by simp [compactlySupportedForms_eq_top])]

/-- A smooth `(k + 1)`-form, read as a smooth section of `Λᵏ⁺¹ T*M`, is harmonic exactly when the
section is killed by the codifferential and the exterior derivative of sections. -/
theorem ofContMDiffSection_mem_harmonicForms_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m)
    (s : Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hkl ↔
      s ∈ LinearMap.ker (codifferentialSection o hkl) ⊓
        LinearMap.ker (mextDerivSection I M (k + 1)) := by
  rw [mem_harmonicForms_add_one_iff, ← ofContMDiffSection_mextDerivSection,
    ← ofContMDiffSection_codifferentialSection, and_comm, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.mem_ker]
  simp only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.map_eq_zero_iff]

/-- **Harmonic functions are locally constant**: on a compact oriented boundaryless Riemannian
manifold, a function is harmonic exactly when its differential vanishes. -/
theorem mem_harmonicForms_zero_iff (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m)
    (f : SmoothForm I M ℝ 0) :
    f ∈ harmonicForms o hl ↔ mextDerivₗ I 0 f = 0 := by
  rw [mem_harmonicForms, SmoothForm.hodgeLaplacian_eq_zero_iff_mextDeriv_eq_zero o hl
    (by simp [compactlySupportedForms_eq_top])]

/-- A smooth function, read as a smooth section of `Λ⁰ T*M`, is harmonic exactly when the section
is killed by the exterior derivative of sections. -/
theorem ofContMDiffSection_mem_harmonicForms_zero_iff (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m)
    (s : Cₛ^∞⟮I; E [⋀^Fin 0]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hl ↔
      s ∈ LinearMap.ker (mextDerivSection I M 0) := by
  rw [mem_harmonicForms_zero_iff, ← ofContMDiffSection_mextDerivSection, LinearMap.mem_ker]
  simp only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.map_eq_zero_iff]

/-- A smooth top form, read as a smooth section of `Λᵐ T*M`, is harmonic exactly when the section
is killed by the codifferential of sections: every top form is closed. -/
theorem ofContMDiffSection_mem_harmonicForms_top_iff
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 0 = m)
    (s : Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hkl ↔
      s ∈ LinearMap.ker (codifferentialSection o hkl) := by
  have h : Module.finrank ℝ E ≤ k + 1 := by
    rw [← o.card_eq, Fintype.card_fin]
    omega
  rw [ofContMDiffSection_mem_harmonicForms_iff, mextDerivSection_eq_zero_of_finrank_le h,
    LinearMap.ker_zero, inf_top_eq]

/-- **Harmonic sections are closed and coclosed**: on a compact oriented boundaryless Riemannian
manifold, the kernel of the Hodge Laplacian on the smooth sections of `Λᵏ⁺¹ T*M` consists of the
sections killed by the codifferential and the exterior derivative. -/
theorem ker_hodgeLaplacianSection (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    LinearMap.ker (hodgeLaplacianSection o hkl) =
      LinearMap.ker (codifferentialSection o hkl) ⊓ LinearMap.ker (mextDerivSection I M (k + 1)) :=
  Submodule.ext fun s ↦ (mem_ker_hodgeLaplacianSection_iff o hkl s).trans
    (ofContMDiffSection_mem_harmonicForms_iff o hkl s)

/-- On a compact oriented boundaryless Riemannian manifold, the kernel of the Hodge Laplacian on
the smooth sections of `Λ⁰ T*M` consists of the sections killed by the exterior derivative. -/
theorem ker_hodgeLaplacianSection_zero (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m) :
    LinearMap.ker (hodgeLaplacianSection o hl) = LinearMap.ker (mextDerivSection I M 0) :=
  Submodule.ext fun s ↦ (mem_ker_hodgeLaplacianSection_iff o hl s).trans
    (ofContMDiffSection_mem_harmonicForms_zero_iff o hl s)

/-- On a compact oriented boundaryless Riemannian manifold of dimension `m = k + 1`, the kernel of
the Hodge Laplacian on the smooth sections of `Λᵐ T*M` consists of the sections killed by the
codifferential. -/
theorem ker_hodgeLaplacianSection_top (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 0 = m) :
    LinearMap.ker (hodgeLaplacianSection o hkl) = LinearMap.ker (codifferentialSection o hkl) :=
  Submodule.ext fun s ↦ (mem_ker_hodgeLaplacianSection_iff o hkl s).trans
    (ofContMDiffSection_mem_harmonicForms_top_iff o hkl s)

/-- On a compact oriented boundaryless Riemannian manifold, harmonic forms are closed. -/
theorem harmonicForms_le_closedForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl ≤ closedForms I M k := by
  intro α hα
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  rcases k with _ | k
  · exact (mem_harmonicForms_zero_iff o hkl α).1 hα
  · exact ((mem_harmonicForms_add_one_iff o hkl α).1 hα).1

/-- On a compact oriented boundaryless Riemannian manifold, harmonic `(k + 1)`-forms are
coclosed. -/
theorem codifferential_eq_zero_of_mem_harmonicForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) {α : SmoothForm I M ℝ (k + 1)} (hα : α ∈ harmonicForms o hkl) :
    SmoothForm.codifferential o hkl α = 0 :=
  ((mem_harmonicForms_add_one_iff o hkl α).1 hα).2

/-- **A closed coexact form vanishes**: on a compact oriented boundaryless Riemannian manifold,
closed and coexact forms meet only in `0`. -/
theorem disjoint_closedForms_coexactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) : Disjoint (closedForms I M k) (coexactForms o hkl) := by
  rcases l with _ | l
  · simp
  have : NeZero m := ⟨by omega⟩
  have hkl' : k + 1 + l = m := by omega
  rw [Submodule.disjoint_def]
  rintro φ hφ hφ'
  obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hkl φ).1 hφ'
  -- `∫ |d*β|² vol = ∫ ⟨d*β, d*β⟩ vol` vanishes since `d*β` is closed, and the pairing is definite.
  refine (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
    (by simp [compactlySupportedForms_eq_top])).1 ?_
  exact SmoothForm.integralTopForm_inner_codifferential_eq_zero_of_mextDeriv_eq_zero o hkl'
    ((mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 hφ) β
    (.inr (by simp [compactlySupportedForms_eq_top]))

/-- **A coclosed exact form vanishes**: on a compact oriented boundaryless Riemannian manifold,
an exact `(k + 1)`-form `φ` with `d*φ = 0` is zero. -/
theorem eq_zero_of_mem_exactForms_of_codifferential_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) {φ : SmoothForm I M ℝ (k + 1)}
    (hφ : φ ∈ exactForms I M (k + 1)) (hφ' : SmoothForm.codifferential o hkl φ = 0) : φ = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [exactForms_succ, LinearMap.mem_range] at hφ
  obtain ⟨α, rfl⟩ := hφ
  -- `∫ |dα|² vol = ∫ ⟨dα, dα⟩ vol` vanishes since `dα` is coclosed, and the pairing is definite.
  refine (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
    (by simp [compactlySupportedForms_eq_top])).1 ?_
  exact SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero o hkl α hφ'
    (.inl (by simp [compactlySupportedForms_eq_top]))

/-- **A harmonic exact form vanishes**: on a compact oriented boundaryless Riemannian manifold,
harmonic and exact forms meet only in `0`. -/
theorem disjoint_harmonicForms_exactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) : Disjoint (harmonicForms o hkl) (exactForms I M k) := by
  rcases k with _ | k
  · simp
  rw [Submodule.disjoint_def]
  exact fun φ hφ hφ' ↦ eq_zero_of_mem_exactForms_of_codifferential_eq_zero o hkl hφ'
    (codifferential_eq_zero_of_mem_harmonicForms o hkl hφ)

/-- **The Hodge summands are independent**: on a compact oriented boundaryless Riemannian
manifold, the sum of the harmonic and exact forms meets the coexact forms only in `0`. Together
with `TauCeti.disjoint_harmonicForms_exactForms` this makes the sum `ℋ ⊔ B ⊔ B*` direct. -/
theorem disjoint_harmonicForms_sup_exactForms_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Disjoint (harmonicForms o hkl ⊔ exactForms I M k) (coexactForms o hkl) :=
  (disjoint_closedForms_coexactForms o hkl).mono_left
    (sup_le (harmonicForms_le_closedForms o hkl) (exactForms_le_closedForms I k))

/-- **The closed part of the Hodge sum**: on a compact oriented boundaryless Riemannian manifold,
the closed forms in `ℋ ⊔ B ⊔ B*` are exactly `ℋ ⊔ B`. Thus once every form lies in `ℋ ⊔ B ⊔ B*`,
every closed form is a harmonic form plus an exact form. -/
theorem closedForms_inf_sup_coexactForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) :
    closedForms I M k ⊓ (harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl) =
      harmonicForms o hkl ⊔ exactForms I M k := by
  rw [inf_comm, sup_inf_assoc_of_le _
      (sup_le (harmonicForms_le_closedForms o hkl) (exactForms_le_closedForms I k)),
    inf_comm, (disjoint_closedForms_coexactForms o hkl).eq_bot, sup_bot_eq]

/-! ### Harmonic representatives of de Rham classes -/

/-- The de Rham class of a harmonic form on a compact oriented boundaryless Riemannian
manifold. -/
def harmonicForms.toDeRhamCohomology (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl →ₗ[ℝ] deRhamCohomology I M k :=
  deRhamCohomology.mk I k ∘ₗ Submodule.inclusion (harmonicForms_le_closedForms o hkl)

/-- A harmonic form is sent to the de Rham class of the underlying closed form. -/
@[simp]
theorem harmonicForms.toDeRhamCohomology_apply (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : harmonicForms o hkl) :
    harmonicForms.toDeRhamCohomology o hkl α =
      deRhamCohomology.mk I k ⟨α.val, harmonicForms_le_closedForms o hkl α.property⟩ :=
  (rfl)

/-- **Harmonic representatives are unique**: on a compact oriented boundaryless Riemannian
manifold, a harmonic form whose de Rham class vanishes is zero, so the de Rham class map on
harmonic forms is injective. -/
theorem harmonicForms.toDeRhamCohomology_injective (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) : Function.Injective (harmonicForms.toDeRhamCohomology o hkl) := by
  -- The difference of two harmonic forms with the same class is harmonic and exact.
  intro α β h
  rw [harmonicForms.toDeRhamCohomology_apply, harmonicForms.toDeRhamCohomology_apply,
    ← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff] at h
  exact Subtype.ext (sub_eq_zero.1 (Submodule.disjoint_def.1
    (disjoint_harmonicForms_exactForms o hkl) _ (sub_mem α.property β.property) h))

/-! ### The Hodge theorem in degree zero -/

/-- On a compact oriented boundaryless Riemannian manifold, the harmonic functions are exactly the
closed `0`-forms. -/
@[simp]
theorem harmonicForms_zero_eq_closedForms (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) : harmonicForms o hl = closedForms I M 0 := by
  ext f
  rw [mem_harmonicForms_zero_iff, mem_closedForms_iff_mextDerivₗ_eq_zero]

/-- **The Hodge theorem in degree zero**: on a compact oriented boundaryless Riemannian manifold,
every degree-zero de Rham class has exactly one harmonic representative. -/
theorem harmonicForms.toDeRhamCohomology_bijective_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) : Function.Bijective (harmonicForms.toDeRhamCohomology o hl) := by
  refine ⟨harmonicForms.toDeRhamCohomology_injective o hl, fun c ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I 0 c
  exact ⟨⟨φ.val, (harmonicForms_zero_eq_closedForms o hl).ge φ.property⟩,
    harmonicForms.toDeRhamCohomology_apply o hl _⟩

/-- **Harmonic functions are the locally constant functions**: on a compact oriented boundaryless
Riemannian manifold, the harmonic functions form the space of locally constant real functions. -/
def harmonicFormsZeroEquiv (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m) :
    harmonicForms o hl ≃ₗ[ℝ] LocallyConstant M ℝ :=
  LinearEquiv.ofEq _ _ (harmonicForms_zero_eq_closedForms o hl) ≪≫ₗ closedFormsZeroEquiv I M

/-- The locally constant function of a harmonic function is its value on the empty tuple. -/
@[simp]
theorem harmonicFormsZeroEquiv_apply (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m)
    (f : harmonicForms o hl) (x : M) : harmonicFormsZeroEquiv o hl f x = f.val.val x 0 := by
  rw [harmonicFormsZeroEquiv, LinearEquiv.trans_apply, closedFormsZeroEquiv_apply,
    LinearEquiv.coe_ofEq_apply]

/-- The harmonic function of a locally constant function is its `0`-form. -/
@[simp]
theorem coe_harmonicFormsZeroEquiv_symm_apply (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + l = m) (f : LocallyConstant M ℝ) :
    ((harmonicFormsZeroEquiv o hl).symm f).val.val = RoughForm.ofFunction I f := by
  rw [harmonicFormsZeroEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, coe_closedFormsZeroEquiv_symm_apply]

/-! ### The Hodge theorem in the top degree -/

/-- **Harmonic top forms**: on a compact oriented boundaryless Riemannian manifold of dimension
`m`, the Hodge star identifies the harmonic `m`-forms with the locally constant real functions;
the inverse sends `f` to `f vol`. -/
def harmonicFormsTopEquiv (o : Manifold.Orientation I M (Fin m)) (hm : m + 0 = m) :
    harmonicForms o hm ≃ₗ[ℝ] LocallyConstant M ℝ :=
  harmonicForms.hodgeStar o hm (Nat.zero_add m) ≪≫ₗ harmonicFormsZeroEquiv o (Nat.zero_add m)

/-- The locally constant function of a harmonic top form `α` is `⋆α`. -/
@[simp]
theorem harmonicFormsTopEquiv_apply (o : Manifold.Orientation I M (Fin m)) (hm : m + 0 = m)
    (α : harmonicForms o hm) (x : M) :
    harmonicFormsTopEquiv o hm α x = (SmoothForm.hodgeStar o hm α.val).val x 0 := by
  rw [harmonicFormsTopEquiv, LinearEquiv.trans_apply, harmonicFormsZeroEquiv_apply,
    harmonicForms.coe_hodgeStar_apply]

/-- The harmonic top form of a locally constant function `f` is `f vol`. -/
@[simp]
theorem coe_harmonicFormsTopEquiv_symm_apply (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) (f : LocallyConstant M ℝ) :
    ((harmonicFormsTopEquiv o hm).symm f).val.val = fun x ↦ f x • riemannianVolumeForm o x := by
  rw [harmonicFormsTopEquiv, LinearEquiv.symm_trans_apply,
    harmonicForms.coe_hodgeStar_symm_apply, Nat.mul_zero, pow_zero, one_smul,
    SmoothForm.coe_hodgeStar, coe_harmonicFormsZeroEquiv_symm_apply,
    RoughForm.hodgeStar_ofFunction]

/-- **Harmonic top forms are the locally constant multiples of the volume form**: on a compact
oriented boundaryless Riemannian manifold of dimension `m`, an `m`-form is harmonic exactly when it
is `f vol` for a locally constant function `f`. -/
theorem mem_harmonicForms_top_iff (o : Manifold.Orientation I M (Fin m)) (hm : m + 0 = m)
    (α : SmoothForm I M ℝ m) :
    α ∈ harmonicForms o hm ↔
      ∃ f : LocallyConstant M ℝ, α.val = fun x ↦ f x • riemannianVolumeForm o x := by
  refine ⟨fun hα ↦ ⟨harmonicFormsTopEquiv o hm ⟨α, hα⟩, ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · rw [← coe_harmonicFormsTopEquiv_symm_apply o hm, LinearEquiv.symm_apply_apply]
  · rw [← coe_harmonicFormsTopEquiv_symm_apply o hm f] at hf
    exact (Subtype.ext hf : α = _) ▸ ((harmonicFormsTopEquiv o hm).symm f).property

/-- **Harmonic top forms on a preconnected manifold**: on a compact preconnected oriented
boundaryless Riemannian manifold of dimension `m`, an `m`-form is harmonic exactly when it is a
constant multiple of the volume form. -/
theorem mem_harmonicForms_top_iff_of_preconnectedSpace [PreconnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) (hm : m + 0 = m) (α : SmoothForm I M ℝ m) :
    α ∈ harmonicForms o hm ↔ ∃ c : ℝ, α.val = c • riemannianVolumeForm o := by
  rw [mem_harmonicForms_top_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨LocallyConstant.const M c, hc⟩⟩
  obtain ⟨c, rfl⟩ := f.exists_eq_const
  exact ⟨c, hf⟩

open compactlySupportedDeRhamCohomology in
/-- **The Hodge theorem in the top degree**: on a compact oriented boundaryless Riemannian
manifold of dimension `m`, every de Rham class of degree `m` has exactly one harmonic
representative. -/
theorem harmonicForms.toDeRhamCohomology_bijective_top (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) : Function.Bijective (harmonicForms.toDeRhamCohomology o hm) := by
  refine ⟨harmonicForms.toDeRhamCohomology_injective o hm, fun c ↦ ?_⟩
  let _ : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  -- The compactly supported classes whose de Rham class has a harmonic representative.
  let K := (LinearMap.range (harmonicForms.toDeRhamCohomology o hm)).comap
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M m)
  -- It suffices that `K` contains the classes from each connected component, which is clopen.
  let V (x : M) : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hK : K = ⊤ := by
    refine eq_top_of_forall_range_extendByZeroTop_le (by simpa using o.card_eq.ge) V
      (fun x ↦ mem_connectedComponent) ?_
    rintro x _ ⟨y, rfl⟩
    have : PreconnectedSpace (V x) := Subtype.preconnectedSpace isPreconnected_connectedComponent
    have : CompactSpace (V x) := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    -- The harmonic form `1_V vol` of the component `V` lies in `K` and comes from `H^m_c(V)`.
    let h := (harmonicFormsTopEquiv o hm).symm
      (LocallyConstant.charFn ℝ (isClopen_connectedComponent (x := x)))
    let φ : compactlySupportedClosedForms I M m := ⟨h.val, (mem_compactlySupportedClosedForms I).2
      ⟨by simp [compactlySupportedForms_eq_top], harmonicForms_le_closedForms o hm h.property⟩⟩
    have hφ : harmonicForms.toDeRhamCohomology o hm h =
        compactlySupportedDeRhamCohomology.toDeRhamCohomology I M m (mk I m φ) := by
      simp [φ]
    have hsupp : tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val ⊆ V x := by
      refine closure_minimal (fun y hy ↦ by_contra fun hyV ↦ hy ?_) isClosed_connectedComponent
      have hy0 : LocallyConstant.charFn ℝ (isClopen_connectedComponent (x := x)) y = 0 :=
        (LocallyConstant.charFn_eq_zero ℝ y _).2 hyV
      -- The final `rfl` identifies the zero of the fibre with the zero of the model fibre.
      exact (congrFun (coe_harmonicFormsTopEquiv_symm_apply o hm _) y).trans
        (by rw [hy0, zero_smul]; rfl)
    obtain ⟨z, hz⟩ := mk_mem_range_extendByZeroTop (V x) φ hsupp
    -- The class `z` has nonzero integral: otherwise it vanishes, and with it `1_V vol`.
    have hz0 : integral (o.restrict (V x)) z ≠ 0 := by
      intro h0
      have hh : h = 0 := harmonicForms.toDeRhamCohomology_injective o hm <| by
        rw [hφ, ← hz, (injective_iff_map_eq_zero _).1 (injective_integral (o.restrict (V x))) z h0,
          map_zero, map_zero, map_zero]
      exact (LocallyConstant.charFn_eq_zero ℝ x _).1 (DFunLike.congr_fun
        ((harmonicFormsTopEquiv o hm).symm.map_eq_zero_iff.1 hh) x) mem_connectedComponent
    -- Integration is injective on `H^m_c(V)`, so `y` is a multiple of `z`.
    have hy : y = (integral (o.restrict (V x)) y / integral (o.restrict (V x)) z) • z :=
      injective_integral (o.restrict (V x)) <| by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz0]
    rw [hy, map_smul, hz]
    exact K.smul_mem _ (Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨h, hφ⟩))
  obtain ⟨c, rfl⟩ := (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I m).2 c
  exact LinearMap.mem_range.1 (Submodule.mem_comap.1 (hK.ge Submodule.mem_top))

/-- **Harmonic top forms on a connected manifold form a line**: on a compact connected oriented
boundaryless Riemannian manifold of dimension `m`, the harmonic `m`-forms are one-dimensional. -/
theorem finrank_harmonicForms_top [ConnectedSpace M] (o : Manifold.Orientation I M (Fin m))
    (hm : m + 0 = m) : Module.finrank ℝ (harmonicForms o hm) = 1 :=
  ((harmonicFormsTopEquiv o hm).trans (deRhamCohomologyZeroEquiv I M).symm).finrank_eq.trans
    (finrank_deRhamCohomology_zero I M)

end Compact

end TauCeti
