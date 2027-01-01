/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Hom
import TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Nondegenerate bivector fields and nondegenerate two-forms

A bivector field `π` on a finite-dimensional real manifold is *nondegenerate*
(`TauCeti.MultivectorField.IsNondegenerate`) when at every point only the zero covector pairs to
zero with every covector, that is, when `π♯ : T*M → TM`, `β(π♯α) = π(α, β)`, is invertible.
Nondegenerate bivector fields are the same as nondegenerate two-forms, through

`π♯ = -(σ♭)⁻¹`, where `σ♭ v = σ(v, ·)`:

* a nondegenerate two-form `σ` has the bivector field
  `TauCeti.SmoothTwoForm.IsNondegenerate.toBivector`, with `π(α, β) = σ((σ♭)⁻¹ α, (σ♭)⁻¹ β)`, whose
  sharp map is `-(σ♭)⁻¹` (`TauCeti.SmoothTwoForm.IsNondegenerate.sharp_toBivector_apply`);
* a nondegenerate bivector field `π` has the two-form
  `TauCeti.MultivectorField.IsNondegenerate.toTwoForm`, whose flat map takes `π♯α` to `-α`
  (`TauCeti.MultivectorField.IsNondegenerate.flat_toTwoForm_sharp`);
* the two constructions are inverse to each other
  (`TauCeti.SmoothTwoForm.nondegenerateEquivBivector`).

No closedness of the two-form and no Jacobi identity of the bivector field is involved.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Chapter 2 (nondegenerate Poisson
  structures). The sign `π♯ = -(σ♭)⁻¹` makes `π(df, dg)` the bracket `σ(X_f, X_g)` of the
  Hamiltonian vector fields `ι_{X_f} σ = df`.
-/

public section

noncomputable section

open Bundle (TotalSpace Trivial)
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

local notation "Ω¹" => Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯

/-! ### Nondegenerate bivector fields -/

namespace MultivectorField

omit [FiniteDimensional ℝ E] in
/-- A bivector field `π` is *nondegenerate* when at every point `x` the only covector `α` with
`π x (α, β) = 0` for every covector `β` is zero. -/
def IsNondegenerate [IsManifold I 1 M] (π : MultivectorField I M 2) : Prop :=
  ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), (∀ β, π x ![α, β] = 0) → α = 0

omit [FiniteDimensional ℝ E] in
/-- The defining condition of a nondegenerate bivector field. -/
theorem isNondegenerate_iff [IsManifold I 1 M] {π : MultivectorField I M 2} :
    π.IsNondegenerate ↔
      ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), (∀ β, π x ![α, β] = 0) → α = 0 :=
  Iff.rfl

variable [IsManifold I ∞ M] {π : MultivectorField I M 2}

/-- For a nondegenerate bivector field `π`, the vector field `π♯α` vanishes exactly where the
covector field `α` does. -/
theorem IsNondegenerate.sharp_apply_eq_zero_iff (h : π.IsNondegenerate) {α : Ω¹} {x : M} :
    π.sharp α x = 0 ↔ α x = 0 := by
  refine ⟨fun hα ↦ h x _ fun β ↦ by rw [← apply_sharp_apply, hα, map_zero], fun hα ↦ ?_⟩
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun β ↦ ?_
  rw [apply_sharp_apply]
  exact (π x).map_coord_zero 0 hα

/-! ### The two-form of a nondegenerate bivector field -/

/-- The flat map `α ↦ π(α, ·)` of a bivector field at `x`: `ContinuousAlternatingMap.flatL`, as a
map on the cotangent space rather than on the dual of the model space. -/
private def flatAt (π : MultivectorField I M 2) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousAlternatingMap.flatL ℝ (E →L[ℝ] ℝ) ℝ (π x)

omit [FiniteDimensional ℝ E] in
private theorem flatAt_apply (π : MultivectorField I M 2) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : π.flatAt x α β = π x ![α, β] :=
  ContinuousAlternatingMap.flatL_apply_apply (E := E →L[ℝ] ℝ) (π x) α β

/-- At every point, each covector `α` has a vector `π♯α` with `β(π♯α) = π(α, β)`. -/
private theorem exists_forall_apply_eq (π : MultivectorField I M 2) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : ∃ v : TangentSpace I x, ∀ β, β v = π x ![α, β] :=
  ⟨(bundleDoubleDualEquiv (𝕜 := ℝ) (F := E) (TangentSpace I : M → Type _) x).symm
    (π.flatAt x α), fun β ↦ by rw [apply_bundleDoubleDualEquiv_symm, flatAt_apply]⟩

private theorem IsNondegenerate.isInvertible_flatAt (h : π.IsNondegenerate) (x : M) :
    (π.flatAt x).IsInvertible := by
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] ℝ))
  refine ContinuousLinearMap.isInvertible_of_injective
    ((injective_iff_map_eq_zero _).2 fun α hα ↦ h x α fun β ↦ ?_)
  rw [← flatAt_apply, hα, zero_apply]

/-- The linear map `(π♯)⁻¹ : T_x M → T*_x M` of a nondegenerate bivector field. -/
private def sharpInverseAt (π : MultivectorField I M 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (π.flatAt x).inverse ∘L bundleDoubleDual (F := E) (TangentSpace I : M → Type _) x

private theorem IsNondegenerate.contMDiff_sharpInverseAt (h : π.IsNondegenerate) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        x (π.sharpInverseAt x)) := by
  -- Naming these instances keeps the nested spaces of linear maps within the search budget.
  let : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  let : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  have hπ := ContMDiff.clm_bundle_inverse (F₁ := E →L[ℝ] ℝ) (F₂ := StrongDual ℝ (StrongDual ℝ E))
    (E₁ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (E₂ := fun x : M ↦ StrongDual ℝ (StrongDual ℝ (TangentSpace I x)))
    (b := fun x : M ↦ x) (ϕ := π.flatAt) (IM := I) (IB := I) (n := ∞)
    (fun x ↦ contMDiffAt_bilinear_of_continuousAlternatingMap_bundle (b := fun x ↦ x)
      (E₁ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (E₂ := Trivial M ℝ)
      (α := fun x ↦ π x) (β := π.flatAt) (π.contMDiff x) π.flatAt_apply)
    h.isInvertible_flatAt
  exact hπ.clm_bundle_comp (contMDiff_bundleDoubleDual (TangentSpace I : M → Type _))

/-- The bundle map `(π♯)⁻¹ : TM → T*M` of a nondegenerate bivector field. -/
private def IsNondegenerate.sharpInverse (h : π.IsNondegenerate) :
    Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯ :=
  ⟨π.sharpInverseAt, h.contMDiff_sharpInverseAt⟩

/-- `(π♯)⁻¹ v` is the only covector `α` with `β v = π(α, β)` for every covector `β`. -/
private theorem IsNondegenerate.sharpInverse_eq_iff (h : π.IsNondegenerate) {x : M}
    {v : TangentSpace I x} {α : TangentSpace I x →L[ℝ] ℝ} :
    h.sharpInverse x v = α ↔ ∀ β, β v = π x ![α, β] := by
  -- This unfolds the definition of `sharpInverse`.
  have hv : h.sharpInverse x v = (π.flatAt x).inverse
      (bundleDoubleDual (F := E) (TangentSpace I : M → Type _) x v) := rfl
  rw [hv, (h.isInvertible_flatAt x).inverse_apply_eq, ContinuousLinearMap.ext_iff]
  simp only [bundleDoubleDual_apply, flatAt_apply]

/-- **The two-form of a nondegenerate bivector field** `π`: the two-form `σ` with
`σ(π♯α, π♯β) = π(α, β)` for covectors `α`, `β`
(`TauCeti.MultivectorField.IsNondegenerate.eval₂_toTwoForm_sharp`). Its flat map is `σ♭ = -(π♯)⁻¹`
(`TauCeti.MultivectorField.IsNondegenerate.flat_toTwoForm_sharp`). -/
def IsNondegenerate.toTwoForm (h : π.IsNondegenerate) : SmoothTwoForm I M :=
  .ofContMDiffSection (π.compContinuousLinearMap h.sharpInverse)

private theorem IsNondegenerate.toTwoForm_val_apply (h : π.IsNondegenerate) (x : M)
    (v w : TangentSpace I x) :
    h.toTwoForm.val x ![v, w] = π x ![h.sharpInverse x v, h.sharpInverse x w] := by
  have hx : h.toTwoForm.val x = (π x).compContinuousLinearMap (h.sharpInverse x) := by
    refine (SmoothForm.toContMDiffSection_apply h.toTwoForm x).symm.trans ?_
    rw [toTwoForm, SmoothForm.toContMDiffSection_ofContMDiffSection]
    exact ContMDiffSection.compContinuousLinearMap_apply ..
  rw [hx, ContinuousAlternatingMap.compContinuousLinearMap_apply, Matrix.comp_vec2]

/-- **The flat map of the two-form of a nondegenerate bivector field**, `σ♭ = -(π♯)⁻¹`, at a point:
if `v = π♯α`, that is, `β v = π(α, β)` for every covector `β`, then `σ♭ v = -α`. -/
theorem IsNondegenerate.flat_toTwoForm_eq_neg (h : π.IsNondegenerate) {x : M}
    {v : TangentSpace I x} {α : TangentSpace I x →L[ℝ] ℝ} (hα : ∀ β, β v = π x ![α, β]) :
    h.toTwoForm.flat x v = -α := by
  ext w
  rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply, toTwoForm_val_apply,
    h.sharpInverse_eq_iff.2 hα, neg_apply, (h.sharpInverse_eq_iff.1 rfl) α]
  exact (π x).apply_vecCons_swap _ _

/-- **The flat map of the two-form of a nondegenerate bivector field** is `σ♭ = -(π♯)⁻¹`: it takes
`π♯α` to `-α`. -/
@[simp]
theorem IsNondegenerate.flat_toTwoForm_sharp (h : π.IsNondegenerate) (α : Ω¹) (x : M) :
    h.toTwoForm.flat x (π.sharp α x) = -α x :=
  h.flat_toTwoForm_eq_neg (π.apply_sharp_apply α x)

/-- The two-form `σ` of a nondegenerate bivector field `π` satisfies `σ(π♯α, π♯β) = π(α, β)`. -/
theorem IsNondegenerate.eval₂_toTwoForm_sharp (h : π.IsNondegenerate) (α β : Ω¹) (x : M) :
    SmoothBundleForm.eval₂ h.toTwoForm x (π.sharp α x) (π.sharp β x) = π x ![α x, β x] := by
  rw [← SmoothTwoForm.flat_apply, h.flat_toTwoForm_sharp, neg_apply, apply_sharp_apply]
  exact ((π x).apply_vecCons_swap _ _).symm

/-- The two-form of a nondegenerate bivector field is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_toTwoForm (h : π.IsNondegenerate) :
    h.toTwoForm.IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_injective_flat]
  refine fun x ↦ (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  have hα := h.sharpInverse_eq_iff.1 (rfl : h.sharpInverse x v = _)
  rw [h.flat_toTwoForm_eq_neg hα, neg_eq_zero] at hv
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun β ↦ ?_
  rw [hα, hv]
  exact (π x).map_coord_zero 0 rfl

end MultivectorField

/-! ### The bivector field of a nondegenerate two-form -/

namespace SmoothTwoForm

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M}

/-- **The bivector field of a nondegenerate two-form** `σ`: the bivector field `π` with
`π(α, β) = σ((σ♭)⁻¹ α, (σ♭)⁻¹ β)` for covectors `α`, `β`. Its sharp map is `π♯ = -(σ♭)⁻¹`
(`TauCeti.SmoothTwoForm.IsNondegenerate.sharp_toBivector_apply`). -/
def IsNondegenerate.toBivector (h : σ.IsNondegenerate) : MultivectorField I M 2 :=
  ContMDiffSection.compContinuousLinearMap (V₃ := Trivial M ℝ) σ.toContMDiffSection
    ⟨fun x ↦ (σ.flat x).inverse, contMDiff_inverse_flat h.isInvertible_flat⟩

/-- The bivector field of a nondegenerate two-form `σ` takes covectors `α`, `β` to
`σ((σ♭)⁻¹ α, (σ♭)⁻¹ β)`. -/
theorem IsNondegenerate.toBivector_apply (h : σ.IsNondegenerate) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    h.toBivector x ![α, β] =
      SmoothBundleForm.eval₂ σ x ((σ.flat x).inverse α) ((σ.flat x).inverse β) := by
  have hσ : σ.toContMDiffSection x = σ.val x := SmoothForm.toContMDiffSection_apply σ x
  have hx : h.toBivector x = (σ.val x).compContinuousLinearMap (σ.flat x).inverse := by
    rw [← hσ]
    exact ContMDiffSection.compContinuousLinearMap_apply ..
  rw [hx, ContinuousAlternatingMap.compContinuousLinearMap_apply, Matrix.comp_vec2,
    SmoothBundleForm.eval₂_apply]

/-- The bivector field of a nondegenerate two-form `σ` takes covectors `α`, `β` to
`-β((σ♭)⁻¹ α)`. -/
theorem IsNondegenerate.toBivector_apply_eq_neg (h : σ.IsNondegenerate) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    h.toBivector x ![α, β] = -β ((σ.flat x).inverse α) := by
  rw [h.toBivector_apply, SmoothBundleForm.eval₂_swap, ← flat_apply,
    (h.isInvertible_flat x).self_apply_inverse]

/-- **The sharp map of the bivector field of a nondegenerate two-form** is `π♯ = -(σ♭)⁻¹`. -/
@[simp]
theorem IsNondegenerate.sharp_toBivector_apply (h : σ.IsNondegenerate) (α : Ω¹) (x : M) :
    h.toBivector.sharp α x = -(σ.flat x).inverse (α x) := by
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun β ↦ ?_
  rw [MultivectorField.apply_sharp_apply, h.toBivector_apply_eq_neg, map_neg]

/-- The bivector field of a nondegenerate two-form is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_toBivector (h : σ.IsNondegenerate) :
    h.toBivector.IsNondegenerate := by
  intro x α hα
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  have h0 : (σ.flat x).inverse α = 0 :=
    (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun β ↦ by
      rw [← neg_eq_zero, ← h.toBivector_apply_eq_neg, hα]
  rw [← (h.isInvertible_flat x).self_apply_inverse α, h0, map_zero]

/-! ### The two constructions are inverse to each other -/

/-- The two-form of the bivector field of a nondegenerate two-form `σ` is `σ`. -/
@[simp]
theorem IsNondegenerate.toTwoForm_toBivector (h : σ.IsNondegenerate) :
    h.isNondegenerate_toBivector.toTwoForm = σ := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  have hv (β : TangentSpace I x →L[ℝ] ℝ) :
      β (v 0) = h.toBivector x ![-σ.flat x (v 0), β] := by
    rw [h.toBivector_apply_eq_neg, map_neg, map_neg, neg_neg,
      (h.isInvertible_flat x).inverse_apply_self]
  have hflat := h.isNondegenerate_toBivector.flat_toTwoForm_eq_neg hv
  rw [neg_neg] at hflat
  have h2 := congr($hflat (v 1))
  rw [flat_apply, flat_apply, SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at h2
  rwa [← FinVec.etaExpand_eq v]

end SmoothTwoForm

/-- The bivector field of the two-form of a nondegenerate bivector field `π` is `π`. -/
@[simp]
theorem MultivectorField.IsNondegenerate.toBivector_toTwoForm [IsManifold I ∞ M]
    {π : MultivectorField I M 2} (h : π.IsNondegenerate) :
    h.isNondegenerate_toTwoForm.toBivector = π := by
  ext x v
  obtain ⟨w, hw⟩ := π.exists_forall_apply_eq x (v 0)
  have hinv : (h.toTwoForm.flat x).inverse (v 0) = -w := by
    rw [(h.isNondegenerate_toTwoForm.isInvertible_flat x).inverse_apply_eq, map_neg,
      h.flat_toTwoForm_eq_neg hw, neg_neg]
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, h.isNondegenerate_toTwoForm.toBivector_apply_eq_neg, hinv, map_neg, neg_neg, hw]

variable (I M) in
/-- **Nondegenerate two-forms are the same as nondegenerate bivector fields**, through
`π♯ = -(σ♭)⁻¹`. -/
def SmoothTwoForm.nondegenerateEquivBivector [IsManifold I ∞ M] :
    {σ : SmoothTwoForm I M // σ.IsNondegenerate} ≃
      {π : MultivectorField I M 2 // π.IsNondegenerate} where
  toFun σ := ⟨σ.property.toBivector, σ.property.isNondegenerate_toBivector⟩
  invFun π := ⟨π.property.toTwoForm, π.property.isNondegenerate_toTwoForm⟩
  left_inv σ := Subtype.ext σ.property.toTwoForm_toBivector
  right_inv π := Subtype.ext π.property.toBivector_toTwoForm

@[simp]
theorem SmoothTwoForm.coe_nondegenerateEquivBivector_apply [IsManifold I ∞ M]
    (σ : {σ : SmoothTwoForm I M // σ.IsNondegenerate}) :
    (nondegenerateEquivBivector I M σ : MultivectorField I M 2) = σ.property.toBivector :=
  (rfl)

@[simp]
theorem SmoothTwoForm.coe_nondegenerateEquivBivector_symm_apply [IsManifold I ∞ M]
    (π : {π : MultivectorField I M 2 // π.IsNondegenerate}) :
    ((nondegenerateEquivBivector I M).symm π : SmoothTwoForm I M) = π.property.toTwoForm :=
  (rfl)

end TauCeti
