/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Bundle
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Regularity of wedge products of differential forms

The paired wedge of two fixed-coefficient forms of class `C^n` is again of class `C^n`, for
every continuous bilinear pairing of the coefficient spaces. These results specialize the
bundle-valued smooth wedge to trivial coefficient bundles and a constant pairing. The constant
pairing defines a smooth section of the bundle of bilinear maps.

The relative statements use no derivative, so they hold within arbitrary subsets and at
boundary and corner points. In particular smooth forms are closed under the paired wedge, and
`TauCeti.SmoothForm.wedgeWith` and `TauCeti.SmoothForm.wedge` specialize
`TauCeti.SmoothBundleForm.wedgeWith` (and thus `ContMDiffSection.wedgeWith` and
`ContMDiffSection.wedge`, with conversion lemmas `wedgeWith_toContMDiffSection` and
`wedge_toContMDiffSection`); these supply the product on de Rham cohomology.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  [IsManifold I 1 M] {k l : ℕ} {n : WithTop ℕ∞} {s : Set M} {x : M}

/-- The paired wedge of forms differentiable at a point is differentiable there. -/
theorem RoughForm.IsMDifferentiableAt.wedgeWith
    {φ : RoughForm I M F₁ k} {ψ : RoughForm I M F₂ l}
    (hφ : φ.IsMDifferentiableAt x) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hψ : ψ.IsMDifferentiableAt x) : (φ.wedgeWith μ ψ).IsMDifferentiableAt x := by
  rw [RoughForm.IsMDifferentiableAt, mdifferentiableAt_continuousAlternatingMap_bundle]
    at hφ hψ ⊢
  let L := ContinuousAlternatingMap.pairedWedgeCLM (E := E) (k := k) (l := l) μ
  have hL := (L.mdifferentiableAt
    (E' := (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃))).comp x hφ.2
  refine ⟨mdifferentiableAt_id,
    (hL.clm_apply hψ.2).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)⟩
  ext v
  simp [L, ContinuousAlternatingMap.inCoordinates, RoughForm.wedgeWith_apply,
    ContinuousAlternatingMap.pairedWedge_apply, Function.comp_def]

/-- The paired wedge of two `C^n` sections of the alternating bundle is a `C^n` section,
within an arbitrary subset. -/
theorem _root_.ContMDiffWithinAt.wedgeWith_form
    {φ : RoughForm I M F₁ k} {ψ : RoughForm I M F₂ l}
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F₁)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F₁) y (φ y)) s x)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hψ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] F₂)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] F₂) y (ψ y)) s x) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + l)]→L[ℝ] F₃)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + l)]→L[ℝ] F₃) y (φ.wedgeWith μ ψ y)) s x := by
  rw [← bundleWedgeWith_trivial μ φ ψ]
  simpa only [bundleWedgeWith_apply'] using
    ContMDiffWithinAt.pairedWedge_bundle (fun _ ↦ μ.continuous₂)
      ((contMDiff_const_bundlePairing μ x).contMDiffWithinAt) hφ hψ

/-- The paired wedge of two `C^n` sections of the alternating bundle is a `C^n` section on an
arbitrary subset. -/
theorem _root_.ContMDiffOn.wedgeWith_form
    {φ : RoughForm I M F₁ k} {ψ : RoughForm I M F₂ l}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F₁)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F₁) y (φ y)) s)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hψ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] F₂)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] F₂) y (ψ y)) s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + l)]→L[ℝ] F₃)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + l)]→L[ℝ] F₃) y (φ.wedgeWith μ ψ y)) s :=
  fun x hx ↦ (hφ x hx).wedgeWith_form μ (hψ x hx)

/-- The paired wedge of two sections of the alternating bundle that are `C^n` at a point is
`C^n` at that point. -/
theorem _root_.ContMDiffAt.wedgeWith_form
    {φ : RoughForm I M F₁ k} {ψ : RoughForm I M F₂ l}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F₁)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F₁) y (φ y)) x)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] F₂)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] F₂) y (ψ y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + l)]→L[ℝ] F₃)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + l)]→L[ℝ] F₃) y (φ.wedgeWith μ ψ y)) x :=
  ContMDiffWithinAt.wedgeWith_form hφ μ hψ

/-- The paired wedge of two fixed-coefficient forms of class `C^n` is of class `C^n`. -/
theorem IsSmoothForm.wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {φ : RoughForm I M F₁ k}
    {ψ : RoughForm I M F₂ l} (hφ : IsSmoothForm I n φ) (hψ : IsSmoothForm I n ψ) :
    IsSmoothForm I n (φ.wedgeWith μ ψ) := by
  rw [isSmoothForm_def] at hφ hψ ⊢
  simpa only [isSmoothBundleForm_def, bundleWedgeWith_trivial] using
    IsSmoothBundleForm.bundleWedgeWith (fun _ ↦ μ.continuous₂) (contMDiff_const_bundlePairing μ)
      ((isSmoothBundleForm_def n φ).mpr hφ) ((isSmoothBundleForm_def n ψ).mpr hψ)

/-- The real wedge of two real-valued forms of class `C^n` is of class `C^n`. -/
theorem IsSmoothForm.wedge {φ : RoughForm I M ℝ k} {ψ : RoughForm I M ℝ l}
    (hφ : IsSmoothForm I n φ) (hψ : IsSmoothForm I n ψ) : IsSmoothForm I n (φ.wedge ψ) := by
  rw [RoughForm.wedge_def]
  exact hφ.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) hψ

/-- Smooth fixed-coefficient forms are closed under the paired wedge, for every continuous
bilinear pairing of the coefficient spaces. -/
theorem smoothForms_wedgeWith_mem (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) :
    RoughForm.wedgeWith μ (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) ∈
      smoothBundleForms I F₃ (Bundle.Trivial M F₃) (k + l) := by
  apply mem_smoothBundleForms.mpr
  simpa only [bundleWedgeWith_trivial] using
    IsSmoothBundleForm.bundleWedgeWith (fun _ ↦ μ.continuous₂)
      (contMDiff_const_bundlePairing μ) φ.isSmoothBundleForm ψ.isSmoothBundleForm

/-- Smooth real-valued forms are closed under the real wedge. -/
theorem smoothForms_wedge_mem (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    RoughForm.wedge (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) ∈
      smoothBundleForms I ℝ (Bundle.Trivial M ℝ) (k + l) := by
  rw [RoughForm.wedge_def]
  exact smoothForms_wedgeWith_mem (ContinuousLinearMap.mul ℝ ℝ) φ ψ

namespace SmoothForm

/-- The paired wedge of smooth fixed-coefficient forms, as a bilinear map, obtained by specializing
`SmoothBundleForm.wedgeWith` to the constant pairing `μ`. -/
def wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    SmoothForm I M F₁ k →ₗ[ℝ] SmoothForm I M F₂ l →ₗ[ℝ] SmoothForm I M F₃ (k + l) :=
  SmoothBundleForm.wedgeWith (fun _ ↦ μ) (fun _ ↦ μ.continuous₂) (contMDiff_const_bundlePairing μ)

/-- The underlying rough form of the smooth paired wedge is the rough paired wedge. -/
@[simp]
theorem coe_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) :
    (wedgeWith μ φ ψ : RoughForm I M F₃ (k + l)) =
      RoughForm.wedgeWith μ (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) := by
  rw [wedgeWith, SmoothBundleForm.coe_wedgeWith, bundleWedgeWith_trivial]

/-- Evaluation of the smooth fixed-coefficient paired wedge. -/
theorem wedgeWith_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (wedgeWith μ φ ψ).val x v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          μ (φ.val x (fun i ↦ v (σ (Fin.castAdd l i))))
            (ψ.val x (fun j ↦ v (σ (Fin.natAdd k j)))) := by
  rw [coe_wedgeWith, RoughForm.wedgeWith_apply]

/-- Converting the smooth paired wedge of two forms to a section gives
`ContMDiffSection.wedgeWith` of their converted sections. -/
@[simp]
theorem wedgeWith_toContMDiffSection (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) :
    (wedgeWith μ φ ψ).toContMDiffSection =
      ContMDiffSection.wedgeWith (fun _ ↦ μ) (fun _ ↦ μ.continuous₂)
        (contMDiff_const_bundlePairing μ) φ.toContMDiffSection ψ.toContMDiffSection := by
  ext x v
  simp only [toContMDiffSection_apply, ContMDiffSection.wedgeWith_apply_sum]
  exact wedgeWith_apply μ φ ψ x v

/-- Pairing a smooth form with a degree-zero form pairs its value with the function value. -/
@[simp]
theorem wedgeWith_apply_zero_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ 0)
    (x : M) (v : Fin k → TangentSpace I x) :
    (wedgeWith μ φ ψ).val x v = μ (φ.val x v) (ψ.val x 0) := by
  rw [coe_wedgeWith]
  exact RoughForm.wedgeWith_apply_zero_right μ φ.val ψ.val x v

/-- Evaluation of the smooth paired wedge on two one-forms. -/
theorem wedgeWith_apply_one_one (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : SmoothForm I M F₁ 1) (ψ : SmoothForm I M F₂ 1) (x : M)
    (v w : TangentSpace I x) :
    (wedgeWith μ φ ψ).val x ![v, w] =
      μ (φ.val x ![v]) (ψ.val x ![w]) - μ (φ.val x ![w]) (ψ.val x ![v]) := by
  rw [coe_wedgeWith, RoughForm.wedgeWith_apply_one_one]

/-- The real wedge of smooth real-valued forms, as a bilinear map. -/
def wedge : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l →ₗ[ℝ] SmoothForm I M ℝ (k + l) :=
  wedgeWith (ContinuousLinearMap.mul ℝ ℝ)

/-- The smooth real wedge specializes the paired wedge to multiplication. -/
theorem wedge_def (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    wedge φ ψ = wedgeWith (ContinuousLinearMap.mul ℝ ℝ) φ ψ := by
  rw [wedge]

/-- The underlying rough form of the smooth real wedge is the rough real wedge. -/
@[simp]
theorem coe_wedge (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    (wedge φ ψ : RoughForm I M ℝ (k + l)) =
      RoughForm.wedge (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) := by
  rw [wedge, coe_wedgeWith, RoughForm.wedge_def]

/-- Evaluation of the smooth real-valued wedge in every degree. -/
theorem wedge_apply (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (wedge φ ψ).val x v =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          (φ.val x (fun i ↦ v (σ (Fin.castAdd l i))) *
            ψ.val x (fun j ↦ v (σ (Fin.natAdd k j)))) := by
  rw [coe_wedge, RoughForm.wedge_apply]

/-- The value of the smooth real wedge at a point is the real paired wedge of the values. -/
theorem wedge_val_apply (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) (x : M) :
    (wedge φ ψ).val x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (φ.val x) (ψ.val x) := by
  rw [coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']

/-- Converting the smooth real wedge of two forms to a section gives the fibrewise wedge of their
converted sections. -/
@[simp]
theorem wedge_toContMDiffSection (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    (wedge φ ψ).toContMDiffSection =
      φ.toContMDiffSection.wedge ψ.toContMDiffSection := by
  ext x v
  simp only [toContMDiffSection_apply, ContMDiffSection.wedge_apply_sum]
  exact wedge_apply φ ψ x v

/-- Wedging a smooth real-valued form with a degree-zero form multiplies its value by the
function value. -/
@[simp]
theorem wedge_apply_zero_right (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ 0)
    (x : M) (v : Fin k → TangentSpace I x) :
    (wedge φ ψ).val x v = φ.val x v * ψ.val x 0 := by
  rw [coe_wedge, RoughForm.wedge_apply_zero_right]

/-- At each point `x`, wedging a smooth real-valued `k`-form on the right with a smooth zero-form
scales its fibrewise alternating form by `ψ.1 x 0`. -/
theorem wedge_zero_right_apply_eq_smul (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ 0)
    (x : M) :
    (wedge φ ψ).val x = ψ.val x 0 • φ.val x := by
  ext v
  rw [wedge_apply_zero_right, _root_.smul_apply, smul_eq_mul, mul_comm]

/-- The smooth real-valued wedge of two one-forms evaluates as a determinant. -/
theorem wedge_apply_one_one (φ : SmoothForm I M ℝ 1) (ψ : SmoothForm I M ℝ 1) (x : M)
    (v w : TangentSpace I x) :
    (wedge φ ψ).val x ![v, w] =
      φ.val x ![v] * ψ.val x ![w] - φ.val x ![w] * ψ.val x ![v] := by
  rw [coe_wedge, RoughForm.wedge_apply_one_one]

/-- The smooth real-valued wedge of two one-forms, evaluated on an ordered pair of tangent vectors,
is a determinant. -/
theorem eval₂_wedge_one_one (φ ψ : SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (wedge φ ψ) x v w =
      φ.val x ![v] * ψ.val x ![w] - φ.val x ![w] * ψ.val x ![v] := by
  rw [SmoothBundleForm.eval₂_apply, wedge_apply_one_one]

/-- Swapping smooth paired forms flips the coefficient pairing and contributes the graded sign. -/
theorem wedgeWith_flip (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    (wedgeWith μ φ ψ).val x v =
      (-1 : ℝ) ^ (k * l) •
        (wedgeWith μ.flip ψ φ).val x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simpa only [coe_wedgeWith] using
    RoughForm.wedgeWith_flip μ (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) x v

/-- A symmetric coefficient pairing makes the smooth paired wedge graded-commutative. -/
theorem wedgeWith_comm (μ : F₁ →L[ℝ] F₁ →L[ℝ] F₃)
    (hμ : ∀ a b, μ a b = μ b a) (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₁ l)
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (wedgeWith μ φ ψ).val x v =
      (-1 : ℝ) ^ (k * l) •
        (wedgeWith μ ψ φ).val x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simpa only [coe_wedgeWith] using
    RoughForm.wedgeWith_comm μ hμ (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₁ l) x v

/-- A symmetric coefficient pairing makes the smooth paired wedge of two one-forms
antisymmetric: `μ(ψ ∧ φ) = -μ(φ ∧ ψ)`. -/
theorem wedgeWith_comm_one_one (μ : F₁ →L[ℝ] F₁ →L[ℝ] F₃) (hμ : ∀ a b, μ a b = μ b a)
    (φ ψ : SmoothForm I M F₁ 1) : wedgeWith μ ψ φ = -wedgeWith μ φ ψ :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [wedgeWith_comm μ hμ, Fin.cast_refl, Function.comp_id, pow_one, neg_one_smul,
      Submodule.coe_neg, Pi.neg_apply, _root_.neg_apply]

/-- An antisymmetric coefficient pairing, such as a Lie bracket, makes the smooth paired wedge
graded-anticommutative: swapping a `k`-form and an `l`-form changes the wedge by the sign
`-(-1) ^ (k * l)`. -/
theorem wedgeWith_comm_of_antisymm (μ : F₁ →L[ℝ] F₁ →L[ℝ] F₃)
    (hμ : ∀ a b, μ a b = -μ b a) (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₁ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    (wedgeWith μ φ ψ).val x v =
      -((-1 : ℝ) ^ (k * l) • (wedgeWith μ ψ φ).val x (v ∘ Fin.cast (Nat.add_comm l k))) := by
  simpa only [coe_wedgeWith] using
    RoughForm.wedgeWith_comm_of_antisymm μ hμ (φ : RoughForm I M F₁ k)
      (ψ : RoughForm I M F₁ l) x v

/-- An antisymmetric coefficient pairing, such as a Lie bracket, makes the smooth paired wedge of
two one-forms symmetric: `μ(ψ ∧ φ) = μ(φ ∧ ψ)`. -/
theorem wedgeWith_comm_one_one_of_antisymm (μ : F₁ →L[ℝ] F₁ →L[ℝ] F₃)
    (hμ : ∀ a b, μ a b = -μ b a) (φ ψ : SmoothForm I M F₁ 1) :
    wedgeWith μ ψ φ = wedgeWith μ φ ψ :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [wedgeWith_comm_of_antisymm μ hμ ψ φ]
    simp

/-- Real-valued smooth forms commute with the usual graded sign. -/
theorem wedge_comm (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    (wedge φ ψ).val x v =
      (-1 : ℝ) ^ (k * l) • (wedge ψ φ).val x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simpa only [wedge, coe_wedgeWith, RoughForm.wedge_def] using
    RoughForm.wedge_comm (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) x v

/-- Bundled graded commutativity of the smooth real-valued wedge: `φ ∧ ψ` equals `(-1) ^ (k * l)`
times the degree transport of `ψ ∧ φ`. -/
theorem wedge_eq_smul_cast_wedge_comm (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    wedge φ ψ = (-1 : ℝ) ^ (k * l) •
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm l k) (wedge ψ φ) := by
  apply Subtype.ext
  funext x
  ext v
  rw [wedge_comm, Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply,
    cast_apply]

/-- Graded commutativity of the smooth real-valued wedge of two forms of the same degree:
`φ ∧ ψ = (-1) ^ (k * k) • ψ ∧ φ`. -/
theorem wedge_eq_neg_one_pow_smul_wedge_comm (φ ψ : SmoothForm I M ℝ k) :
    wedge φ ψ = (-1 : ℝ) ^ (k * k) • wedge ψ φ := by
  rw [wedge_eq_smul_cast_wedge_comm, LinearEquiv.cast_apply, cast_eq]

/-- Real-valued smooth forms of the same even degree commute. -/
theorem wedge_comm_of_even (hk : Even k) (φ ψ : SmoothForm I M ℝ k) :
    wedge φ ψ = wedge ψ φ := by
  rw [wedge_eq_neg_one_pow_smul_wedge_comm, (hk.mul_right k).neg_one_pow, one_smul]

/-- The paired wedge commutes with transport of its right factor across an equality of
degrees. -/
theorem wedgeWith_cast_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k) {n m : ℕ}
    (h : n = m) (ψ : SmoothForm I M F₂ n) :
    wedgeWith μ φ (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F₂ q) h ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F₃ q) (congrArg (k + ·) h)
        (wedgeWith μ φ ψ) := by
  subst h
  simp only [LinearEquiv.cast_apply, cast_eq]

/-- The paired wedge commutes with transport of its left factor across an equality of
degrees. -/
theorem wedgeWith_cast_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {n m : ℕ} (h : n = m)
    (φ : SmoothForm I M F₁ n) (ψ : SmoothForm I M F₂ l) :
    wedgeWith μ (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F₁ q) h φ) ψ =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F₃ q) (congrArg (· + l) h)
        (wedgeWith μ φ ψ) := by
  subst h
  simp only [LinearEquiv.cast_apply, cast_eq]

end SmoothForm

end TauCeti
