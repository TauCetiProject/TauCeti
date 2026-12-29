/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Bundle
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The wedge of one-forms as a smooth bilinear bundle map

A smooth fibrewise bilinear pairing `μ : V₁ × V₂ → V₃` of vector bundles over `M` pairs one-forms
with values in `V₁` and `V₂` to two-forms with values in `V₃`,
`(a ∧ b)(u, v) = μ (a u, b v) - μ (a v, b u)`
(`TauCeti.SmoothBundleForm.wedgeWith_apply_one_one`). This is a fibrewise operation, and this file
packages it as a smooth section `TauCeti.SmoothBundleForm.wedgeOneSection μ` of

`Hom(Hom(TM, V₁), Hom(Hom(TM, V₂), Λ² T*M ⊗ V₃))`,

the form in which it acts on sections which are not smooth, such as those of a Sobolev space.

## Main definitions

* `TauCeti.SmoothBundleForm.wedgeOneSection`: the wedge of one-forms along `μ`, as a smooth section
  of the bundle of bilinear maps.

## Main results

* `TauCeti.SmoothBundleForm.continuous_uncurry_pairing`: a smooth bilinear pairing of vector bundles
  of finite rank is jointly continuous on each fibre.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothBundleForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₁ V₂ V₃ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  [ContMDiffVectorBundle ∞ F₃ V₃ I]

section Norm

variable (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The operator norm on the linear maps from `F`-valued one-forms to `G`-valued two-forms on `E`.
This is the standard instance; as a local instance it lets the norm on the model fibre of
`TauCeti.SmoothBundleForm.wedgeOneSection` be found, which the default search does not reach. -/
abbrev normedAddCommGroupOneFormToTwoForm :
    NormedAddCommGroup ((E →L[ℝ] F) →L[ℝ] E [⋀^Fin 2]→L[ℝ] G) :=
  inferInstance

/-- The normed space structure on the linear maps from `F`-valued one-forms to `G`-valued two-forms
on `E`. This is the standard instance, for use as a local instance alongside
`TauCeti.SmoothBundleForm.normedAddCommGroupOneFormToTwoForm`. -/
abbrev normedSpaceOneFormToTwoForm : NormedSpace ℝ ((E →L[ℝ] F) →L[ℝ] E [⋀^Fin 2]→L[ℝ] G) :=
  inferInstance

end Norm

/-- Addition of continuous linear maps is continuous. This is the standard instance; as a local
instance it shortcuts the search for the module structure on fibrewise bilinear maps, such as the
quadratic terms built from `TauCeti.SmoothBundleForm.wedgeOneSection`, which otherwise exceeds its
limit. -/
theorem continuousAddContinuousLinearMap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] : ContinuousAdd (V →L[ℝ] W) :=
  IsTopologicalAddGroup.toContinuousAdd

attribute [local instance] normedAddCommGroupOneFormToTwoForm normedSpaceOneFormToTwoForm

variable (μ : Cₛ^∞⟮I; F₁ →L[ℝ] F₂ →L[ℝ] F₃, fun x : M ↦ V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x⟯)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  [ContMDiffVectorBundle ∞ F₂ V₂ I] [ContMDiffVectorBundle ∞ F₃ V₃ I] in
/-- A smooth bilinear pairing of vector bundles of finite rank is jointly continuous on each fibre,
since the fibres are finite-dimensional. This is the continuity hypothesis of
`TauCeti.SmoothBundleForm.wedgeWith`. -/
theorem continuous_uncurry_pairing (x : M) :
    Continuous (Function.uncurry fun a b ↦ μ x a b) := by
  have := VectorBundle.finiteDimensional ℝ F₁ V₁ x
  have := VectorBundle.finiteDimensional ℝ F₂ V₂ x
  have := VectorBundle.finiteDimensional ℝ F₃ V₃ x
  have := FiberBundle.t2Space F₁ V₁ x
  have := FiberBundle.t2Space F₂ V₂ x
  have := FiberBundle.t2Space F₃ V₃ x
  have : IsModuleTopology ℝ (V₁ x) := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology ℝ (V₂ x) := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology ℝ (V₃ x) := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.continuous_bilinear_of_finite_left
    ((ContinuousLinearMap.coeLM ℝ).comp (μ x).toLinearMap)

/-- The wedge `(a, b) ↦ ((u, v) ↦ μ (a u, b v) - μ (a v, b u))` on the fibre over `x`. -/
private def wedgeOneAt (x : M) : (TangentSpace I x →L[ℝ] V₁ x) →L[ℝ]
    (TangentSpace I x →L[ℝ] V₂ x) →L[ℝ] TangentSpace I x [⋀^Fin 2]→L[ℝ] V₃ x :=
  have := VectorBundle.finiteDimensional ℝ F₁ V₁ x
  have := VectorBundle.finiteDimensional ℝ F₂ V₂ x
  have := FiberBundle.t2Space F₁ V₁ x
  have := FiberBundle.t2Space F₂ V₂ x
  let o₁ := ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V₁ x) (0 : Fin 1)
  let o₂ := ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V₂ x) (0 : Fin 1)
  have hμ := continuous_uncurry_pairing μ x
  (LinearMap.mk₂ ℝ (fun a b ↦ ContinuousAlternatingMap.pairedWedge (μ x) hμ (o₁ a) (o₂ b))
    (fun a a' b ↦ ContinuousAlternatingMap.pairedWedge_add_left _ hμ (o₁ a) (o₁ a') (o₂ b))
    (fun c a b ↦ ContinuousAlternatingMap.pairedWedge_smul_left _ hμ c (o₁ a) (o₂ b))
    (fun a b b' ↦ ContinuousAlternatingMap.pairedWedge_add_right _ hμ (o₁ a) (o₂ b) (o₂ b'))
    (fun c a b ↦ ContinuousAlternatingMap.pairedWedge_smul_right _ hμ c (o₁ a)
      (o₂ b))).toContinuousBilinearMap

omit [T2Space M] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  [ContMDiffVectorBundle ∞ F₂ V₂ I] [ContMDiffVectorBundle ∞ F₃ V₃ I] in
private theorem wedgeOneAt_apply (x : M) (a : TangentSpace I x →L[ℝ] V₁ x)
    (b : TangentSpace I x →L[ℝ] V₂ x) :
    wedgeOneAt μ x a b = ContinuousAlternatingMap.pairedWedge (k := 1) (l := 1) (μ x)
      (continuous_uncurry_pairing μ x)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V₁ x) 0 a)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (V₂ x) 0 b) :=
  rfl

/-- **The wedge of one-forms as a smooth bilinear bundle map**: for a smooth fibrewise bilinear
pairing `μ : V₁ × V₂ → V₃`, the smooth section of
`Hom(Hom(TM, V₁), Hom(Hom(TM, V₂), Λ² T*M ⊗ V₃))` whose value on `a` and `b` is
`(u, v) ↦ μ (a u, b v) - μ (a v, b u)`. -/
def wedgeOneSection :
    Cₛ^∞⟮I; (E →L[ℝ] F₁) →L[ℝ] (E →L[ℝ] F₂) →L[ℝ] E [⋀^Fin 2]→L[ℝ] F₃,
      fun x : M ↦ (TangentSpace I x →L[ℝ] V₁ x) →L[ℝ] (TangentSpace I x →L[ℝ] V₂ x) →L[ℝ]
        TangentSpace I x [⋀^Fin 2]→L[ℝ] V₃ x⟯ :=
  ⟨wedgeOneAt μ, (Manifold.contMDiff_hom_iff _).2 fun a ha ↦
    (Manifold.contMDiff_hom_iff _).2 fun b hb ↦
      -- On smooth one-forms the fibre maps give the smooth wedge.
      ((wedgeWith (μ ·) (continuous_uncurry_pairing μ) μ.contMDiff (degreeOneEquiv.symm ⟨a, ha⟩)
        (degreeOneEquiv.symm ⟨b, hb⟩)).toContMDiffSection.contMDiff).congr fun x ↦ by
          rw [wedgeOneAt_apply, wedgeWith_toContMDiffSection, ContMDiffSection.wedgeWith_apply,
            toContMDiffSection_apply, toContMDiffSection_apply]
          congr 2 <;> ext v <;> simp⟩

private theorem wedgeOneSection_apply (x : M) : wedgeOneSection μ x = wedgeOneAt μ x :=
  rfl

/-- The wedge of two covectors with values in `V₁` and `V₂`, evaluated on two tangent vectors. -/
@[simp]
theorem wedgeOneSection_apply_apply (x : M) (a : TangentSpace I x →L[ℝ] V₁ x)
    (b : TangentSpace I x →L[ℝ] V₂ x) (u v : TangentSpace I x) :
    wedgeOneSection μ x a b ![u, v] = μ x (a u) (b v) - μ x (a v) (b u) := by
  rw [wedgeOneSection_apply, wedgeOneAt_apply]
  exact ContinuousAlternatingMap.pairedWedge_apply_one_one (μ := μ x)
    (continuous_uncurry_pairing μ x) _ _ u v

end TauCeti.SmoothBundleForm
