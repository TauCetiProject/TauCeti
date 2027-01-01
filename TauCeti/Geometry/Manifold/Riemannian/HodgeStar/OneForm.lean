/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Bundle
public import TauCeti.Geometry.Manifold.Riemannian.Orientation.AlmostComplex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Analysis.InnerProductSpace.HodgeStar.TwoDim
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace

/-!
# The Hodge star on bundle-valued one-forms over an oriented surface

Let `M` be an oriented Riemannian surface with right-angle rotation `J`, and let `V → M` be a smooth
vector bundle. The Hodge star of a `V`-valued one-form `α` is `★ α = -α ∘ J`. In a positive
orthonormal basis `(e₁, e₂)` of a tangent plane, where `J e₁ = e₂`,
`(★ α) e₁ = -α e₂` and `(★ α) e₂ = α e₁`, so for `V` trivial `★ e¹ = e²` and `★ e² = -e¹`.

For `V` of finite rank this is the Hodge star `TauCeti.SmoothBundleForm.hodgeStar` of smooth
`V`-valued forms in degree one, read through `TauCeti.SmoothBundleForm.degreeOneEquiv`
(`TauCeti.Manifold.Orientation.oneFormHodgeStar_degreeOneEquiv`). The direct definition needs no
finiteness of the rank of `V`.

## Main definitions

* `TauCeti.Manifold.Orientation.oneFormHodgeStar`: the Hodge star as an operator on smooth sections
  of `Hom(TM, V)`.

## Main results

* `TauCeti.Manifold.Orientation.oneFormHodgeStar_oneFormHodgeStar`: `★ ★ α = -α`.
* `TauCeti.Manifold.Orientation.oneFormHodgeStar_degreeOneEquiv`: for `V` of finite rank, `★` is the
  Hodge star of smooth `V`-valued forms in degree one.
* `TauCeti.Manifold.Orientation.exists_eq_riemannianVolumeForm_smul`: every smooth `V`-valued
  two-form is `ξ vol` for a smooth section `ξ` of `V`, using the expression `vol (u, v) = ⟪J u, v⟫`
  of the area form (`TauCeti.Manifold.Orientation.riemannianVolumeForm_eq_inner`).

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §4 (the star operator on one-forms with values in
  the adjoint bundle over a Riemann surface).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **The Hodge star on `V`-valued one-forms** over an oriented Riemannian surface: `★ α = -α ∘ J`,
where `J` is the positive rotation by a right angle. -/
def oneFormHodgeStar (o : Manifold.Orientation I M (Fin 2)) :
    Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ where
  toFun α := -α.clmComp o.rightAngleAlmostComplexStructure.toEndomorphism
  map_add' α β := by
    ext x v
    simp [add_comm]
  map_smul' c α := by
    ext x v
    simp

/-- The value of `★ α` on a tangent vector `v` is `-α (J v)`. -/
@[simp]
theorem oneFormHodgeStar_apply_apply (o : Manifold.Orientation I M (Fin 2))
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M)
    (v : TangentSpace I x) :
    o.oneFormHodgeStar α x v = -α x (o.rightAngleAlmostComplexStructure x v) := by
  simp [oneFormHodgeStar]

/-- The square of the Hodge star on one-forms over a surface is `-1`. -/
@[simp]
theorem oneFormHodgeStar_oneFormHodgeStar (o : Manifold.Orientation I M (Fin 2))
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    o.oneFormHodgeStar (o.oneFormHodgeStar α) = -α := by
  ext x v
  rw [oneFormHodgeStar_apply_apply, oneFormHodgeStar_apply_apply, neg_neg,
    SmoothAlmostComplexStructure.apply_apply]
  simp

/-- **The Hodge star on one-forms is the Hodge star of bundle-valued forms**: for `V` of finite
rank, `★` is `TauCeti.SmoothBundleForm.hodgeStar` in degree one, read through
`TauCeti.SmoothBundleForm.degreeOneEquiv`. -/
theorem oneFormHodgeStar_degreeOneEquiv [FiniteDimensional ℝ F]
    (o : Manifold.Orientation I M (Fin 2)) (φ : SmoothBundleForm I F V 1) :
    o.oneFormHodgeStar (SmoothBundleForm.degreeOneEquiv φ) =
      SmoothBundleForm.degreeOneEquiv (SmoothBundleForm.hodgeStar o rfl φ) := by
  ext x v
  let := o.fact_finrank_tangentSpace x
  rw [oneFormHodgeStar_apply_apply, rightAngleAlmostComplexStructure_apply,
    SmoothBundleForm.degreeOneEquiv_apply_apply,
    SmoothBundleForm.degreeOneEquiv_apply_apply, SmoothBundleForm.coe_hodgeStar,
    RoughBundleForm.hodgeStar_apply,
    Orientation.valuedFormHodgeStar_apply_eq_neg_apply_rightAngleRotation]
  -- `J ∘ (fun _ ↦ v)` is `fun _ ↦ J v`.
  rfl

section VolumeForm

attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

variable [ContMDiffVectorBundle ∞ F V I] (o : Manifold.Orientation I M (Fin 2))

/-- **A smooth `V`-valued two-form on an oriented surface is `ξ vol`** for a smooth section `ξ` of
`V`, its coefficient against the area form. The coefficient is read off with the metric trace of
`(u, v) ↦ ζ (J u, v)`, so `V` may have infinite rank; for `V` of finite rank it is the Hodge star
`TauCeti.SmoothBundleForm.hodgeStar` of `ζ`. -/
theorem exists_eq_riemannianVolumeForm_smul
    (ζ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯) :
    ∃ ξ : Cₛ^∞⟮I; F, V⟯, ∀ x (u v : TangentSpace I x),
      ζ x ![u, v] = riemannianVolumeForm o x ![u, v] • ξ x := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  -- The bilinear maps `(u, v) ↦ ζ (J u, v)`, whose trace is `-2` times the coefficient of `ζ`.
  let B := SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection ζ)
  let C := B.clmComp o.rightAngleAlmostComplexStructure.toEndomorphism
  let ξ : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun x ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (C x)),
      fun x ↦ ContMDiffAt.metricTrace (V := V) (C.contMDiff x)⟩
  refine ⟨(-2⁻¹ : ℝ) • ξ, fun x u v ↦ ?_⟩
  obtain ⟨b, -, hJ, hJ', hvol⟩ := o.exists_orthonormalBasis_rightAngleAlmostComplexStructure x
  have hB (u v : TangentSpace I x) : B x u v = ζ x ![u, v] := by simp [B]
  have hswap (u v : TangentSpace I x) : B x u v = -B x v u := by
    rw [hB, hB, (ζ x).apply_vecCons_swap]
  have hξ : ξ x = (-2 : ℝ) • B x (b 0) (b 1) := by
    have h : ξ x = ∑ i, B x (o.rightAngleAlmostComplexStructure x (b i)) (b i) := by
      refine (LinearMap.BilinMap.metricTrace_eq_sum _ b).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [C]
    rw [h, Fin.sum_univ_two, hJ, hJ', map_neg, neg_apply, hswap (b 1)]
    module
  -- A two-form on the plane is its value on the unit square `(b 0, b 1)` times the area form.
  rw [apply_eq_smul_riemannianVolumeForm_of_apply_eq_one o (ζ x) hvol, ContMDiffSection.coe_smul,
    Pi.smul_apply, hξ, hB]
  module

end VolumeForm

end TauCeti.Manifold.Orientation
