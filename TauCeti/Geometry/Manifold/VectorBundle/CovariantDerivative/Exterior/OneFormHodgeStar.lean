/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.OneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.FormalAdjoint
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Hodge star and covariant differentiation over an oriented surface

Let `M` be an oriented Riemannian surface and `∇` a connection on a vector bundle `V → M`. The
rotation `J` by a right angle is parallel for the Levi-Civita connection, so the Hodge star
`★ α = -α ∘ J` of `V`-valued one-forms (`TauCeti.Manifold.Orientation.oneFormHodgeStar`) exchanges
the two first-order operators on one-forms and those into one-forms:

* `d_∇ (★ α) = -(∇* α) vol`, so `★ α` is closed if and only if `α` is coclosed;
* `★ d_∇* (ξ vol) = ∇ ξ` for a section `ξ` of `V`, so the star of a coexact form is exact.

Both are pointwise identities. The connection `∇` need not be flat or preserve a metric on `V`.

## Main results

* `CovariantDerivative.hom_oneFormHodgeStar_apply`: `∇_w (★ α) = -(∇_w α) ∘ J`, that is, `★` is
  parallel.
* `CovariantDerivative.hom_hom_toBilinearSection_apply_of_eq_riemannianVolumeForm_smul`:
  `∇_w (ξ vol) = (∇_w ξ) vol`.
* `CovariantDerivative.smoothExteriorCovDeriv_oneFormHodgeStar_apply`: `d_∇ (★ α) = -(∇* α) vol`.
* `CovariantDerivative.smoothExteriorCovDeriv_oneFormHodgeStar_apply_basis`: the value of
  `d_∇ (★ α)` on a positive orthonormal basis is `-∇* α`.
* `CovariantDerivative.smoothExteriorCovDeriv_oneFormHodgeStar_eq_zero_iff`: `d_∇ (★ α) = 0` if and
  only if `∇* α = 0`.
* `CovariantDerivative.oneFormHodgeStar_smoothExteriorCodifferential_eq`: `★ d_∇* (ξ vol) = ∇ ξ`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §4.
-/

public section

noncomputable section

open Bundle FiberBundle TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (o : Manifold.Orientation I M (Fin 2))

attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

namespace CovariantDerivative

variable (cov : _root_.CovariantDerivative I F V)

omit [ContMDiffVectorBundle ∞ F V I] in
/-- **The Hodge star commutes with covariant differentiation**: `∇_w (★ α) = -(∇_w α) ∘ J`, for any
metric connection on the tangent bundle in the definition of `∇ α`. -/
theorem hom_oneFormHodgeStar_apply
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hT : IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M)
    (w v : TangentSpace I x) :
    covT.hom cov (o.oneFormHodgeStar α) x w v =
      -covT.hom cov α x w (o.rightAngleAlmostComplexStructure x v) := by
  have h : ⇑(o.oneFormHodgeStar α) =
      -fun y ↦ (α y).comp (o.rightAngleAlmostComplexStructure.toEndomorphism y) := by
    ext y u
    simp
  rw [h, hom_neg, neg_apply, neg_apply,
    hom_comp covT covT cov (o.rightAngleAlmostComplexStructure.toEndomorphism.contMDiff
      |>.mdifferentiableAt (by simp)) (α.contMDiff.mdifferentiableAt (by simp)),
    hT.hom_rightAngleAlmostComplexStructure_eq_zero o]
  simp

/-- The covariant derivative of `ξ vol`, as a section of bilinear maps, is `∇ξ ⊗ vol`:
`∇_w (ξ vol) (u, v) = ⟪J u, v⟫ ∇_w ξ`, for any metric connection on the tangent bundle. -/
theorem hom_hom_toBilinearSection_apply_of_eq_riemannianVolumeForm_smul
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hT : IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    {ζ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯}
    {ξ : Cₛ^∞⟮I; F, V⟯} (hζ : ∀ x (u v : TangentSpace I x),
      ζ x ![u, v] = riemannianVolumeForm o x ![u, v] • ξ x) (x : M) (w u v : TangentSpace I x) :
    covT.hom (covT.hom cov) (SmoothBundleForm.toBilinearSection
        (SmoothBundleForm.ofContMDiffSection ζ)) x w u v =
      ⟪o.rightAngleAlmostComplexStructure x u, v⟫ • cov ξ x w := by
  set B := SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection ζ)
  set J := o.rightAngleAlmostComplexStructure
  have hB (y : M) (u v : TangentSpace I y) : B y u v = ⟪J y u, v⟫ • ξ y := by
    simpa [B, J, o.riemannianVolumeForm_eq_inner] using hζ y u v
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hX' := hX.mdifferentiableAt (x := x) (by simp)
  have hY' := hY.mdifferentiableAt (x := x) (by simp)
  have hJ := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hJX : MDiffAt (T% fun y ↦ J y (X y)) x := hJ.clm_bundle_apply hX'
  have hξ := ξ.contMDiff.mdifferentiableAt (x := x) (by simp)
  -- As `J` is parallel, `w ⟪J X, Y⟫ = ⟪J (∇_w X), Y⟫ + ⟪J X, ∇_w Y⟫`.
  have hcovJ : covT (fun y ↦ J y (X y)) x w = J x (covT X x w) :=
    covT.covariantDerivative_clm_apply_of_hom_eq_zero covT hJ hX'
      (hT.hom_rightAngleAlmostComplexStructure_eq_zero o x) w
  have hd : mvfderiv I (fun y ↦ ⟪J y (X y), Y y⟫) x w =
      ⟪J x (covT X x w), Y x⟫ + ⟪J x (X x), covT Y x w⟫ := by
    classical
    simpa only [Pi.single_eq_same, hcovJ] using hT.mvfderiv_inner_eq (Pi.single x w) hJX hY'
  have hBXY : (fun y ↦ B y (X y) (Y y)) = (fun y ↦ ⟪J y (X y), Y y⟫) • ⇑ξ := by
    ext y
    exact hB y _ _
  have hf : MDiffAt (fun y ↦ ⟪J y (X y), Y y⟫) x :=
    MDifferentiableAt.inner_bundle (E := fun y : M ↦ TangentSpace I y) hJX hY'
  rw [hom_hom_apply covT covT cov (B.contMDiff.mdifferentiableAt (by simp)) hX' hY', hBXY,
    cov.isCovariantDerivativeOnUniv.leibniz hξ hf, hB, hB]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hd]
  module

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The exterior derivative of the Hodge star is the formal adjoint**: `d_∇ (★ α) = -(∇* α) vol`,
evaluated on a positive orthonormal basis of a tangent plane. -/
theorem smoothExteriorCovDeriv_oneFormHodgeStar_apply_basis
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) {x : M}
    {b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)}
    (hb : b.toBasis.orientation = o.orientationAt x) :
    cov.smoothExteriorCovDeriv (o.oneFormHodgeStar α) x ![b 0, b 1] =
      -cov.smoothFormalAdjoint (leviCivitaConnection I M) α x := by
  let := o.fact_finrank_tangentSpace x
  have hT := isMetricCompatible_leviCivitaConnection (M := M) I
  rw [cov.smoothExteriorCovDeriv_apply_eq_hom_sub_hom (torsion_leviCivitaConnection_eq_zero I),
    hom_oneFormHodgeStar_apply o cov hT, hom_oneFormHodgeStar_apply o cov hT,
    o.rightAngleAlmostComplexStructure_apply, o.rightAngleAlmostComplexStructure_apply,
    (o.orientationAt x).rightAngleRotation_basis_zero hb,
    (o.orientationAt x).rightAngleRotation_basis_one hb, smoothFormalAdjoint_apply,
    formalAdjoint_eq_sum _ _ _ _ b]
  simp [Fin.sum_univ_two]

/-- **The exterior derivative of the Hodge star is the formal adjoint**: `d_∇ (★ α) = -(∇* α) vol`,
for any connection `∇` on a bundle over an oriented Riemannian surface. -/
theorem smoothExteriorCovDeriv_oneFormHodgeStar_apply
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M)
    (u v : TangentSpace I x) :
    cov.smoothExteriorCovDeriv (o.oneFormHodgeStar α) x ![u, v] =
      riemannianVolumeForm o x ![u, v] •
        -cov.smoothFormalAdjoint (leviCivitaConnection I M) α x := by
  obtain ⟨b, hb, hJ⟩ := o.exists_orthonormalBasis_rightAngleAlmostComplexStructure x
  have hvol : riemannianVolumeForm o x ![b 0, b 1] = 1 := by
    rw [o.riemannianVolumeForm_eq_inner, hJ, real_inner_self_eq_norm_sq, b.orthonormal.1 1,
      one_pow]
  rw [apply_eq_smul_riemannianVolumeForm_of_apply_eq_one o _ hvol,
    cov.smoothExteriorCovDeriv_oneFormHodgeStar_apply_basis o α
      (hb.trans (o.toVectorBundleOrientation_apply x))]

/-- **The Hodge star exchanges closed and coclosed one-forms**: `d_∇ (★ α) = 0` if and only if
`∇* α = 0`, for any connection `∇` on a bundle over an oriented Riemannian surface. -/
theorem smoothExteriorCovDeriv_oneFormHodgeStar_eq_zero_iff
    {α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯} :
    cov.smoothExteriorCovDeriv (o.oneFormHodgeStar α) = 0 ↔
      cov.smoothFormalAdjoint (leviCivitaConnection I M) α = 0 := by
  refine ⟨fun h ↦ ContMDiffSection.ext fun x ↦ ?_, fun h ↦ ContMDiffSection.ext fun x ↦ ?_⟩
  · obtain ⟨b, hb, -⟩ := o.exists_orthonormalBasis_rightAngleAlmostComplexStructure x
    have hx := cov.smoothExteriorCovDeriv_oneFormHodgeStar_apply_basis o α
      (hb.trans (o.toVectorBundleOrientation_apply x))
    rw [h] at hx
    simpa using hx.symm
  · ext w
    obtain ⟨u, v, rfl⟩ : ∃ u v, w = ![u, v] := ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
    rw [smoothExteriorCovDeriv_oneFormHodgeStar_apply, h]
    simp

/-- **The Hodge star of a coexact one-form is exact**: `★ d_∇* (ξ vol) = ∇ ξ` for a section `ξ` of
`V`, and any metric connection on the tangent bundle in the definition of `d_∇*`. By
`TauCeti.Manifold.Orientation.exists_eq_riemannianVolumeForm_smul` every two-form is `ξ vol` for
some `ξ`. -/
theorem oneFormHodgeStar_smoothExteriorCodifferential_eq
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative covT ∞]
    (hT : IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) covT)
    {ζ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯}
    {ξ : Cₛ^∞⟮I; F, V⟯} (hζ : ∀ x (u v : TangentSpace I x),
      ζ x ![u, v] = riemannianVolumeForm o x ![u, v] • ξ x) :
    o.oneFormHodgeStar (cov.smoothExteriorCodifferential covT ζ) =
      cov.smoothCovariantDerivative ξ := by
  ext x v
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [Manifold.Orientation.oneFormHodgeStar_apply_apply, smoothExteriorCodifferential_apply,
    smoothFormalAdjoint_apply, formalAdjoint_eq_sum _ _ _ _ b, neg_apply, neg_neg,
    sum_apply, smoothCovariantDerivative_apply]
  simp only [hom_hom_toBilinearSection_apply_of_eq_riemannianVolumeForm_smul o cov hT hζ,
    o.inner_rightAngleAlmostComplexStructure]
  conv_rhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul]

end CovariantDerivative
