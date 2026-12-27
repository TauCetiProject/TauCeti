/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.EventuallyConst
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.BranchPoint
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic

/-!
# Descent of the kernel of a pulled-back Cauchy–Riemann operator across branch values

Let `φ : M → N` be a surjective holomorphic map of Riemann surfaces, nowhere locally constant, with
`N` compact, such as a branched cover of closed surfaces. Let `D` be a smooth real Cauchy–Riemann
operator on a complex vector bundle `V → N`. If `t` is a section of `V` such that `t ∘ φ` is a
smooth section of `φ*V` in the kernel of `φ*D`, then `t` is smooth and `D t = 0`
(`TauCeti.IsRealCauchyRiemannOperator.contMDiff_and_eq_zero_of_sectionPullback`).

Nothing is assumed of `t` itself. Off the branch values `φ` has a holomorphic local inverse, so `t`
is `C¹` there and in the kernel of `D`. At a branch value `φ` reads as `z ↦ z ^ d` in holomorphic
charts, so in a trivialization `t (z ^ d)` is a smooth function of `z`. The derivative of `t` then
has a singularity in `Lᵖ` with `p = 2 + 2 / d > 2`, the Cauchy–Riemann equation holds weakly across
the point, and elliptic regularity applies.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Proposition
  2.5.1 and its proof.
-/

public section

noncomputable section

open Bundle Filter Metric Set
open ContinuousLinearMap (complexAntilinearPartL)
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]

/-- **A holomorphic map is a power map near a point.** Let `φ` be holomorphic and not constant near
`x₀`, let `c` be a holomorphic chart at `φ x₀`, and let `U` be a neighbourhood of `φ x₀`. Then there
is a holomorphic chart `e` of `M` in which `φ` reads as `ζ ↦ c (φ x₀) + ζᵈ` on a disc about `0`
mapped into `U`, and `φ` is unbranched on this disc off `0`. -/
private theorem exists_chart_eq_add_pow {φ : M → N} (hφ : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x)
    {x₀ : M} (hne : ¬ EventuallyConst φ (𝓝 x₀)) {c : OpenPartialHomeomorph N ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 N) (hx₀ : φ x₀ ∈ c.source) {U : Set N}
    (hU : U ∈ 𝓝 (φ x₀)) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M, ∃ d ≠ 0, ∃ ρ > 0, ball 0 ρ ⊆ e.target ∧
      ∀ ζ ∈ ball 0 ρ, φ (e.symm ζ) ∈ U ∧ c (φ (e.symm ζ)) = c (φ x₀) + ζ ^ d ∧
        (ζ ≠ 0 → RiemannSurface.localMultiplicity φ (e.symm ζ) = 1) := by
  have hW : {x | x ≠ x₀ → RiemannSurface.localMultiplicity φ x = 1} ∩ φ ⁻¹' U ∈ 𝓝 x₀ :=
    inter_mem (eventually_nhdsWithin_iff.1
      (RiemannSurface.eventually_localMultiplicity_eq_one (.of_forall hφ) hne))
      ((hφ x₀).continuousAt hU)
  obtain ⟨e, he, hxe, he0, heW, hpow⟩ :=
    RiemannSurface.exists_chart_eq_pow_localMultiplicity (.of_forall hφ) hne hc hx₀ hW
  obtain ⟨ρ, hρ, hρe⟩ := Metric.isOpen_iff.1 e.open_target 0 (he0 ▸ e.map_source hxe)
  refine ⟨e, he, _, ((RiemannSurface.localMultiplicity_pos_iff (.of_forall hφ)).2 hne).ne', ρ, hρ,
    hρe, fun ζ hζ ↦ ?_⟩
  have hs := e.map_target (hρe hζ)
  have hr := e.right_inv (hρe hζ)
  refine ⟨(heW hs).2, ?_, fun h ↦ (heW hs).1 fun hx ↦ h (by rw [← hr, hx, he0])⟩
  rw [← sub_eq_iff_eq_add', (hpow _ hs).2, hr]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, ContinuousSMul ℂ (V y)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealDescent : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] {φ : C^∞⟮𝓘(ℝ, ℂ), M; 𝓘(ℝ, ℂ), N⟯}
  {D : (Π y : N, V y) → Π y : N, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y}

/-- **Descent at a point where the cover is unbranched.** If `φ` is a local biholomorphism at `x`
and `t ∘ φ` is a smooth section of `φ*V` in the kernel of `φ*D`, then `t` is `C¹` at `φ x` and
`D t = 0` there. -/
private theorem contMDiffAt_one_and_eq_zero_of_isLocalDiffeomorphAt
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)
    {t : ∀ y, V y}
    (ht : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun x ↦
      TotalSpace.mk' F (φ x) (t (φ x)))
    (h0 : cauchyRiemannOperatorPullback F (ofComplexManifold ℂ M) φ D (sectionPullback φ t) = 0)
    {x : M} (hx : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) 1 φ x) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (t y)) (φ x) ∧
      D t (φ x) = 0 := by
  have hxR : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ x := hx.restrictScalars ℝ
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (t y))
      (φ x) := by
    refine (((ht _).of_le (by simp)).comp _ hxR.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    filter_upwards [hxR.localInverse_eventuallyEq_right] with y hy
    simp only [Function.comp_apply, id_eq] at hy ⊢
    rw [hy]
  refine ⟨hc, ContinuousLinearMap.ext fun w ↦ ?_⟩
  have h := hD.cauchyRiemannOperatorPullback_sectionPullback (hφ.isPseudoholomorphicAt x)
    (hc.mdifferentiableAt one_ne_zero)
  -- The differential of `φ` at `x` is onto.
  obtain ⟨v, rfl⟩ := (hxR.isInvertible_mfderiv one_ne_zero).surjective w
  have hv := congrArg (fun T ↦ T v) ((congrFun h0 x).symm.trans h)
  exact (formPullback_apply (D t) x v).symm.trans hv.symm

/-- **Descent in a chart.** Let `t ∘ φ` be smooth, and let `t` be `C¹` with `D t = 0` at the images
of the unbranched points of `φ`. Then the coordinate expression of `t` in a chart is smooth at every
point `z₀` over which `φ` has a preimage near which it is nonconstant, and solves the coordinate
equation there. -/
private theorem contDiffAt_coord_and_eq_zero [T2Space N] (A : FiniteBundleAtlas ℂ N F V)
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hφ : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x) {t : ∀ y, V y}
    (ht : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F (φ x) (t (φ x)))
    (hreg : ∀ x, RiemannSurface.localMultiplicity φ x = 1 →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (t y)) (φ x) ∧
        D t (φ x) = 0)
    {i : Fin A.n} {z₀ : ℂ} (hz₀ : z₀ ∈ A.image i) {x₀ : M} (hx₀ : φ x₀ = (A.chart i).symm z₀)
    (hne : ¬ EventuallyConst φ (𝓝 x₀)) :
    ContDiffAt ℝ ∞ (A.coord i t) z₀ ∧ complexAntilinearPartL (fderiv ℝ (A.coord i t) z₀) +
      A.chartZeroOrder D i z₀ (A.coord i t z₀) = 0 := by
  have hxi : φ x₀ ∈ A.dom i := hx₀ ▸ A.symm_mem_dom hz₀
  obtain ⟨e, he, d, hd, ρ, hρ, hρe, h⟩ := exists_chart_eq_add_pow hφ hne
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (A.center i))
    (A.dom_subset_chart_source i hxi) ((A.isOpen_dom i).mem_nhds hxi)
  rw [hx₀, (A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hz₀).1] at h
  have hmem (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) : z₀ + ζ ^ d ∈ A.image i :=
    A.mem_image.2 ⟨_, (h ζ hζ).1, (h ζ hζ).2.1⟩
  have hchart (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) : (A.chart i).symm (z₀ + ζ ^ d) = φ (e.symm ζ) := by
    rw [← (h ζ hζ).2.1, (A.chart i).left_inv (A.dom_subset_chart_source i (h ζ hζ).1)]
  have hreg' (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) (h0 : ζ ≠ 0) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (t y))
        ((A.chart i).symm (z₀ + ζ ^ d)) ∧ D t ((A.chart i).symm (z₀ + ζ ^ d)) = 0 :=
    hchart ζ hζ ▸ hreg _ ((h ζ hζ).2.2 h0)
  refine contDiffAt_and_complexAntilinearPartL_add_eq_zero_of_add_pow hd hρ
    (U := fun ζ ↦ (A.triv i ⟨φ (e.symm ζ), t (φ (e.symm ζ))⟩).2) ?_ (fun ζ hζ ↦ ?_)
    (A.image i).isOpen hz₀ (A.contDiffOn_chartZeroOrder_image hD hDs i) (fun z hz v ↦ ?_)
    (fun ζ hζ h0 ↦ ?_) (fun ζ hζ h0 ↦ ?_)
  · -- The reading of `t ∘ φ` in the chart `e` is `C¹`.
    have hes : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm e.target := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (contMDiffOn_symm_of_mem_maximalAtlas he).restrictScalars ℝ
    have h₁ := ((A.triv i).contMDiffOn (n := 1) (IB := 𝓘(ℝ, ℂ))).comp
      ((ht.of_le (by simp)).comp_contMDiffOn (hes.mono hρe))
      fun ζ hζ ↦ (A.triv i).mem_source.2 (A.dom_subset_baseSet i (h ζ hζ).1)
    exact contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn h₁)
  · rw [A.coord_def, hchart ζ hζ]
  · simpa only [smul_eq_mul, mul_one] using A.chartZeroOrder_apply_I_smul hD hz v 1
  · have hb := A.dom_subset_baseSet i (A.symm_mem_dom (hmem ζ hζ))
    have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (A.chart i).symm (z₀ + ζ ^ d) :=
      (contMDiffOn_chart_symm (x := A.center i)).contMDiffAt ((A.chart i).open_target.mem_nhds
        (A.image_subset_target_inter_preimage_baseSet i (hmem ζ hζ)).1)
    exact contMDiffAt_iff_contDiffAt.1
      ((((A.triv i).contMDiffAt_section_iff hb).1 (hreg' ζ hζ h0).1).comp _ hs
        |>.congr_of_eventuallyEq (.of_forall fun y ↦ A.coord_def i t y))
  · rw [← A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD (hmem ζ hζ)
      ((hreg' ζ hζ h0).1.mdifferentiableAt one_ne_zero)]
    exact A.tangentHom.coord_eq_zero (by rw [A.image_tangentHom]; exact hmem ζ hζ)
      (hreg' ζ hζ h0).2

/-- **The kernel of a pulled-back Cauchy–Riemann operator descends.** Let `φ : M → N` be a
surjective holomorphic map of Riemann surfaces, nowhere locally constant, with `N` compact, and let
`D` be a smooth real Cauchy–Riemann operator on `V → N`. If the pullback `t ∘ φ` of a section `t` of
`V`, not assumed to be continuous, is a smooth section of `φ*V` with `φ*D (t ∘ φ) = 0`, then `t` is
smooth and `D t = 0`, also at the branch values of `φ`. -/
theorem IsRealCauchyRiemannOperator.contMDiff_and_eq_zero_of_sectionPullback [CompactSpace N]
    [T2Space N] (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)
    (hφs : Function.Surjective φ) (hne : ∀ x, ¬ EventuallyConst φ (𝓝 x)) {t : ∀ y, V y}
    (ht : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun x ↦
      TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) x (sectionPullback φ t x))
    (h0 : cauchyRiemannOperatorPullback F (ofComplexManifold ℂ M) φ D (sectionPullback φ t) = 0) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (t y)) ∧ D t = 0 := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := N) (F := F) (V := V)
  have hhol := isPseudoholomorphic_ofComplexManifold_iff.1 hφ
  have ht' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun x ↦
      TotalSpace.mk' F (φ x) (t (φ x)) := by
    simpa only [sectionPullback_apply] using (Pullback.contMDiff_mk_iff φ φ.contMDiff).1 ht
  have hreg (x : M) (hx : RiemannSurface.localMultiplicity φ x = 1) :=
    contMDiffAt_one_and_eq_zero_of_isLocalDiffeomorphAt hD hφ ht' h0
      ((RiemannSurface.localMultiplicity_eq_one_iff_isLocalDiffeomorphAt (.of_forall hhol)).1 hx)
  -- In each chart `t` is a smooth solution of the coordinate equation.
  have key (i : Fin A.n) (z₀ : ℂ) (hz₀ : z₀ ∈ A.image i) : ContDiffAt ℝ ∞ (A.coord i t) z₀ ∧
      complexAntilinearPartL (fderiv ℝ (A.coord i t) z₀) +
        A.chartZeroOrder D i z₀ (A.coord i t z₀) = 0 := by
    obtain ⟨x₀, hx₀⟩ := hφs ((A.chart i).symm z₀)
    exact contDiffAt_coord_and_eq_zero A hD hDs hhol ht' hreg hz₀ hx₀ (hne x₀)
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun y ↦ TotalSpace.mk' F y (t y) :=
    A.contMDiff_of_forall_contDiffOn_coord fun i z hz ↦ (key i z hz).1.contDiffWithinAt
  refine ⟨hs, A.tangentHom.eq_of_forall_eqOn_coord fun (i : Fin A.n) z hz ↦ ?_⟩
  rw [A.image_tangentHom] at hz
  rw [A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    ((hs _).mdifferentiableAt (by simp)), (key i z hz).2]
  exact (A.tangentHom.coord_zero i (by rwa [A.image_tangentHom])).symm

end TauCeti
