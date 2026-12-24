/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TotalSpace
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Curves in the total space of a line bundle over a branched cover of the base

Let `V` be a line bundle with model fibre `ℂ` over a Riemann surface `M`, let `D` be a real
Cauchy–Riemann operator on `V`, and give the total space of `V` the normal model structure `J_N`
of `D` (`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure` for the bundle charts of a finite
bundle atlas, `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`). The `J_N`-holomorphic
graphs of sections of `V` are the solutions of `D`
(`TauCeti.FiniteBundleAtlas.isPseudoholomorphic_section_iff`). This file treats all the other
`J_N`-holomorphic curves, those whose projection to `M` is a map `φ : X → M` of any degree, possibly
branched or constant: a multisection of `V`.

* **The criterion.** The bundle projection is holomorphic, so the projection `φ` of a `J_N`-curve
  `u : X → V` is a holomorphic map, and `u x = (φ x, σ x)` for a section `σ` of the pullback bundle
  `φ*V`. For a holomorphic `φ` and a section `σ` of `φ*V` differentiable at `x`, the map
  `x ↦ (φ x, σ x)` is `J_N`-holomorphic at `x` exactly when the pullback operator `φ*D`
  (`TauCeti.cauchyRiemannOperatorPullback`) satisfies `(φ*D) σ x = 0`
  (`TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_mk_iff`). So the `J_N`-curves over `φ` are the
  kernel of `φ*D` (`TauCeti.FiniteBundleAtlas.isPseudoholomorphic_mk_iff`), and every `J_N`-curve
  arises in this way
  (`TauCeti.FiniteBundleAtlas.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero`).
* **The proof.** In a bundle chart of `V` and a chart of `X` the curve reads as `(p, w)`, for
  functions of one complex variable, and `D` as `∂bar + ν + μ conj`. Both sides of the criterion
  are the equation `∂bar w + conj p' (ν(p) w + μ(p) conj w) = 0`: the curve by
  `TauCeti.isJHolomorphicAt_prodMk_normalModelStructure_iff`, and `φ*D` by its chart formula
  `TauCeti.FiniteBundleAtlas.triv_cauchyRiemannOperatorPullback_apply`.
* **Vertical curves.** A closed `J_N`-curve lying in one fibre is constant
  (`TauCeti.FiniteBundleAtlas.apply_eq_of_proj_eq`), so a nonconstant closed `J_N`-curve has
  nonconstant projection (`TauCeti.FiniteBundleAtlas.exists_proj_ne`).

In Taubes's analysis of Seiberg–Witten solutions concentrating along an embedded pseudoholomorphic
curve `C`, the limits are cycles of `J_N`-curves in the normal line of `C`, whose components project
to `C` with positive degree. The criterion identifies a component of any degree with an element of
the kernel of the normal operator pulled back to its domain.

## Main results

* `TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_mk_iff`,
  `TauCeti.FiniteBundleAtlas.isPseudoholomorphic_mk_iff`: the `J_N`-curves over `φ` are the kernel
  of `φ*D`.
* `TauCeti.FiniteBundleAtlas.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero`: every
  `J_N`-curve is given by a section of a pullback bundle in the kernel of the pullback operator.
* `TauCeti.FiniteBundleAtlas.apply_eq_of_proj_eq`, `TauCeti.FiniteBundleAtlas.exists_proj_ne`:
  there are no nonconstant closed vertical curves.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3.2 (pullbacks of Cauchy–Riemann operators under branched covers).
-/

public section

noncomputable section

open Bundle Set Filter Complex ComplexConjugate
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

namespace FiniteBundleAtlas

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ∞ X] {x : X}

/-! ### The preferred chart of a Riemann surface -/

omit [IsManifold 𝓘(ℂ, ℂ) ∞ X] in
/-- The inverse of the preferred chart at `x` is a local diffeomorphism at the chart point. -/
private theorem isLocalDiffeomorphAt_chartAt_symm [IsManifold 𝓘(ℝ, ℂ) ∞ X] (x : X) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x).symm (chartAt ℂ x x) :=
  (chartAt ℂ x).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x) ((chartAt ℂ x).map_source (mem_chart_source ℂ x))

/-- A `(0,1)`-form at a point of a Riemann surface vanishes when it vanishes on the tangent vector
with coordinate `1` in the preferred chart there. -/
private theorem eq_zero_of_isZeroOneForm_of_apply_one {W : X → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, TopologicalSpace (W x)] {x : X} {η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
    (hη : (ofComplexManifold ℂ X).IsZeroOneForm η) (h : η (1 : ℂ) = 0) : η = 0 := by
  let e : TangentSpace 𝓘(ℝ, ℂ) x := (1 : ℂ)
  ext v
  have hv : v = (v : ℂ).re • e + (v : ℂ).im • ofComplexManifold ℂ X x e := by
    refine Eq.trans ?_ (congrArg (fun w : ℂ ↦ (v : ℂ).re • (1 : ℂ) + (v : ℂ).im • w)
      (ofComplexManifold_apply (E := ℂ) x (1 : ℂ)).symm)
    have hz (z : ℂ) : z = z.re • (1 : ℂ) + z.im • I • (1 : ℂ) := by simp
    exact hz v
  have h' : η e = 0 := h
  rw [hv, map_add, map_smul, map_smul, isZeroOneForm_iff.1 hη, h']
  simp

/-! ### Curves in the total space in coordinates -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle ℂ V] (A : FiniteBundleAtlas ℂ M ℂ V)

/-- The base coordinate, in the bundle chart `i`, of a curve in the total space over `φ`, read in
the preferred chart at `x`. -/
private abbrev baseReading (i : Fin A.n) (φ : X → M) (x : X) : ℂ → ℂ :=
  (A.chart i ∘ φ) ∘ (chartAt ℂ x).symm

/-- The fibre coordinate, in the bundle chart `i`, of a curve in the total space, read in the
preferred chart at `x`. -/
private abbrev fiberReading (i : Fin A.n) (u : X → TotalSpace ℂ V) (x : X) : ℂ → ℂ :=
  (fun y ↦ (A.triv i (u y)).2) ∘ (chartAt ℂ x).symm

/-- The value `∂bar w + conj p' (ν(p) w + μ(p) conj w)` at the chart point of `x`, for the base
coordinate `p` and the fibre coordinate `w` of a curve `u` over `φ`, in the bundle chart `i` and the
preferred chart at `x`. -/
private def dbarReading (ν μ : Fin A.n → ℂ → ℂ) (i : Fin A.n) (φ : X → M)
    (u : X → TotalSpace ℂ V) (x : X) : ℂ :=
  let z := chartAt ℂ x x
  let p := A.baseReading i φ x
  let w := A.fiberReading i u x
  conjWirtingerDeriv w z 1 + conj (deriv p z) * (ν i (p z) * w z + μ i (p z) * conj (w z))

variable {φ : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), M⟯} {σ : Π x, ((φ : X → M) *ᵖ V) x}
  {ν μ : Fin A.n → ℂ → ℂ} {i : Fin A.n} [IsManifold 𝓘(ℂ, ℂ) ∞ M]

/-- The base coordinate of a curve over a holomorphic map is complex differentiable. -/
private theorem differentiableAt_chart_comp (hi : φ x ∈ A.dom i)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ) :
    DifferentiableAt ℂ (A.baseReading i φ x) (chartAt ℂ x x) := by
  have hp : IsPseudoholomorphicAt (ofComplexManifold ℂ X)
      (AlmostComplexStructure.ofComplexModule ℂ).constSmooth (A.chart i ∘ φ) x :=
    (isPseudoholomorphicAt_chartAt (A.dom_subset_chart_source i hi)).comp
      (hφ.isPseudoholomorphicAt x)
  rw [← (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hp
  have h1 := hp.comp (isPseudoholomorphicAt_chartAt_symm
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  rw [← ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_ofComplexManifold_iff] at h1
  exact h1.differentiableAt

variable [∀ x, AddCommGroup (V x)]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ X] [IsManifold 𝓘(ℂ, ℂ) ∞ M] in
/-- Near the chart point of `x`, the curve `y ↦ (φ y, σ y)` read in the preferred chart at `x` is
the bundle chart `i` composed with its base and fibre coordinates. -/
private theorem comp_chartAt_symm_eventuallyEq (hi : φ x ∈ A.dom i) :
    (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
      A.totalSpaceChart i ∘ fun z ↦
        (A.baseReading i φ x z, A.fiberReading i (fun y ↦ ⟨φ y, σ y⟩) x z) := by
  have hcont : ContinuousAt (φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    φ.contMDiff.continuous.continuousAt.comp ((chartAt ℂ x).continuousAt_symm
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  filter_upwards [hcont.preimage_mem_nhds ((A.isOpen_dom i).mem_nhds
    (by rwa [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]))] with z hz
  exact (A.totalSpaceChart_chart_triv
    (y := ⟨φ ((chartAt ℂ x).symm z), σ ((chartAt ℂ x).symm z)⟩) hz).symm

variable [∀ x, Module ℝ (V x)] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ X] [IsManifold 𝓘(ℂ, ℂ) ∞ M] in
/-- The fibre coordinate of a differentiable curve in the total space is differentiable. -/
private theorem mdifferentiableAt_triv_snd (hi : φ x ∈ A.dom i)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) x) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y ↦ (A.triv i ⟨φ y, σ y⟩).2) x :=
  have : ContMDiffVectorBundle 1 ℂ V 𝓘(ℝ, ℂ) := .of_le (n := ∞) (by simp)
  (((A.triv i).mdifferentiableAt_totalSpace_iff (IB := 𝓘(ℝ, ℂ)) _
    ((A.triv i).mem_source.2 (A.dom_subset_baseSet i hi))).1 hσ).2

/-- **Curves in the total space in coordinates.** In a bundle chart `i` at `φ x` and the preferred
chart of `X` at `x`, where the curve `y ↦ (φ y, σ y)` reads as `(p, w)`, the curve is
pseudoholomorphic at `x` exactly when `∂bar w + conj p' (ν(p) w + μ(p) conj w) = 0`. -/
private theorem isPseudoholomorphicAt_mk_iff_conjWirtingerDeriv
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ)
    (hi : φ x ∈ A.dom i) (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) x) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    IsPseudoholomorphicAt (ofComplexManifold ℂ X) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) x ↔
      A.dbarReading ν μ i φ (fun y ↦ ⟨φ y, σ y⟩) x = 0 := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ X)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ M)
  have hcx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hpc := A.differentiableAt_chart_comp hi hφ
  have hwc := (A.mdifferentiableAt_triv_snd hi hσ).differentiableAt_comp_extChartAt_symm
  rw [extChartAt_model_symm_eq_chartAt_symm, extChartAt_model_apply_eq_chartAt_apply] at hwc
  -- Reparametrize by the inverse chart of `X`, a holomorphic local diffeomorphism.
  have h1 := (isLocalDiffeomorphAt_chartAt_symm x).isPseudoholomorphicAt_comp_iff
    (L := h.smoothNormalModelStructure) (v := fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y))
    (isPseudoholomorphicAt_chartAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  rw [hcx] at h1
  have hev := A.comp_chartAt_symm_eventuallyEq (σ := σ) hi
  have hmem : (A.baseReading i φ x (chartAt ℂ x x),
      A.fiberReading i (fun y ↦ ⟨φ y, σ y⟩) x (chartAt ℂ x x)) ∈
        (A.image i : Set ℂ) ×ˢ (univ : Set ℂ) :=
    ⟨A.mem_image.2 ⟨φ x, hi, by simp only [Function.comp_apply, hcx]⟩, trivial⟩
  have h2 := h.isPseudoholomorphicAt_comp_iff
    (j := (AlmostComplexStructure.ofComplexModule ℂ).constSmooth)
    ((hpc.restrictScalars ℝ).prodMk hwc).mdifferentiableAt hmem
  have hstd : (AlmostComplexStructure.ofComplexModule ℂ).constSmooth.almostComplexStructureAt =
      fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ :=
    funext (AlmostComplexStructure.constSmooth_almostComplexStructureAt _)
  rw [isPseudoholomorphicAt_iff_isJHolomorphicAt, hstd, h.almostComplexStructureAt_chartStructure,
    isJHolomorphicAt_prodMk_normalModelStructure_iff] at h2
  rw [← h1]
  refine Iff.trans ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩
    (h2.trans ?_)
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hpc, hwc, h⟩⟩

/-! ### Curves in the total space and the pullback operator -/

variable [∀ x, Module ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ V]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

/-- **The pullback operator on the tangent vector `1`.** In a bundle chart `i` at `φ x` and the
preferred chart of `X` at `x`, where the curve `y ↦ (φ y, σ y)` reads as `(p, w)`, the value of
`φ*D σ` on the tangent vector with coordinate `1` is `∂bar w + conj p' (ν(p) w + μ(p) conj w)`. -/
private theorem triv_cauchyRiemannOperatorPullback_apply_one
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ)
    (hi : φ x ∈ A.dom i) (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) x) :
    (A.triv i ⟨φ x, cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ x (1 : ℂ)⟩).2 =
      A.dbarReading ν μ i φ (fun y ↦ ⟨φ y, σ y⟩) x := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ X)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ M)
  have hcx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  let p : X → ℂ := A.chart i ∘ φ
  let w : X → ℂ := fun y ↦ (A.triv i ⟨φ y, σ y⟩).2
  have hz : p x ∈ A.image i := A.mem_image.2 ⟨φ x, hi, rfl⟩
  have hform : (A.triv i ⟨φ x, cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ x
      (1 : ℂ)⟩).2 = (2⁻¹ : ℝ) • (mvfderiv 𝓘(ℝ, ℂ) w x (1 : ℂ) +
        I • mvfderiv 𝓘(ℝ, ℂ) w x (I • (1 : ℂ))) +
      A.chartZeroOrder D i (p x) (w x) (mvfderiv 𝓘(ℝ, ℂ) p x (1 : ℂ)) := by
    rw [← ofComplexManifold_apply x (1 : ℂ)]
    exact A.triv_cauchyRiemannOperatorPullback_apply hD hφ hσ hi _
  have hwx : A.fiberReading i (fun y ↦ ⟨φ y, σ y⟩) x (chartAt ℂ x x) = w x := congrArg w hcx
  have hpx : A.baseReading i φ x (chartAt ℂ x x) = p x := congrArg p hcx
  have hwd : mvfderiv 𝓘(ℝ, ℂ) w x =
      fderiv ℝ (A.fiberReading i (fun y ↦ ⟨φ y, σ y⟩) x) (chartAt ℂ x x) :=
    (fderiv_comp_chartAt_symm (g := w)).symm
  have hpd : mvfderiv 𝓘(ℝ, ℂ) p x (1 : ℂ) = deriv (A.baseReading i φ x) (chartAt ℂ x x) := by
    rw [← fderiv_comp_chartAt_symm]
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1)
      ((A.differentiableAt_chart_comp hi hφ).fderiv_restrictScalars ℝ)).trans
        fderiv_apply_one_eq_deriv
  simp only [dbarReading]
  rw [hform, hwx, hpx, hpd, hwd, A.chartZeroOrder_apply_apply_eq_conj_smul hD hz, hZ i _ hz,
    conjWirtingerDeriv_apply, Complex.real_smul, ofReal_inv, ofReal_ofNat]
  -- The differentials on the two sides are applied to elements of `TangentSpace 𝓘(ℝ, ℂ) x` and of
  -- `ℂ`, which are the same space by definition.
  rfl

/-- **Curves over `φ` are the kernel of the pullback operator, at a point.** Let `D` be a real
Cauchy–Riemann operator on a line bundle `V` over a Riemann surface `M`, whose zeroth-order term
reads as `ν i z * v + μ i z * conj v` in the charts of a finite bundle atlas `A`, and suppose that
the bundle charts of `A` with these coefficients form a normal model atlas. Let `φ : X → M` be a
holomorphic map of Riemann surfaces, possibly with critical points, and `σ` a section of `φ*V`
such that `y ↦ (φ y, σ y)`, a map to the total space of `V`, is differentiable at `x`. This map is
pseudoholomorphic at `x` for the normal model structure exactly when `(φ*D) σ` vanishes at `x`. For
`φ` the identity of `M` this is the criterion
`TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_section_iff` for graphs of sections. -/
theorem isPseudoholomorphicAt_mk_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) x) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    IsPseudoholomorphicAt (ofComplexManifold ℂ X) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) x ↔
      cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ x = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ X)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ M)
  obtain ⟨i, hi⟩ := A.exists_mem_dom (φ x)
  have hb := A.dom_subset_baseSet i hi
  rw [A.isPseudoholomorphicAt_mk_iff_conjWirtingerDeriv h hφ hi hσ,
    ← A.triv_cauchyRiemannOperatorPullback_apply_one hD hZ hφ hi hσ]
  refine ⟨fun h0 ↦ eq_zero_of_isZeroOneForm_of_apply_one ((hD.pullback hφ).isZeroOneForm σ x) ?_,
    fun h0 ↦ ?_⟩
  · exact (Trivialization.snd_apply_eq_zero_iff ℝ _ hb).1 h0
  · rw [h0]
    exact (Trivialization.snd_apply_eq_zero_iff ℝ _ hb).2 rfl

/-- **Curves over `φ` are the kernel of the pullback operator.** Under the hypotheses of
`TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_mk_iff`, if `y ↦ (φ y, σ y)` is differentiable, it
is a pseudoholomorphic curve for the normal model structure exactly when `(φ*D) σ = 0`. -/
theorem isPseudoholomorphic_mk_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ)
    (hσ : MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ (φ y) (σ y)) ↔
      cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ = 0 := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  rw [isPseudoholomorphic_iff, funext_iff]
  exact forall_congr' fun x ↦ A.isPseudoholomorphicAt_mk_iff hD h hZ hφ (hσ x)

/-- **Every curve in the total space is a section of a pullback bundle in the kernel of the pullback
operator.** Let `D` be a real Cauchy–Riemann operator on a line bundle `V` over a Riemann surface
`M`, with coefficients `ν i`, `μ i` in the charts of `A` making the bundle charts a normal model
atlas, and let `u : X → TotalSpace ℂ V` be a `Cⁿ` map from a Riemann surface, pseudoholomorphic for
the normal model structure. The projection `φ` of `u` to `M` is a holomorphic map, and
`u x = (φ x, σ x)` for a `Cⁿ` section `σ` of `φ*V` with `(φ*D) σ = 0`. -/
theorem exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {n : ℕ∞ω} {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u) :
    ∃ (φ : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), M⟯) (σ : Π x, ((φ : X → M) *ᵖ V) x),
      ⇑φ = TotalSpace.proj ∘ u ∧
      IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ ∧
      (∀ x, u x = TotalSpace.mk' ℂ (φ x) (σ x)) ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n
        (fun x ↦ TotalSpace.mk' ℂ (E := (φ : X → M) *ᵖ V) x (σ x)) ∧
      cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ = 0 := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  have hp := (A.isPseudoholomorphic_proj_smoothNormalModelStructure h).comp hhol
  have hps := isPseudoholomorphic_ofComplexManifold_iff.1 hp
  let φ : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), M⟯ := ⟨TotalSpace.proj ∘ u, hps.contMDiff_real⟩
  let σ : Π x, ((φ : X → M) *ᵖ V) x := fun x ↦ (u x).snd
  have hd : MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) u := by
    have hd : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) u :=
      fun x ↦ (hhol.isPseudoholomorphicAt x).mdifferentiableAt
    rwa [modelWithCornersSelf_prod] at hd
  refine ⟨φ, σ, rfl, hp, fun _ ↦ rfl, ?_,
    (A.isPseudoholomorphic_mk_iff (φ := φ) (σ := σ) hD h hZ hp hd).1 hhol⟩
  exact (Pullback.contMDiff_mk_iff φ hps.contMDiff_real).2 hu

/-! ### Vertical curves -/

omit [∀ x, Module ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ V] in
/-- **Closed vertical curves are constant.** Let `u : X → TotalSpace ℂ V` be a `C¹` map from a
closed connected Riemann surface, pseudoholomorphic for the normal model structure. If its
projection to the base is constant, then `u` is constant: in a bundle chart it is a closed
holomorphic curve in one fibre `ℂ`. -/
theorem apply_eq_of_proj_eq [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hproj : ∀ x x', (u x).proj = (u x').proj) (x x' : X) : u x = u x' := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ X)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ M)
  have hu' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ u := by
    refine hhol.contMDiff ?_
    rwa [modelWithCornersSelf_prod]
  have hus : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u := by
    rwa [modelWithCornersSelf_prod] at hu'
  obtain ⟨i, hi⟩ := A.exists_mem_dom (u x).proj
  have hdom (y : X) : (u y).proj ∈ A.dom i := hproj x y ▸ hi
  -- The curve in the bundle chart `i`, where its base coordinate is constant.
  let v : X → ℂ × ℂ := fun y ↦ (A.chart i (u x).proj, (A.triv i (u y)).2)
  have huv : u = A.totalSpaceChart i ∘ v := funext fun y ↦ by
    have := A.totalSpaceChart_chart_triv (hdom y)
    rw [hproj y x] at this
    exact this.symm
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ v := fun y ↦ contMDiffAt_const.prodMk_space
    (((A.triv i).contMDiffAt_iff (IB := 𝓘(ℝ, ℂ))
      ((A.triv i).mem_source.2 (A.dom_subset_baseSet i (hdom y)))).1 (hus y)).2
  have hmem (y : X) : v y ∈ (A.image i : Set ℂ) ×ˢ (univ : Set ℂ) :=
    ⟨A.mem_image.2 ⟨_, hi, rfl⟩, trivial⟩
  have hvhol (y : X) : IsPseudoholomorphicAt (ofComplexManifold ℂ X) (h.chartStructure i) v y :=
    (h.isPseudoholomorphicAt_comp_iff ((hv y).mdifferentiableAt (by simp)) (hmem y)).1
      (huv ▸ hhol.isPseudoholomorphicAt y)
  have hvc := apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure
    (h.contDiff_coeff i).1 (h.contDiff_coeff i).2
    (o := (complexManifoldOrientation ℂ X).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    hv (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _) hvhol x x'
  rw [huv, Function.comp_apply, Function.comp_apply, hvc]

omit [∀ x, Module ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ V] in
/-- A nonconstant closed `J_N`-curve in the total space has nonconstant projection to the base,
since a closed curve in one fibre is constant (`TauCeti.FiniteBundleAtlas.apply_eq_of_proj_eq`). -/
theorem exists_proj_ne [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hne : ∃ x x', u x ≠ u x') : ∃ x x', (u x).proj ≠ (u x').proj := by
  by_contra! hc
  obtain ⟨x, x', hxx'⟩ := hne
  exact hxx' (A.apply_eq_of_proj_eq h hu hhol hc x x')

end FiniteBundleAtlas

end TauCeti
