/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Local coordinate divergence-form representation of the Dirichlet form on `H¹(M)`

Let `M` be a closed smooth manifold equipped with a continuous Riemannian metric, its Riemannian
volume `dV`, and the Sobolev space `H¹(M)` (`TauCeti.Manifold.SobolevH1`). Reading an element
`w ∈ H¹(M)` in an extended chart around `p ∈ M` produces a Euclidean Sobolev function
`T w ∈ W^{1,2}(Ω)` (`TauCeti.Manifold.SobolevH1.exists_continuousLinearMap_w1p_extChartAt`).
This file packages the local coordinate bridge turning the Dirichlet form `D(w, ·)` and weak
elliptic equations `Δ⁺w + V w = f` into uniformly elliptic divergence-form equations on open
coordinate domains `Ω ⊂ ℝⁿ`.

In the basis-adapted coordinates `TauCeti.EuclideanSpace.coordEquiv E ∘ extChartAt I p`:

* The Dirichlet form becomes the divergence-form energy form with principal coefficient matrix
  `a(y) = √(det g(ψ(y))) g⁻¹(ψ(y))` (`TauCeti.Manifold.SobolevH1.chartMatrix`), where `g` is the
  chart Gram matrix and `ψ` is the inverse chart (`TauCeti.Manifold.SobolevH1.chartInvMap`).
* On a closed coordinate ball inside the chart target, `a` is continuous and pointwise positive
  definite, hence uniformly elliptic
  (`TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef`), and the chart volume density
  `ρ` is bounded above and below by positive constants.
* Test functions `φ ∈ 𝓓(Ω, ℝ)` transplant to smooth functions `Φ ∈ C^∞(M)` turning `D(w, Φ)` into
  `PDE.energyFormH1 a 0 0 (T w) φ` and `∫_M f Φ dV` into `∫_Ω (chartWeighted p f) φ`, and
  conversely compactly supported smooth functions supported in the open chart set `chartNbhd p U`
  read back as test functions in `𝓓(U, ℝ)`.
* Weak solutions `w ∈ H¹(M)` of `Δ⁺w + V w = f` with continuous `V` and `f ∈ L²(M)` solve the
  corresponding Euclidean divergence-form equation against all of `H¹₀(Ω)`
  (`TauCeti.Manifold.SobolevH1.IsChartPDEData.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq`).
* When the Riemannian metric is smooth, the chart volume density, weighted coordinate readings of
  smooth functions, and the coefficient matrix `chartMatrix p` are smooth on the coordinate domain
  (`TauCeti.Manifold.SobolevH1.contDiffOn_chartVolumeDensity_chartInvMap`,
  `TauCeti.Manifold.SobolevH1.contDiffOn_chartWeighted`,
  `TauCeti.Manifold.SobolevH1.contDiffOn_chartMatrix`).

## Main definitions

* `TauCeti.Manifold.SobolevH1.chartInvMap`: the inverse chart map in `coordEquiv` coordinates.
* `TauCeti.Manifold.SobolevH1.chartNbhd`: the open chart subset of `(extChartAt I p).source`
  corresponding to a coordinate open set `Ω`.
* `TauCeti.Manifold.SobolevH1.chartMatrix`: the divergence-form principal coefficient matrix
  `ρ(ψ y) • G⁻¹(ψ y)`.
* `TauCeti.Manifold.SobolevH1.chartWeighted`: the density-weighted coordinate reading `ρ (g ∘ ψ)`.
* `TauCeti.Manifold.SobolevH1.IsChartPDEData`: Prop-valued predicate asserting that `(Ω, T)` is a
  local divergence-form PDE chart around `p ∈ M`.

## Main results

* `TauCeti.Manifold.SobolevH1.exists_isChartPDEData`: every point `p ∈ M` admits a pair `(Ω, T)`
  satisfying `IsChartPDEData`.
* `TauCeti.Manifold.SobolevH1.dirichletForm_eq_energyFormH1_of_eq`: equality between the manifold
  Dirichlet form and the Euclidean divergence-form energy form on matching test functions.
* `TauCeti.Manifold.SobolevH1.IsChartPDEData.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq`:
  a weak solution of `Δ⁺w + V w = f` solves the coordinate divergence-form equation against `H¹₀`.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §3.7.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society (2010),
  §6.3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Chapter 8.

## Attribution

Adapted from the chart bridge of
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TopologicalSpace
open TauCeti.EuclideanSpace (coordEquiv coordEquiv_symm_single measurePreserving_coordEquiv_symm)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

section CoordinatePDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse chart map `(extChartAt I p).symm ∘ (coordEquiv E).symm`. -/
def chartInvMap (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : M :=
  (extChartAt I p).symm ((coordEquiv E).symm y)

/-- Unfolding lemma for `chartInvMap`. -/
@[simp]
theorem chartInvMap_apply (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    chartInvMap (I := I) p y = (extChartAt I p).symm ((coordEquiv E).symm y) :=
  (rfl)

/-- The open subset of `(extChartAt I p).source` corresponding to an open coordinate set `Ω`. It
is an open neighbourhood of `p` whenever `coordEquiv E (extChartAt I p p) ∈ Ω`
(`mem_chartNbhd_self`). -/
def chartNbhd (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) : Set M :=
  (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((coordEquiv E).symm '' (Ω : Set _))

/-- A point `x` lies in `chartNbhd p Ω` if and only if it belongs to `(extChartAt I p).source`
and its coordinate image `coordEquiv E (extChartAt I p x)` lies in `Ω`. -/
@[simp]
theorem mem_chartNbhd_iff {p : M} {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))} {x : M} :
    x ∈ chartNbhd (I := I) p Ω ↔
      x ∈ (extChartAt I p).source ∧ coordEquiv E (extChartAt I p x) ∈ Ω := by
  constructor
  · rintro ⟨hxs, y, hyΩ, hyx⟩
    exact ⟨hxs, by rwa [← hyx, (coordEquiv E).apply_symm_apply]⟩
  · rintro ⟨hxs, hxΩ⟩
    exact ⟨hxs, _, hxΩ, (coordEquiv E).symm_apply_apply _⟩

/-- The open chart set corresponding to an open coordinate set `Ω` is open in `M`. -/
theorem isOpen_chartNbhd (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :
    IsOpen (chartNbhd (I := I) p Ω) :=
  isOpen_extChartAt_preimage' p ((coordEquiv E).symm.toHomeomorph.isOpenMap _ Ω.isOpen)

/-- If the coordinate image of `p` lies in `Ω`, then `p` belongs to `chartNbhd p Ω`. -/
theorem mem_chartNbhd_self (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hpΩ : coordEquiv E (extChartAt I p p) ∈ Ω) :
    p ∈ chartNbhd (I := I) p Ω :=
  mem_chartNbhd_iff.2 ⟨mem_extChartAt_source p, hpΩ⟩

/-- Every open chart set `chartNbhd p Ω` is contained in the chart source at `p`. -/
theorem chartNbhd_subset_source (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :
    chartNbhd (I := I) p Ω ⊆ (extChartAt I p).source :=
  inter_subset_left

/-- The coordinate map `coordEquiv E ∘ extChartAt I p` maps `chartNbhd p Ω` into `Ω`. -/
theorem mapsTo_coordEquiv_extChartAt_chartNbhd (p : M)
    (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) :
    MapsTo (fun x ↦ coordEquiv E (extChartAt I p x)) (chartNbhd (I := I) p Ω) Ω :=
  fun _ hx ↦ (mem_chartNbhd_iff.1 hx).2

/-- The inverse chart `chartInvMap p` maps coordinates in the chart target into the base set of
the tangent trivialization at `p`. -/
private theorem mapsTo_chartInvMap_baseSet [IsManifold I 1 M] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (coordEquiv E).symm s (extChartAt I p).target) :
    MapsTo (chartInvMap (I := I) p) s (trivializationAt E (TangentSpace I) p).baseSet :=
  fun y hy ↦ by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target (hs hy)

/-- The inverse chart map `chartInvMap p` is smooth on any set mapped into the chart target. -/
theorem contMDiffOn_chartInvMap [IsManifold I ∞ M] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (coordEquiv E).symm s (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ (chartInvMap (I := I) p) s :=
  (contMDiffOn_extChartAt_symm p).comp (coordEquiv E).symm.contDiff.contMDiff.contMDiffOn hs

/-- A smooth function of the coordinates on `Ω`, read on `M` through the chart at `p`, is smooth
on `chartNbhd p Ω`. -/
theorem contMDiffOn_comp_coordEquiv_extChartAt [IsManifold I ∞ M] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {G : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hG : ContDiffOn ℝ ∞ G Ω) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ G (coordEquiv E (extChartAt I p x)))
      (chartNbhd (I := I) p Ω) :=
  hG.contMDiffOn.comp ((coordEquiv E).contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).mono
      (extChartAt_source I p ▸ chartNbhd_subset_source p Ω)))
    (mapsTo_coordEquiv_extChartAt_chartNbhd p Ω)

/-- A compactly supported smooth function supported in `chartNbhd p U` is read in coordinates as a
test function on `U`. -/
theorem exists_testFunction_eq_chartInvMap [IsManifold I ∞ M]
    (p : M) {U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hUt : MapsTo (coordEquiv E).symm U (extChartAt I p).target) {Φ : C^∞⟮I, M; ℝ⟯}
    (hΦc : HasCompactSupport (Φ : M → ℝ))
    (hΦ : tsupport (Φ : M → ℝ) ⊆ chartNbhd (I := I) p U) :
    ∃ φ : 𝓓(U, ℝ), ∀ y ∈ U, φ y = Φ (chartInvMap (I := I) p y) := by
  let e := coordEquiv E
  let UE : Set E := e.symm '' (U : Set _)
  have hUEo : IsOpen UE := e.symm.toHomeomorph.isOpenMap _ U.isOpen
  have hUEt : UE ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hUt hy
  let c : OpenPartialHomeomorph M E :=
    { toFun := extChartAt I p
      invFun := (extChartAt I p).symm
      source := chartNbhd (I := I) p U
      target := UE
      map_source' := fun x hx ↦ ⟨_, mapsTo_coordEquiv_extChartAt_chartNbhd p U hx,
        e.symm_apply_apply _⟩
      map_target' := fun z hz ↦ by
        rcases hz with ⟨y, hy, rfl⟩
        refine mem_chartNbhd_iff.2 ⟨(extChartAt I p).map_target (hUt hy), ?_⟩
        rw [(extChartAt I p).right_inv (hUt hy), e.apply_symm_apply]
        exact hy
      left_inv' := fun x hx ↦ (extChartAt I p).left_inv (chartNbhd_subset_source p U hx)
      right_inv' := fun z hz ↦ (extChartAt I p).right_inv (hUEt hz)
      open_source := isOpen_chartNbhd p U
      open_target := hUEo
      continuousOn_toFun := (continuousOn_extChartAt p).mono (chartNbhd_subset_source p U)
      continuousOn_invFun := (continuousOn_extChartAt_symm p).mono hUEt }
  obtain ⟨ψ, -, hψ⟩ := c.exists_testFunction_apply_eq
    ((contMDiffOn_extChartAt_symm p).mono hUEt) hΦc hΦ
  have hmaps : MapsTo e (⟨c.target, c.open_target⟩ : Opens E) U := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [e] using hy
  refine ⟨e.transportTestFunction ℝ hmaps ψ, fun y hy ↦ ?_⟩
  rw [ContinuousLinearEquiv.transportTestFunction_apply]
  have hy_mem : chartInvMap (I := I) p y ∈ c.source := c.map_target ⟨y, hy, rfl⟩
  have hcy : c (chartInvMap (I := I) p y) = e.symm y := (extChartAt I p).right_inv (hUt hy)
  rw [← hcy, hψ _ hy_mem]

/-- In the basis-adapted coordinates `coordEquiv E ∘ extChartAt I p`, the Euclidean gradient of
`u ∘ chartInvMap p` has components equal to the derivatives of `u` along `chartLocalFrame`. -/
private theorem gradient_comp_coordEquiv_apply [I.Boundaryless] [IsManifold I ∞ M] (p : M)
    {u : M → ℝ} {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (coordEquiv E).symm y ∈ (extChartAt I p).target)
    (k : Fin (finrank ℝ E)) :
    ∇ (fun z ↦ u (chartInvMap (I := I) p z)) y k =
      mvfderiv I u (chartInvMap (I := I) p y)
        (chartLocalFrame (I := I) p k (chartInvMap (I := I) p y)) := by
  have hx_src : chartInvMap (I := I) p y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target hy
  have hz_eq : extChartAt I p (chartInvMap (I := I) p y) = (coordEquiv E).symm y :=
    (extChartAt I p).right_inv hy
  have hcoord : ∇ (fun w ↦ u (chartInvMap (I := I) p w)) y k =
      ⟪∇ ((u ∘ (extChartAt I p).symm) ∘ (coordEquiv E).symm) y,
        EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    -- `chartInvMap p` is `(extChartAt I p).symm ∘ (coordEquiv E).symm` by definition.
    rfl
  rw [hcoord, gradient, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coordEquiv_symm_single, ← hz_eq, chartLocalFrame_def,
    (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin p
      hx_src u k, I.range_eq_univ, fderivWithin_univ]

/-- Pointwise identity between the Riemannian gradient inner product and the inverse chart Gram
bilinear form in coordinates. -/
private theorem inner_mgradient_eq_matrixBilinearForm [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) {u v : M → ℝ}
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (coordEquiv E).symm y ∈ (extChartAt I p).target) :
    ⟪mgradient I u (chartInvMap (I := I) p y),
        mgradient I v (chartInvMap (I := I) p y)⟫_ℝ =
      PDE.matrixBilinearForm
        (chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y))
        (∇ (fun z ↦ v (chartInvMap (I := I) p z)) y)
        (∇ (fun z ↦ u (chartInvMap (I := I) p z)) y) := by
  have hx_src : chartInvMap (I := I) p y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target hy
  rw [real_inner_comm, inner_mgradient, mgradient_def,
    rieszDual_eq_sum_chartLocalFrame (I := I) p hx_src, map_sum]
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, PDE.matrixBilinearForm_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, gradient_comp_coordEquiv_apply p hy i]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gradient_comp_coordEquiv_apply p hy j]

section ChartFields

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The divergence-form principal matrix field `a(y) = ρ(ψ y) G⁻¹(ψ y)` in coordinates at `p`. -/
def chartMatrix (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) •
    chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y)

/-- Unfolding lemma for `chartMatrix`. -/
@[simp]
theorem chartMatrix_apply (p : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    chartMatrix (I := I) p y =
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) •
        chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y) :=
  (rfl)

/-- The reading `ρ (g ∘ ψ)` in the coordinates at `p` of a function `g` on `M`, weighted by the
chart volume density `ρ`, where `ψ` is the inverse chart. Integrals against the Riemannian volume
become Lebesgue integrals of such readings. -/
def chartWeighted (p : M) (g : M → ℝ) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : ℝ :=
  chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) * g (chartInvMap (I := I) p y)

/-- Unfolding lemma for `chartWeighted`. -/
@[simp]
theorem chartWeighted_apply (p : M) (g : M → ℝ) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    chartWeighted (I := I) p g y =
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) * g (chartInvMap (I := I) p y) :=
  (rfl)

/-- Function-level unfolding lemma for `chartWeighted`. -/
theorem chartWeighted_eq (p : M) (g : M → ℝ) :
    chartWeighted (I := I) p g =
      fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
        g (chartInvMap (I := I) p y) :=
  (rfl)

end ChartFields

section CoordIntegral

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable [LindelofSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A real function on `M` vanishing outside `chartNbhd p Ω` integrates over `M` to the
density-weighted Euclidean integral over `Ω`. -/
private theorem integral_riemannianVolume_eq_setIntegral_coord (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target)
    {h : M → ℝ} (hsupp : ∀ x, x ∉ chartNbhd (I := I) p Ω → h x = 0) :
    ∫ x, h x ∂riemannianVolume I M =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p h y := by
  let ΩE : Set E := (coordEquiv E).symm '' (Ω : Set _)
  have hΩEt : ΩE ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩt hy
  have hUsub : chartNbhd (I := I) p Ω ⊆ (chartAt H p).source :=
    extChartAt_source (I := I) p ▸ chartNbhd_subset_source p Ω
  have hUmeas : MeasurableSet (chartNbhd (I := I) p Ω) := (isOpen_chartNbhd p Ω).measurableSet
  have himg : extChartAt I p '' chartNbhd (I := I) p Ω = ΩE := by
    dsimp only [chartNbhd]
    rw [PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage, inter_eq_right.2 hΩEt]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    setIntegral_riemannianVolume_of_subset hUsub hUmeas, himg]
  simp only [smul_eq_mul]
  have hpre : (coordEquiv E).symm ⁻¹' ΩE = (Ω : Set _) :=
    (coordEquiv E).symm.injective.preimage_image _
  have hemb := (coordEquiv E).symm.toHomeomorph.measurableEmbedding
  have hmp := (measurePreserving_coordEquiv_symm E).restrict_preimage_emb hemb ΩE
  rw [← hpre]
  exact (hmp.integral_comp hemb fun z ↦
    chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
      h ((extChartAt I p).symm z)).symm

/-- A `riemannianVolume`-null subset of `chartNbhd p Ω` corresponds to a Lebesgue null subset of
`Ω`. -/
theorem ae_eq_restrict_chartNbhd_iff (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target)
    {u g : M → ℝ} :
    u =ᵐ[(riemannianVolume I M).restrict (chartNbhd (I := I) p Ω)] g ↔
      (fun y ↦ u (chartInvMap (I := I) p y)) =ᵐ[volume.restrict (Ω : Set _)]
        fun y ↦ g (chartInvMap (I := I) p y) := by
  rw [EventuallyEq, EventuallyEq, ae_restrict_iff' (isOpen_chartNbhd p Ω).measurableSet,
    ae_restrict_iff' Ω.isOpen.measurableSet, MeasureTheory.ae_iff, MeasureTheory.ae_iff]
  simp only [Classical.not_imp]
  let S : Set M := {x | x ∈ chartNbhd (I := I) p Ω ∧ u x ≠ g x}
  let T : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    {y | y ∈ (Ω : Set _) ∧ u (chartInvMap (I := I) p y) ≠ g (chartInvMap (I := I) p y)}
  have hSsub : S ⊆ (extChartAt I p).source := fun _ hx ↦ chartNbhd_subset_source p Ω hx.1
  rw [riemannianVolume_eq_zero_iff_image_of_subset hSsub (Module.finBasis ℝ E).addHaar]
  have himg : (coordEquiv E).symm '' T = extChartAt I p '' S := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyΩ, hne⟩, rfl⟩
      have hzt : (coordEquiv E).symm y ∈ (extChartAt I p).target := hΩt hyΩ
      refine ⟨chartInvMap (I := I) p y, ⟨mem_chartNbhd_iff.2 ⟨(extChartAt I p).map_target hzt, ?_⟩,
        hne⟩, (extChartAt I p).right_inv hzt⟩
      rw [chartInvMap_apply, (extChartAt I p).right_inv hzt, (coordEquiv E).apply_symm_apply]
      exact hyΩ
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      obtain ⟨hxs, hxΩ⟩ := mem_chartNbhd_iff.1 hx
      have hxy : chartInvMap (I := I) p (coordEquiv E (extChartAt I p x)) = x := by
        rw [chartInvMap_apply, (coordEquiv E).symm_apply_apply, (extChartAt I p).left_inv hxs]
      exact ⟨coordEquiv E (extChartAt I p x), ⟨hxΩ, by rwa [hxy]⟩,
        (coordEquiv E).symm_apply_apply _⟩
  have hvol : volume T = (Module.finBasis ℝ E).addHaar ((coordEquiv E).symm '' T) := by
    have hemb := (coordEquiv E).symm.toHomeomorph.measurableEmbedding
    have hpre : (coordEquiv E).symm ⁻¹' ((coordEquiv E).symm '' T) = T :=
      (coordEquiv E).symm.injective.preimage_image T
    rw [← (measurePreserving_coordEquiv_symm E).measure_preimage_emb hemb, hpre]
  rw [← himg, hvol]

/-- If the chart density is at least `m > 0` on `Ω`, precomposition with `chartInvMap p` multiplies
`Lʳ` norms by at most `m^(-1/r)`: `‖f ∘ chartInvMap p‖_{Lʳ(Ω)} ≤ m^(-1/r) ‖f‖_{Lʳ(M)}`. -/
private theorem eLpNorm_comp_chartInvMap_le (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))
    (r : ℝ≥0∞) (f : M → ℝ) :
    eLpNorm (fun y ↦ f (chartInvMap (I := I) p y)) r (volume.restrict (Ω : Set _)) ≤
      ENNReal.ofReal m⁻¹ ^ (1 / r).toReal * eLpNorm f r (riemannianVolume I M) := by
  classical
  let ΩE : Set E := (coordEquiv E).symm '' (Ω : Set _)
  have hΩEo : IsOpen ΩE := (coordEquiv E).symm.toHomeomorph.isOpenMap _ Ω.isOpen
  have hΩEt : ΩE ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩt hy
  let ψ₀ : E → M := ΩE.piecewise (extChartAt I p).symm fun _ ↦ p
  have hψ₀m : Measurable ψ₀ :=
    ContinuousOn.measurable_piecewise ((continuousOn_extChartAt_symm p).mono hΩEt)
      continuousOn_const hΩEo.measurableSet
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M := ψ₀ ∘ (coordEquiv E).symm
  have hψm : Measurable ψ := hψ₀m.comp (coordEquiv E).symm.continuous.measurable
  have hmap : (volume.restrict (Ω : Set _)).map ψ ≤
      ENNReal.ofReal m⁻¹ • riemannianVolume I M := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply hψm hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (hψm hs)]
    have hemb := (coordEquiv E).symm.toHomeomorph.measurableEmbedding
    have hpre : (coordEquiv E).symm ⁻¹' ΩE = (Ω : Set _) :=
      (coordEquiv E).symm.injective.preimage_image _
    have hmp := (measurePreserving_coordEquiv_symm E).restrict_preimage_emb hemb ΩE
    calc ∫⁻ y, (ψ ⁻¹' s).indicator 1 y ∂volume.restrict (Ω : Set _)
        = ∫⁻ y, (ψ₀ ⁻¹' s).indicator 1 ((coordEquiv E).symm y)
            ∂volume.restrict ((coordEquiv E).symm ⁻¹' ΩE) := by
          rw [hpre]
          refine lintegral_congr fun y ↦ ?_
          simp only [ψ, indicator_apply, mem_preimage, Function.comp_apply, Pi.one_apply]
      _ = ∫⁻ z in ΩE, (ψ₀ ⁻¹' s).indicator 1 z ∂(Module.finBasis ℝ E).addHaar :=
          hmp.lintegral_comp_emb hemb _
      _ = ∫⁻ z in ΩE, s.indicator 1 ((extChartAt I p).symm z)
            ∂(Module.finBasis ℝ E).addHaar := by
          refine setLIntegral_congr_fun hΩEo.measurableSet fun z hz ↦ ?_
          have hzψ : ψ₀ z = (extChartAt I p).symm z := piecewise_eq_of_mem _ _ _ hz
          simp only [indicator_apply, mem_preimage, hzψ, Pi.one_apply]
      _ ≤ ENNReal.ofReal m⁻¹ * ∫⁻ x, s.indicator 1 x ∂riemannianVolume I M := by
          refine setLIntegral_comp_extChartAt_symm_le_mul_lintegral p hΩEo hΩEt hm ?_ _
          rintro _ ⟨y, hy, rfl⟩
          exact hρ y hy
  have hψf : f ∘ ψ =ᵐ[volume.restrict (Ω : Set _)] fun y ↦ f (chartInvMap (I := I) p y) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have hmemE : (coordEquiv E).symm y ∈ ΩE := ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, ψ, ψ₀, chartInvMap, piecewise_eq_of_mem _ _ _ hmemE]
  rw [← eLpNorm_congr_ae hψf]
  exact eLpNorm_comp_le_of_map_le_smul hψm.aemeasurable hmap r

/-- Precomposition with `chartInvMap p` maps `Lʳ(M)` into `Lʳ(Ω)` whenever the chart density is
bounded below on `Ω`. -/
private theorem memLp_comp_coordEquiv_of_memLp (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))
    {r : ℝ≥0∞} {f : M → ℝ} (hf : MemLp f r (riemannianVolume I M)) :
    MemLp (fun y ↦ f (chartInvMap (I := I) p y)) r (volume.restrict (Ω : Set _)) :=
  memLp_iff.2 ((eLpNorm_comp_chartInvMap_le p hΩt hm hρ r f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top) (memLp_iff.1 hf)))

/-- If the chart density is at least `m > 0` on `Ω`, then the `L²(Ω)` norm of `f ∘ chartInvMap p`
is at most `√m⁻¹` times the `L²(M)` norm of `f`. -/
theorem norm_le_sqrt_inv_mul_of_ae_eq_comp_chartInvMap (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target) {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) {f : M → ℝ}
    {v : Lp ℝ 2 (volume.restrict (Ω : Set _))} {F : Lp ℝ 2 (riemannianVolume I M)}
    (hv : v =ᵐ[volume.restrict (Ω : Set _)] fun y ↦ f (chartInvMap (I := I) p y))
    (hF : F =ᵐ[riemannianVolume I M] f) : ‖v‖ ≤ √m⁻¹ * ‖F‖ := by
  have h := eLpNorm_comp_chartInvMap_le p hΩt hm hρ 2 f
  rw [← eLpNorm_congr_ae hv, ← eLpNorm_congr_ae hF] at h
  simpa [Lp.norm_def, ← ENNReal.toReal_rpow, hm.le, Real.sqrt_eq_rpow] using
    ENNReal.toReal_mono (by finiteness) h

end CoordIntegral

section Coefficients

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The chart volume density read in coordinates is continuous on any set mapped into the chart
target. -/
private theorem continuousOn_chartVolumeDensity_chartInvMap (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hKt : MapsTo (coordEquiv E).symm K (extChartAt I p).target) :
    ContinuousOn (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) K :=
  (continuousOn_chartVolumeDensity_extChartAt_symm p).comp
    (coordEquiv E).symm.continuous.continuousOn hKt

/-- Continuity of the density-weighted coordinate reading `chartWeighted p g` for a continuous
Riemannian metric and a function `g` continuous on `chartInvMap p '' s`. -/
theorem continuousOn_chartWeighted (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (coordEquiv E).symm s (extChartAt I p).target)
    {g : M → ℝ} (hg : ContinuousOn g (chartInvMap (I := I) p '' s)) :
    ContinuousOn (chartWeighted (I := I) p g) s := by
  rw [chartWeighted_eq]
  have hψ : ContinuousOn (chartInvMap (I := I) p) s :=
    (continuousOn_extChartAt_symm p).comp (coordEquiv E).symm.continuous.continuousOn hs
  exact (continuousOn_chartVolumeDensity_chartInvMap p hs).mul (hg.comp hψ (mapsTo_image _ _))

/-- The coefficient field `chartMatrix p` is continuous on any set mapped into the chart target. -/
private theorem continuousOn_chartMatrix (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hKt : MapsTo (coordEquiv E).symm K (extChartAt I p).target) :
    ContinuousOn (chartMatrix (I := I) p) K := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := 1) (by simp)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  refine (continuousOn_chartVolumeDensity_chartInvMap p hKt).smul
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_)
  exact (contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) p i j).continuousOn.comp
    ((continuousOn_extChartAt_symm p).comp (coordEquiv E).symm.continuous.continuousOn hKt)
    (mapsTo_chartInvMap_baseSet p hKt)

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The coefficient field `chartMatrix p` is positive definite at every point of the chart
target. -/
private theorem posDef_chartMatrix (p : M) {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (coordEquiv E).symm y ∈ (extChartAt I p).target) :
    (chartMatrix (I := I) p y).PosDef := by
  have hyb := mapsTo_chartInvMap_baseSet (I := I) p (s := {y}) (by simpa using hy) rfl
  rw [chartMatrix, chartInvGramMatrix_def]
  exact (posDef_chartGramMatrix p hyb).inv.smul (chartVolumeDensity_pos p hyb)

end Coefficients

section SmoothCoefficients

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of the chart volume density in coordinates when the Riemannian metric is smooth. -/
theorem contDiffOn_chartVolumeDensity_chartInvMap (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (coordEquiv E).symm s (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) s := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp
    (contMDiffOn_chartInvMap p hs) (mapsTo_chartInvMap_baseSet p hs)).contDiffOn

/-- Smoothness of the density-weighted coordinate reading `chartWeighted p g` when the Riemannian
metric is smooth and `g` is smooth on `chartInvMap p '' s`. -/
theorem contDiffOn_chartWeighted (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (coordEquiv E).symm s (extChartAt I p).target)
    {g : M → ℝ} (hg : ContMDiffOn I 𝓘(ℝ) ∞ g (chartInvMap (I := I) p '' s)) :
    ContDiffOn ℝ ∞ (chartWeighted (I := I) p g) s := by
  rw [chartWeighted_eq]
  exact (contDiffOn_chartVolumeDensity_chartInvMap p hs).mul
    (hg.comp (contMDiffOn_chartInvMap p hs) (mapsTo_image _ _)).contDiffOn

/-- Smoothness of the coordinate coefficient matrix `chartMatrix p` when the Riemannian metric is
smooth. -/
theorem contDiffOn_chartMatrix (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target)
    (i j : Fin (finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun y ↦ chartMatrix (I := I) p y i j) Ω := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hG : ContDiffOn ℝ ∞
      (fun y ↦ chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y) i j) Ω :=
    ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p i j).comp
      (contMDiffOn_chartInvMap p hΩt) (mapsTo_chartInvMap_baseSet p hΩt)).contDiffOn
  simpa only [chartMatrix, Matrix.smul_apply, smul_eq_mul] using
    (contDiffOn_chartVolumeDensity_chartInvMap p hΩt).mul hG

end SmoothCoefficients

section ChartBridge

variable [CompactSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Identity between `dirichletForm w (ofSmooth Φ)` and the Euclidean `energyFormH1` when `Φ` is a
smooth function supported in `chartNbhd p Ω` that agrees with `φ ∈ 𝓓(Ω, ℝ)` in coordinates. -/
theorem dirichletForm_eq_energyFormH1_of_eq [I.Boundaryless] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target)
    (hcoeff : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
      (volume.restrict (Ω : Set _)))
    (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2)
    (hTg : ∀ u : C^∞⟮I, M; ℝ⟯, W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
      ∇ (fun y ↦ u (chartInvMap (I := I) p y)))
    (φ : 𝓓(Ω, ℝ)) (Φ : C^∞⟮I, M; ℝ⟯)
    (hΦ_ψ : ∀ y ∈ Ω, Φ (chartInvMap (I := I) p y) = φ y)
    (hΦ_U : tsupport (Φ : M → ℝ) ⊆ chartNbhd (I := I) p Ω) (w : SobolevH1 I M) :
    dirichletForm w (ofSmooth Φ) =
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
  have hcont_lhs : Continuous fun w : SobolevH1 I M ↦ dirichletForm w (ofSmooth Φ) :=
    (dirichletForm.flip (ofSmooth Φ)).continuous
  have hcont_rhs : Continuous fun w : SobolevH1 I M ↦
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
    have hL : (fun w : SobolevH1 I M ↦ PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume Ω 2 φ)) =
        (((PDE.energyFormH1L hcoeff).flip (W1p.ofTestFunctionₗ volume Ω 2 φ)).comp T) :=
      funext fun w ↦ (PDE.energyFormH1L_apply hcoeff (T w) _).symm
    rw [hL]
    exact ContinuousLinearMap.continuous _
  refine induction_on w (isClosed_eq hcont_lhs hcont_rhs) fun u ↦ ?_
  rw [dirichletForm_ofSmooth, PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hgrad_supp : ∀ x, x ∉ chartNbhd (I := I) p Ω →
      ⟪mgradient I u x, mgradient I Φ x⟫_ℝ = 0 := fun x hxU ↦ by
    have hxΦ : x ∉ tsupport (Φ : M → ℝ) := fun h ↦ hxU (hΦ_U h)
    have hev : (Φ : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hxΦ
    have hm0 : mgradient I (Φ : M → ℝ) x = 0 := by
      rw [mgradient_eq_zero_iff, hev.mvfderiv_eq, mvfderiv_eq_zero_iff]
      exact mfderiv_const
    rw [hm0, inner_zero_right]
  rw [integral_riemannianVolume_eq_setIntegral_coord p hΩt hgrad_supp]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hTg u,
    gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with y hy hgu hgφ
  have hΦ_ev : (fun z ↦ Φ (chartInvMap (I := I) p z)) =ᶠ[𝓝 y] (φ : _ → ℝ) :=
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hy) fun z hz ↦ hΦ_ψ z hz
  have hgradΦ : ∇ (fun z ↦ Φ (chartInvMap (I := I) p z)) y = ∇ (φ : _ → ℝ) y := by
    rw [gradient, gradient, hΦ_ev.fderiv_eq]
  rw [W1p.gradient_ofTestFunctionₗ, hgφ, hgu, chartWeighted_apply,
    inner_mgradient_eq_matrixBilinearForm p (hΩt hy), hgradΦ]
  simp [chartMatrix, PDE.matrixBilinearForm_apply, smul_eq_mul]

/-- Transplant a Euclidean test function `φ ∈ 𝓓(Ω, ℝ)` along `coordEquiv E ∘ extChartAt I p` to
`Φ ∈ C^∞(M)`, transforming both `dirichletForm` and `L²(M)` pairings into coordinates. -/
private theorem exists_contMDiff_of_testFunction [I.Boundaryless] [T2Space M] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target)
    (hcoeff : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
      (volume.restrict (Ω : Set _)))
    (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2)
    (hTg : ∀ u : C^∞⟮I, M; ℝ⟯, W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
      ∇ (fun y ↦ u (chartInvMap (I := I) p y)))
    (φ : 𝓓(Ω, ℝ)) :
    ∃ Φ : C^∞⟮I, M; ℝ⟯,
      (∀ w : SobolevH1 I M, dirichletForm w (ofSmooth Φ) =
        PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume Ω 2 φ)) ∧
      ∀ f : M → ℝ, ∫ x, f x * Φ x ∂riemannianVolume I M =
        ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * φ y := by
  have hφΩ : tsupport (φ : _ → ℝ) ⊆ (Ω : Set _) := φ.tsupport_subset
  obtain ⟨Φ₀, hΦ₀, -, hΦ₀supp, hΦ₀eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_comp_symm_eq (I := I) (n := ∞) (c := p) (coordEquiv E)
      φ.contDiff φ.hasCompactSupport fun y hy ↦ hΩt (hφΩ hy)
  let Φ : C^∞⟮I, M; ℝ⟯ := ⟨Φ₀, hΦ₀⟩
  have hΦ_coe (x : M) : Φ x = Φ₀ x := congrFun (ContMDiffMap.coeFn_mk Φ₀ hΦ₀) x
  have hΦ_ψ (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) (hy : y ∈ Ω) :
      Φ (chartInvMap (I := I) p y) = φ y := by
    rw [hΦ_coe, chartInvMap, hΦ₀eq _ (hΩt hy)]
  have hΦ_U : tsupport (Φ : M → ℝ) ⊆ chartNbhd (I := I) p Ω := by
    refine hΦ₀supp.trans ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyt : (coordEquiv E).symm y ∈ (extChartAt I p).target := hΩt (hφΩ hy)
    refine mem_chartNbhd_iff.2 ⟨(extChartAt I p).map_target hyt, ?_⟩
    rw [(extChartAt I p).right_inv hyt, (coordEquiv E).apply_symm_apply]
    exact hφΩ hy
  refine ⟨Φ, dirichletForm_eq_energyFormH1_of_eq p hΩt hcoeff T hTg φ Φ hΦ_ψ hΦ_U, fun f ↦ ?_⟩
  have hf_supp : ∀ x, x ∉ chartNbhd (I := I) p Ω → f x * Φ x = 0 := fun x hxU ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hΦ_U h), mul_zero]
  rw [integral_riemannianVolume_eq_setIntegral_coord p hΩt hf_supp]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
  rw [chartWeighted_apply, chartWeighted_apply, hΦ_ψ y hy, mul_assoc]

/-- Predicate asserting that `(Ω, T)` is a local divergence-form PDE chart at `p ∈ M` identifying
`dirichletForm` on `H¹(M)` with the Euclidean divergence-form energy form
`energyFormH1 (chartMatrix p) 0 0` on the open coordinate domain `Ω`. -/
structure IsChartPDEData (p : M) (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2) : Prop where
  /-- The coordinate image of `p` lies in `Ω`. -/
  mem_domain : coordEquiv E (extChartAt I p p) ∈ Ω
  /-- `(coordEquiv E).symm` maps `Ω` into the chart target at `p`. -/
  mapsTo_target : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target
  /-- The chart volume density read in coordinates is continuous on `Ω`. -/
  continuousOn_density : ContinuousOn
    (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) Ω
  /-- The chart volume density is bounded below by a positive constant on `Ω`. -/
  exists_pos_le_density : ∃ m > 0,
    ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)
  /-- The chart volume density is bounded above in norm on `Ω`. -/
  exists_norm_density_le : ∃ M,
    ∀ y ∈ Ω, ‖chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)‖ ≤ M
  /-- `chartMatrix p` is uniformly elliptic on `Ω`. -/
  exists_uniformlyEllipticOn : ∃ lam Lam,
    PDE.UniformlyEllipticOn (Ω : Set _) (chartMatrix (I := I) p) lam Lam
  /-- Strong measurability of `chartMatrix p` on `Ω`. -/
  aestronglyMeasurable_chartMatrix :
    AEStronglyMeasurable (chartMatrix (I := I) p) (volume.restrict (Ω : Set _))
  /-- Essential boundedness of the principal energy integrand on `Ω`. -/
  memLp_energyIntegrand : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
    (volume.restrict (Ω : Set _))
  /-- The value of `T w` agrees almost everywhere with `toLp w ∘ chartInvMap p`. -/
  value_ae_eq : ∀ w : SobolevH1 I M,
    W1p.value (T w) =ᵐ[volume.restrict (Ω : Set _)]
      fun y ↦ toLp w (chartInvMap (I := I) p y)
  /-- On smooth functions, the weak gradient of `T (ofSmooth u)` is the classical gradient. -/
  gradient_ofSmooth_ae_eq : ∀ u : C^∞⟮I, M; ℝ⟯,
    W1p.gradient (T (ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
      ∇ (fun y ↦ u (chartInvMap (I := I) p y))
  /-- Test function transplantation from `𝓓(Ω, ℝ)` to `C^∞(M)`. -/
  exists_contMDiff_testFunction : ∀ φ : 𝓓(Ω, ℝ), ∃ Φ : C^∞⟮I, M; ℝ⟯,
    (∀ w : SobolevH1 I M, dirichletForm w (ofSmooth Φ) =
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ)) ∧
    ∀ f : M → ℝ, ∫ x, f x * Φ x ∂riemannianVolume I M =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * φ y

/-- Existence of a local divergence-form PDE chart `(Ω, T)` around any point `p ∈ M`. -/
theorem exists_isChartPDEData [I.Boundaryless] [T2Space M] (p : M) :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (T : SobolevH1 I M →L[ℝ] W1p volume Ω 2),
      IsChartPDEData (I := I) p Ω T := by
  obtain ⟨Ω₀, hpΩ₀, hΩ₀t, T₀, hT₀s, hT₀v⟩ :=
    exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p (coordEquiv E)
  let z₀ := coordEquiv E (extChartAt I p p)
  obtain ⟨δ, hδ, hKΩ₀⟩ := nhds_basis_closedBall.mem_iff.1 (Ω₀.isOpen.mem_nhds hpΩ₀)
  let K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) := closedBall z₀ δ
  let Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨ball z₀ δ, isOpen_ball⟩
  have hKcomp : IsCompact K := isCompact_closedBall z₀ δ
  have hKne : K.Nonempty := ⟨z₀, mem_closedBall_self hδ.le⟩
  have hΩK : (Ω : Set _) ⊆ K := ball_subset_closedBall
  have hΩΩ₀ : Ω ≤ Ω₀ := hΩK.trans hKΩ₀
  have hKt : MapsTo (coordEquiv E).symm K (extChartAt I p).target := hΩ₀t.mono_left hKΩ₀
  have hΩt : MapsTo (coordEquiv E).symm Ω (extChartAt I p).target := hKt.mono_left hΩK
  -- On the compact ball `K` the density is bounded above and below, and `a = chartMatrix p` is
  -- continuous and positive definite, hence uniformly elliptic.
  have hρ_contK := continuousOn_chartVolumeDensity_chartInvMap p hKt
  obtain ⟨y_min, hy_min, hρ_min⟩ := hKcomp.exists_isMinOn hKne hρ_contK
  have hm_pos : 0 < chartVolumeDensity (I := I) p (chartInvMap (I := I) p y_min) :=
    chartVolumeDensity_pos p (mapsTo_chartInvMap_baseSet p hKt hy_min)
  obtain ⟨y_max, -, hρ_max⟩ := hKcomp.exists_isMaxOn hKne hρ_contK.norm
  have ha_cont := continuousOn_chartMatrix p hKt
  have ha_pos : ∀ y ∈ K, (chartMatrix (I := I) p y).PosDef := fun y hy ↦
    posDef_chartMatrix p (hKt hy)
  obtain ⟨lam, Lam, hell⟩ :=
    PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef hKcomp ha_cont ha_pos
  replace hell := hell.mono_set hΩK
  let : PseudoMetrizableSpace (Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))
  have ha_meas : AEStronglyMeasurable (chartMatrix (I := I) p) (volume.restrict (Ω : Set _)) :=
    (ha_cont.mono hΩK).aestronglyMeasurable Ω.isOpen.measurableSet
  have hTg : ∀ u : C^∞⟮I, M; ℝ⟯, W1p.gradient ((W1p.restrictL hΩΩ₀).comp T₀ (ofSmooth u))
      =ᵐ[volume.restrict (Ω : Set _)] ∇ (fun y ↦ u (chartInvMap (I := I) p y)) := fun u ↦
    (W1p.gradient_restrictL_ae hΩΩ₀ (T₀ (ofSmooth u))).trans
      (ae_restrict_of_ae_restrict_of_subset hΩΩ₀ (hT₀s u).2)
  -- The coefficients of the energy form are bounded.
  have hcoeff : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0 0) ⊤
      (volume.restrict (Ω : Set _)) :=
    PDE.memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      hell.upper_nonneg ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hy η ξ ↦ hell.upper_bound hy η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  exact ⟨Ω, (W1p.restrictL hΩΩ₀).comp T₀,
    ⟨mem_ball_self hδ, hΩt, hρ_contK.mono hΩK, ⟨_, hm_pos, fun y hy ↦ hρ_min (hΩK hy)⟩,
      ⟨_, fun y hy ↦ hρ_max (hΩK hy)⟩, ⟨lam, Lam, hell⟩, ha_meas, hcoeff,
      fun w ↦ (W1p.value_restrictL_ae hΩΩ₀ (T₀ w)).trans
        (ae_restrict_of_ae_restrict_of_subset hΩΩ₀ (hT₀v w)), hTg,
      exists_contMDiff_of_testFunction p hΩt hcoeff ((W1p.restrictL hΩΩ₀).comp T₀) hTg⟩⟩

/-- The coordinate reading `ρ (f ∘ ψ)` of a function `f ∈ Lʳ(M)` lies in `Lʳ` of the coordinate
domain of the chart data `d`, since the chart density is bounded above and below there. -/
theorem IsChartPDEData.memLp_chartWeighted {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {r : ℝ≥0∞} {f : M → ℝ} (hf : MemLp f r (riemannianVolume I M)) :
    MemLp (chartWeighted (I := I) p f) r (volume.restrict (Ω : Set _)) := by
  obtain ⟨m, hm, hρ_min⟩ := d.exists_pos_le_density
  obtain ⟨Mρ, hρ_max⟩ := d.exists_norm_density_le
  have hf_coord := memLp_comp_coordEquiv_of_memLp p d.mapsTo_target hm hρ_min hf
  exact hf_coord.of_le_mul
    ((d.continuousOn_density.aestronglyMeasurable Ω.isOpen.measurableSet).mul
      hf_coord.aestronglyMeasurable)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ by
      rw [chartWeighted, norm_mul]
      exact mul_le_mul_of_nonneg_right (hρ_max y hy) (norm_nonneg _))

/-- On an open set `U` inside the coordinate domain of the chart data `d`, the value of the
restricted chart reading `T w` is the reading `w ∘ ψ` of `w` in coordinates. -/
theorem IsChartPDEData.value_restrictL_ae {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hUΩ : U ≤ Ω) (w : SobolevH1 I M) :
    W1p.value (W1p.restrictL hUΩ (T w)) =ᵐ[volume.restrict (U : Set _)]
      fun y ↦ toLp w (chartInvMap (I := I) p y) :=
  (W1p.value_restrictL_ae hUΩ (T w)).trans
    (ae_restrict_of_ae_restrict_of_subset hUΩ (d.value_ae_eq w))

/-- An open set `U` containing the chart point whose closure is compact and contained in the
coordinate domain `Ω` of the chart data `d`; in particular `U ≤ Ω` and `(coordEquiv E).symm` maps
`U` into the chart target. -/
theorem IsChartPDEData.exists_isCompact_closure_subset {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T) :
    ∃ U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))), coordEquiv E (extChartAt I p p) ∈ U ∧
      IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))) ∧
      closure (U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ⊆ Ω ∧ U ≤ Ω ∧
      MapsTo (coordEquiv E).symm U (extChartAt I p).target := by
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds d.mem_domain)
  have hUK : closure (ball (coordEquiv E (extChartAt I p p)) r) ⊆
      closedBall (coordEquiv E (extChartAt I p p)) r :=
    closure_ball_subset_closedBall
  have hUΩ : closure (ball (coordEquiv E (extChartAt I p p)) r) ⊆ Ω := hUK.trans hrΩ
  exact ⟨⟨ball _ r, isOpen_ball⟩, mem_ball_self hr,
    (isCompact_closedBall _ r).of_isClosed_subset isClosed_closure hUK, hUΩ,
    SetLike.coe_subset_coe.mp (subset_closure.trans hUΩ),
    d.mapsTo_target.mono_left (subset_closure.trans hUΩ)⟩

/-- The coordinate reading `ρ (V ∘ ψ)` of a continuous function `V` is bounded on the coordinate
domain of the chart data `d`, since the chart density is bounded there and `V` is bounded on the
compact manifold. -/
private theorem IsChartPDEData.exists_norm_chartWeighted_le {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V : M → ℝ} (hV : Continuous V) :
    ∃ C, ∀ y ∈ (Ω : Set _), ‖chartWeighted (I := I) p V y‖ ≤ C := by
  obtain ⟨Mρ, hρ_max⟩ := d.exists_norm_density_le
  obtain ⟨CV, hCV⟩ := (isCompact_range hV).isBounded.exists_norm_le
  refine ⟨Mρ * CV, fun y hy ↦ ?_⟩
  rw [chartWeighted, norm_mul]
  exact mul_le_mul (hρ_max y hy) (hCV _ (mem_range_self _)) (norm_nonneg _)
    ((norm_nonneg _).trans (hρ_max y hy))

/-- The coordinate reading `ρ (V ∘ ψ)` of a continuous function `V` is essentially bounded on the
coordinate domain of the chart data `d`. -/
private theorem IsChartPDEData.memLp_top_chartWeighted {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V : M → ℝ} (hV : Continuous V) :
    MemLp (chartWeighted (I := I) p V) ⊤ (volume.restrict (Ω : Set _)) := by
  obtain ⟨C, hC⟩ := d.exists_norm_chartWeighted_le hV
  have hc_cont := continuousOn_chartWeighted p d.mapsTo_target hV.continuousOn
  exact memLp_top_of_bound (hc_cont.aestronglyMeasurable Ω.isOpen.measurableSet) C
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono hC)

/-- **The weak equation `Δ⁺w + V w = f` in a chart, against test functions.** Read in the
coordinates of the chart data `d`, a weak solution `w ∈ H¹(M)` of `Δ⁺w + V w = f` with
continuous `V` weakly solves `-div(a ∇(w ∘ ψ)) + ρ (V ∘ ψ) (w ∘ ψ) = ρ (f ∘ ψ)` against test
functions. -/
private theorem IsChartPDEData.energyFormH1_ofTestFunctionₗ_eq_of_dirichletForm_add_eq {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V f : M → ℝ} (hV : Continuous V) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) (φ : 𝓓(Ω, ℝ)) :
    PDE.energyFormH1 (chartMatrix (I := I) p) 0 (chartWeighted (I := I) p V) (T w)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * φ y := by
  obtain ⟨Φ, hD, hI⟩ := d.exists_contMDiff_testFunction φ
  have hmass := PDE.energyFormH1_mass_add (b := 0) (c := 0) d.memLp_energyIntegrand
    (d.memLp_top_chartWeighted hV) (T w) (W1p.ofTestFunctionₗ volume Ω 2 φ)
  simp only [Pi.zero_apply, zero_add] at hmass
  -- In coordinates the potential term `∫ V w Φ dV` is the mass term `∫ ρ (V ∘ ψ) (w ∘ ψ) φ`.
  have hVw := hI fun x ↦ V x * toLp w x
  refine Eq.trans ?_ ((hw Φ).trans (hI f))
  rw [hmass, ← hD w, hVw]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [d.value_ae_eq w, W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with y hy hφ
  rw [hy, hφ, chartWeighted_apply, chartWeighted_apply]
  ring

/-- **The weak equation `Δ⁺w + V w = f` in a chart.** Read in the coordinates of the chart data
`d`, a weak solution `w ∈ H¹(M)` of `Δ⁺w + V w = f` with continuous `V` and `f ∈ L²(M)` weakly
solves `-div(a ∇(w ∘ ψ)) + ρ (V ∘ ψ) (w ∘ ψ) = ρ (f ∘ ψ)` against all of `H¹₀`. -/
theorem IsChartPDEData.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V f : M → ℝ} (hV : Continuous V)
    (hf : MemLp f 2 (riemannianVolume I M)) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) (v : W1p0 volume Ω 2) :
    PDE.energyFormH1 (chartMatrix (I := I) p) 0 (chartWeighted (I := I) p V) (T w)
        (v : W1p volume Ω 2) =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * W1p.value (v : W1p volume Ω 2) y := by
  -- With the mass `ρ (V ∘ ψ)` added, the coefficients of the energy form are still bounded.
  obtain ⟨lam, Lam, hell⟩ := d.exists_uniformlyEllipticOn
  obtain ⟨C, hC⟩ := d.exists_norm_chartWeighted_le hV
  have hcoeff : MemLp (fun y ↦ PDE.energyIntegrand (chartMatrix (I := I) p y) 0
      (chartWeighted (I := I) p V y)) ⊤ (volume.restrict (Ω : Set _)) :=
    PDE.memLp_energyIntegrand_of_bounds (b := 0) (beta := 0) hell.upper_nonneg
      d.aestronglyMeasurable_chartMatrix aestronglyMeasurable_const
      (d.memLp_top_chartWeighted hV).aestronglyMeasurable
      (fun _ hy η ξ ↦ hell.upper_bound hy η ξ) (fun _ _ ↦ by simp) hC
  have hF : MemLp (chartWeighted (I := I) p f) 2 (volume.restrict (Ω : Set _)) :=
    d.memLp_chartWeighted hf
  have hcongr (g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) :
      ∫ y in (Ω : Set _), hF.toLp _ y * g y =
        ∫ y in (Ω : Set _), chartWeighted (I := I) p f y * g y :=
    integral_congr_ae (hF.coeFn_toLp.mono fun y hy ↦ congrArg (· * g y) hy)
  rw [← hcongr]
  exact (PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff _ (T w)).2
    (fun φ ↦ (d.energyFormH1_ofTestFunctionₗ_eq_of_dirichletForm_add_eq hV hw φ).trans
      (hcongr φ).symm) v

end ChartBridge

end CoordinatePDE

end SobolevH1

end TauCeti.Manifold
