/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Analysis.PDE.EnergyForm.WeakDivergence
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Linear
import TauCeti.Analysis.Sobolev.Wkp.ClosedGraph
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart

/-!
# Interior `H²` elliptic regularity on the Sobolev space `H¹(M)`

Let `M` be a closed manifold equipped with a smooth Riemannian metric, its Riemannian volume `dV`,
and the Sobolev space `H¹(M)` (`TauCeti.Manifold.SobolevH1`). Using the local coordinate
divergence-form representation of `TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart`,
this file proves interior `H²` (`W^{2,2}`) regularity, the corresponding a priori `H²` estimate,
and the converse `L²`-boundedness of the Dirichlet form for functions which are locally `W^{2,2}`
in charts:

* **Interior `H²` regularity**
  (`TauCeti.Manifold.SobolevH1.exists_wkp_ae_eq_of_dirichletForm_add_eq`): for a smooth metric, a
  continuous potential `V` and a forcing `f ∈ L²(M)`, every weak solution `w ∈ H¹(M)` of
  `Δ⁺w + V w = f` has square-integrable second weak derivatives near every point: near each chart
  point its reading in coordinates lies in `W^{2,2}`. In coordinates the coefficient `a` is smooth,
  so Euclidean interior `H²` regularity
  (`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`) applies to the
  forcing `√(det g) (f ∘ ψ)`, which is square integrable because the density is bounded above and
  below on a coordinate ball.
* **Interior `H²` a priori estimate**
  (`TauCeti.Manifold.SobolevH1.exists_norm_wkp_le_of_dirichletForm_add_eq`): the corresponding
  estimate `‖w‖_{W^{2,2}} ≤ C (‖f‖_{L²(M)} + ‖w‖_{H¹(M)})` near each point, with `C` independent of
  `w` and `f`, follows by the closed graph theorem: the solution-forcing pairs form a closed
  subspace of `H¹(M) × L²(M)`, and regularity factors the chart reading through `W^{2,2}`.
* **`H²` implies an `L²`-bounded Dirichlet form**
  (`TauCeti.Manifold.SobolevH1.exists_mem_nhds_abs_dirichletForm_le_of_wkp_ae_eq`): near a point
  where `w ∈ H¹(M)` is `W^{2,2}` in a chart, integration by parts in coordinates gives
  `|D(w, Φ)| ≤ C ‖Φ‖_{L²(M)}` for every smooth `Φ` supported nearby.

## Main results

* `TauCeti.Manifold.SobolevH1.exists_wkp_ae_eq_of_dirichletForm_add_eq`: a weak solution of
  `Δ⁺w + V w = f` with continuous `V` and `f ∈ L²(M)` lies in `W^{2,2}` in charts near every point.
* `TauCeti.Manifold.SobolevH1.exists_norm_wkp_le_of_dirichletForm_add_eq`: the interior `H²`
  estimate `‖w‖_{W^{2,2}} ≤ C (‖f‖_{L²(M)} + ‖w‖_{H¹(M)})` in charts near every point.
* `TauCeti.Manifold.SobolevH1.exists_mem_nhds_abs_dirichletForm_le_of_wkp_ae_eq`: near a point
  where `w ∈ H¹(M)` is `W^{2,2}` in a chart, `|D(w, Φ)| ≤ C ‖Φ‖_{L²(M)}` for `Φ` supported nearby.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §3.7.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society (2010),
  §6.3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Chapter 8.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

section InteriorH2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [I.Boundaryless] [T2Space M] in
/-- **`H²` in a chart for `Δ⁺ + V`.** If `w ∈ H¹(M)` weakly solves `Δ⁺w + V w = f` with continuous
`V` and `f ∈ L²(M)`, then on every open set `U` whose closure is compact and contained in the
coordinate domain of the chart data `d`, the reading of `w` in coordinates is the value of an
element of `W^{2,2}(U)`. -/
private theorem IsChartPDEData.exists_wkp_ae_eq_of_dirichletForm_add_eq {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {V f : M → ℝ} (hV : Continuous V)
    (hf : MemLp f 2 (riemannianVolume I M)) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M)
    {U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hU : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ⊆ Ω) :
    ∃ u : Wkp volume U 2 2, (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (U : Set _)]
      fun y ↦ toLp w (chartInvMap (I := I) p y) := by
  obtain ⟨_, _, hell⟩ := d.exists_uniformlyEllipticOn
  have hF := d.memLp_chartWeighted hf
  -- The mass `ρ (V ∘ ψ)` is continuous and the coefficient matrix smooth on the coordinate
  -- domain, so interior `H²` regularity applies with the forcing `ρ (f ∘ ψ) ∈ L²`.
  have hc : ContDiffOn ℝ 0 (chartWeighted (I := I) p V) Ω :=
    contDiffOn_zero.2 (continuousOn_chartWeighted p d.mapsTo_target hV.continuousOn)
  obtain ⟨u, hu⟩ := hell.exists_value_eq_value_restrictL_of_contDiffOn 0
    (fun i j ↦ (contDiffOn_chartMatrix p d.mapsTo_target i j).of_le (by exact_mod_cast le_top))
    (b := 0) contDiffOn_const hc (F := hF.toLp _) (u := T w) (fun v ↦ by
      rw [d.energyFormH1_eq_setIntegral_of_dirichletForm_add_eq hV hf hw v, Wkp.value_zero]
      exact integral_congr_ae (hF.coeFn_toLp.mono fun y hy ↦ by simp only [hy]))
    hU hUΩ
  have hUΩ' : U ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hUΩ)
  -- With `k = 0`, `u` lies in `Wkp volume U 2 (0 + 2)`, which is `Wkp volume U 2 2` because the
  -- literal `0 + 2` reduces to `2` definitionally.
  have hu' : Wkp.value 2 u = W1p.value (W1p.restrictL hUΩ' (T w)) := hu
  exact ⟨u, hu' ▸ d.value_restrictL_ae hUΩ' w⟩

omit [T2Space M] in
/-- **The Dirichlet form of a function which is `H²` in a chart.** If the reading of `w ∈ H¹(M)` in
the coordinates of the chart data `d` is the value of an element of `W^{2,2}(U)`, for an open `U`
whose closure is compact and contained in the coordinate domain, then `|D(w, Φ)| ≤ C ‖Φ‖_{L²(M)}`
for every smooth `Φ` supported in the open chart set `chartSet p U`: in coordinates `D(w, Φ)` is
the pairing of the reading of `Φ` with `-div(a ∇(w ∘ ψ)) ∈ L²(U)`. -/
private theorem IsChartPDEData.exists_abs_dirichletForm_le_of_wkp {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    {U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hU : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ⊆ Ω) {w : SobolevH1 I M}
    {u : Wkp volume U 2 2} (hu : (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (U : Set _)]
      fun y ↦ toLp w (chartInvMap (I := I) p y)) :
    ∃ C, 0 ≤ C ∧ ∀ Φ : C^∞⟮I, M; ℝ⟯, tsupport (Φ : M → ℝ) ⊆ chartSet (I := I) p U →
      |dirichletForm w (ofSmooth Φ)| ≤ C * ‖toLp (ofSmooth Φ)‖ := by
  obtain ⟨m, hm, hρ_min⟩ := d.exists_pos_le_density
  have hUΩ' : U ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hUΩ)
  have hUt : MapsTo (finBasis ℝ E).euclideanEquivL.symm U (extChartAt I p).target :=
    d.mapsTo_target.mono_left hUΩ'
  -- The entries of `a = chartMatrix p` and their derivatives are bounded on compact `closure U`.
  have hcd := contDiffOn_chartMatrix p d.mapsTo_target
  choose K hK using fun i j ↦ hU.exists_bound_of_continuousOn (((hcd i j).continuousOn.prodMk
    ((hcd i j).continuousOn_fderiv_of_isOpen Ω.isOpen (by simp))).mono hUΩ)
  have hKle (i j) : K i j ≤ ∑ i, ∑ j, |K i j| := (le_abs_self _).trans <| (Finset.single_le_sum
    (fun j _ ↦ abs_nonneg (K i j)) (Finset.mem_univ j)).trans <| Finset.single_le_sum
      (f := fun i ↦ ∑ j, |K i j|) (fun _ _ ↦ by positivity) (Finset.mem_univ _)
  -- So the energy pairing with `w ∘ ψ ∈ H²(U)` is an `L²` pairing.
  obtain ⟨g, hg⟩ := PDE.exists_energyFormH1_eq_setIntegral_of_wkp_two
    (fun i j ↦ ((hcd i j).mono hUΩ').of_le (by exact_mod_cast le_top)) (fun i j y hy ↦
      have h := (hK i j y (subset_closure hy)).trans (hKle i j)
      ⟨(Real.norm_eq_abs _).symm.trans_le (h.trans' (norm_fst_le (_, _))),
        (norm_gradient_eq_norm_fderiv _ _).trans_le
        (h.trans' (norm_snd_le (chartMatrix (I := I) p y i j, _)))⟩)
    u
  rw [Wkp.value_succ, Wkp.value_one] at hu
  have hTu : W1p.restrictL hUΩ' (T w) = Wkp.lowerOrder 1 u :=
    W1p.ext_value (Lp.ext ((d.value_restrictL_ae hUΩ' w).trans hu.symm))
  refine ⟨‖g‖ * √m⁻¹, by positivity, fun Φ hΦ ↦ ?_⟩
  obtain ⟨φ, hφ⟩ :=
    exists_testFunction_eq_chartInvMap p hUt (HasCompactSupport.of_compactSpace _) hΦ
  have hD := dirichletForm_eq_energyFormH1_of_eq p hUt
    (d.memLp_energyIntegrand.mono_measure (Measure.restrict_mono hUΩ' le_rfl))
    ((W1p.restrictL hUΩ').comp T) (d.gradient_ofSmooth_restrictL_ae hUΩ') φ Φ
    (fun y hy ↦ (hφ y hy).symm) hΦ w
  rw [ContinuousLinearMap.comp_apply, hTu,
    hg ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩] at hD
  let v := W1p.value (W1p.ofTestFunctionₗ volume U 2 φ)
  have hinner : ∫ y in (U : Set _), g y * v y = ⟪g, v⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hD, hinner, mul_assoc]
  refine (abs_real_inner_le_norm g v).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
  -- `‖φ‖_{L²(U)} ≤ m^(-1/2) ‖Φ‖_{L²(M)}`, as the chart density is at least `m`.
  refine norm_le_sqrt_inv_mul_of_ae_eq_comp_chartInvMap p hUt hm
    (fun y hy ↦ hρ_min y (hUΩ' hy)) ?_ (toLp_ofSmooth_ae_eq Φ)
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ,
    ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
  rw [hy, hφ y hyU]

/-- Shrink an open coordinate domain around a point to one with compact closure inside it. -/
private theorem exists_opens_isCompact_closure_subset {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [R1Space X] {Ω : Opens X} {z : X} (hz : z ∈ Ω) :
    ∃ U : Opens X, z ∈ U ∧ IsCompact (closure (U : Set X)) ∧ closure (U : Set X) ⊆ Ω := by
  obtain ⟨K, hK, hzK, hKΩ⟩ := exists_compact_subset Ω.isOpen hz
  exact ⟨⟨interior K, isOpen_interior⟩, hzK, hK.closure_of_subset interior_subset,
    (closure_mono interior_subset).trans (hK.closure_subset_of_isOpen Ω.isOpen hKΩ)⟩

/-- **Interior `H²` regularity on a closed manifold.** Let `M` be a closed smooth Riemannian
manifold, `V` a continuous potential and `f ∈ L²(M)`. If `w ∈ H¹(M)` solves
`D(w, φ) + ∫ V w φ dV = ∫ f φ dV` against every smooth function `φ`, that is `Δ⁺w + V w = f`
weakly, then `w` has square-integrable second weak derivatives near every point of `M`: for every
`p ∈ M` there are a linear identification `L` of the model space with `ℝⁿ`, an open neighbourhood
`Ω` of `L (φ p)` in `ℝⁿ`, where `φ = extChartAt I p`, on which `φ⁻¹ ∘ L⁻¹` is defined, and an
element of `W^{2,2}(Ω)` whose value is `w ∘ φ⁻¹ ∘ L⁻¹` almost everywhere on `Ω`. -/
theorem exists_wkp_ae_eq_of_dirichletForm_add_eq {V f : M → ℝ} (hV : Continuous V)
    (hf : MemLp f 2 (riemannianVolume I M)) {w : SobolevH1 I M}
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
      ∫ x, f x * φ x ∂riemannianVolume I M) (p : M) :
    ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
      (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))),
      L (extChartAt I p p) ∈ Ω ∧ MapsTo L.symm Ω (extChartAt I p).target ∧
      ∃ u : Wkp volume Ω 2 2, (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun y ↦ toLp w ((extChartAt I p).symm (L.symm y)) := by
  obtain ⟨Ω, T, d⟩ := exists_isChartPDEData (I := I) p
  obtain ⟨U, hpU, hUc, hUΩ⟩ := exists_opens_isCompact_closure_subset d.mem_domain
  have hUΩ' : U ≤ Ω := subset_closure.trans hUΩ
  obtain ⟨u, hu⟩ := d.exists_wkp_ae_eq_of_dirichletForm_add_eq (U := U) hV hf hw
    hUc hUΩ
  refine ⟨(finBasis ℝ E).euclideanEquivL, U, hpU, d.mapsTo_target.mono_left hUΩ', u, ?_⟩
  exact hu.mono fun y hy ↦ by simpa only [chartInvMap_apply] using hy

omit [I.Boundaryless] [T2Space M] in
/-- The pairs `(w, f) ∈ H¹(M) × L²(M)` such that `w` weakly solves `Δ⁺w + V w = f` form a closed
subspace: testing the equation against a smooth `φ` is the vanishing of a continuous linear
functional of `(w, f)`. -/
private theorem exists_isClosed_and_mem_iff_dirichletForm_add_eq {V : M → ℝ}
    (hV : Continuous V) :
    ∃ S : Submodule ℝ (SobolevH1 I M × Lp ℝ 2 (riemannianVolume I M)),
      IsClosed (S : Set (SobolevH1 I M × Lp ℝ 2 (riemannianVolume I M))) ∧
      ∀ q : SobolevH1 I M × Lp ℝ 2 (riemannianVolume I M), q ∈ S ↔
        ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm q.1 (ofSmooth φ) +
            ∫ x, V x * toLp q.1 x * φ x ∂riemannianVolume I M =
          ∫ x, q.2 x * φ x ∂riemannianVolume I M := by
  have hVφ (φ : C^∞⟮I, M; ℝ⟯) : MemLp (fun x ↦ V x * φ x) 2 (riemannianVolume I M) :=
    (hV.mul (map_continuous φ)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ℓ (φ : C^∞⟮I, M; ℝ⟯) : (SobolevH1 I M × Lp ℝ 2 (riemannianVolume I M)) →L[ℝ] ℝ :=
    (dirichletForm.flip (ofSmooth φ)).comp (ContinuousLinearMap.fst ℝ _ _) +
      ((innerSL ℝ ((hVφ φ).toLp _)).comp toLp).comp (ContinuousLinearMap.fst ℝ _ _) -
      (innerSL ℝ (toLp (ofSmooth φ))).comp (ContinuousLinearMap.snd ℝ _ _)
  have hℓ (φ : C^∞⟮I, M; ℝ⟯) (q : SobolevH1 I M × Lp ℝ 2 (riemannianVolume I M)) :
      ℓ φ q = dirichletForm q.1 (ofSmooth φ) +
        ∫ x, V x * toLp q.1 x * φ x ∂riemannianVolume I M -
          ∫ x, q.2 x * φ x ∂riemannianVolume I M := by
    simp only [ℓ, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      L2.inner_def]
    congr 1
    · congr 1
      refine integral_congr_ae ((hVφ φ).coeFn_toLp.mono fun x hx ↦ ?_)
      simp only [hx, RCLike.inner_apply, conj_trivial]
      ring
    · refine integral_congr_ae ((toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ ?_)
      simp only [hx, RCLike.inner_apply, conj_trivial]
  refine ⟨(ContinuousLinearMap.pi ℓ).ker, ContinuousLinearMap.isClosed_ker _, fun q ↦ ?_⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff,
    ContinuousLinearMap.pi_apply, Pi.zero_apply, hℓ, sub_eq_zero]

/-- **The interior `H²` estimate on a closed manifold.** Let `M` be a closed smooth Riemannian
manifold and `V` a continuous potential. Near every point `p ∈ M` the `W^{2,2}` norm of the chart
reading of a weak solution `w ∈ H¹(M)` of `Δ⁺w + V w = f`, `f ∈ L²(M)`, is controlled by the data:
there are a linear identification `L` of the model space with `ℝⁿ`, an open neighbourhood `Ω` of
`L (φ p)` in `ℝⁿ`, where `φ = extChartAt I p`, on which `φ⁻¹ ∘ L⁻¹` is defined, and a constant `C`
such that for every such `w` and `f` the element of `W^{2,2}(Ω)` with value `w ∘ φ⁻¹ ∘ L⁻¹` has
norm at most `C (‖f‖_{L²(M)} + ‖w‖_{H¹(M)})`. -/
theorem exists_norm_wkp_le_of_dirichletForm_add_eq {V : M → ℝ} (hV : Continuous V) (p : M) :
    ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
      (Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))),
      L (extChartAt I p p) ∈ Ω ∧ MapsTo L.symm Ω (extChartAt I p).target ∧
      ∃ C, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 (riemannianVolume I M)) (w : SobolevH1 I M),
        (∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) +
            ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
          ∫ x, f x * φ x ∂riemannianVolume I M) →
        ∃ u : Wkp volume Ω 2 2, (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          (fun y ↦ toLp w ((extChartAt I p).symm (L.symm y))) ∧ ‖u‖ ≤ C * (‖f‖ + ‖w‖) := by
  obtain ⟨Ω, T, d⟩ := exists_isChartPDEData (I := I) p
  obtain ⟨U, hpU, hUc, hUΩ⟩ := exists_opens_isCompact_closure_subset d.mem_domain
  have hUΩ' : U ≤ Ω := subset_closure.trans hUΩ
  obtain ⟨S, hS, hmem⟩ := exists_isClosed_and_mem_iff_dirichletForm_add_eq (I := I) hV
  have : CompleteSpace S := hS.completeSpace_coe
  -- The chart reading on `U` factors through `W^{2,2}(U)` by interior regularity, so by the closed
  -- graph theorem the factorization is bounded.
  let F : S →L[ℝ] Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))) :=
    W1p.value.comp ((W1p.restrictL hUΩ').comp
      (T.comp ((ContinuousLinearMap.fst ℝ _ _).comp S.subtypeL)))
  have hF (q : S) : (F q : _ → ℝ) =ᵐ[volume.restrict (U : Set _)]
      fun y ↦ toLp q.val.1 (chartInvMap (I := I) p y) := by
    simpa [F] using d.value_restrictL_ae hUΩ' q.val.1
  obtain ⟨C, hC⟩ := Wkp.exists_norm_le_of_forall_exists_value_ae_eq (k := 2) F fun q ↦
    (d.exists_wkp_ae_eq_of_dirichletForm_add_eq (U := U) hV (Lp.memLp q.val.2)
      ((hmem _).1 q.property) hUc hUΩ).elim fun u hu ↦
        ⟨u, hu.trans (hF q).symm⟩
  refine ⟨(finBasis ℝ E).euclideanEquivL, U, hpU, d.mapsTo_target.mono_left hUΩ', max C 0,
    le_max_right _ _, fun f w hw ↦ ?_⟩
  obtain ⟨u, hu, hCu⟩ := hC ⟨(w, f), (hmem _).2 hw⟩
  refine ⟨u, (hu.trans (hF _)).mono fun y hy ↦ by
      dsimp only at hy ⊢
      rwa [chartInvMap_apply] at hy,
    hCu.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)))⟩
  rw [← Submodule.norm_coe, Prod.norm_def]
  exact max_le (le_add_of_nonneg_left (norm_nonneg f)) (le_add_of_nonneg_right (norm_nonneg w))

/-- **A function which is `H²` near a point has an `L²`-bounded Dirichlet form there.** Let `M` be
a closed smooth Riemannian manifold, `w ∈ H¹(M)` and `p ∈ M`. Suppose that, for a linear
identification `L` of the model space with `ℝⁿ` and an open neighbourhood `Ω` of `L (φ p)`, where
`φ = extChartAt I p`, the reading `w ∘ φ⁻¹ ∘ L⁻¹` is the value of an element of `W^{2,2}(Ω)`.
Then there are a neighbourhood `N` of `p` and a constant `C` with `|D(w, Φ)| ≤ C ‖Φ‖_{L²(M)}` for
every smooth `Φ` supported in `N`: in coordinates `D(w, Φ)` is the pairing of the reading of `Φ`
with `-div(a ∇(w ∘ φ⁻¹)) ∈ L²`. -/
theorem exists_mem_nhds_abs_dirichletForm_le_of_wkp_ae_eq {w : SobolevH1 I M} {p : M}
    {L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hpΩ : L (extChartAt I p p) ∈ Ω)
    {u : Wkp volume Ω 2 2} (hu : (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun y ↦ toLp w ((extChartAt I p).symm (L.symm y))) :
    ∃ N ∈ 𝓝 p, ∃ C, 0 ≤ C ∧ ∀ Φ : C^∞⟮I, M; ℝ⟯, tsupport (Φ : M → ℝ) ⊆ N →
      |dirichletForm w (ofSmooth Φ)| ≤ C * ‖toLp (ofSmooth Φ)‖ := by
  -- Move the reading to the coordinates `(finBasis ℝ E).euclideanEquivL ∘ φ` of the chart data.
  let e := (finBasis ℝ E).euclideanEquivL.symm.trans L
  let Ω' : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨e ⁻¹' Ω, Ω.isOpen.preimage e.continuous⟩
  obtain ⟨u', hu', -, -⟩ :=
    Wkp.exists_value_ae_eq_comp_continuousLinearEquiv (U := Ω') e rfl u
  have hu'' : (Wkp.value 2 u' : _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
      fun y ↦ toLp w (chartInvMap (I := I) p y) := by
    filter_upwards [hu', (e.quasiMeasurePreserving_restrict volume
      (fun _ hy ↦ hy : MapsTo e Ω' Ω)).ae hu] with y h₁ h₂
    rw [h₁, h₂]
    simp only [e, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
      chartInvMap_apply]
  obtain ⟨Ω₀, T, d⟩ := exists_isChartPDEData (I := I) p
  have hp' : (finBasis ℝ E).euclideanEquivL (extChartAt I p p) ∈ Ω₀ ⊓ Ω' :=
    ⟨d.mem_domain, by simpa [Ω', e] using hpΩ⟩
  obtain ⟨B, hpB, hBc, hBΩ⟩ := exists_opens_isCompact_closure_subset hp'
  have hBΩ' : B ≤ Ω' := fun _ hy ↦ (hBΩ (subset_closure hy)).2
  obtain ⟨C, hC, hCΦ⟩ := d.exists_abs_dirichletForm_le_of_wkp (U := B) hBc (fun _ hy ↦ (hBΩ hy).1)
    ((Wkp.value_restrictL_ae hBΩ' 2 u').trans (ae_restrict_of_ae_restrict_of_subset hBΩ' hu''))
  exact ⟨_, (isOpen_chartSet p B).mem_nhds (mem_chartSet_self p hpB), C, hC, hCΦ⟩

end InteriorH2

end SobolevH1

end TauCeti.Manifold
