/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Exponential.EndpointCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Local reduced exponential coordinates

The normalized endpoint of the reduced Euler family gives a smooth local coordinate in the
initial velocity. At nonzero times this determines a local family of reduced Euler curves joining
the initial point to prescribed nearby endpoints. The inverse stays smooth in square-root time
through zero when the endpoint is parametrized by its normalized displacement.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Inverse

/-- The normalized endpoint displacement, paired with time, has a smooth local inverse around
`(0, 2 • Z₀)` whenever the smooth phase chart has the prescribed initial velocity. -/
theorem exists_openPartialHomeomorph_reducedEndpointDisplacement [CompleteSpace E]
    {β : E → ℝ → E × E} {n : ℕ∞} (hn : 1 ≤ n)
    {W : Set E} {a b : ℝ} {Z₀ : E} (hW : IsOpen W) (hZ₀ : Z₀ ∈ W) (h0 : 0 ∈ Ioo a b)
    (hβ : ContDiffOn ℝ n (fun p : E × ℝ ↦ (β p.1 p.2).2) (W ×ˢ Ioo a b))
    (hvel : ∀ Z ∈ W, (β Z 0).2 = (2 : ℝ) • Z) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      ⇑e = (fun p ↦ (p.1, reducedEndpointDisplacement β p.2 p.1)) ∧
      (0, Z₀) ∈ e.source ∧ (0, (2 : ℝ) • Z₀) ∈ e.target ∧
      e.source ⊆ Ioo a b ×ˢ W ∧ ContDiffOn ℝ n e e.source ∧
      ContDiffOn ℝ n e.symm e.target := by
  let φ (s : ℝ) (Z : E) := reducedEndpointDisplacement β Z s
  have hφ : ContDiffOn ℝ n (Function.uncurry φ) (Ioo a b ×ˢ W) :=
    contDiffOn_reducedEndpointDisplacement_time_fst hW h0 hβ
  let two : E ≃L[ℝ] E := Units.mk0 (2 : ℝ) (by norm_num) • ContinuousLinearEquiv.refl ℝ E
  have hd : HasFDerivAt (φ 0) (two : E →L[ℝ] E) Z₀ := by
    have hvel' : ∀ᶠ Z in 𝓝 Z₀, (β Z 0).2 = (2 : ℝ) • Z := by
      filter_upwards [hW.mem_nhds hZ₀] with Z hZ
      exact hvel Z hZ
    have htwo : (two : E →L[ℝ] E) = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
      ext Z
      simp only [two, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smul_apply,
        Units.val_mk0, ContinuousLinearEquiv.refl_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [htwo]
    exact hasFDerivAt_reducedEndpointDisplacement_zero hvel'
  obtain ⟨e, he, hp, hsub, hreg, hinv⟩ := hφ.exists_openPartialHomeomorph_prodMk
    (isOpen_Ioo.prod hW) ⟨h0, hZ₀⟩ (by exact_mod_cast hn) hd.fderiv.symm
  refine ⟨e, funext he, hp, ?_, hsub, hreg, hinv⟩
  simpa only [he, φ, reducedEndpointDisplacement_zero, hvel Z₀ hZ₀] using e.map_source hp

end Inverse

section Manifold

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [T2Space M] [IsManifold I ∞ M] in
/-- The endpoints are injective on a common parameter neighborhood for small nonzero square
times. Only the position equation of the Euler family is needed. -/
theorem exists_injOn_reducedEulerEndpoint [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n) {x : M}
    {q : E}
    {Γ : E → ℝ → M} {β : E → ℝ → E × E} {W : Set E} {a c : ℝ} {Z₀ : E}
    (hW : IsOpen W) (hZ₀ : Z₀ ∈ W) (hac : 0 ∈ Ioo a c)
    (hβ : ContDiffOn ℝ n (fun z : E × ℝ ↦ (β z.1 z.2).2) (W ×ˢ Ioo a c))
    (hstart : ∀ Z ∈ W, β Z 0 = (q, (2 : ℝ) • Z))
    (hphase : ∀ Z ∈ W, ∀ s ∈ Ioo a c, extChartAt I x (Γ Z s) = (β Z s).1 ∧
      HasDerivAt (fun r ↦ (β Z r).1) (β Z s).2 s) :
    ∃ V : Set E, IsOpen V ∧ Z₀ ∈ V ∧ V ⊆ W ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∈ Ioo a c ∧ InjOn (fun Z ↦ Γ Z s) V := by
  obtain ⟨e, he, he₀, _, hsub, _, _⟩ :=
    exists_openPartialHomeomorph_reducedEndpointDisplacement hn
      hW hZ₀ hac hβ (fun Z hZ ↦ congrArg Prod.snd (hstart Z hZ))
  obtain ⟨J, V, hJ, h0, hV, hZ, hJV⟩ := mem_nhds_prod_iff'.mp (e.open_source.mem_nhds he₀)
  have hmem (s : ℝ) (hs : s ∈ J) (Y : E) (hY : Y ∈ V) : (s, Y) ∈ e.source :=
    hJV ⟨hs, hY⟩
  refine ⟨V, hV, hZ, fun Y hY ↦ (hsub (hmem 0 h0 Y hY)).2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds h0)] with s hs hJs
  have htime := (hsub (hmem s hJs Z₀ hZ)).1
  have hcoord Z (hZ' : Z ∈ V) : extChartAt I x (Γ Z s) =
      q + s • reducedEndpointDisplacement β Z s := by
    have hz := (hsub (hmem s hJs Z hZ')).2
    have hseg := ordConnected_Ioo.uIcc_subset hac htime
    have hvel : ContinuousOn (fun r ↦ (β Z r).2) (uIcc 0 s) :=
      hβ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hr ↦ ⟨hz, hseg hr⟩)
    rw [(hphase Z hz s htime).1, smul_reducedEndpointDisplacement hvel.intervalIntegrable
      (fun r hr ↦ (hphase Z hz r (hseg hr)).2), hstart Z hz, add_comm, sub_add_cancel]
  refine ⟨htime, fun Y hY Z hZ' hyz ↦ ?_⟩
  have hc := congrArg (extChartAt I x) hyz
  rw [hcoord Y hY, hcoord Z hZ'] at hc
  have hd := smul_right_injective E (show s ≠ 0 from hs) (add_left_cancel hc)
  exact congrArg Prod.snd (e.injOn (hmem s hJs Y hY) (hmem s hJs Z hZ')
    (by rw [he]; exact Prod.ext rfl hd))

/-- Smooth local reduced Euler branches can be parametrized by signed square-root time `s`
and normalized coordinate endpoint displacement `w`. They start at `x`, finish at the inverse
chart of `extChartAt I x x + s • w`, and solve the native reduced phase equation. The endpoint
coordinate in initial velocities is a smooth local homeomorphism at `(0,Z₀)`. -/
theorem exists_reducedEulerEndpointChart
    [FiniteDimensional ℝ E]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (Z₀ : E) (U : Set (ℝ × E)) (hU : IsOpen U)
    (hchart : ∀ z ∈ U, z.2 ∈ (extChartAt I x).target)
    (h0 : (0, extChartAt I x x) ∈ U)
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U) :
    ∃ (Γ : E → ℝ → M) (β : E → ℝ → E × E)
      (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (a b : ℝ),
      ⇑e = (fun p ↦ (p.1, reducedEndpointDisplacement β p.2 p.1)) ∧
      (0, Z₀) ∈ e.source ∧ (0, (2 : ℝ) • Z₀) ∈ e.target ∧
      0 ∈ Ioo a b ∧ MapsTo Prod.fst e.target (Ioo a b) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) I ∞
        (fun p : (ℝ × E) × ℝ ↦ Γ (e.symm p.1).2 p.2) (e.target ×ˢ Ioo a b) ∧
      (∀ q ∈ e.target, (e.symm q).1 = q.1) ∧
      (∀ q ∈ e.target,
        let Z := (e.symm q).2
        let y := extChartAt I x x + q.1 • q.2
        Γ Z 0 = x ∧ curveVelocity I (Γ Z) 0 = (2 : ℝ) • Z ∧
          y ∈ (extChartAt I x).target ∧ Γ Z q.1 = (extChartAt I x).symm y ∧
          β Z 0 = (extChartAt I x x, (2 : ℝ) • Z) ∧
          (∀ r ∈ uIcc 0 q.1,
            Γ Z r = (extChartAt I x).symm (β Z r).1 ∧ (r, (β Z r).1) ∈ U ∧
            HasDerivAt (β Z) (reducedPhase (squareTimeChartMetric g T x)
              (squareTimeChartScalar g T x) (r, β Z r)) r)) := by
  obtain ⟨Γ, β, V, hV, hVo, c, d, hcd, hΓ, hβ, hstart, hchartΓ, hβODE⟩ :=
    exists_contMDiffOn_reducedEulerFamily g T x Z₀ U hU hchart h0 hG hR
  have hZ : Z₀ ∈ V := mem_of_mem_nhds hV
  obtain ⟨e, he, he₀, ht₀, hsub, her, hsr⟩ :=
    exists_openPartialHomeomorph_reducedEndpointDisplacement (n := ⊤) (by exact le_top)
      hVo hZ hcd hβ.snd
      (fun Z _ ↦ congrArg Prod.snd (hstart Z).2)
  have htime q hq : (e.symm q).1 = q.1 := e.fst_symm_of_fst_eq (fun p _ ↦ by rw [he]) hq
  have hmap : MapsTo Prod.fst e.target (Ioo c d) :=
    fun q hq ↦ htime q hq ▸ (hsub (e.map_target hq)).1
  have hZmap := mapsTo_snd_prod.comp (e.mapsTo_symm.mono_right hsub)
  refine ⟨Γ, β, e, c, d, he, he₀, ht₀, hcd, hmap, her, hsr,
    hΓ.comp (hsr.snd.prodMap contDiffOn_id).contMDiffOn (hZmap.prodMap (mapsTo_id _)), htime, ?_⟩
  intro q hq
  dsimp only
  have hqtime := htime q hq
  have hv := hsub (e.map_target hq)
  have hs := hmap hq
  obtain ⟨hvel, hode, _⟩ := hβODE (e.symm q).2 hv.2
  have hseg := ordConnected_Ioo.uIcc_subset hcd hs
  have hend := fst_eq_add_smul_reducedEndpointDisplacement ordConnected_Ioo hcd hs
    (fun r hr ↦ (hode r hr).2) (fun _ _ ↦ reducedPhase_fst _ _ _)
  have hdisp : reducedEndpointDisplacement β (e.symm q).2 q.1 = q.2 := by
    have hr := congrArg Prod.snd (e.right_inv hq)
    simpa only [he, hqtime] using hr
  have hpos : (β (e.symm q).2 q.1).1 = extChartAt I x x + q.1 • q.2 := by
    simpa only [hdisp, congrArg Prod.fst (hstart _).2] using hend
  refine ⟨(hstart _).1, hvel, hpos ▸ hchart _ (hode q.1 hs).1,
    by rw [hchartΓ, hpos], (hstart _).2, ?_⟩
  intro r hr
  exact ⟨hchartΓ _ _, hode r (hseg hr)⟩

end Manifold

end TauCeti.Manifold
