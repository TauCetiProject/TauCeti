/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
public import Mathlib.Topology.UnitInterval
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.SmoothApprox.ClosedBall
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.HausdorffMeasure

/-!
# General position with respect to a set of locally finite Hausdorff measure

Let `M` be a manifold of dimension `n` and let `Z ⊆ M` be a closed set of locally finite
`(n - d)`-dimensional Hausdorff measure, such as the support of a current of codimension `d`. No
smoothness of `Z` is assumed, so a map `g : X → M` from a `d`-dimensional space cannot be asked to
be transverse to `Z`. What remains of transversality is the count of dimensions: a generic `g` meets
`Z` in a discrete set, and misses any set of locally zero `(n - d)`-dimensional measure, for
instance a set of dimension less than `n - d` where `Z` is singular.

* **Families.** Let `F : P × X → M` be a family of maps parametrized by a finite-dimensional space
  `P`. At the regular points of `F`, the preimage of `Z` has locally finite `μH[dim P]` measure
  (`TauCeti.IsRegularPoint.exists_mem_nhds_hausdorffMeasure_preimage_inter_le`), so by Eilenberg's
  inequality almost every slice of it is discrete
  (`TauCeti.ae_isDiscrete_setOf_mem_of_isRegularPoint`). If the measure of `Z` is locally zero,
  almost every slice is empty (`TauCeti.ae_forall_notMem_of_isRegularPoint`).
* **Balls.** A continuous map `σ` of a closed ball of `X` whose boundary sphere misses `Z` is
  homotopic, through maps whose boundary sphere misses `Z`, to a smooth map meeting `Z` in finitely
  many points, none of them in a prescribed set `S` of locally zero measure
  (`ContinuousOn.exists_contMDiff_homotopy_finite_inter_preimage`). First `σ` is made smooth
  (`ContinuousOn.exists_contMDiff_homotopy_of_mapsTo_sphere`). Then it is moved by the flows of
  finitely many vector fields spanning the tangent spaces along its image
  (`TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`), a family which is regular
  near the times zero.

Intersection numbers of discs with a closed set of codimension two which are invariant under such
homotopies can therefore be computed on discs meeting the set in finitely many points.

## Main results

* `TauCeti.ae_isDiscrete_setOf_mem_of_isRegularPoint`, `TauCeti.ae_forall_notMem_of_isRegularPoint`:
  almost every member of a family of maps meets `Z` in a discrete set, and misses a set of locally
  zero measure, at the regular points of the family.
* `ContinuousOn.exists_contMDiff_homotopy_finite_inter_preimage`: general position for a continuous
  map of a closed ball, relative to its boundary sphere.

## References

* H. Federer, *Geometric Measure Theory*, 2.10.25 and 2.10.45.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorems 6.35 and 6.36 (the smooth analogue).
-/

public section

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff Manifold

variable {X E H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti

/-! ### Families of maps -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure] [IsManifold I 1 M]
  {F : P × X → M} {Ω : Set (P × X)} {Z : Set M}

/-- At a regular point of a family `F : P × X → M`, the `(dim P)`-dimensional measure of the
preimage of `Z` is bounded by the `(dim M - dim X)`-dimensional measure of `Z` in a chart. -/
private theorem exists_mem_nhds_hausdorffMeasure_preimage_inter_le [MeasurableSpace X]
    [BorelSpace X] {p : P × X} (hF : ContMDiffAt 𝓘(ℝ, P × X) I 1 F p)
    (hreg : IsRegularPoint 𝓘(ℝ, P × X) I F p) (hdim : finrank ℝ X ≤ finrank ℝ E) {U : Set M}
    (hU : U ∈ 𝓝 (F p)) :
    ∃ W ∈ 𝓝 p, ∃ C : NNReal, μH[finrank ℝ P] (F ⁻¹' Z ∩ W) ≤
      C * μH[(finrank ℝ E : ℝ) - finrank ℝ X] (extChartAt I (F p) '' (Z ∩ U)) := by
  obtain ⟨W, hW, C, hC⟩ := hreg.exists_mem_nhds_hausdorffMeasure_preimage_inter_le hF hU
    (s := (finrank ℝ E : ℝ) - finrank ℝ X) (sub_nonneg.2 (by exact_mod_cast hdim))
  refine ⟨W, hW, C, ?_⟩
  have h := hC Z
  rwa [finrank_prod, Nat.cast_add, show (finrank ℝ E : ℝ) - finrank ℝ X +
    (finrank ℝ P + finrank ℝ X - finrank ℝ E) = finrank ℝ P by ring] at h

/-- **Almost every member of a family meets `Z` in a discrete set.** Let `F : P × X → M` be `C¹` and
regular at the points of `Ω`, and let `Z ⊆ M` have locally finite `(dim M - dim X)`-dimensional
Hausdorff measure in the charts at its points. Then for almost every `w` the points `x` with
`(w, x) ∈ Ω` which `F (w, ·)` sends into `Z` form a discrete set. -/
theorem ae_isDiscrete_setOf_mem_of_isRegularPoint
    (hF : ∀ p ∈ Ω, ContMDiffAt 𝓘(ℝ, P × X) I 1 F p)
    (hreg : ∀ p ∈ Ω, IsRegularPoint 𝓘(ℝ, P × X) I F p) (hdim : finrank ℝ X ≤ finrank ℝ E)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y,
      μH[(finrank ℝ E : ℝ) - finrank ℝ X] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∀ᵐ w ∂ν, IsDiscrete {x | (w, x) ∈ Ω ∧ F (w, x) ∈ Z} := by
  borelize X
  refine ae_isDiscrete_preimage_prodMk ν (S := Ω ∩ F ⁻¹' Z) fun p hp ↦ ?_
  obtain ⟨U, hU, hUZ⟩ := hZ _ hp.2
  obtain ⟨W, hW, C, hC⟩ :=
    exists_mem_nhds_hausdorffMeasure_preimage_inter_le (hF p hp.1) (hreg p hp.1) hdim hU
  exact ⟨W, hW, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hUZ)
    ((measure_mono (inter_subset_inter_left _ inter_subset_right)).trans hC)⟩

/-- **Almost every member of a family misses a set of measure zero.** Let `F : P × X → M` be `C¹`
and regular at the points of `Ω`, and let `Z ⊆ M` have locally zero `(dim M - dim X)`-dimensional
Hausdorff measure in the charts at its points. Then for almost every `w` the map `F (w, ·)` sends no
point `x` with `(w, x) ∈ Ω` into `Z`. -/
theorem ae_forall_notMem_of_isRegularPoint
    (hF : ∀ p ∈ Ω, ContMDiffAt 𝓘(ℝ, P × X) I 1 F p)
    (hreg : ∀ p ∈ Ω, IsRegularPoint 𝓘(ℝ, P × X) I F p) (hdim : finrank ℝ X ≤ finrank ℝ E)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y,
      μH[(finrank ℝ E : ℝ) - finrank ℝ X] (extChartAt I y '' (Z ∩ U)) = 0) :
    ∀ᵐ w ∂ν, ∀ x, (w, x) ∈ Ω → F (w, x) ∉ Z := by
  borelize X
  have hnull : μH[finrank ℝ P + 0] (Ω ∩ F ⁻¹' Z) = 0 := by
    rw [add_zero]
    refine measure_null_of_locally_null _ fun p hp ↦ ?_
    obtain ⟨U, hU, hUZ⟩ := hZ _ hp.2
    obtain ⟨W, hW, C, hC⟩ :=
      exists_mem_nhds_hausdorffMeasure_preimage_inter_le (hF p hp.1) (hreg p hp.1) hdim hU
    rw [hUZ, mul_zero, nonpos_iff_eq_zero] at hC
    exact ⟨Ω ∩ F ⁻¹' Z ∩ W, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hW),
      measure_mono_null (inter_subset_inter_left _ inter_subset_right) hC⟩
  filter_upwards [(LipschitzWith.prod_fst.lipschitzOnWith
    (s := Ω ∩ F ⁻¹' Z)).ae_hausdorffMeasure_inter_preimage_eq_zero ν hnull] with w hw x hx hxZ
  have hne : (Ω ∩ F ⁻¹' Z ∩ Prod.fst ⁻¹' {w}).Nonempty := ⟨(w, x), ⟨hx, hxZ⟩, rfl⟩
  exact (one_pos.trans_le (one_le_hausdorffMeasure_zero_of_nonempty hne)).ne' hw

end Family

end TauCeti

/-! ### Balls -/

section Ball

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

open TauCeti in
/-- A smooth map of a closed ball whose boundary sphere misses the closed set `Z` can be moved, by
the flows of finitely many vector fields, to a map meeting `Z` in finitely many points, none of them
in the set `S` of locally zero measure. The homotopy keeps the boundary sphere off `Z`. -/
private theorem ContMDiff.exists_homotopy_finite_inter_preimage {g : C(X, M)}
    (hg : ContMDiff 𝓘(ℝ, X) I ∞ g) {r : ℝ} {Z S : Set M} (hZc : IsClosed Z)
    (hgZ : ∀ z ∈ sphere (0 : X) r, g z ∉ Z) (hdim : finrank ℝ X ≤ finrank ℝ E)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y,
      μH[(finrank ℝ E : ℝ) - finrank ℝ X] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y,
      μH[(finrank ℝ E : ℝ) - finrank ℝ X] (extChartAt I y '' (S ∩ U)) = 0) :
    ∃ g' : C(X, M), ContMDiff 𝓘(ℝ, X) I ∞ g' ∧ (closedBall 0 r ∩ g' ⁻¹' Z).Finite ∧
      (∀ z ∈ closedBall (0 : X) r, g' z ∉ S) ∧
      ∃ Φ : g.Homotopy g', ∀ t, ∀ z ∈ sphere (0 : X) r, Φ (t, z) ∉ Z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- The flow family of `g` for finitely many fields spanning along the image of the ball.
  obtain ⟨k, V, C, hC, -, hV, hVC, hsub⟩ :=
    exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp (I := I) (J := 𝓘(ℝ, X))
      ((isCompact_closedBall (0 : X) r).image g.continuous) isOpen_univ (subset_univ _) hg
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_isCompact_of_eq_zero_off ((hV i).of_le (by simp)) hC (hVC i)
  set F : (Fin k → ℝ) × X → M := fun p ↦ orderedFlowOf V p.1 (g p.2)
  have hF : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, X)) I ∞ F :=
    (contMDiff_orderedFlowOf_uncurry (by simp) hV hc).comp
      (contMDiff_fst.prodMk (hg.comp contMDiff_snd))
  have hF0 (z : X) : F (0, z) = g z := congrFun (orderedFlowOf_zero V) (g z)
  -- For times near zero the family is regular over the ball and keeps the sphere off `Z`.
  have h₁ : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ z ∈ closedBall (0 : X) r,
      IsRegularPoint 𝓘(ℝ, (Fin k → ℝ) × X) I F (t, z) := by
    refine (isCompact_closedBall (0 : X) r).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    refine (hsub z (mem_image_of_mem g hz)).mono fun p hp ↦ ?_
    have hsurj := hp.surjective_mfderiv (by simp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hsurj
    exact isRegularPoint_iff.2 hsurj
  have h₂ : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ z ∈ sphere (0 : X) r, F (t, z) ∉ Z :=
    (isCompact_sphere (0 : X) r).eventually_forall_of_forall_eventually fun z hz ↦
      hF.continuous.continuousAt.eventually_mem
        (hZc.isOpen_compl.mem_nhds ((hF0 z).symm ▸ hgZ z hz))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and h₂)
  -- Almost every time is good, so some time `w` of norm less than `ε` is.
  have hFs : ContMDiff 𝓘(ℝ, (Fin k → ℝ) × X) I 1 F := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.of_le (by simp)
  set Ω := {p : (Fin k → ℝ) × X | p.1 ∈ ball 0 ε ∧ p.2 ∈ closedBall 0 r}
  have hreg (p) (hp : p ∈ Ω) : IsRegularPoint 𝓘(ℝ, (Fin k → ℝ) × X) I F p :=
    (hball p.1 hp.1).1 p.2 hp.2
  obtain ⟨w, hwε, hwZ, hwS⟩ := (dense_of_ae
    ((ae_isDiscrete_setOf_mem_of_isRegularPoint volume (fun p _ ↦ hFs p) hreg hdim hZ).and
      (ae_forall_notMem_of_isRegularPoint volume (fun p _ ↦ hFs p) hreg hdim
        hS))).inter_open_nonempty (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  let g' : C(X, M) := ⟨fun z ↦ F (w, z), hF.continuous.comp (Continuous.prodMk_right w)⟩
  have hg' : ContMDiff 𝓘(ℝ, X) I ∞ g' := hF.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨g', hg', ?_, fun z hz ↦ hwS z ⟨hwε, hz⟩, ⟨⟨fun p ↦ F ((p.1 : ℝ) • w, p.2), ?_⟩,
    fun z ↦ by simp [hF0], fun z ↦ by simp [g']⟩, fun t z hz ↦ ?_⟩
  · exact ((isCompact_closedBall (0 : X) r).inter_right
      (hZc.preimage g'.continuous)).finite (hwZ.mono fun z hz ↦ ⟨⟨hwε, hz.1⟩, hz.2⟩)
  · exact hF.continuous.comp (by fun_prop)
  · refine (hball ((t : ℝ) • w) ?_).2 z hz
    rw [mem_ball_zero_iff] at hwε ⊢
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) t.property.2).trans_lt hwε

/-- **General position of balls with respect to a set of locally finite measure.** Let `M` be a
Hausdorff manifold without boundary points, let `Z ⊆ M` be closed with locally finite
`(dim M - dim X)`-dimensional Hausdorff measure in the charts at its points, and let `S ⊆ M` have
locally zero `(dim M - dim X)`-dimensional measure. Let `σ` be continuous on the closed ball `B` of
radius `r ≥ 0` of `X`, with values in `M` and boundary sphere off `Z`. There are a smooth map
`g : X → M` which sends only finitely many points of `B` into `Z` and none into `S`, and a homotopy
`Ψ : [0, 1] × B → M` from `σ` to `g` keeping the boundary sphere off `Z`. -/
theorem ContinuousOn.exists_contMDiff_homotopy_finite_inter_preimage {σ : X → M} {r : ℝ}
    (hr : 0 ≤ r) (hσ : ContinuousOn σ (closedBall 0 r)) {Z S : Set M} (hZc : IsClosed Z)
    (hσZ : ∀ z ∈ sphere (0 : X) r, σ z ∉ Z) (hdim : finrank ℝ X ≤ finrank ℝ E)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y,
      μH[(finrank ℝ E : ℝ) - finrank ℝ X] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y,
      μH[(finrank ℝ E : ℝ) - finrank ℝ X] (extChartAt I y '' (S ∩ U)) = 0) :
    ∃ g : C(X, M), ContMDiff 𝓘(ℝ, X) I ∞ g ∧ (closedBall 0 r ∩ g ⁻¹' Z).Finite ∧
      (∀ z ∈ closedBall (0 : X) r, g z ∉ S) ∧
      ∃ Ψ : C(unitInterval × closedBall (0 : X) r, M), (∀ z, Ψ (0, z) = σ z) ∧ (∀ z, Ψ (1, z) = g z)
      ∧ ∀ t (z : closedBall (0 : X) r), ‖(z : X)‖ = r → Ψ (t, z) ∉ Z := by
  obtain ⟨g, hg, hgO, Ψ, hΨ0, hΨ1, hΨO⟩ :=
    hσ.exists_contMDiff_homotopy_of_mapsTo_sphere (J := I) ⊤ hr hZc.isOpen_compl hσZ
  obtain ⟨g', hg', hfin, hS', Φ, hΦ⟩ := hg.exists_homotopy_finite_inter_preimage hZc
    (fun z hz ↦ hgO z (mem_sphere_zero_iff_norm.1 hz).ge) hdim hZ hS
  -- Concatenate the two homotopies on the closed ball.
  let ι : C(closedBall (0 : X) r, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let σ' : C(closedBall (0 : X) r, M) := ⟨fun z ↦ σ z, hσ.domRestrict⟩
  let G : σ'.Homotopy (g.comp ι) := ⟨Ψ, hΨ0, hΨ1⟩
  let G' : (g.comp ι).Homotopy (g'.comp ι) := Φ.compContinuousMap ι
  refine ⟨g', hg', hfin, hS', (G.trans G').toContinuousMap, (G.trans G').apply_zero,
    (G.trans G').apply_one, fun t z hz ↦ ?_⟩
  have h := G.trans_apply G' (t, z)
  refine (congrArg (· ∉ Z) h).mpr ?_
  split_ifs
  · exact hΨO _ z hz
  · exact hΦ _ z (mem_sphere_zero_iff_norm.2 hz)

end Ball
