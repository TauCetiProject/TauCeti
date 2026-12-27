/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Sequences
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Persistence of nondegenerate periodic points under perturbations in a chart

Let `g : M → M` be a `C¹` map of a Hausdorff boundaryless manifold modelled on a
finite-dimensional real space, `K ⊆ M` compact and `k` a period, and suppose that every point
`x ∈ K` with `g^[k] x = x` is a nondegenerate fixed point of `g^[k]`
(`TauCeti.IsNondegenerateFixedPt`). Perturb `g` to `g ∘ Φ`, where `Φ : M → M` is continuous,
equal to the identity outside a closed subset `L` of the source of a partial diffeomorphism
`κ : M → V` into a normed space, such as a Darboux chart, and is read through `κ` as a map `ψ` of
`V`: `Φ = κ⁻¹ ∘ ψ ∘ κ` on the source of `κ`. This file shows that if `ψ` is close enough to the
identity in value and derivative,

`‖ψ z - z‖ ≤ ε`  and  `‖Dψ(z) - 1‖ ≤ ε`  for all `z`,

then every point of `K` of period `k` for `g ∘ Φ` is again nondegenerate
(`IsCompact.eventually_forall_isNondegenerateFixedPt_iterate_comp`), and that if no point of `K`
has period `k` for `g`, none has for `g ∘ Φ` as soon as `ψ` is close enough to the identity in
value (`IsCompact.eventually_forall_not_isFixedPt_iterate_comp`). Likewise, if an iterate `g^[j]`
maps `K` into an open set `O`, so does `(g ∘ Φ)^[j]` for `ψ` close enough to the identity in value
(`IsCompact.eventually_forall_mapsTo_iterate_comp`). These conditions generate the compact-open
topology, so `(g ∘ Φ)^[j]` tends to `g^[j]` in `C(M, M)` as `ψ` tends to the identity in value,
uniformly in the perturbations (`Continuous.eventually_forall_mk_iterate_comp_mem`). Finally, a
perturbation keeping the points of `K` of period `k` periodic creates no other such points in `K`
(`IsCompact.eventually_forall_fixedPoints_iterate_comp_inter_eq`): near each of them the
nondegeneracy makes it the only fixed point of the perturbed iterate, uniformly, by the mean value
inequality in a chart.
All hold for all small enough `ε > 0`, so finitely many such conditions hold together.

A property of self-maps of `M` that persists in this way at every `C¹` map having it is
*stable under perturbations in charts* (`TauCeti.IsStableUnderChartPerturbation`). Such
properties are closed under finite conjunctions, so a perturbation built as a composite of finitely
many perturbations in charts, each chosen small enough after the previous ones, keeps them all.
The invariant of the induction over the periods up to a cutoff `N` is one: if every point of `K` of
period at most `n` is a nondegenerate fixed point of every `g^[k]`, `1 ≤ k ≤ N`, that fixes it
(`TauCeti.IsNondegenerateCoversUpToPeriod`), then this persists
(`TauCeti.isStableUnderChartPerturbation_isNondegenerateCoversUpToPeriod`), because these points
are isolated among the points of period at most `N`.

These are the persistence statements of Robinson's Baire argument on a manifold: the perturbations
making the periodic points of an area-preserving surface map nondegenerate, one chart ball at a
time, are of this form, by
`exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate_comp` in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`, and each must be small enough not to destroy the
nondegeneracy reached before. On a vector space, where the perturbation is measured by global
`C¹` norms, this is `IsCompact.exists_pos_forall_isNondegenerateFixedPt_iterate`. On a manifold
the orbits of the points of `K` pass through other charts on their way, so the perturbation is
measured in the one chart that carries it, and the iterates are read through the extended charts
at the orbit points.

**The proof.** Suppose that perturbations `Φₘ`, read as `ψₘ` with `ψₘ → id` in `C¹`, have
degenerate points `xₘ ∈ K` of period `k`. A subsequence of `xₘ` converges to some `x ∈ K`. Read in
extended charts, the `k`-th iterates of `g ∘ Φₘ` converge to that of `g` in `C¹` along sequences
of points: their values and derivatives at points tending to `z` tend to the value and derivative
of the limit at `z`. This is proved one step of the orbit at a time. The factors coming from `g` do
not move; a factor coming from `Φₘ`, read in the chart at an orbit point `y`, is the identity near
`y` when `y` lies outside `L`, and is `ψₘ` composed with two fixed transition maps when `y` lies in
the source of `κ`. Hence `x` is fixed by `g^[k]`, and, in the chart at `x`, the derivatives of the
iterates of `g ∘ Φₘ` at `xₘ`, which have the eigenvalue `1`, tend to that of `g^[k]` at `x`. The
determinant of `1 - D` is continuous, so the limit has the eigenvalue `1` too, against the
nondegeneracy of `x`. Nondegeneracy is read in a chart by determinants, by
`PartialDiffeomorph.isNondegenerateFixedPt_iff_det_id_sub_fderiv_ne_zero`.

## Main definitions

* `TauCeti.IsStableUnderChartPerturbation`: properties of self-maps persisting under every small
  enough perturbation in a chart.
* `TauCeti.IsNondegenerateCoversUpToPeriod I g K N n`: every point of `K` of period at most `n` is
  a nondegenerate fixed point of every iterate `g^[k]`, `1 ≤ k ≤ N`, that fixes it.

## Main results

* `IsCompact.eventually_forall_isNondegenerateFixedPt_iterate_comp`: nondegeneracy of the points
  of period `k` in `K` survives every perturbation in a chart that is small enough in `C¹`.
* `IsCompact.eventually_forall_not_isFixedPt_iterate_comp`: so does the absence of points of
  period `k` in `K`, under every perturbation small enough in value; this only needs `g`
  continuous.
* `IsCompact.eventually_forall_mapsTo_iterate_comp`: so does the condition that `g^[j]` maps `K`
  into an open set, under every perturbation small enough in value.
* `Continuous.eventually_forall_mk_iterate_comp_mem`: hence the perturbed iterates converge in the
  compact-open topology, uniformly in the perturbations small enough in value.
* `IsCompact.eventually_forall_fixedPoints_iterate_comp_inter_eq`: a perturbation small enough in
  `C¹` that keeps the nondegenerate points of period `k` in `K` periodic adds no new ones.
* `TauCeti.IsStableUnderChartPerturbation.and`,
  `TauCeti.isStableUnderChartPerturbation_forall_mem_finset`: properties stable under perturbations
  in charts are closed under finite conjunctions. Nondegeneracy of the points of period `k` in `K`,
  their absence, and `g^[j]` mapping `K` into an open set, the conditions of the first three results
  above, are examples (`TauCeti.isStableUnderChartPerturbation_forall_isNondegenerateFixedPt`,
  `TauCeti.isStableUnderChartPerturbation_forall_not_isFixedPt`,
  `TauCeti.isStableUnderChartPerturbation_mapsTo_iterate`).
* `TauCeti.isNondegenerateCoversUpToPeriod_succ`: the invariant passes from `n` to `n + 1` once
  the orbits of least period `n + 1` are nondegenerate in all their covers up to period `N`.
* `TauCeti.isStableUnderChartPerturbation_isNondegenerateCoversUpToPeriod`: nondegeneracy of the
  covers of the periodic orbits of period at most `n` through `K` is stable under perturbations in
  charts.

## References

* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603.
* V. Guillemin, A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 3, §4.
-/

public section

noncomputable section

open Filter Function Set
open scoped Topology Manifold ContDiff

namespace TauCeti

/-! ### Convergence in `C¹` along sequences of points -/

section Sequence

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The maps `A m` converge to `f` in `C¹` at `z` along sequences: `f` is differentiable at `z`,
and along every sequence of points `u m → z` the maps `A m` are eventually differentiable at
`u m`, with `A m (u m) → f z` and `D(A m)(u m) → Df(z)`. -/
private def TendstoCOneAt (A : ℕ → E → F) (f : E → F) (z : E) : Prop :=
  DifferentiableAt ℝ f z ∧ ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) →
    (∀ᶠ m in atTop, DifferentiableAt ℝ (A m) (u m)) ∧
      Tendsto (fun m ↦ A m (u m)) atTop (𝓝 (f z)) ∧
      Tendsto (fun m ↦ fderiv ℝ (A m) (u m)) atTop (𝓝 (fderiv ℝ f z))

/-- A fixed map that is `C¹` at `z` converges to itself in `C¹` at `z`. -/
private theorem tendstoCOneAt_const {f : E → F} {z : E} (hf : ContDiffAt ℝ 1 f z) :
    TendstoCOneAt (fun _ ↦ f) f z := by
  refine ⟨hf.differentiableAt one_ne_zero, fun u hu ↦ ⟨?_, hf.continuousAt.tendsto.comp hu,
    ((hf.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto).comp hu⟩⟩
  exact (hu.eventually (hf.eventually (by simp))).mono fun m h ↦ h.differentiableAt one_ne_zero

/-- Convergence in `C¹` along sequences is compatible with composition. -/
private theorem TendstoCOneAt.comp {A : ℕ → E → F} {f : E → F} {Γ : ℕ → F → G} {γ : F → G}
    {z : E} (hΓ : TendstoCOneAt Γ γ (f z)) (hF : TendstoCOneAt A f z) :
    TendstoCOneAt (fun m ↦ Γ m ∘ A m) (γ ∘ f) z := by
  refine ⟨hΓ.1.comp z hF.1, fun u hu ↦ ?_⟩
  obtain ⟨hFd, hFv, hFD⟩ := hF.2 u hu
  obtain ⟨hΓd, hΓv, hΓD⟩ := hΓ.2 _ hFv
  have hD : Tendsto (fun m ↦ (fderiv ℝ (Γ m) (A m (u m))).comp (fderiv ℝ (A m) (u m))) atTop
      (𝓝 ((fderiv ℝ γ (f z)).comp (fderiv ℝ f z))) :=
    ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := F) (G := G)).continuous.tendsto
      (fderiv ℝ γ (f z), fderiv ℝ f z)).comp (hΓD.prodMk_nhds hFD)
  refine ⟨(hΓd.and hFd).mono fun m h ↦ h.1.comp _ h.2, hΓv, ?_⟩
  rw [fderiv_comp z hΓ.1 hF.1]
  exact hD.congr' ((hΓd.and hFd).mono fun m h ↦ (fderiv_comp (u m) h.1 h.2).symm)

/-- Convergence in `C¹` along sequences only depends on the maps near the points of the
sequences, and on the limit near `z`. -/
private theorem TendstoCOneAt.congr {A A' : ℕ → E → F} {f f' : E → F} {z : E}
    (hF : TendstoCOneAt A f z)
    (hFF' : ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) → ∀ᶠ m in atTop, A' m =ᶠ[𝓝 (u m)] A m)
    (hff' : f' =ᶠ[𝓝 z] f) : TendstoCOneAt A' f' z := by
  refine ⟨hF.1.congr_of_eventuallyEq hff', fun u hu ↦ ?_⟩
  obtain ⟨hd, hv, hD⟩ := hF.2 u hu
  have he := hFF' u hu
  refine ⟨(hd.and he).mono fun m h ↦ h.1.congr_of_eventuallyEq h.2, ?_, ?_⟩
  · rw [hff'.eq_of_nhds]
    exact hv.congr' (he.mono fun m h ↦ h.eq_of_nhds.symm)
  · rw [hff'.fderiv_eq]
    exact hD.congr' (he.mono fun m h ↦ h.fderiv_eq.symm)

/-- `TendstoCOneAt.congr` for maps and limits that agree with the given ones on a fixed
neighbourhood of `z`. -/
private theorem TendstoCOneAt.congr_of_eqOn {A A' : ℕ → E → F} {f f' : E → F} {z : E}
    (hF : TendstoCOneAt A f z) {U : Set E} (hU : U ∈ 𝓝 z) (hAA' : ∀ m, EqOn (A' m) (A m) U)
    (hff' : EqOn f' f U) : TendstoCOneAt A' f' z := by
  refine hF.congr (fun u hu ↦ ?_) (eventuallyEq_of_mem hU hff')
  filter_upwards [hu.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))]
    with m hm
  exact eventually_of_mem (isOpen_interior.mem_nhds hm) fun w hw ↦ hAA' m (interior_subset hw)

/-- Maps tending to the identity along sequences of points, with derivatives uniformly close to
the identity, with closeness tending to zero, converge to the identity in `C¹` at every point. -/
private theorem tendstoCOneAt_id_of_norm_le {ψ : ℕ → E → E} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hψ : ∀ m, Differentiable ℝ (ψ m))
    (h₀ : ∀ z (u : ℕ → E), Tendsto u atTop (𝓝 z) → Tendsto (fun m ↦ ψ m (u m)) atTop (𝓝 z))
    (h₁ : ∀ m w, ‖fderiv ℝ (ψ m) w - ContinuousLinearMap.id ℝ E‖ ≤ ε m) (z : E) :
    TendstoCOneAt ψ id z := by
  refine ⟨differentiableAt_id, fun u hu ↦ ⟨.of_forall fun m ↦ hψ m _, h₀ z u hu, ?_⟩⟩
  rw [fderiv_id]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (.of_forall fun m ↦ by
    rw [norm_norm]; exact h₁ m (u m)) hε)

/-- Along the segments from `z` to points `u m → z`, maps converging in `C¹` at `z` are eventually
differentiable with derivatives `δ`-close to the limit derivative: otherwise bad points on the
segments would converge to `z`. -/
private theorem TendstoCOneAt.eventually_forall_mem_segment {A : ℕ → E → F} {f : E → F} {z : E}
    (hA : TendstoCOneAt A f z) {u : ℕ → E} (hu : Tendsto u atTop (𝓝 z)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ w ∈ segment ℝ z (u m),
      DifferentiableAt ℝ (A m) w ∧ ‖fderiv ℝ (A m) w - fderiv ℝ f z‖ ≤ δ := by
  by_contra hcon
  rw [not_eventually] at hcon
  have hex (m : ℕ) : ∃ w ∈ segment ℝ z (u m), (¬∀ w' ∈ segment ℝ z (u m),
      DifferentiableAt ℝ (A m) w' ∧ ‖fderiv ℝ (A m) w' - fderiv ℝ f z‖ ≤ δ) →
      ¬(DifferentiableAt ℝ (A m) w ∧ ‖fderiv ℝ (A m) w - fderiv ℝ f z‖ ≤ δ) := by
    by_cases h : ∀ w' ∈ segment ℝ z (u m),
        DifferentiableAt ℝ (A m) w' ∧ ‖fderiv ℝ (A m) w' - fderiv ℝ f z‖ ≤ δ
    · exact ⟨z, left_mem_segment ℝ _ _, fun h' ↦ absurd h h'⟩
    · obtain ⟨w, hw⟩ := not_forall.1 h
      exact ⟨w, (not_imp.1 hw).1, fun _ ↦ (not_imp.1 hw).2⟩
  choose w hwseg hwbad using hex
  -- The bad points `w m` lie between `z` and `u m`, so they converge to `z`.
  have hw : Tendsto w atTop (𝓝 z) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.1 hu))
    rw [dist_comm (w m), dist_comm (u m)]
    linarith [dist_add_dist_of_mem_segment (hwseg m), dist_nonneg (x := w m) (y := u m)]
  obtain ⟨hd, -, hD⟩ := hA.2 w hw
  have hclose : ∀ᶠ m in atTop, ‖fderiv ℝ (A m) (w m) - fderiv ℝ f z‖ ≤ δ :=
    (hD.eventually (Metric.closedBall_mem_nhds _ hδ)).mono fun m hm ↦ by
      rwa [dist_eq_norm] at hm
  obtain ⟨m, hbadm, hdm, hcm⟩ := (hcon.and_eventually (hd.and hclose)).exists
  exact hwbad m hbadm ⟨hdm, hcm⟩

/-- **Fixed points near a nondegenerate one are unique, uniformly along `C¹`-convergent maps.** Let
`A m` converge in `C¹` at `z` to `f`, with `1 - Df(z)` invertible. If the maps `A m` eventually fix
`z` and the points `u m → z`, then eventually `u m = z`. On the segment from `z` to `u m` the
derivative of `A m` is close to `Df(z)`, so the mean value inequality bounds
`‖(1 - Df(z)) (u m - z)‖` by a small multiple of `‖u m - z‖`. -/
private theorem TendstoCOneAt.eventually_eq_of_isFixedPt [FiniteDimensional ℝ E]
    {A : ℕ → E → E} {f : E → E} {z : E} (hA : TendstoCOneAt A f z)
    (hdet : (ContinuousLinearMap.id ℝ E - fderiv ℝ f z).det ≠ 0) {u : ℕ → E}
    (hu : Tendsto u atTop (𝓝 z)) (hAz : ∀ᶠ m in atTop, A m z = z)
    (hAu : ∀ᶠ m in atTop, A m (u m) = u m) : ∀ᶠ m in atTop, u m = z := by
  set B := ContinuousLinearMap.id ℝ E - fderiv ℝ f z
  -- `B` is injective, so it is bounded below by `‖·‖ / C`.
  have hinj : Injective (B : E →ₗ[ℝ] E) :=
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet))).1
  obtain ⟨C, hC, hCanti⟩ := (B : E →ₗ[ℝ] E).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hCpos : (0 : ℝ) < C := hC
  filter_upwards [hA.eventually_forall_mem_segment hu (by positivity : (0 : ℝ) < 1 / (2 * C)),
    hAz, hAu] with m hm hz hum
  have hmvt := (convex_segment z (u m)).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw ↦ (hm w hw).1) (fun w hw ↦ (hm w hw).2) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  rw [hum, hz] at hmvt
  have hv := ContinuousLinearMap.bound_of_antilipschitz B hCanti (u m - z)
  have heq : B (u m - z) = u m - z - fderiv ℝ f z (u m - z) := by simp [B]
  rw [heq] at hv
  have h0 : ‖u m - z‖ ≤ 1 / 2 * ‖u m - z‖ := by
    calc ‖u m - z‖ ≤ C * (1 / (2 * C) * ‖u m - z‖) :=
          hv.trans (mul_le_mul_of_nonneg_left hmvt hCpos.le)
      _ = 1 / 2 * ‖u m - z‖ := by field_simp
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (u m - z)]))

end Sequence

/-! ### Perturbations in a chart -/

section Chart

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n}

/-- A sequence of perturbations `Φ m` carried by the partial diffeomorphism `κ`: each is
continuous, the identity outside the closed set `L` inside the source of `κ`, and read through `κ`
as `ψ m`, with `ψ m` tending to the identity along sequences of points. -/
private structure IsChartPerturbationSeq (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) (L : Set M)
    (Φ : ℕ → M → M) (ψ : ℕ → V → V) : Prop where
  isClosed : IsClosed L
  subset_source : L ⊆ κ.source
  continuous : ∀ m, Continuous (Φ m)
  eq_self : ∀ m x, x ∉ L → Φ m x = x
  eq_symm : ∀ m, ∀ x ∈ κ.source, Φ m x = κ.symm (ψ m (κ x))
  tendsto : ∀ z (u : ℕ → V), Tendsto u atTop (𝓝 z) → Tendsto (fun m ↦ ψ m (u m)) atTop (𝓝 z)

variable {L : Set M} {Φ : ℕ → M → M} {ψ : ℕ → V → V}

namespace IsChartPerturbationSeq

/-- The perturbations tend to the identity along sequences of points. -/
private theorem tendsto_apply (hP : IsChartPerturbationSeq κ L Φ ψ) {q : ℕ → M} {y : M}
    (hq : Tendsto q atTop (𝓝 y)) : Tendsto (fun m ↦ Φ m (q m)) atTop (𝓝 y) := by
  by_cases hy : y ∈ κ.source
  · have hψ : Tendsto (fun m ↦ ψ m (κ (q m))) atTop (𝓝 (κ y)) :=
      hP.tendsto (κ y) _ ((κ.continuousAt hy).tendsto.comp hq)
    have hs := (κ.symm.continuousAt (κ.map_source hy)).tendsto.comp hψ
    rw [comp_def, κ.symm_apply_apply hy] at hs
    exact hs.congr' ((hq.eventually (κ.open_source.mem_nhds hy)).mono fun m hm ↦
      (hP.eq_symm m _ hm).symm)
  · have hyL : y ∈ Lᶜ := fun h ↦ hy (hP.subset_source h)
    exact hq.congr' ((hq.eventually (hP.isClosed.isOpen_compl.mem_nhds hyL)).mono fun m hm ↦
      (hP.eq_self m _ hm).symm)

/-- The iterates of the perturbed maps `g ∘ Φ m` tend to those of `g` along sequences of
points. -/
private theorem tendsto_iterate_comp (hP : IsChartPerturbationSeq κ L Φ ψ) {g : M → M}
    (hg : Continuous g) (j : ℕ) {q : ℕ → M} {y : M} (hq : Tendsto q atTop (𝓝 y)) :
    Tendsto (fun m ↦ (g ∘ Φ m)^[j] (q m)) atTop (𝓝 (g^[j] y)) := by
  induction j with
  | zero => simpa using hq
  | succ j ih =>
    simp only [iterate_succ_apply', comp_apply]
    exact (hg.tendsto _).comp (hP.tendsto_apply ih)

/-- If moreover the derivatives of `ψ m` are uniformly close to the identity, with closeness
`ε m < 1` tending to zero, then `ψ m` converges to the identity in `C¹` at every point. -/
private theorem tendstoCOneAt_id (hP : IsChartPerturbationSeq κ L Φ ψ) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hε₁ : ∀ m, ε m < 1)
    (h₁ : ∀ m z, ‖fderiv ℝ (ψ m) z - ContinuousLinearMap.id ℝ V‖ ≤ ε m) (z : V) :
    TendstoCOneAt ψ id z := by
  -- A derivative within `ε m < 1` of the identity is not the junk value `0`.
  refine tendstoCOneAt_id_of_norm_le hε (fun m z ↦ ?_) hP.tendsto h₁ z
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact (differentiableAt_const (ψ m 0)).congr_of_eventuallyEq
      (.of_forall fun w ↦ congrArg (ψ m) (Subsingleton.elim w 0))
  · by_contra h
    have := h₁ m z
    rw [fderiv_zero_of_not_differentiableAt h, zero_sub, norm_neg,
      ContinuousLinearMap.norm_id] at this
    linarith [hε₁ m]

/-- If `ψ m` converges to the identity in `C¹`, then, read in a chart `κ'` at `y`, the perturbations
converge to the identity in `C¹` at `κ' y`. Near a point outside `L` they are the identity; near a
point of the source of `κ` they are `ψ m` composed with the transition maps between `κ'` and
`κ`. -/
private theorem tendstoCOneAt_chart (hP : IsChartPerturbationSeq κ L Φ ψ)
    (hψ : ∀ z, TendstoCOneAt ψ id z) (hn : 1 ≤ n)
    (κ' : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {y : M} (hy : y ∈ κ'.source) :
    TendstoCOneAt (fun m ↦ κ' ∘ Φ m ∘ κ'.symm) id (κ' y) := by
  have hκ'y : κ' y ∈ κ'.target := κ'.map_source hy
  have hopen {S : Set M} (hS : IsOpen S) : IsOpen (κ'.target ∩ κ'.symm ⁻¹' S) :=
    κ'.symm.contMDiffOn.continuousOn.isOpen_inter_preimage κ'.open_target hS
  by_cases hyκ : y ∈ κ.source
  · -- Near `y` the perturbations are `ψ m` composed with the transition maps.
    have hT₁y : (κ ∘ κ'.symm) (κ' y) = κ y := by rw [comp_apply, κ'.symm_apply_apply hy]
    have hT₂ : ContDiffAt ℝ 1 (κ' ∘ κ.symm) (id ((κ ∘ κ'.symm) (κ' y))) := by
      rw [id, hT₁y]
      exact κ.contDiffAt_comp_symm hn hyκ
        ((κ'.contMDiffOn.contMDiffAt (κ'.open_source.mem_nhds hy)).of_le hn)
    have hin := TendstoCOneAt.comp (f := κ ∘ κ'.symm) (z := κ' y) (hψ _)
      (tendstoCOneAt_const (κ'.contDiffAt_comp_symm hn hy
        ((κ.contMDiffOn.contMDiffAt (κ.open_source.mem_nhds hyκ)).of_le hn)))
    refine (TendstoCOneAt.comp (f := id ∘ (κ ∘ κ'.symm)) (z := κ' y) (tendstoCOneAt_const hT₂)
      hin).congr_of_eqOn
      ((hopen κ.open_source).mem_nhds ⟨hκ'y, by rwa [mem_preimage, κ'.symm_apply_apply hy]⟩)
      (fun m w hw ↦ ?_) (fun w hw ↦ ?_)
    · simp only [comp_apply]
      rw [hP.eq_symm m _ hw.2]
    · simp only [comp_apply, id_eq]
      rw [κ.symm_apply_apply hw.2, κ'.apply_symm_apply hw.1]
  · -- Near `y`, outside `L`, the perturbations are the identity.
    have hyL : κ'.symm (κ' y) ∈ Lᶜ := by
      rw [κ'.symm_apply_apply hy]
      exact fun h ↦ hyκ (hP.subset_source h)
    refine (tendstoCOneAt_const contDiffAt_id).congr_of_eqOn
      ((hopen hP.isClosed.isOpen_compl).mem_nhds ⟨hκ'y, hyL⟩) (fun m w hw ↦ ?_) fun _ _ ↦ rfl
    simp only [comp_apply, id_eq]
    rw [hP.eq_self m _ hw.2, κ'.apply_symm_apply hw.1]

variable [IsManifold I n M] [BoundarylessManifold I M]

/-- The inductive step of `IsChartPerturbationSeq.tendstoCOneAt_iterate_comp`: from the `j`-th
iterates to the `(j + 1)`-th, through the chart at `g^[j] x`. -/
private theorem tendstoCOneAt_iterate_comp_succ (hP : IsChartPerturbationSeq κ L Φ ψ)
    (hψ : ∀ z, TendstoCOneAt ψ id z) (hn : 1 ≤ n) {g : M → M} (hg : ContMDiff I I 1 g) (x : M)
    (j : ℕ)
    (ih : TendstoCOneAt
      (fun m ↦ extChartPartialDiffeomorph I n (g^[j] x) ∘ (g ∘ Φ m)^[j] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n (g^[j] x) ∘ g^[j] ∘ (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n x x)) :
    TendstoCOneAt
      (fun m ↦ extChartPartialDiffeomorph I n (g^[j + 1] x) ∘ (g ∘ Φ m)^[j + 1] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n (g^[j + 1] x) ∘ g^[j + 1] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n x x) := by
  set c := extChartPartialDiffeomorph I n (M := M)
  set y := g^[j] x
  have hx : x ∈ (c x).source := mem_extChartPartialDiffeomorph_source_self I n x
  have hcx : c x x ∈ (c x).target := (c x).map_source hx
  have hy : y ∈ (c y).source := mem_extChartPartialDiffeomorph_source_self I n y
  have hgc := hg.continuous
  -- The fixed factor `c (g y) ∘ g ∘ (c y)⁻¹`, the perturbation factor and the `j`-th iterates.
  have hCx : (c y ∘ g^[j] ∘ (c x).symm) (c x x) = c y y := by
    rw [comp_apply, comp_apply, (c x).symm_apply_apply hx]
  have hgy : g y ∈ (c (g^[j + 1] x)).source := by
    rw [iterate_succ_apply']; exact mem_extChartPartialDiffeomorph_source_self I n _
  have hA := (c y).contDiffAt_comp_symm hn hy
    ((((c _).contMDiffOn.contMDiffAt ((c _).open_source.mem_nhds hgy)).of_le hn).comp y (hg y))
  have hB := hP.tendstoCOneAt_chart hψ hn (c y) hy
  rw [← hCx] at hB hA
  refine ((tendstoCOneAt_const hA).comp (hB.comp ih)).congr (fun u hu ↦ ?_) ?_
  · -- Near `u m` the orbit point and its perturbation both lie in the source of `c y`.
    have hp := hP.tendsto_iterate_comp hgc j (by
      simpa only [comp_def, (c x).symm_apply_apply hx] using
        ((c x).symm.continuousAt hcx).tendsto.comp hu)
    filter_upwards [hu.eventually ((c x).open_target.mem_nhds hcx),
      hp.eventually ((c y).open_source.mem_nhds hy),
      (hP.tendsto_apply hp).eventually ((c y).open_source.mem_nhds hy)] with m hum hpm hΦm
    have hcont : ContinuousAt (fun w ↦ (g ∘ Φ m)^[j] ((c x).symm w)) (u m) :=
      ((hgc.comp (hP.continuous m)).iterate j).continuousAt.comp ((c x).symm.continuousAt hum)
    filter_upwards [hcont.eventually ((c y).open_source.mem_nhds hpm),
      ((hP.continuous m).continuousAt.comp hcont).eventually
        ((c y).open_source.mem_nhds hΦm)] with w hw hw'
    simp only [comp_apply] at hw hw' ⊢
    rw [(c y).symm_apply_apply hw, (c y).symm_apply_apply hw', ← comp_apply (f := g) (g := Φ m),
      ← iterate_succ_apply' (g ∘ Φ m)]
  · have hy' : g^[j] ((c x).symm (c x x)) ∈ (c y).source := by
      rwa [(c x).symm_apply_apply hx]
    filter_upwards [((hgc.iterate j).continuousAt.comp ((c x).symm.continuousAt hcx)).eventually
      ((c y).open_source.mem_nhds hy')] with w hw
    simp only [comp_apply] at hw ⊢
    rw [(c y).symm_apply_apply hw, ← iterate_succ_apply' g]

/-- **The iterates in charts.** If `ψ m` converges to the identity in `C¹`, then, read in the
extended charts at `x` and at `g^[j] x`, the `j`-th iterates of the perturbed maps `g ∘ Φ m`
converge in `C¹` to that of `g` at the chart point of `x`. -/
private theorem tendstoCOneAt_iterate_comp (hP : IsChartPerturbationSeq κ L Φ ψ)
    (hψ : ∀ z, TendstoCOneAt ψ id z) (hn : 1 ≤ n)
    {g : M → M} (hg : ContMDiff I I 1 g) (x : M) (j : ℕ) :
    TendstoCOneAt
      (fun m ↦ extChartPartialDiffeomorph I n (g^[j] x) ∘ (g ∘ Φ m)^[j] ∘
        (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n (g^[j] x) ∘ g^[j] ∘ (extChartPartialDiffeomorph I n x).symm)
      (extChartPartialDiffeomorph I n x x) := by
  induction j with
  | zero =>
    have hcx := (extChartPartialDiffeomorph I n x).map_source
      (mem_extChartPartialDiffeomorph_source_self I n x)
    refine (tendstoCOneAt_const contDiffAt_id).congr_of_eqOn
      ((extChartPartialDiffeomorph I n x).open_target.mem_nhds hcx) (fun m w hw ↦ ?_)
      fun w hw ↦ ?_ <;>
    simp only [iterate_zero, comp_apply, id_eq,
      (extChartPartialDiffeomorph I n x).apply_symm_apply hw]
  | succ j ih => exact hP.tendstoCOneAt_iterate_comp_succ hψ hn hg x j ih

end IsChartPerturbationSeq

/-- Continuous maps `Φ m`, equal to the identity off `L` and read in the chart `κ` as `ψ m`, whose
closeness `‖ψ m z - z‖ ≤ ε m` in value tends to zero, form an `IsChartPerturbationSeq`. -/
private theorem isChartPerturbationSeq_comp {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) {Φ : ℕ → M → M} {ψ : ℕ → V → V} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hΦc : ∀ m, Continuous (Φ m))
    (hΦL : ∀ m, ∀ x ∉ L, Φ m x = x) (hΦκ : ∀ m, ∀ x ∈ κ.source, Φ m x = κ.symm (ψ m (κ x)))
    (h₀ : ∀ m z, ‖ψ m z - z‖ ≤ ε m) : IsChartPerturbationSeq κ L Φ ψ where
  isClosed := hL
  subset_source := hLκ
  continuous := hΦc
  eq_self := hΦL
  eq_symm := hΦκ
  tendsto z u hu := by
    have h : Tendsto (fun m ↦ ψ m (u m) - u m) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m ↦ h₀ m (u m)) hε
    simpa using h.add hu

/-- A property `P ε` that is antitone in `ε` (`P ε'` implies `P ε` for `ε ≤ ε'`) and holds for some
`ε > 0` holds for all small enough `ε > 0`, that is, eventually in `𝓝[>] 0`. -/
private theorem eventually_of_exists {P : ℝ → Prop} (hP : ∀ ε ε', ε ≤ ε' → P ε' → P ε)
    (h : ∃ ε > 0, P ε) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  exact hP ε ε₀ hε.2 h

/-- The closeness `1 / (m + 1) / 2` of the counterexamples tends to zero. -/
private theorem tendsto_closeness :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) / 2) atTop (𝓝 0) := by
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)

/-- The closeness `1 / (m + 1) / 2` of the counterexamples is less than one. -/
private theorem closeness_lt_one (m : ℕ) : 1 / ((m : ℝ) + 1) / 2 < 1 := by
  rw [div_lt_one two_pos]
  exact (div_le_one (by positivity)).2 (by simp) |>.trans_lt one_lt_two

/-- **The contradiction setup shared by the persistence theorems.** A property `P Φ x` of the
perturbations `Φ` carried by `κ` and of the points `x ∈ K` holds for all perturbations `ψ` small
enough in value and satisfying a condition `D ε ψ` that weakens as `ε` grows, as soon as no
sequence of perturbations `Φ m` in the sense of `IsChartPerturbationSeq`, with `D (ε m) (ψ m)` for
some `ε m < 1` tending to zero, has points `x m` at which `P` fails, converging to a point of
`K`. -/
private theorem eventually_forall_of_isChartPerturbationSeq {K : Set M} (hK : IsCompact K)
    {L : Set M} (hL : IsClosed L) (hLκ : L ⊆ κ.source) {D : ℝ → (V → V) → Prop}
    (hD : ∀ ε ε' ψ, ε ≤ ε' → D ε ψ → D ε' ψ) {P : (M → M) → M → Prop}
    (h : ∀ (Φ : ℕ → M → M) (ψ : ℕ → V → V) (ε : ℕ → ℝ) (x : ℕ → M) (x₀ : M),
      IsChartPerturbationSeq κ L Φ ψ → Tendsto ε atTop (𝓝 0) → (∀ m, ε m < 1) →
        (∀ m, D (ε m) (ψ m)) → x₀ ∈ K → Tendsto x atTop (𝓝 x₀) →
        (∀ m, ¬P (Φ m) (x m)) → False) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) → D ε ψ →
      ∀ x ∈ K, P Φ x := by
  refine eventually_of_exists (fun ε ε' hεε' hε' Φ ψ hΦc hΦL hΦκ h₀ h₁ ↦
    hε' Φ ψ hΦc hΦL hΦκ (fun z ↦ (h₀ z).trans hεε') (hD _ _ _ hεε' h₁)) ?_
  by_contra hcon
  push Not at hcon
  choose Φ ψ hΦc hΦL hΦκ h₀ h₁ x hxK hx using
    fun m : ℕ ↦ hcon (1 / ((m : ℝ) + 1) / 2) (by positivity)
  have : FirstCountableTopology H := I.isClosedEmbedding.isInducing.firstCountableTopology
  have := ChartedSpace.firstCountableTopology (H := H) (X := M)
  obtain ⟨x₀, hx₀K, φ, hφ, hxφ⟩ := hK.tendsto_subseq hxK
  have hε := tendsto_closeness.comp hφ.tendsto_atTop
  exact h _ _ _ _ x₀ (isChartPerturbationSeq_comp (Φ := fun m ↦ Φ (φ m)) (ψ := fun m ↦ ψ (φ m))
    hL hLκ hε (fun m ↦ hΦc _) (fun m ↦ hΦL _) (fun m ↦ hΦκ _) (fun m ↦ h₀ _)) hε
    (fun m ↦ closeness_lt_one _) (fun m ↦ h₁ _) hx₀K hxφ fun m ↦ hx _

variable [IsManifold I n M] [BoundarylessManifold I M]

/-- **Nondegenerate periodic points persist under perturbations in a chart.** Let `g` be a `C¹`
map of a Hausdorff boundaryless manifold `M` modelled on a finite-dimensional real space,
`K ⊆ M` compact and `k` a period such that every point `x ∈ K` with `g^[k] x = x` is a
nondegenerate fixed point of `g^[k]`. Let `κ` be a partial diffeomorphism from `M` to a normed
space `V`, such as a Darboux chart, and `L` a closed subset of its source. For all small enough
`ε > 0`, every continuous `Φ : M → M` equal to the identity outside `L` and read through `κ` as a
map `ψ` of `V` with `‖ψ z - z‖ ≤ ε` and `‖Dψ(z) - 1‖ ≤ ε` for all `z` keeps the points of `K` of
period `k` nondegenerate: every `x ∈ K` with `(g ∘ Φ)^[k] x = x` is a nondegenerate fixed point
of `(g ∘ Φ)^[k]`. -/
theorem _root_.IsCompact.eventually_forall_isNondegenerateFixedPt_iterate_comp
    [FiniteDimensional ℝ E] [T2Space M] {K : Set M} (hK : IsCompact K) {g : M → M}
    (hg : ContMDiff I I 1 g) {k : ℕ}
    (hnd : ∀ x ∈ K, IsFixedPt g^[k] x → IsNondegenerateFixedPt I g^[k] x) (hn : 1 ≤ n)
    (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) →
      ∀ x ∈ K, IsFixedPt (g ∘ Φ)^[k] x → IsNondegenerateFixedPt I (g ∘ Φ)^[k] x := by
  refine eventually_forall_of_isChartPerturbationSeq hK hL hLκ
    (D := fun ε ψ ↦ ∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε)
    (fun ε ε' ψ hεε' h₁ z ↦ (h₁ z).trans hεε') (P := fun Φ x ↦ IsFixedPt (g ∘ Φ)^[k] x →
      IsNondegenerateFixedPt I (g ∘ Φ)^[k] x) fun Φ ψ ε x x₀ hP hε hε₁ h₁ hx₀K hx hdeg ↦ ?_
  have hfix (m : ℕ) : IsFixedPt (g ∘ Φ m)^[k] (x m) := (not_imp.1 (hdeg m)).1
  -- The limit `x₀` is a fixed point of `g^[k]`.
  have hfix₀ : g^[k] x₀ = x₀ := tendsto_nhds_unique
    (hP.tendsto_iterate_comp hg.continuous k hx) (hx.congr fun m ↦ (hfix m).symm)
  -- Read in the extended chart `c` at `x₀`, the iterates converge in `C¹`.
  set c := extChartPartialDiffeomorph I n x₀
  have hx₀ : x₀ ∈ c.source := mem_extChartPartialDiffeomorph_source_self I n x₀
  have hT := hP.tendstoCOneAt_iterate_comp (hP.tendstoCOneAt_id hε hε₁ h₁) hn hg x₀ k
  rw [hfix₀] at hT
  set u : ℕ → E := fun m ↦ c (x m)
  have hu : Tendsto u atTop (𝓝 (c x₀)) := (c.continuousAt hx₀).tendsto.comp hx
  obtain ⟨hd, -, hD⟩ := hT.2 u hu
  have hdet := ((ContinuousLinearMap.continuous_det (E := E)).tendsto _).comp
    ((tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E)).sub hD)
  -- Along the sequence `det (1 - D)` vanishes, since the points `x m` are degenerate.
  have hzero : ∀ᶠ m in atTop, (ContinuousLinearMap.id ℝ E -
      fderiv ℝ (c ∘ (g ∘ Φ m)^[k] ∘ c.symm) (u m)).det = 0 := by
    filter_upwards [hd, hx.eventually (c.open_source.mem_nhds hx₀)] with m hdm hxm
    exact not_not.1 fun h ↦ (not_imp.1 (hdeg m)).2
      ((c.isNondegenerateFixedPt_iff_det_id_sub_fderiv_ne_zero (by positivity) hxm
        ((hg.continuous.comp (hP.continuous m)).iterate k).continuousAt (hfix m) hdm).2 h)
  -- In the limit `det (1 - D) = 0` at `x₀`, against its nondegeneracy.
  exact (c.isNondegenerateFixedPt_iff_det_id_sub_fderiv_ne_zero (by positivity) hx₀
    (hg.continuous.iterate k).continuousAt hfix₀ hT.1).1 (hnd x₀ hx₀K hfix₀)
    (tendsto_nhds_unique hdet (tendsto_const_nhds.congr' (hzero.mono fun m h ↦ h.symm)))

/-- **No new periodic points appear under perturbations in a chart.** Let `g` be a `C¹` map of a
Hausdorff boundaryless manifold `M` modelled on a finite-dimensional real space, `K ⊆ M` compact
and `k` a period such that every point `x ∈ K` with `g^[k] x = x` is a nondegenerate fixed point
of `g^[k]`. Let `κ` be a partial diffeomorphism from `M` to a normed space `V` and `L` a closed
subset of its source. For all small enough `ε > 0`, every continuous `Φ : M → M` equal to the
identity outside `L`, read through `κ` as a map `ψ` of `V` with `‖ψ z - z‖ ≤ ε` and
`‖Dψ(z) - 1‖ ≤ ε` for all `z`, and keeping the points of `K` of period `k` for `g` periodic of
period `k`, has no other points of period `k` in `K`. -/
theorem _root_.IsCompact.eventually_forall_fixedPoints_iterate_comp_inter_eq
    [FiniteDimensional ℝ E] [T2Space M] {K : Set M} (hK : IsCompact K) {g : M → M}
    (hg : ContMDiff I I 1 g) {k : ℕ}
    (hnd : ∀ x ∈ K, IsFixedPt g^[k] x → IsNondegenerateFixedPt I g^[k] x) (hn : 1 ≤ n)
    (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) →
      fixedPoints g^[k] ∩ K ⊆ fixedPoints (g ∘ Φ)^[k] →
      fixedPoints (g ∘ Φ)^[k] ∩ K = fixedPoints g^[k] ∩ K := by
  have key := eventually_forall_of_isChartPerturbationSeq hK hL hLκ
    (D := fun ε ψ ↦ ∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε)
    (fun ε ε' ψ hεε' h₁ z ↦ (h₁ z).trans hεε') (P := fun Φ x ↦
      fixedPoints g^[k] ∩ K ⊆ fixedPoints (g ∘ Φ)^[k] → IsFixedPt (g ∘ Φ)^[k] x →
        IsFixedPt g^[k] x) fun Φ ψ ε x x₀ hP hε hε₁ h₁ hx₀K hx hbad ↦ ?_
  · filter_upwards [key] with ε h Φ ψ hΦc hΦL hΦκ h₀ h₁ hsub
    exact Subset.antisymm (fun x hx ↦ ⟨h Φ ψ hΦc hΦL hΦκ h₀ h₁ x hx.2 hsub hx.1, hx.2⟩)
      fun x hx ↦ ⟨hsub hx, hx.2⟩
  have hsub (m : ℕ) := (not_imp.1 (hbad m)).1
  have hfix (m : ℕ) : IsFixedPt (g ∘ Φ m)^[k] (x m) := (not_imp.1 (not_imp.1 (hbad m)).2).1
  have hnot (m : ℕ) : ¬IsFixedPt g^[k] (x m) := (not_imp.1 (not_imp.1 (hbad m)).2).2
  -- The limit `x₀` is a fixed point of `g^[k]`, so it stays fixed by every `(g ∘ Φ m)^[k]`.
  have hfix₀ : g^[k] x₀ = x₀ := tendsto_nhds_unique
    (hP.tendsto_iterate_comp hg.continuous k hx) (hx.congr fun m ↦ (hfix m).symm)
  have hfix₀m (m : ℕ) : IsFixedPt (g ∘ Φ m)^[k] x₀ := hsub m ⟨hfix₀, hx₀K⟩
  -- Read in the extended chart `c` at `x₀`, the iterates converge in `C¹`, and `x₀` is
  -- nondegenerate, so near `c x₀` the only fixed point of the iterates is `c x₀`.
  set c := extChartPartialDiffeomorph I n x₀
  have hx₀ : x₀ ∈ c.source := mem_extChartPartialDiffeomorph_source_self I n x₀
  have hT := hP.tendstoCOneAt_iterate_comp (hP.tendstoCOneAt_id hε hε₁ h₁) hn hg x₀ k
  rw [hfix₀] at hT
  have hdet := (c.isNondegenerateFixedPt_iff_det_id_sub_fderiv_ne_zero (by positivity) hx₀
    (hg.continuous.iterate k).continuousAt hfix₀ hT.1).1 (hnd x₀ hx₀K hfix₀)
  have hxs := hx.eventually (c.open_source.mem_nhds hx₀)
  have hz (m : ℕ) : (c ∘ (g ∘ Φ m)^[k] ∘ c.symm) (c x₀) = c x₀ := by
    simp only [comp_apply, c.symm_apply_apply hx₀]
    rw [hfix₀m m]
  have hu : ∀ᶠ m in atTop, (c ∘ (g ∘ Φ m)^[k] ∘ c.symm) (c (x m)) = c (x m) :=
    hxs.mono fun m hxm ↦ by
      simp only [comp_apply, c.symm_apply_apply hxm]
      rw [hfix m]
  obtain ⟨m, hum, hxm⟩ := ((hT.eventually_eq_of_isFixedPt hdet
    ((c.continuousAt hx₀).tendsto.comp hx) (.of_forall hz) hu).and hxs).exists
  -- So `x m = x₀`, which is fixed by `g^[k]`.
  have hxeq : x m = x₀ := by
    rw [← c.symm_apply_apply hxm, ← c.symm_apply_apply hx₀]
    exact congrArg c.symm hum
  exact hnot m (hxeq ▸ hfix₀)

omit [IsManifold I n M] [BoundarylessManifold I M] in
/-- **Absence of periodic points persists under perturbations in a chart.** Let `g` be a
continuous map of a Hausdorff charted space `M`, `K ⊆ M` compact and `k` a period such that no
point of `K` is fixed by `g^[k]`. Let `κ` be a partial diffeomorphism from `M` to a normed space
`V` and `L` a closed subset of its source. For all small enough `ε > 0`, no continuous
`Φ : M → M` equal to the identity outside `L` and read through `κ` as a map `ψ` of `V` with
`‖ψ z - z‖ ≤ ε` for all `z` creates a point of `K` fixed by `(g ∘ Φ)^[k]`. -/
theorem _root_.IsCompact.eventually_forall_not_isFixedPt_iterate_comp [T2Space M] {K : Set M}
    (hK : IsCompact K) {g : M → M} (hg : Continuous g) {k : ℕ}
    (hK₀ : ∀ x ∈ K, ¬IsFixedPt g^[k] x) (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M}
    (hL : IsClosed L) (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      ∀ x ∈ K, ¬IsFixedPt (g ∘ Φ)^[k] x := by
  refine (eventually_forall_of_isChartPerturbationSeq hK hL hLκ (D := fun _ _ ↦ True)
    (fun _ _ _ _ _ ↦ trivial) (P := fun Φ x ↦ ¬IsFixedPt (g ∘ Φ)^[k] x)
    fun Φ ψ ε x x₀ hP _ _ _ hx₀K hx hfix ↦ ?_).mono
    fun ε h Φ ψ hΦc hΦL hΦκ h₀ ↦ h Φ ψ hΦc hΦL hΦκ h₀ trivial
  exact hK₀ x₀ hx₀K (tendsto_nhds_unique (hP.tendsto_iterate_comp hg k hx)
    (hx.congr fun m ↦ (not_not.1 (hfix m)).symm))

omit [IsManifold I n M] [BoundarylessManifold I M] in
/-- **Mapping a compact set into an open set persists under perturbations in a chart.** Let `g`
be a continuous map of a charted space `M`, `K ⊆ M` compact and `O ⊆ M` open with
`g^[j] '' K ⊆ O`. Let `κ` be a partial diffeomorphism from `M` to a normed space `V` and `L` a
closed subset of its source. For all small enough `ε > 0`, every continuous `Φ : M → M` equal to
the identity outside `L` and read through `κ` as a map `ψ` of `V` with `‖ψ z - z‖ ≤ ε` for all
`z` keeps `(g ∘ Φ)^[j] '' K ⊆ O`. -/
theorem _root_.IsCompact.eventually_forall_mapsTo_iterate_comp {K : Set M} (hK : IsCompact K)
    {g : M → M} (hg : Continuous g) {j : ℕ} {O : Set M} (hO : IsOpen O) (hKO : MapsTo g^[j] K O)
    (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      MapsTo (g ∘ Φ)^[j] K O := by
  refine (eventually_forall_of_isChartPerturbationSeq hK hL hLκ (D := fun _ _ ↦ True)
    (fun _ _ _ _ _ ↦ trivial) (P := fun Φ x ↦ (g ∘ Φ)^[j] x ∈ O)
    fun Φ ψ ε x x₀ hP _ _ _ hx₀K hx hxO ↦ ?_).mono
    fun ε h Φ ψ hΦc hΦL hΦκ h₀ ↦ h Φ ψ hΦc hΦL hΦκ h₀ trivial
  obtain ⟨m, hm⟩ := ((hP.tendsto_iterate_comp hg j hx).eventually
    (hO.mem_nhds (hKO hx₀K))).exists
  exact hxO m hm

omit [IsManifold I n M] [BoundarylessManifold I M] in
/-- **Perturbations in a chart converge in the compact-open topology.** Let `g` be a continuous
self-map of `M`, `k` a period, `κ` a partial diffeomorphism from `M` to a normed space `V` and `L`
a closed subset of its source. Every neighbourhood of `g^[k]` in the compact-open topology contains,
for all small enough `ε > 0`, the iterate `(g ∘ Φ)^[k]` of every perturbation by a continuous
`Φ : M → M` equal to the identity outside `L` and read through `κ` as a map `ψ` of `V` with
`‖ψ z - z‖ ≤ ε` for all `z`. -/
theorem _root_.Continuous.eventually_forall_mk_iterate_comp_mem {g : M → M} (hg : Continuous g)
    (k : ℕ) {N : Set C(M, M)} (hN : N ∈ 𝓝 (⟨g^[k], hg.iterate k⟩ : C(M, M)))
    (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V) (hΦ : Continuous Φ), (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      (⟨(g ∘ Φ)^[k], (hg.comp hΦ).iterate k⟩ : C(M, M)) ∈ N := by
  -- The perturbations of size `ε`, recorded with `ε`, along the filter `ε → 0⁺`.
  let α := {p : ℝ × (M → M) × (V → V) // Continuous p.2.1 ∧ (∀ x ∉ L, p.2.1 x = x) ∧
    (∀ x ∈ κ.source, p.2.1 x = κ.symm (p.2.2 (κ x))) ∧ ∀ z, ‖p.2.2 z - z‖ ≤ p.1}
  let f : α → C(M, M) := fun p ↦ ⟨(g ∘ p.val.2.1)^[k], (hg.comp p.property.1).iterate k⟩
  have hf : Tendsto f (comap (fun p : α ↦ p.val.1) (𝓝[>] 0)) (𝓝 ⟨g^[k], hg.iterate k⟩) := by
    -- In the compact-open topology this is the persistence of `MapsTo g^[k] K O`.
    refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO ↦ ?_
    refine ((hK.eventually_forall_mapsTo_iterate_comp hg hO hKO κ hL hLκ).comap
      (fun p : α ↦ p.val.1)).mono fun p h ↦ ?_
    obtain ⟨hΦ, hΦL, hΦκ, h₀⟩ := p.property
    exact h _ _ hΦ hΦL hΦκ h₀
  have hev := eventually_comap.1 (hf hN)
  filter_upwards [hev] with ε hε Φ ψ hΦ hΦL hΦκ h₀
  exact hε ⟨(ε, Φ, ψ), hΦ, hΦL, hΦκ, h₀⟩ rfl

end Chart

/-! ### Properties stable under perturbations in charts -/

section Stable

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A property `P` of self-maps of `M` is *stable under perturbations in charts into `V`* when it
survives every small enough perturbation carried by a smooth partial diffeomorphism
`κ : M → V`, at every `C¹` map having it. Explicitly: for every `C¹` map `g` with `P g`, every
such `κ` and every closed subset `L` of its source, for all small enough `ε > 0`, the property
`P (g ∘ Φ)` holds for every continuous `Φ : M → M` equal to the identity outside `L` and read
through `κ` as a map `ψ` of `V` with `‖ψ z - z‖ ≤ ε` and `‖Dψ(z) - 1‖ ≤ ε` for all `z`.

Nondegeneracy of the points of a given period in a compact set, absence of such points, and an
iterate mapping a compact set into an open set are examples
(`TauCeti.isStableUnderChartPerturbation_forall_isNondegenerateFixedPt`,
`TauCeti.isStableUnderChartPerturbation_forall_not_isFixedPt`,
`TauCeti.isStableUnderChartPerturbation_mapsTo_iterate`). -/
def IsStableUnderChartPerturbation (P : (M → M) → Prop) : Prop :=
  ∀ g : M → M, ContMDiff I I 1 g → P g → ∀ (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (L : Set M),
    IsClosed L → L ⊆ κ.source → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V),
      Continuous Φ → (∀ x ∉ L, Φ x = x) → (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) →
      (∀ z, ‖ψ z - z‖ ≤ ε) → (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) →
      P (g ∘ Φ)

variable {I V}

/-- The defining property of `TauCeti.IsStableUnderChartPerturbation`. -/
theorem isStableUnderChartPerturbation_iff {P : (M → M) → Prop} :
    IsStableUnderChartPerturbation I V P ↔
      ∀ g : M → M, ContMDiff I I 1 g → P g → ∀ (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
        (L : Set M), IsClosed L → L ⊆ κ.source → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V),
          Continuous Φ → (∀ x ∉ L, Φ x = x) → (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) →
          (∀ z, ‖ψ z - z‖ ≤ ε) → (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) →
          P (g ∘ Φ) :=
  Iff.rfl

/-- A property stable under perturbations in charts, at a `C¹` map `g` having it, survives every
small enough perturbation of `g` in a chart `κ` that is the identity outside a closed subset `L` of
its source. -/
theorem IsStableUnderChartPerturbation.eventually {P : (M → M) → Prop}
    (hP : IsStableUnderChartPerturbation I V P) {g : M → M} (hg : ContMDiff I I 1 g) (hPg : P g)
    (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {L : Set M} (hL : IsClosed L) (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V), Continuous Φ → (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) → P (g ∘ Φ) :=
  hP g hg hPg κ L hL hLκ

/-- A constant property, such as `True`, is stable under perturbations in charts. -/
theorem isStableUnderChartPerturbation_const (p : Prop) :
    IsStableUnderChartPerturbation I V fun _ : M → M ↦ p :=
  fun _ _ hp _ _ _ _ ↦ Eventually.of_forall fun _ _ _ _ _ _ _ _ ↦ hp

/-- Stability under perturbations in charts is preserved by conjunction. -/
theorem IsStableUnderChartPerturbation.and {P Q : (M → M) → Prop}
    (hP : IsStableUnderChartPerturbation I V P) (hQ : IsStableUnderChartPerturbation I V Q) :
    IsStableUnderChartPerturbation I V fun g ↦ P g ∧ Q g :=
  fun g hg hPQ κ L hL hLκ ↦ (hP g hg hPQ.1 κ L hL hLκ).and (hQ g hg hPQ.2 κ L hL hLκ) |>.mono
    fun _ h Φ ψ hΦc hΦL hΦκ h₀ h₁ ↦
      ⟨h.1 Φ ψ hΦc hΦL hΦκ h₀ h₁, h.2 Φ ψ hΦc hΦL hΦκ h₀ h₁⟩

/-- Stability under perturbations in charts is preserved by finite conjunctions. -/
theorem isStableUnderChartPerturbation_forall_mem_finset {ι : Type*} {s : Finset ι}
    {P : ι → (M → M) → Prop} (hP : ∀ i ∈ s, IsStableUnderChartPerturbation I V (P i)) :
    IsStableUnderChartPerturbation I V fun g ↦ ∀ i ∈ s, P i g :=
  fun g hg hPg κ L hL hLκ ↦ (eventually_all_finset s).2 (fun i hi ↦ hP i hi g hg (hPg i hi) κ L hL
    hLκ) |>.mono fun _ h Φ ψ hΦc hΦL hΦκ h₀ h₁ i hi ↦ h i hi Φ ψ hΦc hΦL hΦκ h₀ h₁

/-- An iterate mapping a compact set into an open set is a property stable under perturbations in
charts. -/
theorem isStableUnderChartPerturbation_mapsTo_iterate {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (j : ℕ) :
    IsStableUnderChartPerturbation I V fun g ↦ MapsTo g^[j] K O :=
  fun _ hg hKO κ _ hL hLκ ↦ (hK.eventually_forall_mapsTo_iterate_comp hg.continuous hO hKO κ hL
    hLκ).mono fun _ h Φ ψ hΦc hΦL hΦκ h₀ _ ↦ h Φ ψ hΦc hΦL hΦκ h₀

/-- Having no point of period `k` in a compact set is a property stable under perturbations in
charts. -/
theorem isStableUnderChartPerturbation_forall_not_isFixedPt [T2Space M] {K : Set M}
    (hK : IsCompact K) (k : ℕ) :
    IsStableUnderChartPerturbation I V fun g ↦ ∀ x ∈ K, ¬IsFixedPt g^[k] x :=
  fun _ hg hK₀ κ _ hL hLκ ↦ (hK.eventually_forall_not_isFixedPt_iterate_comp hg.continuous hK₀ κ hL
    hLκ).mono fun _ h Φ ψ hΦc hΦL hΦκ h₀ _ ↦ h Φ ψ hΦc hΦL hΦκ h₀

/-- On a Hausdorff boundaryless manifold modelled on a finite-dimensional space, nondegeneracy of
the points of period `k` in a compact set is a property stable under perturbations in charts. -/
theorem isStableUnderChartPerturbation_forall_isNondegenerateFixedPt [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {K : Set M} (hK : IsCompact K)
    (k : ℕ) :
    IsStableUnderChartPerturbation I V fun g ↦
      ∀ x ∈ K, IsFixedPt g^[k] x → IsNondegenerateFixedPt I g^[k] x :=
  fun _ hg hnd κ _ hL hLκ ↦
    hK.eventually_forall_isNondegenerateFixedPt_iterate_comp hg hnd (by simp) κ hL hLκ

/-- A property `P` is stable under perturbations in charts as soon as every `C¹` map `g` with
`P g` has a property `Q` stable under perturbations in charts, with `Q g`, that implies `P`. -/
theorem IsStableUnderChartPerturbation.of_forall_exists {P : (M → M) → Prop}
    (h : ∀ g : M → M, ContMDiff I I 1 g → P g → ∃ Q : (M → M) → Prop,
      IsStableUnderChartPerturbation I V Q ∧ Q g ∧ ∀ g', Q g' → P g') :
    IsStableUnderChartPerturbation I V P := fun g hg hPg κ L hL hLκ ↦ by
  obtain ⟨Q, hQ, hQg, hQP⟩ := h g hg hPg
  exact (hQ.eventually hg hQg κ hL hLκ).mono fun _ h' Φ ψ hΦc hΦL hΦκ h₀ h₁ ↦
    hQP _ (h' Φ ψ hΦc hΦL hΦκ h₀ h₁)

variable (I) in
/-- The periodic orbits of period at most `n` through `K` are **nondegenerate in all their covers
up to period `N`**: every point `x ∈ K` fixed by some `g^[j]`, `1 ≤ j ≤ n`, is a nondegenerate
fixed point of every iterate `g^[k]`, `1 ≤ k ≤ N`, that fixes it. This is the invariant of
Robinson's induction over the periods up to the cutoff `N`. -/
def IsNondegenerateCoversUpToPeriod (g : M → M) (K : Set M) (N n : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ K, IsFixedPt g^[k] x → (∃ j ∈ Finset.Icc 1 n, IsFixedPt g^[j] x) →
    IsNondegenerateFixedPt I g^[k] x

/-- The defining property of `TauCeti.IsNondegenerateCoversUpToPeriod`. -/
theorem isNondegenerateCoversUpToPeriod_iff {g : M → M} {K : Set M} {N n : ℕ} :
    IsNondegenerateCoversUpToPeriod I g K N n ↔
      ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ K, IsFixedPt g^[k] x →
        (∃ j ∈ Finset.Icc 1 n, IsFixedPt g^[j] x) → IsNondegenerateFixedPt I g^[k] x :=
  Iff.rfl

/-- The covers of the orbits of period at most `0` are vacuously nondegenerate. -/
@[simp]
theorem isNondegenerateCoversUpToPeriod_zero (g : M → M) (K : Set M) (N : ℕ) :
    IsNondegenerateCoversUpToPeriod I g K N 0 := by
  rintro k - x - - ⟨j, hj, -⟩
  simp at hj

/-- The successor step of `TauCeti.IsNondegenerateCoversUpToPeriod`: if the orbits of period at
most `n` through `K` are nondegenerate in all their covers up to period `N`, and so are the orbits
of least period `n + 1`, then so are the orbits of period at most `n + 1`. A point of `K` of
period at most `n + 1` but of no period at most `n` has least period `n + 1`, so its periods are
the multiples of `n + 1`. -/
theorem isNondegenerateCoversUpToPeriod_succ {g : M → M} {K : Set M} {N n : ℕ}
    (hP : IsNondegenerateCoversUpToPeriod I g K N n)
    (hcov : ∀ x ∈ K, IsFixedPt g^[n + 1] x → (∀ j ∈ Finset.Icc 1 n, ¬IsFixedPt g^[j] x) →
      ∀ m ≠ 0, (n + 1) * m ≤ N → IsNondegenerateFixedPt I g^[(n + 1) * m] x) :
    IsNondegenerateCoversUpToPeriod I g K N (n + 1) := by
  rw [isNondegenerateCoversUpToPeriod_iff] at hP ⊢
  rintro k hk x hxK hfix ⟨j, hj, hjx⟩
  by_cases hsmall : ∃ j ∈ Finset.Icc 1 n, IsFixedPt g^[j] x
  · exact hP k hk x hxK hfix hsmall
  simp only [not_exists, not_and] at hsmall
  obtain rfl : j = n + 1 := by
    rw [Finset.mem_Icc] at hj
    by_contra hne
    exact hsmall j (Finset.mem_Icc.2 ⟨hj.1, by omega⟩) hjx
  -- The least period of `x` is `n + 1`, so `k` is a multiple of it.
  have hmp : minimalPeriod g x = n + 1 := by
    have hpos : 0 < minimalPeriod g x := IsPeriodicPt.minimalPeriod_pos (n := n + 1) n.succ_pos hjx
    have hle : minimalPeriod g x ≤ n + 1 :=
      Nat.le_of_dvd n.succ_pos (IsPeriodicPt.minimalPeriod_dvd (n := n + 1) hjx)
    by_contra hne
    exact hsmall _ (Finset.mem_Icc.2 ⟨hpos, by omega⟩) (isPeriodicPt_minimalPeriod g x)
  obtain ⟨m, rfl⟩ : n + 1 ∣ k := hmp ▸ IsPeriodicPt.minimalPeriod_dvd (n := k) hfix
  exact hcov x hxK hjx hsmall m (by rintro rfl; simp at hk) (Finset.mem_Icc.1 hk).2

/-- **Nondegeneracy of the covers of short orbits is stable under perturbations in charts.** On a
Hausdorff boundaryless manifold modelled on a finite-dimensional space, let `K` be compact and
`n, N` periods. The property `TauCeti.IsNondegenerateCoversUpToPeriod`, that every point `x ∈ K`
fixed by some `g^[j]`, `1 ≤ j ≤ n`, is a nondegenerate fixed point of every `g^[k]`, `1 ≤ k ≤ N`,
that fixes it, is stable under perturbations in charts: the periodic orbits of period at most `n`
through `K` stay nondegenerate in all their covers of period at most `N`.

At a map `g` with this property, the points of `K` of period at most `n` are isolated among the
points of period at most `N`. Small compact neighbourhoods of finitely many of them, on which
the only points of period at most `N` are their centres, cover them. On these neighbourhoods the
points of every period `k ≤ N` stay nondegenerate, and on the rest of `K` no point of period at
most `n` appears. -/
theorem isStableUnderChartPerturbation_isNondegenerateCoversUpToPeriod
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {K : Set M}
    (hK : IsCompact K) (N n : ℕ) :
    IsStableUnderChartPerturbation I V (IsNondegenerateCoversUpToPeriod I · K N n) := by
  refine .of_forall_exists fun g hg hnd ↦ ?_
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  -- The points `F` of `K` of period at most `n`.
  set F := ⋃ j ∈ Finset.Icc 1 n, fixedPoints g^[j] ∩ K
  have hF : IsCompact F := (Finset.Icc 1 n).finite_toSet.isCompact_biUnion fun j _ ↦
    hK.inter_left (isClosed_fixedPoints (hg.continuous.iterate j))
  -- Each of them has a compact neighbourhood with no other point of period at most `N`.
  have hloc (x : M) (hx : x ∈ F) : ∃ B ∈ 𝓝 x, IsCompact B ∧
      ∀ y ∈ B, ∀ k ∈ Finset.Icc 1 N, IsFixedPt g^[k] y → y = x := by
    have hev : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.Icc 1 N, IsFixedPt g^[k] y → y = x := by
      refine (eventually_all_finset _).2 fun k hk ↦ ?_
      by_cases hxk : IsFixedPt g^[k] x
      · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 hx
        have hiso := (hnd k hk x hjx.2 hxk ⟨j, hj, hjx.1⟩).eventually_not_isFixedPt
        rw [eventually_nhdsWithin_iff] at hiso
        exact hiso.mono fun y hy hyfix ↦ by_contra fun hne ↦ hy hne hyfix
      · exact eventually_of_mem
          ((isClosed_fixedPoints (hg.continuous.iterate k)).isOpen_compl.mem_nhds hxk)
          fun y hy hyfix ↦ absurd hyfix hy
    obtain ⟨B, hBn, hBsub, hB⟩ := local_compact_nhds hev
    exact ⟨B, hBn, hB, hBsub⟩
  choose! B hBn hB hBx using hloc
  obtain ⟨t, htF, hFt⟩ := hF.elim_nhds_subcover (fun x ↦ interior (B x))
    fun x hx ↦ interior_mem_nhds.2 (hBn x hx)
  -- Off the interiors of the `B x`, `x ∈ t`, the set `K` has no point of period at most `n`.
  set D := K \ ⋃ x ∈ t, interior (B x)
  have hD : IsCompact D := hK.diff (isOpen_biUnion fun _ _ ↦ isOpen_interior)
  refine ⟨fun g' ↦ (∀ x ∈ t, ∀ k ∈ Finset.Icc 1 N, ∀ y ∈ B x, IsFixedPt g'^[k] y →
      IsNondegenerateFixedPt I g'^[k] y) ∧ ∀ j ∈ Finset.Icc 1 n, ∀ y ∈ D, ¬IsFixedPt g'^[j] y,
    (isStableUnderChartPerturbation_forall_mem_finset fun x hx ↦
      isStableUnderChartPerturbation_forall_mem_finset fun k _ ↦
        isStableUnderChartPerturbation_forall_isNondegenerateFixedPt (hB x (htF x hx)) k).and
      (isStableUnderChartPerturbation_forall_mem_finset fun j _ ↦
        isStableUnderChartPerturbation_forall_not_isFixedPt hD j), ⟨?_, ?_⟩, ?_⟩
  · intro x hx k hk y hy hyfix
    have hyx := hBx x (htF x hx) y hy k hk hyfix
    subst hyx
    obtain ⟨j, hj, hjy⟩ := mem_iUnion₂.1 (htF y hx)
    exact hnd k hk y hjy.2 hyfix ⟨j, hj, hjy.1⟩
  · intro j hj y hy hyfix
    exact hy.2 (hFt (mem_iUnion₂.2 ⟨j, hj, hyfix, hy.1⟩))
  · rintro g' ⟨h₁, h₂⟩ k hk x hxK hfix ⟨j, hj, hjx⟩
    by_cases hxB : x ∈ ⋃ z ∈ t, interior (B z)
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxB
      exact h₁ z hz k hk x (interior_subset hxz) hfix
    · exact absurd hjx (h₂ j hj x ⟨hxK, hxB⟩)

end Stable

end TauCeti
