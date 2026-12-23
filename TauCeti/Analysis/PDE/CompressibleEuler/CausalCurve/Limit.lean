/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Limits of causal curves

Let `κ = (c, v)` be a continuous cone field on a set `D ⊆ ℝ × E`, with `E` finite-dimensional.
Causal curves with graph in a compact set are equi-Lipschitz, so by the Arzelà–Ascoli theorem a
sequence of them has a convergent subsequence, and by the integral characterisation the limit is
causal. For a locally closed `D` this extends to past causal curves `x m` on `[a m, (p m).1]` which
end at points `p m` converging in `D`, without a common compact set. Then the limit curve may fail
to reach the limit `a` of the starting times, and in this case it is past-inextendible in `D`.

The curves `x m` are defined on different intervals, so convergence to `y` at a time `s` means that
`x m (u m) → y s` for all times `u m` in the interval of `x m` with `u m → s`.

## Main results

* `TauCeti.CompressibleEuler.isCausalCurve_of_tendsto`: a limit of causal curves in a compact set,
  on intervals with convergent ends, is causal.
* `TauCeti.CompressibleEuler.exists_strictMono_tendstoUniformlyOn_of_isCausalCurve`: a sequence of
  causal curves on `[a, b]` in a compact set has a subsequence converging uniformly to a causal
  curve.
* `TauCeti.CompressibleEuler.exists_strictMono_tendsto_of_isPastCausalCurve`: the limit curve
  theorem for past causal curves with convergent end points and starting times.

## References

* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), §2.11: limit curve
  theorems for causal curves of a spacetime.
* Piotr T. Chruściel, *Elements of causality theory* (arXiv:1110.6706), §2.6: accumulation curves.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E]

section Integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a continuous function on a compact set along convergent curves in this set, over
intervals with convergent ends, converges. -/
private theorem tendsto_integral_comp_curve {K : Set (ℝ × E)} (hK : IsCompact K) {f : ℝ × E → F}
    (hf : ContinuousOn f K) {a b : ℕ → ℝ} {α β : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (hb : Tendsto b atTop (𝓝 β)) (hab : ∀ m, a m ≤ b m) {x : ℕ → ℝ → E} {y : ℝ → E}
    (hx : ∀ m, ContinuousOn (x m) (Icc (a m) (b m)))
    (hxK : ∀ m, ∀ t ∈ Icc (a m) (b m), (t, x m t) ∈ K)
    (hyK : ∀ t ∈ Icc α β, (t, y t) ∈ K)
    (hxy : ∀ t ∈ Ioo α β, Tendsto (fun m ↦ x m t) atTop (𝓝 (y t))) :
    Tendsto (fun m ↦ ∫ r in a m..b m, f (r, x m r)) atTop (𝓝 (∫ r in α..β, f (r, y r))) := by
  have hαβ : α ≤ β := le_of_tendsto_of_tendsto' ha hb hab
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨A, hA⟩ := ha.bddBelow_range
  obtain ⟨B, hB⟩ := hb.bddAbove_range
  simp only [intervalIntegral.integral_of_le (hab _), intervalIntegral.integral_of_le hαβ,
    ← integral_indicator measurableSet_Ioc]
  refine tendsto_integral_of_dominated_convergence ((Icc A B).indicator fun _ ↦ C) (fun m ↦ ?_)
    ((integrable_indicator_iff measurableSet_Icc).2 (by simp)) (fun m ↦ ae_of_all _ fun r ↦ ?_) ?_
  · refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 ?_
    have h : ContinuousOn (fun r ↦ f (r, x m r)) (Icc (a m) (b m)) :=
      hf.comp (continuousOn_id.prodMk (hx m)) (hxK m)
    exact (h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · by_cases hr : r ∈ Ioc (a m) (b m)
    · have hAB : r ∈ Icc A B :=
        ⟨(hA (mem_range_self m)).trans hr.1.le, hr.2.trans (hB (mem_range_self m))⟩
      rw [indicator_of_mem hr, indicator_of_mem hAB]
      exact hC _ (hxK m r (Ioc_subset_Icc_self hr))
    · rw [indicator_of_notMem hr, norm_zero]
      refine indicator_nonneg (fun _ _ ↦ ?_) r
      exact (norm_nonneg _).trans (hC _ (hyK α ⟨le_rfl, hαβ⟩))
  · filter_upwards [Measure.ae_ne volume α, Measure.ae_ne volume β] with r hrα hrβ
    by_cases hr : r ∈ Ioo α β
    · have hev : ∀ᶠ m in atTop, r ∈ Ioc (a m) (b m) :=
        ((ha.eventually_lt_const hr.1).and (hb.eventually_const_lt hr.2)).mono
          fun m hm ↦ ⟨hm.1, hm.2.le⟩
      rw [indicator_of_mem (Ioo_subset_Ioc_self hr)]
      have hlim : Tendsto (fun m ↦ (r, x m r)) atTop (𝓝[K] (r, y r)) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (hxy r hr),
          hev.mono fun m hm ↦ hxK m r (Ioc_subset_Icc_self hm)⟩
      exact ((hf _ (hyK r (Ioo_subset_Icc_self hr))).tendsto.comp hlim).congr'
        (hev.mono fun m hm ↦ (indicator_of_mem hm _).symm)
    · have hr' : r ∉ Ioc α β := fun h ↦ hr ⟨h.1, lt_of_le_of_ne h.2 hrβ⟩
      rw [indicator_of_notMem hr']
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ m in atTop, r ∉ Ioc (a m) (b m) := by
        rcases lt_or_gt_of_ne hrα with h | h
        · exact (ha.eventually_const_lt h).mono fun m hm hm' ↦ hm.not_gt hm'.1
        · have hβr : β < r := lt_of_not_ge fun h' ↦ hr' ⟨h, h'⟩
          exact (hb.eventually_lt_const hβr).mono fun m hm hm' ↦ hm.not_ge hm'.2
      exact hev.mono fun m hm ↦ (indicator_of_notMem hm _).symm

end Integral

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : ℝ × E → ℝ × E} {D K : Set (ℝ × E)}

/-! ### Limits in a compact set -/

/-- **Limits of causal curves are causal.** Let the cone field be continuous on the compact set `K`,
and let `x m` be causal curves in `K` on intervals `[a m, b m]` whose ends converge to `α` and `β`.
If `x m (u m) → y s` whenever `u m ∈ [a m, b m]` and `u m → s ∈ [α, β]`, then `y` is a causal curve
in `K` on `[α, β]`. -/
theorem isCausalCurve_of_tendsto (hK : IsCompact K) (hκ : ContinuousOn κ K) {a b : ℕ → ℝ}
    {α β : ℝ} (ha : Tendsto a atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 β)) (hab : ∀ m, a m ≤ b m)
    {x : ℕ → ℝ → E} (hx : ∀ m, IsCausalCurve κ K (Icc (a m) (b m)) (x m)) {y : ℝ → E}
    (hy : ∀ s ∈ Icc α β, ∀ u : ℕ → ℝ, (∀ m, u m ∈ Icc (a m) (b m)) → Tendsto u atTop (𝓝 s) →
      Tendsto (fun m ↦ x m (u m)) atTop (𝓝 (y s))) : IsCausalCurve κ K (Icc α β) y := by
  have := FiniteDimensional.completeSpace ℝ E
  -- Each time `s` of the limit is the limit of the times `u s m` of the curves.
  set u : ℝ → ℕ → ℝ := fun s m ↦ max (a m) (min (b m) s)
  have hu (s : ℝ) (m : ℕ) : u s m ∈ Icc (a m) (b m) :=
    ⟨le_max_left _ _, max_le (hab m) (min_le_left _ _)⟩
  have hut (s : ℝ) (hs : s ∈ Icc α β) : Tendsto (u s) atTop (𝓝 s) := by
    have h := ha.max (hb.min (tendsto_const_nhds (x := s)))
    rwa [min_eq_right hs.2, max_eq_right hs.1] at h
  have hlim (s : ℝ) (hs : s ∈ Icc α β) := hy s hs (u s) (hu s) (hut s hs)
  have hyK (s : ℝ) (hs : s ∈ Icc α β) : (s, y s) ∈ K :=
    hK.isClosed.mem_of_tendsto ((hut s hs).prodMk_nhds (hlim s hs))
      (.of_forall fun m ↦ (hx m).mem _ (hu s m))
  refine (isCausalCurve_iff_norm_sub_sub_integral_le hκ ordConnected_Icc hyK).2
    fun s hs t ht hst ↦ ?_
  have hmono (m : ℕ) : u s m ≤ u t m := max_le_max le_rfl (min_le_min le_rfl hst)
  have hsub (m : ℕ) : Icc (u s m) (u t m) ⊆ Icc (a m) (b m) := Icc_subset_Icc (hu s m).1 (hu t m).2
  have hsub' : Icc s t ⊆ Icc α β := Icc_subset_Icc hs.1 ht.2
  have hpt (r : ℝ) (hr : r ∈ Ioo s t) : Tendsto (fun m ↦ x m r) atTop (𝓝 (y r)) := by
    refine (hlim r (hsub' (Ioo_subset_Icc_self hr))).congr' ?_
    filter_upwards [ha.eventually_lt_const (hs.1.trans_lt hr.1),
      hb.eventually_const_lt (hr.2.trans_le ht.2)] with m h₁ h₂
    simp only [u, min_eq_right h₂.le, max_eq_right h₁.le]
  -- The integral inequalities pass to the limit.
  have hcont (m : ℕ) := (hx m).continuousOn.mono (hsub m)
  have hmem (m : ℕ) (r : ℝ) (hr : r ∈ Icc (u s m) (u t m)) := (hx m).mem r (hsub m hr)
  have hmem' (r : ℝ) (hr : r ∈ Icc s t) := hyK r (hsub' hr)
  exact le_of_tendsto_of_tendsto' (((hlim t ht).sub (hlim s hs)).sub (tendsto_integral_comp_curve hK
      hκ.snd (hut s hs) (hut t ht) hmono hcont hmem hmem' hpt)).norm
    (tendsto_integral_comp_curve hK hκ.fst (hut s hs) (hut t ht) hmono hcont hmem hmem' hpt)
    fun m ↦ (hx m).norm_sub_sub_integral_le hκ (hu s m) (hu t m) (hmono m)

/-- Let `x m` be causal curves whose restrictions to `[a j m, b j m]` lie in a compact set `K j`,
for each `j : ℕ`. Then a subsequence of the restrictions converges locally uniformly for every `j`,
after constant extension beyond the ends of the intervals. -/
private theorem exists_strictMono_tendstoLocallyUniformly {K : ℕ → Set (ℝ × E)}
    (hK : ∀ j, IsCompact (K j)) (hκ : ∀ j, ContinuousOn κ (K j)) {a b : ℕ → ℕ → ℝ}
    (hab : ∀ j m, a j m ≤ b j m) {x : ℕ → ℝ → E}
    (hx : ∀ j m, IsCausalCurve κ (K j) (Icc (a j m) (b j m)) (x m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℕ × ℝ → E, Continuous f ∧
      TendstoLocallyUniformly (fun m q ↦ x (φ m) (projIcc _ _ (hab q.1 (φ m)) q.2)) f atTop := by
  choose M hM using fun j ↦ IsCausalCurve.exists_lipschitzOnWith_of_isCompact (hK j) (hκ j)
  have hLip (j m : ℕ) : LipschitzWith (M j) fun t ↦ x m (projIcc _ _ (hab j m) t) := by
    simpa [Function.comp_def] using
      (hM j (hx j m)).to_restrict.comp (LipschitzWith.projIcc (hab j m))
  have hequi : Equicontinuous fun (m : ℕ) (q : ℕ × ℝ) ↦ x m (projIcc _ _ (hab q.1 m) q.2) := by
    rintro ⟨j, t⟩ U hU
    rw [nhds_prod_eq, nhds_discrete, pure_prod, eventually_map]
    exact (LipschitzWith.uniformEquicontinuous _ (M j) (hLip j)).equicontinuous t U hU
  obtain ⟨f, φ, hφ, hf⟩ := ArzelaAscoli.exists_strictMono_tendsto
    (f := fun m ↦ (⟨_, hequi.continuous m⟩ : C(ℕ × ℝ, E))) hequi fun q ↦
      ⟨Prod.snd '' K q.1, (hK q.1).image continuous_snd, fun m ↦
        ⟨_, (hx q.1 m).mem _ (projIcc _ _ (hab q.1 m) q.2).property, rfl⟩⟩
  exact ⟨φ, hφ, f, f.continuous, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hf⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Convergence along the times of the curves, from locally uniform convergence of their constant
extensions. -/
private theorem tendsto_apply_of_tendstoLocallyUniformly {a b : ℕ → ℕ → ℝ}
    {hab : ∀ j m, a j m ≤ b j m} {x : ℕ → ℝ → E} {f : ℕ × ℝ → E} (hf : Continuous f)
    (h : TendstoLocallyUniformly (fun m q ↦ x m (projIcc _ _ (hab q.1 m) q.2)) f atTop) {j : ℕ}
    {s : ℝ} {u : ℕ → ℝ} (hu : ∀ᶠ m in atTop, u m ∈ Icc (a j m) (b j m))
    (hus : Tendsto u atTop (𝓝 s)) : Tendsto (fun m ↦ x m (u m)) atTop (𝓝 (f (j, s))) := by
  refine (h.tendsto_comp hf.continuousAt (tendsto_const_nhds.prodMk_nhds hus)).congr' ?_
  exact hu.mono fun m hm ↦ congrArg (fun t : Icc _ _ ↦ x m t) (projIcc_of_mem (hab j m) hm)

/-- **Compactness of causal curves in a compact set.** Let the cone field be continuous on the
compact set `K`. Every sequence of causal curves in `K` on a common interval `[a, b]` has a
subsequence which converges uniformly to a causal curve in `K`. -/
theorem exists_strictMono_tendstoUniformlyOn_of_isCausalCurve (hK : IsCompact K)
    (hκ : ContinuousOn κ K) {a b : ℝ} {x : ℕ → ℝ → E}
    (hx : ∀ m, IsCausalCurve κ K (Icc a b) (x m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, IsCausalCurve κ K (Icc a b) y ∧
      TendstoUniformlyOn (fun m ↦ x (φ m)) y atTop (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨id, strictMono_id, x 0, hx 0, by simp [Icc_eq_empty hba.not_ge]⟩
  obtain ⟨φ, hφ, f, hf, hlim⟩ := exists_strictMono_tendstoLocallyUniformly (fun _ ↦ hK)
    (fun _ ↦ hκ) (a := fun _ _ ↦ a) (b := fun _ _ ↦ b) (fun _ _ ↦ hab) fun _ ↦ hx
  refine ⟨φ, hφ, fun t ↦ f (0, t), isCausalCurve_of_tendsto hK hκ tendsto_const_nhds
    tendsto_const_nhds (fun _ ↦ hab) (fun m ↦ hx (φ m)) fun s _ u hu hus ↦
      tendsto_apply_of_tendstoLocallyUniformly (hab := fun _ _ ↦ hab) hf hlim (.of_forall hu) hus,
    ?_⟩
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_singleton.prod isCompact_Icc)).1
      (hlim.tendstoLocallyUniformlyOn (s := {0} ×ˢ Icc a b))
  have h := (hu.comp fun t : ℝ ↦ ((0 : ℕ), t)).mono (s' := Icc a b) fun t ht ↦ ⟨rfl, ht⟩
  exact h.congr (.of_forall fun m t ht ↦ by simp [projIcc_of_mem _ ht])

/-! ### Limits in a locally closed set -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The first time from which a curve in `D` stays in the closed set `K`, given that it ends in `K`:
if it is not the starting time, then the curve is there outside every set `K'` of which `K` is a
neighbourhood within `D`. -/
private theorem exists_first_time {x : ℝ → E} {a b : ℝ} (hx : ContinuousOn x (Icc a b))
    (hab : a ≤ b) (hD : ∀ t ∈ Icc a b, (t, x t) ∈ D) (hK : IsClosed K) (hb : (b, x b) ∈ K) :
    ∃ σ ∈ Icc a b, (∀ r ∈ Icc σ b, (r, x r) ∈ K) ∧
      (∀ s ∈ Icc a b, (∀ r ∈ Icc s b, (r, x r) ∈ K) → σ ≤ s) ∧
      ∀ K' : Set (ℝ × E), (∀ q ∈ K', K ∈ 𝓝[D] q) → a < σ → (σ, x σ) ∉ K' := by
  have hgraph : ContinuousOn (fun t ↦ (t, x t)) (Icc a b) := continuousOn_id.prodMk hx
  set T : Set ℝ := {s ∈ Icc a b | ∀ r ∈ Icc s b, (r, x r) ∈ K}
  have hbT : b ∈ T := ⟨⟨hab, le_rfl⟩, fun r hr ↦ le_antisymm hr.2 hr.1 ▸ hb⟩
  have hbdd : BddBelow T := ⟨a, fun s hs ↦ hs.1.1⟩
  have hσ : sInf T ∈ Icc a b := ⟨le_csInf ⟨b, hbT⟩ fun s hs ↦ hs.1.1, csInf_le hbdd hbT⟩
  have hgt (r : ℝ) (hr : sInf T < r) (hrb : r ≤ b) : (r, x r) ∈ K := by
    obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt ⟨b, hbT⟩ hr
    exact hs.2 r ⟨hsr.le, hrb⟩
  have hmem : ∀ r ∈ Icc (sInf T) b, (r, x r) ∈ K := by
    rcases hσ.2.eq_or_lt with h | h
    · rw [h]
      exact hbT.2
    · have hcl := hgraph.preimage_isClosed_of_isClosed isClosed_Icc hK
      have hsub : Ioc (sInf T) b ⊆ Icc a b ∩ (fun t ↦ (t, x t)) ⁻¹' K := fun r hr ↦
        ⟨⟨hσ.1.trans hr.1.le, hr.2⟩, hgt r hr.1 hr.2⟩
      rw [← closure_Ioc h.ne]
      exact fun r hr ↦ (closure_minimal hsub hcl hr).2
  refine ⟨sInf T, hσ, hmem, fun s hs h ↦ csInf_le hbdd ⟨hs, h⟩, fun K' hK' haσ hσK ↦ ?_⟩
  -- Otherwise the curve is in `K` for a short time before `sInf T`.
  have hev : ∀ᶠ r in 𝓝[Icc a b] (sInf T), (r, x r) ∈ K :=
    (tendsto_nhdsWithin_iff.2 ⟨hgraph _ hσ, eventually_mem_nhdsWithin.mono hD⟩).eventually
      (hK' _ hσK)
  have hev' : {r | (r, x r) ∈ K} ∈ 𝓝[≤] (sInf T) :=
    nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsLE haσ) (Icc_subset_Icc_right hσ.2)) hev
  obtain ⟨l, hl, hlK⟩ := (mem_nhdsLE_iff_exists_mem_Ico_Ioc_subset haσ).1 hev'
  obtain ⟨s, hls, hsσ⟩ := exists_between hl.2
  refine hsσ.not_ge (csInf_le hbdd ⟨⟨hl.1.trans hls.le, hsσ.le.trans hσ.2⟩, fun r hr ↦ ?_⟩)
  rcases le_or_gt r (sInf T) with h | h
  · exact hlK ⟨hls.trans_le hr.1, h⟩
  · exact hgt r h hr.2

/-- The data of a convergent sequence of past causal curves, used in the proof of the limit curve
theorem. The sets `K j` exhaust `D` by compact sets, and `σ j m` is the first time from which on the
curve `x m`, given on `[a m, (p m).1]`, stays in `K j`. For each `j` these times converge to `τ j`,
and the curves on `[σ j m, (p m).1]` converge to `f j`. -/
private structure ConvergentCurves (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (K : ℕ → Set (ℝ × E))
    (a : ℕ → ℝ) (α : ℝ) (p : ℕ → ℝ × E) (p' : ℝ × E) (x : ℕ → ℝ → E) (σ : ℕ → ℕ → ℝ) (τ : ℕ → ℝ)
    (f : ℕ → ℝ → E) : Prop where
  continuousOn : ContinuousOn κ D
  isCompact j : IsCompact (K j)
  subset j : K j ⊆ D
  mem_nhdsWithin : ∀ i j, i < j → ∀ q ∈ K i, K j ∈ 𝓝[D] q
  exists_mem : ∀ q ∈ D, ∃ j, q ∈ K j
  tendsto_start : Tendsto a atTop (𝓝 α)
  tendsto_end : Tendsto p atTop (𝓝 p')
  isPastCausalCurve m : IsPastCausalCurve κ D (p m) (Icc (a m) (p m).1) (x m)
  mem_Icc j m : σ j m ∈ Icc (a m) (p m).1
  mem j m : ∀ r ∈ Icc (σ j m) (p m).1, (r, x m r) ∈ K j
  anti : ∀ i j, i ≤ j → ∀ m, σ j m ≤ σ i m
  notMem : ∀ i j, i < j → ∀ m, a m < σ j m → (σ j m, x m (σ j m)) ∉ K i
  tendsto_time j : Tendsto (σ j) atTop (𝓝 (τ j))
  tendsto_apply j s (u : ℕ → ℝ) : (∀ᶠ m in atTop, u m ∈ Icc (σ j m) (p m).1) →
    Tendsto u atTop (𝓝 s) → Tendsto (fun m ↦ x m (u m)) atTop (𝓝 (f j s))

namespace ConvergentCurves

variable {K : ℕ → Set (ℝ × E)} {a : ℕ → ℝ} {α : ℝ} {p : ℕ → ℝ × E} {p' : ℝ × E} {x : ℕ → ℝ → E}
  {σ : ℕ → ℕ → ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → E}

omit [FiniteDimensional ℝ E] in
private theorem mem_Icc_lim (h : ConvergentCurves κ D K a α p p' x σ τ f) (j : ℕ) :
    τ j ∈ Icc α p'.1 :=
  ⟨le_of_tendsto_of_tendsto' h.tendsto_start (h.tendsto_time j) fun m ↦ (h.mem_Icc j m).1,
    le_of_tendsto_of_tendsto' (h.tendsto_time j) h.tendsto_end.fst_nhds fun m ↦ (h.mem_Icc j m).2⟩

omit [FiniteDimensional ℝ E] in
private theorem antitone (h : ConvergentCurves κ D K a α p p' x σ τ f) : Antitone τ := fun i j hij ↦
  le_of_tendsto_of_tendsto' (h.tendsto_time j) (h.tendsto_time i) (h.anti i j hij)

omit [FiniteDimensional ℝ E] in
/-- The limit curves extend each other. -/
private theorem apply_eq_apply (h : ConvergentCurves κ D K a α p p' x σ τ f) {i j : ℕ}
    (hij : i ≤ j) {s : ℝ} (hs : s ∈ Icc (τ i) p'.1) : f i s = f j s := by
  set u : ℕ → ℝ := fun m ↦ max (σ i m) (min (p m).1 s)
  have hu (m : ℕ) : u m ∈ Icc (σ i m) (p m).1 :=
    ⟨le_max_left _ _, max_le (h.mem_Icc i _).2 (min_le_left _ _)⟩
  have hus : Tendsto u atTop (𝓝 s) := by
    have h' := (h.tendsto_time i).max (h.tendsto_end.fst_nhds.min (tendsto_const_nhds (x := s)))
    rwa [min_eq_right hs.2, max_eq_right hs.1] at h'
  exact tendsto_nhds_unique (h.tendsto_apply i s u (.of_forall hu) hus)
    (h.tendsto_apply j s u (.of_forall fun m ↦ ⟨(h.anti i j hij _).trans (hu m).1, (hu m).2⟩) hus)

/-- The limit curves on the intervals `[τ j, p'.1]` are causal. -/
private theorem isCausalCurve (h : ConvergentCurves κ D K a α p p' x σ τ f) (j : ℕ) :
    IsCausalCurve κ (K j) (Icc (τ j) p'.1) (f j) :=
  isCausalCurve_of_tendsto (h.isCompact j) (h.continuousOn.mono (h.subset j)) (h.tendsto_time j)
    h.tendsto_end.fst_nhds (fun m ↦ (h.mem_Icc j m).2)
    (fun m ↦ ((h.isPastCausalCurve m).toIsCausalCurve.restrict ordConnected_Icc
      (Icc_subset_Icc_left (h.mem_Icc j m).1)).of_mem (h.mem j m))
    fun s _ u hu hus ↦ h.tendsto_apply j s u (.of_forall hu) hus

/-- The limit curves glue to a past causal curve `y` on the union of their intervals. -/
private theorem exists_isPastCausalCurve (h : ConvergentCurves κ D K a α p p' x σ τ f) :
    ∃ y, IsPastCausalCurve κ D p' (⋃ j, Icc (τ j) p'.1) y ∧ ∀ j, EqOn y (f j) (Icc (τ j) p'.1) := by
  choose! k hk using fun (s : ℝ) (hs : s ∈ ⋃ j, Icc (τ j) p'.1) ↦ mem_iUnion.1 hs
  have hy (j : ℕ) : EqOn (fun s ↦ f (k s) s) (f j) (Icc (τ j) p'.1) := fun s hs ↦ by
    have hsJ := hk s (mem_iUnion.2 ⟨j, hs⟩)
    rcases le_total (k s) j with hj | hj
    · exact h.apply_eq_apply hj hsJ
    · exact (h.apply_eq_apply hj hs).symm
  refine ⟨fun s ↦ f (k s) s, ⟨isCausalCurve_of_forall_Icc ⟨fun s hs t ht r hr ↦ ?_⟩
    fun s hs t ht _ ↦ ?_, ⟨mem_iUnion.2 ⟨0, (h.mem_Icc_lim 0).2, le_rfl⟩, fun s hs ↦ (hk s hs).2⟩,
    ?_⟩, hy⟩
  · exact mem_iUnion.2 ⟨k s, (hk s hs).1.trans hr.1, hr.2.trans (hk t ht).2⟩
  · exact (((h.isCausalCurve (k s)).congr (hy (k s))).mono (h.subset _)).restrict ordConnected_Icc
      (Icc_subset_Icc (hk s hs).1 (hk t ht).2)
  · refine (hy 0 ⟨(h.mem_Icc_lim 0).2, le_rfl⟩).trans (tendsto_nhds_unique (h.tendsto_apply 0 _ _
      (.of_forall fun m ↦ ⟨(h.mem_Icc 0 m).2, le_rfl⟩) h.tendsto_end.fst_nhds) ?_)
    simpa only [(h.isPastCausalCurve _).apply_fst] using h.tendsto_end.snd_nhds

omit [FiniteDimensional ℝ E] in
/-- If the limit curve is well inside `K j` at the time `τ j`, then the curves start in `K j`. -/
private theorem eventually_eq (h : ConvergentCurves κ D K a α p p' x σ τ f) {i j : ℕ} (hij : i < j)
    (hK : K i ∈ 𝓝[D] (τ j, f j (τ j))) : ∀ᶠ m in atTop, σ j m = a m := by
  have hlim : Tendsto (fun m ↦ (σ j m, x m (σ j m))) atTop (𝓝[D] (τ j, f j (τ j))) :=
    tendsto_nhdsWithin_iff.2 ⟨(h.tendsto_time j).prodMk_nhds (h.tendsto_apply j _ _
      (.of_forall fun m ↦ ⟨le_rfl, (h.mem_Icc j m).2⟩) (h.tendsto_time j)),
      .of_forall fun m ↦ (h.isPastCausalCurve m).mem _ (h.mem_Icc j m)⟩
  filter_upwards [hlim.eventually hK] with m hm
  by_contra hne
  exact h.notMem i j hij m (lt_of_le_of_ne (h.mem_Icc j m).1 (Ne.symm hne)) hm

/-- The curves converge to the limit curve at all its times. -/
private theorem tendsto_apply_of_mem_iUnion (h : ConvergentCurves κ D K a α p p' x σ τ f)
    {y : ℝ → E} (hy : ∀ j, EqOn y (f j) (Icc (τ j) p'.1)) {s : ℝ}
    (hs : s ∈ ⋃ j, Icc (τ j) p'.1) {u : ℕ → ℝ}
    (hu : ∀ m, u m ∈ Icc (a m) (p m).1) (hus : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun m ↦ x m (u m)) atTop (𝓝 (y s)) := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hs
  -- The times `u m` lie eventually in `[σ j m, (p m).1]` for some `j`.
  suffices h' : ∃ j, s ∈ Icc (τ j) p'.1 ∧ ∀ᶠ m in atTop, σ j m ≤ u m by
    obtain ⟨j, hsj, h'⟩ := h'
    exact hy j hsj ▸ h.tendsto_apply j s u (h'.mono fun m hm ↦ ⟨hm, (hu m).2⟩) hus
  by_cases hlt : ∃ j, τ j < s
  · obtain ⟨j, hj⟩ := hlt
    exact ⟨j, ⟨hj.le, hk.2⟩, ((h.tendsto_time j).eventually_lt hus hj).mono fun _ ↦ le_of_lt⟩
  · push Not at hlt
    have hτs : τ (k + 2) = s := ((h.antitone (by lia : k ≤ k + 2)).trans hk.1).antisymm (hlt _)
    refine ⟨k + 2, ⟨hτs.le, hk.2⟩, ?_⟩
    refine (h.eventually_eq (i := k + 1) (by lia) ?_).mono fun m hm ↦ hm.trans_le (hu m).1
    rw [hτs, ← h.apply_eq_apply (by lia : k ≤ k + 2) hk]
    exact h.mem_nhdsWithin _ _ (by lia) _ ((h.isCausalCurve k).mem s hk)

omit [FiniteDimensional ℝ E] in
/-- If the limit curve does not reach the limit `α` of the starting times, then it is
past-inextendible. -/
private theorem isPastInextendible (h : ConvergentCurves κ D K a α p p' x σ τ f) {y : ℝ → E}
    (hy : ∀ j, EqOn y (f j) (Icc (τ j) p'.1)) (hα : α ∉ ⋃ j, Icc (τ j) p'.1) :
    IsPastInextendible κ D p' (⋃ j, Icc (τ j) p'.1) y := by
  refine isPastInextendible_iff.2 fun J' z hz hJJ' hzy ↦ Subset.antisymm (fun t ht ↦ ?_) hJJ'
  by_contra htJ
  -- An extension `z` has a value at the infimum `l` of the times `τ j`.
  have htτ (j : ℕ) : t ≤ τ j :=
    le_of_not_ge fun h' ↦ htJ (mem_iUnion.2 ⟨j, h', hz.isGreatest.2 ht⟩)
  have hbdd : BddBelow (range τ) := ⟨t, forall_mem_range.2 htτ⟩
  have hτJ (j : ℕ) : τ j ∈ ⋃ j, Icc (τ j) p'.1 := mem_iUnion.2 ⟨j, le_rfl, (h.mem_Icc_lim j).2⟩
  have hl : ⨅ j, τ j ∈ J' :=
    hz.ordConnected.out ht (hJJ' (hτJ 0)) ⟨le_ciInf htτ, ciInf_le hbdd 0⟩
  obtain ⟨i, hi⟩ := h.exists_mem _ (hz.mem _ hl)
  have hlim : Tendsto (fun j ↦ (τ j, z (τ j))) atTop (𝓝[D] (⨅ j, τ j, z (⨅ j, τ j))) := by
    have hτ : Tendsto τ atTop (𝓝[J'] ⨅ j, τ j) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_atTop_ciInf h.antitone hbdd, .of_forall fun j ↦ hJJ' (hτJ j)⟩
    exact tendsto_nhdsWithin_iff.2 ⟨(tendsto_nhdsWithin_iff.1 hτ).1.prodMk_nhds
      ((hz.continuousOn _ hl).tendsto.comp hτ), .of_forall fun j ↦ hz.mem _ (hJJ' (hτJ j))⟩
  -- For large `j` the limit curve is well inside `K j` at the time `τ j`, so `τ j = α`.
  obtain ⟨j, hj, hij⟩ := ((hlim.eventually (eventually_eventually_nhdsWithin.2
    (h.mem_nhdsWithin i (i + 1) i.lt_succ_self _ hi))).and (eventually_gt_atTop (i + 1))).exists
  have hαj : τ j = α := by
    refine tendsto_nhds_unique (h.tendsto_time j)
      (h.tendsto_start.congr' ((h.eventually_eq hij ?_).mono fun _ ↦ Eq.symm))
    rw [← hy j ⟨le_rfl, (h.mem_Icc_lim j).2⟩, ← hzy (hτJ j)]
    exact hj
  exact hα (hαj ▸ hτJ j)

end ConvergentCurves

/-- For a given exhaustion of `D` by compact sets `K j`, each a neighbourhood within `D` of the
points of the previous one, with all end points in `K 0`, a subsequence of past causal curves
converges. -/
private theorem exists_convergentCurves (hκ : ContinuousOn κ D)
    {K : ℕ → Set (ℝ × E)} (hK : ∀ j, IsCompact (K j)) (hKD : ∀ j, K j ⊆ D)
    (hKn : ∀ i j, i < j → ∀ q ∈ K i, K j ∈ 𝓝[D] q) (hex : ∀ q ∈ D, ∃ j, q ∈ K j)
    {a : ℕ → ℝ} {α : ℝ} (ha : Tendsto a atTop (𝓝 α)) {p : ℕ → ℝ × E} {p' : ℝ × E}
    (hp : Tendsto p atTop (𝓝 p')) (hpK : ∀ m, p m ∈ K 0) {x : ℕ → ℝ → E}
    (hx : ∀ m, IsPastCausalCurve κ D (p m) (Icc (a m) (p m).1) (x m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ σ τ f,
      ConvergentCurves κ D K (a ∘ φ) α (p ∘ φ) p' (x ∘ φ) σ τ f := by
  have hKm (i j : ℕ) (hij : i ≤ j) : K i ⊆ K j := by
    rcases hij.eq_or_lt with rfl | h
    · exact Subset.rfl
    · exact fun q hq ↦ mem_of_mem_nhdsWithin (hKD i hq) (hKn i j h q hq)
  choose σ hσI hσK hσle hσK' using fun j m ↦ exists_first_time (hx m).continuousOn
    (hx m).isGreatest.1.1 (hx m).mem (hK j).isClosed (K := K j)
    (hKm 0 j j.zero_le ((hx m).apply_fst.symm ▸ hpK m))
  -- Along a subsequence the times converge, and then the curves from these times on.
  obtain ⟨A, hA⟩ := ha.bddBelow_range
  obtain ⟨B, hB⟩ := hp.fst_nhds.bddAbove_range
  obtain ⟨τ, -, φ₁, hφ₁, hτ⟩ := (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc (a := A)
    (b := B)).tendsto_subseq (x := fun m j ↦ σ j m) fun m j _ ↦
      ⟨(hA (mem_range_self m)).trans (hσI j m).1, (hσI j m).2.trans (hB (mem_range_self m))⟩
  obtain ⟨φ₂, hφ₂, f, hf, hlim⟩ := exists_strictMono_tendstoLocallyUniformly hK
    (fun j ↦ hκ.mono (hKD j)) (a := fun j m ↦ σ j (φ₁ m)) (b := fun _ m ↦ (p (φ₁ m)).1)
    (fun j m ↦ (hσI j (φ₁ m)).2) (x := fun m ↦ x (φ₁ m)) fun j m ↦
      ((hx (φ₁ m)).toIsCausalCurve.restrict ordConnected_Icc
        (Icc_subset_Icc_left (hσI j (φ₁ m)).1)).of_mem (hσK j (φ₁ m))
  have hφ := hφ₁.comp hφ₂
  exact ⟨φ₁ ∘ φ₂, hφ, fun j m ↦ σ j (φ₁ (φ₂ m)), τ, fun j s ↦ f (j, s),
    { continuousOn := hκ
      isCompact := hK
      subset := hKD
      mem_nhdsWithin := hKn
      exists_mem := hex
      tendsto_start := ha.comp hφ.tendsto_atTop
      tendsto_end := hp.comp hφ.tendsto_atTop
      isPastCausalCurve := fun m ↦ hx _
      mem_Icc := fun j m ↦ hσI j _
      mem := fun j m ↦ hσK j _
      anti := fun i j hij m ↦ hσle j _ _ (hσI i _) fun r hr ↦ hKm i j hij (hσK i _ r hr)
      notMem := fun i j hij m ↦ hσK' j _ (K i) (hKn i j hij)
      tendsto_time := fun j ↦ (tendsto_pi_nhds.1 hτ j).comp hφ₂.tendsto_atTop
      tendsto_apply := fun j s u hu hus ↦
        tendsto_apply_of_tendstoLocallyUniformly (a := fun j m ↦ σ j (φ₁ (φ₂ m)))
          (b := fun _ m ↦ (p (φ₁ (φ₂ m))).1) (hab := fun j m ↦ (hσI j _).2) hf hlim hu hus }⟩

/-- **The limit curve theorem for past causal curves.** Let `κ = (c, v)` be a continuous cone field
on a locally closed set `D`, for example on a relatively open subset of a half-space `[t₀, ∞) × E`.
Let `x m` be causal curves in `D` on `[a m, (p m).1]` ending at points `p m` which converge to
`p' ∈ D`, with `a m → α`. Then there are a subsequence `φ`, an interval `J ⊆ [α, p'.1]` containing
`p'.1` and a causal curve `y` in `D` on `J` ending at `p'` such that `x (φ m) (u m) → y s` whenever
`u m ∈ [a (φ m), (p (φ m)).1]` and `u m → s ∈ J`. If `α ∈ J`, then in particular
`x (φ m) (a (φ m)) → y α`; if `α ∉ J`, then `y` is past-inextendible in `D`. -/
theorem exists_strictMono_tendsto_of_isPastCausalCurve (hD : IsLocallyClosed D)
    (hκ : ContinuousOn κ D) {a : ℕ → ℝ} {α : ℝ} (ha : Tendsto a atTop (𝓝 α)) {p : ℕ → ℝ × E}
    {p' : ℝ × E} (hp : Tendsto p atTop (𝓝 p')) (hp' : p' ∈ D) {x : ℕ → ℝ → E}
    (hx : ∀ m, IsPastCausalCurve κ D (p m) (Icc (a m) (p m).1) (x m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (J : Set ℝ) (y : ℝ → E), IsPastCausalCurve κ D p' J y ∧
      J ⊆ Icc α p'.1 ∧
      (∀ s ∈ J, ∀ u : ℕ → ℝ, (∀ m, u m ∈ Icc (a (φ m)) (p (φ m)).1) → Tendsto u atTop (𝓝 s) →
        Tendsto (fun m ↦ x (φ m) (u m)) atTop (𝓝 (y s))) ∧
      (α ∉ J → IsPastInextendible κ D p' J y) := by
  have := FiniteDimensional.proper ℝ E
  have := hD.locallyCompactSpace
  let C := CompactExhaustion.choice D
  obtain ⟨n, hn⟩ := C.exists_mem_nhds ⟨p', hp'⟩
  have hnhds {i j : ℕ} (hij : i < j) (q : ℝ × E) (hq : q ∈ Subtype.val '' C (n + i)) :
      Subtype.val '' C (n + j) ∈ 𝓝[D] q := by
    obtain ⟨q, hq, rfl⟩ := hq
    exact mem_nhds_subtype_iff_nhdsWithin.1
      (mem_interior_iff_mem_nhds.1 (C.subset_interior (by lia) hq))
  -- All but finitely many of the end points lie in the first set of the exhaustion.
  have hev : ∀ᶠ m in atTop, p m ∈ Subtype.val '' C n :=
    (tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall fun m ↦
      by simpa only [(hx m).apply_fst] using (hx m).mem _ (hx m).isGreatest.1⟩).eventually
        (mem_nhds_subtype_iff_nhdsWithin.1 hn)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨φ, hφ, σ, τ, f, h⟩ := exists_convergentCurves hκ
    (K := fun j ↦ Subtype.val '' C (n + j)) (fun j ↦ (C.isCompact _).image continuous_subtypeVal)
    (fun j ↦ Subtype.coe_image_subset _ _) (fun i j ↦ hnhds)
    (fun q hq ↦ (C.exists_mem ⟨q, hq⟩).imp fun j hj ↦ ⟨_, C.subset (Nat.le_add_left j n) hj, rfl⟩)
    ((tendsto_add_atTop_iff_nat N).2 ha) ((tendsto_add_atTop_iff_nat N).2 hp)
    (fun m ↦ hN _ (Nat.le_add_left N m)) fun m ↦ hx (m + N)
  obtain ⟨y, hyc, hy⟩ := h.exists_isPastCausalCurve
  exact ⟨fun m ↦ φ m + N, fun _ _ hij ↦ Nat.add_lt_add_right (hφ hij) N, _, y, hyc,
    iUnion_subset fun j ↦ Icc_subset_Icc_left (h.mem_Icc_lim j).1,
    fun s hs u hu hus ↦ h.tendsto_apply_of_mem_iUnion hy hs hu hus, h.isPastInextendible hy⟩

end TauCeti.CompressibleEuler
