/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Topology.Order.Cadlag.Modulus

import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence

/-!
# Upper semicontinuity of the càdlàg modulus

Convergence in the J1 topology controls the càdlàg modulus at a strictly shorter horizon. The
proof moves a partition of the limiting path by time changes of small log-slope. Ethier and
Kurtz's comparison (6.3) is used interval by interval for this one moved partition, rather than
as a separate inequality between moduli.

## Main declarations

* `TauCeti.Cadlag.eventually_cadlagModulus_lt`: the eventual strict-bound form.
* `TauCeti.Cadlag.limsup_cadlagModulus_le`: the limsup form on a longer horizon.

Writing `T' = T + ε` with `ε > 0` gives the roadmap's `T + ε` formulation of the limsup result.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, (6.3), p. 122, and Lemma 6.2(b), p. 123.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}
  {δ T T' : ℝ≥0}

/-- Small log-slope makes the value of a time change converge at every fixed time. -/
private theorem tendsto_clock_apply {clocks : ι → ℝ≥0 ≃o ℝ≥0}
    (hlog : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0)) (s : ℝ≥0) :
    Tendsto (fun i ↦ clocks i s) l (𝓝 s) := by
  refine tendsto_def.2 fun U hU ↦ ?_
  obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem s hU
  exact (hlog.eventually_lt_const hc).mono fun i hi ↦ hcU (clocks i) hi

/-- A uniform pointwise bound controls the diameter of one image by that of another. -/
private theorem ediam_image_le_of_edist_le {f g : ℝ≥0 → E} {s : Set ℝ≥0} {c : ℝ≥0∞}
    (h : ∀ t ∈ s, edist (f t) (g t) ≤ c) :
    ediam (f '' s) ≤ ediam (g '' s) + (c + c) := by
  refine ediam_image_le_iff.2 fun t ht u hu ↦ ?_
  calc
    edist (f t) (f u) ≤ edist (f t) (g t) + edist (g t) (g u) + edist (g u) (f u) :=
      edist_triangle4 _ _ _ _
    _ ≤ c + ediam (g '' s) + c := add_le_add (add_le_add (h t ht)
      (edist_le_ediam_of_mem (mem_image_of_mem g ht) (mem_image_of_mem g hu)))
      (by simpa only [edist_comm] using h u hu)
    _ = ediam (g '' s) + (c + c) := by ac_rfl

/-- **Upper semicontinuity of the modulus on a longer horizon**, eventual form: if `x i → y` in
the J1 topology along `l`, `0 < T < T'` and `w'(y, δ, T') < c`, then eventually
`w'(x i, δ, T) < c`. -/
theorem eventually_cadlagModulus_lt (hx : Tendsto x l (𝓝 y)) (hT : 0 < T) (hTT' : T < T')
    {c : ℝ≥0∞} (hc : cadlagModulus y δ T' < c) : ∀ᶠ i in l, cadlagModulus (x i) δ T < c := by
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1 hx
  obtain ⟨n, p, hp0, hgap, hpT', hT'p, hM⟩ := cadlagModulus_lt_iff.1 hc
  let M := ⨆ k < n, ediam (y '' Ico (p k) (p (k + 1)))
  let η := fun i ↦ ⨆ t ∈ Iic (p n), edist (x i (clocks i t)) (y t)
  have hclock := tendsto_clock_apply hlog
  have hgap_event : ∀ᶠ i in l, ∀ k < n, clocks i (p k) + δ < clocks i (p (k + 1)) :=
    ((eventually_all_finset (Finset.range n)).2 fun k hk ↦
      ((hclock (p k)).add tendsto_const_nhds).eventually_lt (hclock (p (k + 1)))
        (hgap k (Finset.mem_range.1 hk))).mono fun _ hi k hk ↦ hi k (Finset.mem_range.2 hk)
  have hT_event : ∀ᶠ i in l, T ≤ clocks i (p n) :=
    (tendsto_const_nhds.eventually_lt (hclock (p n)) (hTT'.trans_le hT'p)).mono fun _ ↦ le_of_lt
  have hη : Tendsto (fun i ↦ M + 2 * η i) l (𝓝 M) := by
    have hmul := ENNReal.Tendsto.const_mul (a := 2) (hstate (p n))
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa only [η, mul_zero, add_zero] using tendsto_const_nhds.add hmul
  filter_upwards [hgap_event, hT_event, hη.eventually_lt_const hM] with i hgapi hTi hMi
  have hlast : p (n - 1) < p n := hpT'.trans_le hT'p
  have hbound : cadlagModulus (x i) δ (clocks i (p n)) ≤ M + 2 * η i := by
    dsimp only [M, η]
    refine (cadlagModulus_le (p := fun k ↦ clocks i (p k))
      (by rw [hp0]; exact (clocks i).map_bot) hgapi
      ((clocks i).strictMono hlast) le_rfl).trans (iSup₂_le fun k hk ↦ ?_)
    rw [← (clocks i).image_Ico, two_mul]
    have hpmono : StrictMonoOn p (Iic n) := strictMonoOn_Iic_of_lt_succ fun m hm ↦ by
      simpa only [Nat.succ_eq_succ, Nat.succ_eq_add_one] using le_self_add.trans_lt (hgap m hm)
    have hpk : p (k + 1) ≤ p n := hpmono.monotoneOn (Nat.succ_le_iff.2 hk) (Set.mem_Iic.2 le_rfl)
      (Nat.succ_le_iff.2 hk)
    rw [Set.image_image]
    refine (ediam_image_le_of_edist_le (s := Ico (p k) (p (k + 1))) (fun t ht ↦
      le_iSup₂_of_le (f := fun t (_ : t ≤ p n) ↦ edist (x i (clocks i t)) (y t))
        t (ht.2.le.trans hpk) le_rfl)).trans ?_
    gcongr
    exact le_iSup₂_of_le
      (f := fun j (_ : j < n) ↦ ediam (y '' Ico (p j) (p (j + 1)))) k hk le_rfl
  exact ((monotoneOn_cadlagModulus (x i) δ hT (hT.trans_le hTi) hTi).trans hbound).trans_lt hMi

/-- **Upper semicontinuity of the modulus on a longer horizon** (EK, Lemma 6.2(b), p. 123): if
`x i → y` in the J1 topology along `l` and `0 < T < T'`, then
`limsup w'(x i, δ, T) ≤ w'(y, δ, T')`. -/
theorem limsup_cadlagModulus_le (hx : Tendsto x l (𝓝 y)) (δ : ℝ≥0) (hT : 0 < T) (hTT' : T < T') :
    limsup (fun i ↦ cadlagModulus (x i) δ T) l ≤ cadlagModulus y δ T' := by
  refine (limsup_le_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun c hc ↦ ?_
  exact eventually_cadlagModulus_lt hx hT hTT' hc

end TauCeti.Cadlag
