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
# The càdlàg modulus along J1 convergence

Write `w'(x, δ, T)` for `TauCeti.cadlagModulus x δ T`, the càdlàg modulus of Ethier and
Kurtz. If `x i → y` in the J1 topology along a filter and `0 < T < T'`, every strict upper
bound of `w'(y, δ, T')` is eventually a strict upper bound of `w'(x i, δ, T)`; hence
`limsup w'(x i, δ, T) ≤ w'(y, δ, T')`. At a fixed horizon (`T = T'`) this fails.
With `l = 𝓝 y`, the eventual form says that `{z | w'(z, δ, T) < c}` is a neighbourhood of `y`
whenever `w'(y, δ, T') < c`. Ethier and Kurtz deduce from the limsup form, with the monotonicity
of `w'` in `T`, the Borel measurability of `w'` (Lemma 6.2(c), p. 123), and use it in their
relative compactness criterion (Theorem 6.3, p. 123).

## Main declarations

* `Filter.Tendsto.eventually_cadlagModulus_lt`: the eventual strict-bound form.
* `Filter.Tendsto.limsup_cadlagModulus_le`: the limsup form on a longer horizon.

Taking `T' = T + ε` gives Ethier and Kurtz's form
`limsup w'(x i, δ, T) ≤ w'(y, δ, T + ε)` for every `ε > 0`.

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

/-- **The càdlàg modulus along J1 convergence**, eventual form: if `x i → y` in the J1 topology
along `l`, `0 < T < T'` and `w'(y, δ, T') < c`, then eventually `w'(x i, δ, T) < c`. -/
theorem _root_.Filter.Tendsto.eventually_cadlagModulus_lt (hx : Tendsto x l (𝓝 y)) (hT : 0 < T)
    (hTT' : T < T') {c : ℝ≥0∞} (hc : cadlagModulus y δ T' < c) :
    ∀ᶠ i in l, cadlagModulus (x i) δ T < c := by
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1 hx
  obtain ⟨n, p, hp0, hgap, hpT', hT'p, hM⟩ := cadlagModulus_lt_iff.1 hc
  let M := ⨆ k < n, ediam (y '' Ico (p k) (p (k + 1)))
  let η := fun i ↦ ⨆ t ∈ Iic (p n), edist (x i (clocks i t)) (y t)
  have hclock (s : ℝ≥0) : Tendsto (fun i ↦ clocks i s) l (𝓝 s) := by
    refine tendsto_def.2 fun U hU ↦ ?_
    obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem s hU
    exact (hlog.eventually_lt_const hc).mono fun i hi ↦ hcU (clocks i) hi
  -- The moved partition's gaps stay larger than `δ`.
  have hgap_event : ∀ᶠ i in l, ∀ k < n, clocks i (p k) + δ < clocks i (p (k + 1)) :=
    (eventually_all_finite (Set.finite_Iio_nat n)).2 fun k hk ↦
      ((hclock (p k)).add tendsto_const_nhds).eventually_lt (hclock (p (k + 1))) (hgap k hk)
  -- The longer horizon keeps the moved partition's last point beyond `T`.
  have hT_event : ∀ᶠ i in l, T ≤ clocks i (p n) :=
    (hclock (p n)).eventually_const_le (hTT'.trans_le hT'p)
  have hη : Tendsto (fun i ↦ M + (η i + η i)) l (𝓝 M) := by
    simpa only [add_zero] using tendsto_const_nhds.add ((hstate (p n)).add (hstate (p n)))
  have hpmono : StrictMonoOn p (Iic n) :=
    strictMonoOn_Iic_of_lt_succ fun m hm ↦ le_self_add.trans_lt (hgap m hm)
  filter_upwards [hgap_event, hT_event, hη.eventually_lt_const hM] with i hgapi hTi hMi
  have hlast : p (n - 1) < p n := hpT'.trans_le hT'p
  have hbound : cadlagModulus (x i) δ (clocks i (p n)) ≤ M + (η i + η i) := by
    refine (cadlagModulus_le (p := fun k ↦ clocks i (p k))
      (by simpa [hp0, bot_eq_zero'] using (clocks i).map_bot) hgapi
      ((clocks i).strictMono hlast) le_rfl).trans (iSup₂_le fun k hk ↦ ?_)
    rw [← (clocks i).image_Ico]
    have hpk : p (k + 1) ≤ p n := hpmono.monotoneOn (Nat.succ_le_iff.2 hk) (Set.mem_Iic.2 le_rfl)
      (Nat.succ_le_iff.2 hk)
    rw [Set.image_image]
    -- Each moved interval changes oscillation by at most twice the uniform distance
    -- (Ethier and Kurtz's (6.3)).
    refine le_trans (b := ediam (y '' Ico (p k) (p (k + 1))) + (η i + η i)) ?_ ?_
    · refine ediam_image_le_iff.2 fun s hs t ht ↦ ?_
      calc
        edist (x i (clocks i s)) (x i (clocks i t)) ≤
            edist (x i (clocks i s)) (y s) + edist (y s) (y t) +
              edist (y t) (x i (clocks i t)) := edist_triangle4 _ _ _ _
        _ ≤ η i + ediam (y '' Ico (p k) (p (k + 1))) + η i := by
          gcongr
          · exact le_iSup₂_of_le s (hs.2.le.trans hpk) le_rfl
          · exact edist_le_ediam_of_mem (mem_image_of_mem y hs) (mem_image_of_mem y ht)
          · rw [edist_comm]
            exact le_iSup₂_of_le t (ht.2.le.trans hpk) le_rfl
        _ = ediam (y '' Ico (p k) (p (k + 1))) + (η i + η i) := by ac_rfl
    · gcongr
      exact le_iSup₂_of_le
        (f := fun j (_ : j < n) ↦ ediam (y '' Ico (p j) (p (j + 1)))) k hk le_rfl
  exact ((monotoneOn_cadlagModulus (x i) δ hT (hT.trans_le hTi) hTi).trans hbound).trans_lt hMi

/-- **The càdlàg modulus along J1 convergence** (Ethier and Kurtz, Lemma 6.2(b), p. 123):
if `x i → y` in the J1 topology along `l` and `0 < T < T'`, then
`limsup w'(x i, δ, T) ≤ w'(y, δ, T')`. -/
theorem _root_.Filter.Tendsto.limsup_cadlagModulus_le (hx : Tendsto x l (𝓝 y)) (δ : ℝ≥0)
    (hT : 0 < T) (hTT' : T < T') :
    limsup (fun i ↦ cadlagModulus (x i) δ T) l ≤ cadlagModulus y δ T' :=
  (limsup_le_iff).2 fun _ hc ↦ hx.eventually_cadlagModulus_lt hT hTT' hc

end TauCeti.Cadlag
