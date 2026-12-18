/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
public import TauCeti.Analysis.Sobolev.BesselPotential.Energy.Basic
import TauCeti.Analysis.PDE.Incompressible.Enstrophy
import TauCeti.Analysis.PDE.Incompressible.Planar.SobolevRegularity
import TauCeti.Analysis.PDE.Incompressible.Planar.StrongSolution
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Instantaneous smoothing for the Navier–Stokes equations in the plane

Let `E` have dimension two, `ν > 0`, and let `u` be a weak solution of the Navier–Stokes equations
on `(a, b)` with no force and an initial value `u₀ ∈ L²_σ(E)` only. Let `w` be its representative
continuous on `[a, b]` with values in `L²_σ(E)`
(`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two`). This file
proves that the solution becomes regular at once:

* for every `t ∈ (a, b]`, `w t` lies in `H¹_σ(E)`, the resulting path is continuous on `(a, b]`
  with values in `H¹_σ(E)`, and its enstrophy decays like the inverse of the elapsed time,

  `‖∇u(t)‖₂² ≤ ‖u₀‖₂² / (2ν (t - a))`

  (`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two`),
  where `‖∇u‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal;
* for every `s ∈ (a, b)`, `u` is a strong solution on `(s, b)` with initial value `w s`
  (`TauCeti.IsNavierStokesWeakSolution.isNavierStokesStrongSolution_mono_left_of_finrank_eq_two`);
* for every `t ∈ (a, b]` and every real `σ`, `w t` lies in `H^σ`
  (`TauCeti.IsNavierStokesWeakSolution.besselEnergy_ne_top_of_finrank_eq_two`, with the `H^σ`
  energy `TauCeti.besselEnergy`, and
  `TauCeti.IsNavierStokesWeakSolution.memSobolev_of_finrank_eq_two` for Mathlib's
  Bessel-potential spaces).

## The argument

Since `u ∈ L²(a, b; H¹_σ)`, almost every time `s ∈ (a, b)` has `w s = u(s) ∈ H¹_σ(E)`. From such
a time `u` is a weak solution with initial value in `H¹_σ(E)`
(`TauCeti.IsNavierStokesWeakSolution.mono_left`), hence a strong solution
(`TauCeti.IsNavierStokesWeakSolution.isNavierStokesStrongSolution_of_finrank_eq_two`), whose
enstrophy satisfies `‖∇u(t)‖₂² ≤ ‖w s‖₂² / (2ν (t - s))`
(`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two`).
That decay comes from `2ν ∫ₛᵗ ‖∇u‖₂² ≤ ‖w s‖₂²` and the fact that `‖∇u‖₂` does not increase.
The energy equality gives `‖w s‖₂ ≤ ‖u₀‖₂`, and letting such times `s` tend to `a` gives the
bound.

Higher regularity follows by induction on the order. If `w t ∈ H^σ` for every `t > a`, with
`σ ≥ 1`, then from any `t' > a` the solution stays in `H^σ` and has `u ∈ L²(t', b; H^{σ+1})`
(`TauCeti.IsNavierStokesWeakSolution.exists_besselEnergy_le_of_finrank_eq_two`), so almost every
later time is in `H^{σ+1}`; restarting there gives `w t ∈ H^{σ+1}` for every `t > a`.

## References

* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations: An Introduction*, Graduate Studies in Mathematics 225, American Mathematical Society,
  2022, Theorem 4.5 (planar weak solutions with no force) and Section 4.1 (the decay of `‖∇u‖₂`).
* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed., Gordon
  and Breach, 1969, Chapter 6.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter Topology SolenoidalW1p
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace IsNavierStokesWeakSolution

variable {ν a b : ℝ} {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

/-- Two representatives of `u` continuous on `[s, c]`, `s < c`, agree on `[s, c]`. -/
private theorem eqOn_Icc_of_ae_eq {s c : ℝ} (hsc : s < c)
    {w' : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hw : ContinuousOn w (Icc s c)) (hw' : ContinuousOn w' (Icc s c))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo s c)] w)
    (hw'u : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo s c)] w') :
    EqOn w w' (Icc s c) := by
  refine Measure.eqOn_Icc_of_ae_eq volume hsc.ne ?_ hw hw'
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact hwu.symm.trans hw'u

/-- A representative continuous on `[a, b]` is weakly continuous on `[a, b]`, as
`TauCeti.IsNavierStokesWeakSolution.mono_left` asks. -/
private theorem continuousOn_inner (hw : ContinuousOn w (Icc a b)) (g : Lp E 2 volume) :
    ContinuousOn (fun t ↦ ⟪(w t : Lp E 2 (volume : Measure E)), g⟫_ℝ) (Icc a b) :=
  (continuous_subtypeVal.comp_continuousOn hw).inner continuousOn_const

/-- From almost every time `s ∈ (a, b)` the solution restarts as a strong solution with initial
value `w s ∈ H¹_σ(E)`, whose enstrophy decays from time `s` with the initial energy `‖u₀‖₂²`. -/
private theorem ae_exists_gradientForm_le (hE : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesWeakSolution ν 0 u₀ a b u) (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∀ᵐ s ∂volume.restrict (Ioo a b), ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      ContinuousOn v (Icc s b) ∧ (∀ t ∈ Icc s b, toLpL E 2 volume (v t) = w t) ∧
      ∀ t ∈ Ioc s b, gradientForm volume (v t) (v t) ≤ ‖u₀‖ ^ 2 / (2 * ν * (t - s)) := by
  filter_upwards [hwu, ae_restrict_mem measurableSet_Ioo] with s hs hsI
  have hs' : toLpL E 2 volume (u s) = w s := hs
  have hab : a < b := hsI.1.trans hsI.2
  -- `w a = u₀`, by uniqueness of the continuous representative.
  obtain ⟨w₀, hw₀, hw₀u, hw₀a⟩ := h.exists_continuousOn_ae_eq_of_finrank_eq_two hE integrableOn_zero
  have hwa : w a = u₀ := hw₀a ▸ eqOn_Icc_of_ae_eq hab hw hw₀ hwu hw₀u (left_mem_Icc.2 hab.le)
  -- The strong solution from time `s`, and the decay of its enstrophy.
  have h' := h.mono_left (continuousOn_inner hw) hwu ⟨hsI.1.le, hsI.2⟩
  rw [← hs'] at h'
  obtain ⟨v, hv, huv, -, hle⟩ :=
    (h'.isNavierStokesStrongSolution_of_finrank_eq_two hE hν hsI.2
      MemLp.zero).exists_continuousOn_and_gradientForm_le_of_finrank_eq_two hE hν
  -- The energy equality: `‖w s‖₂ ≤ ‖u₀‖₂`.
  have hen := h.norm_sq_add_two_mul_integral_eq_of_finrank_eq_two hE integrableOn_zero hw hwu
    (left_mem_Icc.2 hab.le) ⟨hsI.1.le, hsI.2.le⟩
  simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero, mul_zero, add_zero,
    hwa] at hen
  have hnorm : ‖w s‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    have : 0 ≤ ∫ r in a..s, gradientForm volume (u r) (u r) :=
      intervalIntegral.integral_nonneg hsI.1.le fun r _ ↦
      gradientForm_self_nonneg (μ := (volume : Measure E)) (u r)
    nlinarith
  refine ⟨v, hv, fun t ht ↦ (eqOn_Icc_of_ae_eq hsI.2
    ((toLpL E 2 volume).continuous.comp_continuousOn hv) (hw.mono (Icc_subset_Icc_left hsI.1.le))
    (huv.mono fun r hr ↦ by simp only [hr, Function.comp_apply])
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsI.1.le) hwu) ht), fun t ht ↦
    (hle t ht).trans ?_⟩
  have : 0 < 2 * ν * (t - s) := by have := sub_pos.2 ht.1; positivity
  rw [hs']
  gcongr

/-- **Instantaneous `H¹` regularity and decay of the enstrophy in the plane.** Let `E` have
dimension two, `ν > 0`, and let `u` be a weak solution of the Navier–Stokes equations on `(a, b)`
with no force and initial value `u₀ ∈ L²_σ(E)`, with representative `w` continuous on `[a, b]` with
values in `L²_σ(E)`. Then for every `t ∈ (a, b]`, `w t` lies in `H¹_σ(E)`: there is a path `v`
in `H¹_σ(E)`, continuous on `(a, b]`, with `v t = w t` there, and

`‖∇v(t)‖₂² ≤ ‖u₀‖₂² / (2ν (t - a))`,

where `‖∇v‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal, which in the plane is the
squared `L²` norm of the scalar vorticity. For initial values in `H¹_σ(E)` this is
`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two`. -/
theorem exists_continuousOn_and_gradientForm_le_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (hν : 0 < ν) (h : IsNavierStokesWeakSolution ν 0 u₀ a b u) (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Ioc a b) ∧
      (∀ t ∈ Ioc a b, toLpL E 2 volume (v t) = w t) ∧
      ∀ t ∈ Ioc a b, gradientForm volume (v t) (v t) ≤ ‖u₀‖ ^ 2 / (2 * ν * (t - a)) := by
  set P : ℝ → Prop := fun s ↦ ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      ContinuousOn v (Icc s b) ∧ (∀ t ∈ Icc s b, toLpL E 2 volume (v t) = w t) ∧
      ∀ t ∈ Ioc s b, gradientForm volume (v t) (v t) ≤ ‖u₀‖ ^ 2 / (2 * ν * (t - s))
  -- The times of `ae_exists_gradientForm_le` accumulate at `a` from the right.
  have hfreq (t : ℝ) (ht : t ∈ Ioc a b) : ∃ᶠ s in 𝓝[>] a, s < t ∧ P s := by
    have hab : a < b := ht.1.trans_le ht.2
    have : (𝓝[>] a ⊓ ae volume).NeBot :=
      isOpen_Ioi.neBot_nhdsWithin_inf_ae (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
    refine Frequently.filter_mono (Eventually.frequently ?_) (inf_le_left (b := ae volume))
    filter_upwards [(eventually_lt_nhds ht.1).filter_mono (inf_le_left.trans nhdsWithin_le_nhds),
      (h.ae_exists_gradientForm_le hE hν hw hwu).filter_mono
        (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)] with s h₁ h₂ using ⟨h₁, h₂⟩
  have hmem (t : ℝ) (ht : t ∈ Ioc a b) : ∃ x : SolenoidalW1p E 2 (volume : Measure E),
      toLpL E 2 volume x = w t := by
    obtain ⟨s, hst, v, -, hv, -⟩ := (hfreq t ht).exists
    exact ⟨v t, hv t ⟨hst.le, ht.2⟩⟩
  choose! v hv using hmem
  -- On `[s, b]`, for such a time `s`, the path `v` is the strong solution from `s`.
  have heq {s : ℝ} (hs : a < s) {v' : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
      (hv' : ∀ t ∈ Icc s b, toLpL E 2 volume (v' t) = w t) : EqOn v v' (Icc s b) := fun t ht ↦
    toLpL_injective ((hv t ⟨hs.trans_le ht.1, ht.2⟩).trans (hv' t ht).symm)
  refine ⟨v, fun t ht ↦ ?_, hv, fun t ht ↦ ?_⟩
  · obtain ⟨s, ⟨hst, v', hv'c, hv', -⟩, has⟩ :=
      ((hfreq t ht).and_eventually self_mem_nhdsWithin).exists
    have hts : t ∈ Icc s b := ⟨hst.le, ht.2⟩
    refine ((hv'c t hts).congr (fun y hy ↦ heq has hv' hy) (heq has hv' hts)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi s, isOpen_Ioi, hst, fun y hy ↦ ⟨hy.1.le, hy.2.2⟩⟩)
  · -- Let the restarting time `s` tend to `a`.
    have hta : 2 * ν * (t - a) ≠ 0 := by have := sub_pos.2 ht.1; positivity
    have hlim : Tendsto (fun s ↦ ‖u₀‖ ^ 2 / (2 * ν * (t - s))) (𝓝[>] a)
        (𝓝 (‖u₀‖ ^ 2 / (2 * ν * (t - a)))) :=
      (continuousAt_const.div (f := fun _ : ℝ ↦ ‖u₀‖ ^ 2) (g := fun s : ℝ ↦ 2 * ν * (t - s))
        (by fun_prop) hta).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto_of_frequently hlim
      (((hfreq t ht).and_eventually self_mem_nhdsWithin).mono ?_)
    rintro s ⟨⟨hst, v', -, hv', hle⟩, has⟩
    rw [heq has hv' ⟨hst.le, ht.2⟩]
    exact hle t ⟨hst, ht.2⟩

/-- **Planar weak solutions are strong from every positive time.** Let `E` have dimension two,
`ν > 0`, and let `u` be a weak solution of the Navier–Stokes equations on `(a, b)` with no force
and initial value `u₀ ∈ L²_σ(E)`, with representative `w` continuous on `[a, b]` with values in
`L²_σ(E)`. Then for every `s ∈ (a, b)`, `u` is a strong solution on `(s, b)` with initial value
`w s`: its gradient lies in `L^∞(s, b; L²)` and its Laplacian in `L²(s, b; L²)`. -/
theorem isNavierStokesStrongSolution_mono_left_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (hν : 0 < ν) (h : IsNavierStokesWeakSolution ν 0 u₀ a b u) (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s : ℝ}
    (hs : s ∈ Ioo a b) : IsNavierStokesStrongSolution ν 0 (w s) s b u := by
  obtain ⟨v, -, hv, -⟩ := h.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two hE hν hw hwu
  have h' := h.mono_left (continuousOn_inner hw) hwu ⟨hs.1.le, hs.2⟩
  rw [← hv s ⟨hs.1, hs.2.le⟩] at h' ⊢
  exact h'.isNavierStokesStrongSolution_of_finrank_eq_two hE hν hs.2 MemLp.zero

/-- One derivative more: if `w t ∈ H^σ` for every `t ∈ (a, b]`, with `σ ≥ 1`, then
`w t ∈ H^{σ+1}` for every `t ∈ (a, b]`. -/
private theorem besselEnergy_add_one_ne_top (hE : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesWeakSolution ν 0 u₀ a b u) (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {σ : ℝ}
    (hσ : 1 ≤ σ) (hH : ∀ t ∈ Ioc a b, besselEnergy σ (w t : Lp E 2 (volume : Measure E)) ≠ ∞)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    besselEnergy (σ + 1) (w t : Lp E 2 (volume : Measure E)) ≠ ∞ := by
  obtain ⟨v, -, hv, -⟩ := h.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two hE hν hw hwu
  -- From a time `t' ∈ (a, t)` the solution lies in `L²(t', b; H^{σ+1})`.
  obtain ⟨t', ht'⟩ := exists_between ht.1
  have ht'b : t' < b := ht'.2.trans_le ht.2
  have h' := h.mono_left (continuousOn_inner hw) hwu ⟨ht'.1.le, ht'b⟩
  rw [← hv t' ⟨ht'.1, ht'b.le⟩] at h'
  obtain ⟨-, -, -, -, C, -, hC⟩ := h'.exists_besselEnergy_le_of_finrank_eq_two hE hν ht'b hσ
    (by rw [hv t' ⟨ht'.1, ht'b.le⟩]; exact hH t' ⟨ht'.1, ht'b.le⟩)
  borelize ↥(Lp E 2 (volume : Measure E))
  have hfin := ae_lt_top' ((measurable_besselEnergy (σ + 1)).comp_aemeasurable
    h'.memLp_top.aestronglyMeasurable.aemeasurable) (ne_top_of_le_ne_top ENNReal.coe_ne_top hC)
  -- So some time `r ∈ (t', t)` has `w r = u(r) ∈ H^{σ+1}`; restart from it.
  have : (ae (volume.restrict (Ioo t' t))).NeBot := ae_restrict_neBot.2 (by simp [ht'.2])
  obtain ⟨r, hr, hrfin, hrw⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) (hfin.and
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht'.1.le) hwu)))).exists
  have hrI : r ∈ Ioo a b := ⟨ht'.1.trans hr.1, hr.2.trans_le ht.2⟩
  have hrw' : toLpL E 2 volume (u r) = w r := hrw
  have h'' := h.mono_left (continuousOn_inner hw) hwu ⟨hrI.1.le, hrI.2⟩
  rw [← hrw'] at h''
  obtain ⟨w', hw', hw'u, -, C', hC', -⟩ := h''.exists_besselEnergy_le_of_finrank_eq_two hE hν hrI.2
    (by linarith) hrfin.ne
  have htr : t ∈ Icc r b := ⟨hr.2.le, ht.2⟩
  rw [eqOn_Icc_of_ae_eq hrI.2 (hw.mono (Icc_subset_Icc_left hrI.1.le)) hw'
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hrI.1.le) hwu) hw'u htr]
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC' t htr)

/-- **Instantaneous smoothing in the plane.** Let `E` have dimension two, `ν > 0`, and let `u` be a
weak solution of the Navier–Stokes equations on `(a, b)` with no force and initial value
`u₀ ∈ L²_σ(E)`, with representative `w` continuous on `[a, b]` with values in `L²_σ(E)`. Then for
every `t ∈ (a, b]` and every real `σ`, `w t` lies in `H^σ`: its energy `TauCeti.besselEnergy σ`
is finite. -/
theorem besselEnergy_ne_top_of_finrank_eq_two (hE : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesWeakSolution ν 0 u₀ a b u) (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (σ : ℝ) {t : ℝ}
    (ht : t ∈ Ioc a b) : besselEnergy σ (w t : Lp E 2 (volume : Measure E)) ≠ ∞ := by
  obtain ⟨v, -, hv, -⟩ := h.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two hE hν hw hwu
  have hn (n : ℕ) :
      ∀ t ∈ Ioc a b, besselEnergy (1 + n) (w t : Lp E 2 (volume : Measure E)) ≠ ∞ := by
    induction n with
    | zero =>
      intro t ht
      rw [Nat.cast_zero, add_zero, ← hv t ht]
      exact besselEnergy_one_ne_top (hasWeakFDerivOn (v t))
    | succ n ih =>
      intro t ht
      rw [Nat.cast_succ, ← add_assoc]
      exact h.besselEnergy_add_one_ne_top hE hν hw hwu (by linarith [n.cast_nonneg (α := ℝ)]) ih ht
  obtain ⟨n, hn'⟩ := exists_nat_ge σ
  exact ne_top_of_le_ne_top (hn n t ht) (besselEnergy_mono (by linarith) _)

/-- **Instantaneous smoothing in the plane, in Mathlib's Bessel-potential spaces.** Under the
hypotheses of `TauCeti.IsNavierStokesWeakSolution.besselEnergy_ne_top_of_finrank_eq_two`, the
complexification of `w t` lies in `H^σ` for every `t ∈ (a, b]` and every real `σ`. -/
theorem memSobolev_of_finrank_eq_two (hE : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesWeakSolution ν 0 u₀ a b u) (hw : ContinuousOn w (Icc a b))
    (hwu : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (σ : ℝ) {t : ℝ}
    (ht : t ∈ Ioc a b) :
    TemperedDistribution.MemSobolev σ 2 (Lp.toTemperedDistribution
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (w t : Lp E 2 (volume : Measure E)))) :=
  ((besselEnergy_ne_top_iff_memSobolev (le_max_right σ 0) _).1
    (h.besselEnergy_ne_top_of_finrank_eq_two hE hν hw hwu _ ht)).mono (le_max_left σ 0)

end IsNavierStokesWeakSolution

end TauCeti
