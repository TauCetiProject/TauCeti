/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Solution
import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Duhamel
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.SmallMeasure

/-!
# Uniqueness of solutions of the nonlinear Schrödinger equation

For `α > 0` in dimension `d ≥ 1` with `dα ≤ 4`, two solutions of the nonlinear Schrödinger equation
`i∂ₜu + Δu = μ|u|^α u` on `[0, T)` (`TauCeti.IsNLSSolution`) with the same initial value agree on
`[0, T)` (`TauCeti.IsNLSSolution.eqOn_of_mul_le_four`). This covers the `L²`-subcritical powers
`dα < 4` and the `L²`-critical power `dα = 4`, for every coupling `μ`.

The proof works on the integral equation. Write `r = α + 2`, `q = 4(α + 2)/(dα)`, and let
`g(z) = μ|z|^α z`. On every `[0, b]` with `b < T`, both solutions are given by Duhamel's formula
(`TauCeti.isNLSSolution_iff_exists_duhamel_of_mul_le_four`), so their difference is the retarded
integral of the difference of the two nonlinearities. Suppose that `u = v` on `[0, a]` and put
`J = (a, b]`. The nonlinearities then agree on `(0, a]`, so the forcing is supported in `J`. The
retarded Strichartz estimate and the nonlinear estimate of
`TauCeti.NLS.eNorm_sub_le_of_ae_eq_powerNonlinearity` give, for `b - a ≤ 1`,

`‖u - v‖_J ≤ C |μ| (α + 1) (‖u‖_J + ‖v‖_J)^α ‖u - v‖_J`,

where `‖·‖_J` is the norm of `L^q(J; L^r)`.

Since `q` is finite, the norms of `u` and `v` over `J` are small once `J` is short, uniformly in
the position of `J` (`MeasureTheory.MemLp.exists_pos_eLpNorm_restrict_lt_of_measure_lt`). Then the
factor in front is less than `1`, so `u = v` on `J`. Steps of a fixed length cover every `[0, t]`
with `t < T`.

At the critical power this smallness is what replaces the factor `T^{1 - dα/4}` of the
subcritical estimate, which there equals `1`.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Theorem 4.6.1 (uniqueness for `dα < 4`) and Theorem 4.7.1 (`dα = 4`).
* Y. Tsutsumi, *L²-solutions for nonlinear Schrödinger equations and nonlinear groups*,
  Funkcial. Ekvac. 30 (1987), Theorem 1.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module NLS
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ α T : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}

local notation "R" => ENNReal.ofReal (α + 2)
local notation "Q" => ENNReal.ofReal (strichartzExponent E α)

/-- The retarded Strichartz estimate at the pair `(q, α + 2)`, with forcing in its dual space,
in the range `dα ≤ 4`, where `q ≥ α + 2 > 2` so the pair is admissible and not the endpoint. -/
private theorem exists_eLpNorm_eLpNorm_schrodingerRetardedL_le_of_mul_le_four (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) :
    ∃ C : ℝ≥0, ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent (volume.restrict I),
        eLpNorm (fun t ↦ eLpNorm (schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t)
          R volume) Q volume ≤ C * ‖Φ‖ₑ := by
  have hr : 2 < R := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hq := hr.trans_le
    (ENNReal.ofReal_le_ofReal ((add_two_le_strichartzExponent_iff hα hE).2 hd))
  have hn : Q = 2 → 2 < finrank ℝ E := fun h ↦ (hq.ne' h).elim
  have hqr := two_mul_toReal_inv_ofReal_strichartzExponent_add (E := E) hα.le
  have : (Q).conjExponent.HolderConjugate Q :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hq.le)).symm
  have : (R).conjExponent.HolderConjugate R :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hr.le)).symm
  exact exists_eLpNorm_eLpNorm_schrodingerRetardedL_le hE hq.le hn hqr hq.le hn hqr

/-- **The nonlinear estimate on an interval past the agreement time.** Let `Φ` and `Ψ` represent
the nonlinearities `g(u)` and `g(v)` of two solutions in the dual Strichartz space on `(0, b]`. If
the solutions agree on `[0, a]` and `J = (a, b]`, with `b < T`, has length at most `1`, then
`Φ - Ψ` is supported in `J` and

`‖Φ - Ψ‖ ≤ |μ| (α + 1) (‖u‖_{L^q(J; L^r)} + ‖v‖_{L^q(J; L^r)})^α ‖u - v‖_{L^q(J; L^r)}`. -/
private theorem eNorm_sub_le_of_eqOn_Icc (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) (hu : IsNLSSolution μ α T u) (hv : IsNLSSolution μ α T v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : b - a ≤ 1) (hbT : b < T) (huv : EqOn u v (Icc 0 a))
    {Φ Ψ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
      (volume.restrict (Ioc 0 b))}
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 b), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x))
    (hΨ : ∀ᵐ s ∂volume.restrict (Ioc 0 b), ∀ᵐ x ∂volume,
      Ψ s x = Semilinear.powerNonlinearity μ (α + 1) (v s x)) :
    ‖Φ - Ψ‖ₑ ≤ ENNReal.ofReal (|μ| * (α + 1)) *
      (eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q (volume.restrict (Ioc a b)) +
        eLpNorm (fun t ↦ eLpNorm (v t) R volume) Q (volume.restrict (Ioc a b))) ^ α *
      eLpNorm (fun t ↦ eLpNorm ((u - v) t) R volume) Q (volume.restrict (Ioc a b)) := by
  have hJ : Ioc a b ⊆ Ioc 0 b := Ioc_subset_Ioc_left ha
  set ρ := volume.restrict (Ioc a b)
  have hρ : (volume.restrict (Ioc 0 b)).restrict (Ioc a b) = ρ :=
    Measure.restrict_restrict_of_subset hJ
  -- The two nonlinearities agree on `(0, a]`, so the forcing `Φ - Ψ` lives on `J = (a, b]`.
  have hind : (⇑Φ - ⇑Ψ) =ᵐ[volume.restrict (Ioc 0 b)] (Ioc a b).indicator (⇑Φ - ⇑Ψ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hΦ, hΨ] with t ht htΦ htΨ
    by_cases htJ : t ∈ Ioc a b
    · rw [indicator_of_mem htJ]
    rw [indicator_of_notMem htJ, Pi.sub_apply, sub_eq_zero]
    have hta : u t = v t := huv ⟨ht.1.le, not_lt.1 fun h ↦ htJ ⟨h, ht.2⟩⟩
    refine Lp.ext ?_
    filter_upwards [htΦ, htΨ] with x hx hy
    rw [hx, hy, hta]
  -- Restricted to `J`, the representatives still represent the nonlinearities.
  have hrep (w : ℝ → Lp ℂ 2 (volume : Measure E))
      {Θ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
        (volume.restrict (Ioc 0 b))}
      (hΘ : ∀ᵐ s ∂volume.restrict (Ioc 0 b), ∀ᵐ x ∂volume,
        Θ s x = Semilinear.powerNonlinearity μ (α + 1) (w s x))
      (hΘρ : MemLp (⇑Θ) (Q).conjExponent ρ) :
      ∀ᵐ s ∂ρ, ∀ᵐ x ∂volume, hΘρ.toLp _ s x = Semilinear.powerNonlinearity μ (α + 1) (w s x) := by
    filter_upwards [hΘρ.coeFn_toLp, ae_restrict_of_ae_restrict_of_subset hJ hΘ] with s h₁ h₂
    rwa [h₁]
  have hΦρ : MemLp (⇑Φ) (Q).conjExponent ρ := hρ ▸ (Lp.memLp Φ).restrict (Ioc a b)
  have hΨρ : MemLp (⇑Ψ) (Q).conjExponent ρ := hρ ▸ (Lp.memLp Ψ).restrict (Ioc a b)
  have hnorm : ‖Φ - Ψ‖ₑ = ‖hΦρ.toLp _ - hΨρ.toLp _‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _), eLpNorm_congr_ae hind,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet, hρ]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hΦρ.toLp _) (hΨρ.toLp _), hΦρ.coeFn_toLp, hΨρ.coeFn_toLp]
      with t ht h₁ h₂
    simp only [ht, Pi.sub_apply, h₁, h₂]
  -- The nonlinear estimate on `J`, whose time factor is at most `1`.
  have hcont (w : ℝ → Lp ℂ 2 (volume : Measure E)) (hw : IsNLSSolution μ α T w) :
      AEStronglyMeasurable w ρ :=
    (hw.continuousOn.mono (show Ioc a b ⊆ Ico 0 T from
      fun t ht ↦ ⟨ha.trans ht.1.le, ht.2.trans_lt hbT⟩)).aestronglyMeasurable measurableSet_Ioc
  have htime : ρ univ ^ (1 - finrank ℝ E * α / 4) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by linarith)
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_le_one.2 hab
  rw [hnorm]
  refine (eNorm_sub_le_of_ae_eq_powerNonlinearity hα hE hd (hcont u hu) (hcont v hv)
    (hrep u hΦ hΦρ) (hrep v hΨ hΨρ)).trans ?_
  grw [htime, mul_one]

/-- **One step of the uniqueness argument.** Let `C` be a constant of the retarded Strichartz
estimate at the pair `(q, α + 2)`. If two solutions with the same initial value agree on `[0, a]`,
and `J = (a, b]` with `b < T` has length at most `1` and the Strichartz norms of the solutions over
`J` are so small that `C |μ| (α + 1) (‖u‖_{L^q(J; L^r)} + ‖v‖_{L^q(J; L^r)})^α < 1`, then the
solutions agree on `[0, b]`. -/
private theorem eqOn_Icc_of_eqOn_Icc (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) (hu : IsNLSSolution μ α T u) (hv : IsNLSSolution μ α T v)
    (h0 : u 0 = v 0) {C : ℝ≥0}
    (hC : ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent (volume.restrict I),
        eLpNorm (fun t ↦ eLpNorm (schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t)
          R volume) Q volume ≤ C * ‖Φ‖ₑ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : b - a ≤ 1) (hbT : b < T)
    (hsmall : C * ENNReal.ofReal (|μ| * (α + 1)) *
      (eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q (volume.restrict (Ioc a b)) +
        eLpNorm (fun t ↦ eLpNorm (v t) R volume) Q (volume.restrict (Ioc a b))) ^ α < 1)
    (huv : EqOn u v (Icc 0 a)) : EqOn u v (Icc 0 b) := by
  -- Duhamel's formula for both solutions on `[0, b]`: their difference is `-i` times the retarded
  -- integral `W` of the difference of the nonlinearities.
  obtain ⟨Φ, hΦ, hΦu⟩ := (isNLSSolution_iff_exists_duhamel_of_mul_le_four hα hE hd).1 hu b hbT
  obtain ⟨Ψ, hΨ, hΨv⟩ := (isNLSSolution_iff_exists_duhamel_of_mul_le_four hα hE hd).1 hv b hbT
  set W := schrodingerRetardedL (E := E) (Q).conjExponent (R).conjExponent (Ioc 0 b) (Φ - Ψ)
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 b) : u t - v t = -(Complex.I • W t) := by
    rw [hΦu ht, hΨv ht, h0]
    simp only [W, map_sub, FunLike.coe_sub, Pi.sub_apply, smul_sub]
    abel
  -- The nonlinear estimate bounds `‖Φ - Ψ‖` by the norm `X` of `u - v` over `J = (a, b]`, and the
  -- Strichartz estimate bounds `X` by `C ‖Φ - Ψ‖`.
  have hle := eNorm_sub_le_of_eqOn_Icc hα hE hd hu hv ha hab hbT huv hΦ hΨ
  set X := eLpNorm (fun t ↦ eLpNorm ((u - v) t) R volume) Q (volume.restrict (Ioc a b))
  have hQ0 : Q ≠ 0 := (ENNReal.ofReal_pos.2 (strichartzExponent_pos hα hE)).ne'
  have hX : X ≤ C * ‖Φ - Ψ‖ₑ := by
    have hXW : X = eLpNorm (fun t ↦ eLpNorm (-Complex.I • W t) R volume) Q
        (volume.restrict (Ioc a b)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Pi.sub_apply, hdiff t ⟨ha.trans ht.1.le, ht.2⟩, neg_smul]
    rw [hXW, eLpNorm_eLpNorm_const_smul _ _ hQ0, eNorm_neg, ← ofReal_norm, Complex.norm_I,
      ENNReal.ofReal_one, one_mul]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC measurableSet_Ioc _)
  -- So `X ≤ K X` with `K < 1` and `X < ∞`, hence `X = 0`.
  have hXK : X ≤ C * ENNReal.ofReal (|μ| * (α + 1)) *
      (eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q (volume.restrict (Ioc a b)) +
        eLpNorm (fun t ↦ eLpNorm (v t) R volume) Q (volume.restrict (Ioc a b))) ^ α * X := by
    refine hX.trans ((mul_le_mul' le_rfl hle).trans_eq ?_)
    simp only [mul_assoc]
  have hXtop : X ≠ ∞ :=
    (hX.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)).ne
  have hX0 : X = 0 := by
    by_contra hX0
    exact (lt_irrefl X) (hXK.trans_lt
      (by simpa using (ENNReal.mul_lt_mul_iff_left hX0 hXtop).2 hsmall))
  -- Then the forcing vanishes, and so does the difference of the solutions.
  have hΦΨ : Φ - Ψ = 0 :=
    eNorm_eq_zero.1 (le_antisymm (hle.trans_eq (by rw [hX0, mul_zero])) zero_le)
  have hW : W = 0 := by simp only [W, hΦΨ, map_zero]
  intro t ht
  rw [← sub_eq_zero, hdiff t ht, hW]
  simp

/-- The Strichartz norm of a solution on `[0, T)` over subsets of `(0, t]` of small measure, for
`t < T`, is less than any given `ε > 0`. -/
private theorem IsNLSSolution.exists_pos_eLpNorm_eLpNorm_restrict_lt_of_measure_lt
    (hα : 0 < α) (hE : 0 < finrank ℝ E) (hu : IsNLSSolution μ α T u) {t : ℝ} (ht : t < T) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ s, volume.restrict (Ioc 0 t) s < δ →
      eLpNorm (fun τ ↦ eLpNorm (u τ) R volume) Q ((volume.restrict (Ioc 0 t)).restrict s) < ε := by
  obtain ⟨T', htT', hT'⟩ := exists_between ht
  have hQ0 : Q ≠ 0 := (ENNReal.ofReal_pos.2 (strichartzExponent_pos hα hE)).ne'
  refine MemLp.exists_pos_eLpNorm_restrict_lt_of_measure_lt
    ((memLp_iff_eLpNorm_of_ne_zero hQ0).2 ?_) ENNReal.ofReal_ne_top hε
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono (show Ioc 0 t ⊆ Ico 0 T' from
    fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans_lt htT'⟩) le_rfl)).trans_lt (hu.eLpNorm_eLpNorm_lt_top T' hT')

/-- **Uniqueness of solutions of the nonlinear Schrödinger equation up to the mass-critical
power.** For `α > 0` in dimension `d ≥ 1` with `dα ≤ 4`, and every coupling `μ`, two solutions
of `i∂ₜu + Δu = μ|u|^α u` on `[0, T)` with the same initial value agree on `[0, T)`.

Solutions on intervals of different lengths agree on the shorter one, by
`TauCeti.IsNLSSolution.mono`. -/
theorem IsNLSSolution.eqOn_of_mul_le_four (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) (hu : IsNLSSolution μ α T u) (hv : IsNLSSolution μ α T v)
    (h0 : u 0 = v 0) : EqOn u v (Ico 0 T) := by
  intro t ht
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerRetardedL_le_of_mul_le_four hα hE hd
  -- A bound `ε` on the Strichartz norms over a short interval that makes the step apply.
  set K := (C : ℝ≥0∞) * ENNReal.ofReal (|μ| * (α + 1))
  have hlim : Filter.Tendsto (fun ε : ℝ≥0∞ ↦ K * (ε + ε) ^ α) (𝓝 0) (𝓝 0) := by
    have h : Filter.Tendsto (fun ε : ℝ≥0∞ ↦ (ε + ε) ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hα] using
        ((ENNReal.continuous_rpow_const (y := α)).comp (continuous_id.add continuous_id)).tendsto 0
    simpa using ENNReal.Tendsto.const_mul (a := K) h (.inr (by finiteness))
  obtain ⟨η, hη, hηK⟩ :=
    ENNReal.nhds_zero_basis.eventually_iff.1 (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨ε, hε0, hεη⟩ := exists_between hη
  -- A step length `h ≤ 1` for which the Strichartz norms over intervals of length `h` in `(0, t]`
  -- are less than `ε`.
  obtain ⟨δu, hδu, hu'⟩ :=
    hu.exists_pos_eLpNorm_eLpNorm_restrict_lt_of_measure_lt hα hE ht.2 hε0.ne'
  obtain ⟨δv, hδv, hv'⟩ :=
    hv.exists_pos_eLpNorm_eLpNorm_restrict_lt_of_measure_lt hα hE ht.2 hε0.ne'
  obtain ⟨h, -, hδh, hhδ⟩ :=
    ENNReal.lt_iff_exists_real_btwn.1 (lt_min (lt_min hδu hδv) one_pos)
  have hh : 0 < h := ENNReal.ofReal_pos.1 hδh
  have hh1 : h ≤ 1 := (ENNReal.ofReal_lt_one.1 (hhδ.trans_le (min_le_right _ _))).le
  -- Steps of length `h` cover `[0, t]`.
  have key (n : ℕ) : EqOn u v (Icc 0 (min (n * h) t)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, min_eq_left ht.1, Icc_self, eqOn_singleton]
      exact h0
    | succ n ih =>
      set a := min (n * h) t
      set b := min ((n + 1 : ℕ) * h) t
      have ha : 0 ≤ a := le_min (by positivity) ht.1
      have hab : b - a ≤ h := by
        refine (le_abs_self _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
        simp only [sub_self, abs_zero, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left,
          abs_of_pos hh, max_eq_left hh.le, le_refl]
      have hsub : Ioc a b ⊆ Ioc 0 t := Ioc_subset_Ioc ha (min_le_right _ _)
      have hvol : volume.restrict (Ioc 0 t) (Ioc a b) < min (min δu δv) 1 := by
        refine (Measure.restrict_apply_le _ _).trans_lt (lt_of_le_of_lt ?_ hhδ)
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_le_ofReal hab
      have hA := hu' _ (hvol.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hB := hv' _ (hvol.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Measure.restrict_restrict_of_subset hsub] at hA hB
      refine eqOn_Icc_of_eqOn_Icc hα hE hd hu hv h0 hC ha (hab.trans hh1)
        ((min_le_right _ _).trans_lt ht.2) (lt_of_le_of_lt ?_ (hηK hεη)) ih
      gcongr
  obtain ⟨n, hn⟩ := exists_nat_ge (t / h)
  refine key n ⟨ht.1, ?_⟩
  rw [min_eq_right ((div_le_iff₀ hh).1 hn)]

end TauCeti
