/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Solution
import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Duhamel
import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Mass
import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Restart
import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.LpValuedRepresentative
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Global existence and uniqueness in `L²` below the mass-critical power

For `α > 0` in dimension `d ≥ 1` with `dα < 4`, every `u₀ ∈ L²` is the initial value of a
unique global solution of the nonlinear Schrödinger equation `i∂ₜu + Δu = μ|u|^α u`
(`TauCeti.IsNLSSolution`), and that solution conserves its mass `‖u(t)‖₂²`
(`TauCeti.existsUnique_isNLSSolution_of_mul_lt_four`). This is Tsutsumi's theorem. The solution
depends continuously on `u₀`, uniformly in time on bounded intervals
(`TauCeti.tendsto_iSup_enorm_sub_of_mul_lt_four`) and in `L^q(0, t; L^{α+2})`
(`TauCeti.tendsto_eLpNorm_eLpNorm_sub_of_mul_lt_four`).

Write `r = α + 2`, `q = 4(α + 2)/(dα)` and `g(z) = μ|z|^α z`.

* **Local existence** (`TauCeti.exists_pos_forall_exists_isNLSSolution_of_mul_lt_four`). For
  every bound `m` there is `T > 0` such that every `u₀` with `‖u₀‖₂ ≤ m` has a solution on
  `[0, T)`. The solution is the fixed point of the Duhamel map
  `v ↦ S(·)u₀ - i ∫₀ᵗ S(t - s) g(v(s)) ds` on a closed ball of the Banach space
  `L^q(0, T; L^r)`. The Strichartz estimates at the admissible pair `(q, r)` and the nonlinear
  estimate `TauCeti.NLS.eNorm_sub_le_of_ae_eq_powerNonlinearity`, whose factor `T^{1 - dα/4}`
  is a positive power of `T` exactly when `dα < 4`, make this map a contraction of the ball of
  radius `2C‖u₀‖₂` once `T` is small in terms of `m`. The fixed point is a function of time with
  values in `L^r`; Duhamel's formula evaluated with its nonlinearity is a continuous curve in
  `L²` that agrees with it at almost every time, and that curve is the solution.
* **Global existence.** Mass is conserved (`TauCeti.IsNLSSolution.norm_eq_of_mul_le_four`), so
  the existence time from every later time is the same `T`, and gluing
  (`TauCeti.IsNLSSolution.glue_of_mul_le_four`) continues the solution to every `[0, T')`.
  Uniqueness (`TauCeti.IsNLSSolution.eqOn_of_mul_le_four`) makes these continuations agree.
* **Continuous dependence** (`TauCeti.exists_forall_norm_sub_le_of_mul_lt_four`,
  `TauCeti.exists_forall_eLpNorm_eLpNorm_sub_le_of_mul_lt_four`). On a bounded set of initial
  values the flow is Lipschitz into `C([0, T); L²)` and into `L^q(0, t; L^r)` for `t < T`. By
  uniqueness every solution from `‖u₀‖₂ ≤ m` is the fixed point above on a short interval, so its
  norm in `L^q L^r` there is bounded in terms of `m`. The Strichartz estimates and the nonlinear
  estimate applied to the difference of two Duhamel formulas then bound `u - v` on an interval
  of length `τ = τ(m)` by a multiple of `‖u(0) - v(0)‖₂`, and mass conservation lets this step be
  repeated from the times `k τ`.

## References

* Y. Tsutsumi, *L²-solutions for nonlinear Schrödinger equations and nonlinear groups*,
  Funkcial. Ekvac. 30 (1987), 115–125, Theorem 1.1.
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Theorem 4.6.1 and its proof, (4.6.6)–(4.6.7), and Corollary 4.6.5 (continuous
  dependence).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module NLS Filter
open scoped ENNReal NNReal InnerProductSpace SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ α : ℝ}

local notation "R" => ENNReal.ofReal (α + 2)
local notation "Q" => ENNReal.ofReal (strichartzExponent E α)

/-! ### The Duhamel map -/

/-- The Strichartz estimates at the pair `(q, α + 2)`, with one constant, for the solution
`S(t) f - i ∫₀ᵗ S(t - s) Φ(s) ds` with forcing in the dual space and for the difference of two such
solutions with the same initial value. -/
private theorem exists_eLpNorm_eLpNorm_duhamel_le (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent (volume.restrict I),
        eLpNorm (fun t ↦ eLpNorm ((schrodingerPropagator ℂ t f -
          Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) R volume) Q volume ≤ C * (‖f‖ₑ + ‖Φ‖ₑ) ∧
      ∀ Ψ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent (volume.restrict I),
        eLpNorm (fun t ↦ eLpNorm (((schrodingerPropagator ℂ t f -
            Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t) -
          (schrodingerPropagator ℂ t f -
            Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Ψ t) :
              Lp ℂ 2 (volume : Measure E)) : E → ℂ) R volume) Q volume ≤ C * ‖Φ - Ψ‖ₑ := by
  obtain ⟨hq, hn, hqr, _, _⟩ := admissible_ofReal_strichartzExponent hα hE hαd
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le
    (p₁ := (Q).conjExponent) (r₁' := (R).conjExponent) hE hq hn hqr hq hn hqr
  obtain ⟨C₂, hC₂⟩ :=
    exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sub_le hαd
  refine ⟨C₁ + C₂, fun f I hI Φ ↦ ⟨(hC₁ f hI Φ).trans ?_, fun Ψ ↦ (hC₂ hI f Φ Ψ).trans ?_⟩⟩ <;>
  gcongr <;> simp

/-- **One step of the Duhamel map.** For `v ∈ L^q(0, T; L^{α+2})` the nonlinearity `g(v)` is
represented by some `Φ` in the dual Strichartz space, and Duhamel's formula
`S(t) u₀ - i ∫₀ᵗ S(t - s) Φ(s) ds`, a curve in `L²`, represents some element of
`L^q(0, T; L^{α+2})`. -/
private theorem exists_ae_eq_duhamel (μ : ℝ) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α < 4) [Fact (1 ≤ ENNReal.ofReal (α + 2))] {T : ℝ}
    (u₀ : Lp ℂ 2 (volume : Measure E))
    (v : Lp (Lp ℂ R (volume : Measure E)) Q (volume.restrict (Ioc 0 T))) :
    ∃ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
        (volume.restrict (Ioc 0 T)),
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume,
        Φ s x = Semilinear.powerNonlinearity μ (α + 1) (v s x)) ∧
      ∃ w : Lp (Lp ℂ R (volume : Measure E)) Q (volume.restrict (Ioc 0 T)),
        ∀ᵐ t ∂volume.restrict (Ioc 0 T), (w t : E → ℂ) =ᵐ[volume]
          (schrodingerPropagator ℂ t u₀ -
            Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent (Ioc 0 T) Φ t :
              Lp ℂ 2 (volume : Measure E)) := by
  obtain ⟨Φ, hΦ⟩ := NLS.exists_ae_eq_powerNonlinearity μ hα hE hd.le ENNReal.ofReal_ne_top
    (fun _ ↦ measure_ne_top _ _) (Lp.aestronglyMeasurable v)
    ((eLpNorm_eLpNorm_eq_eNorm_of_ae_eq (ae_of_all _ fun _ ↦ .rfl)).trans_lt eNorm_lt_top)
  refine ⟨Φ, hΦ, ?_⟩
  have hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4 := by nlinarith
  obtain ⟨hq, hn, hqr, _, _⟩ := admissible_ofReal_strichartzExponent hα hE hαd
  refine ((continuous_phasePropagator_apply laplacianSymbol u₀).sub
    ((schrodingerRetardedL _ _ _ Φ).continuous.const_smul Complex.I)).aestronglyMeasurable
    |>.exists_ae_ae_eq_of_eLpNorm_eLpNorm_lt_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 (strichartzExponent_pos hα hE)).ne' ?_
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
    (eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_lt_top hα hE hαd
      hq hn hqr measurableSet_Ioc u₀ Φ)

/-- **The nonlinear estimate in `L^q(0, T; L^{α+2})`.** If `Φ` and `Ψ` represent `g(v)` and `g(w)`,
and `‖v‖ + ‖w‖ ≤ b`, then `‖Φ - Ψ‖ ≤ |μ|(α + 1) T^{1 - dα/4} b^α ‖v - w‖`. -/
private theorem eNorm_sub_le_of_ae_eq (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) [Fact (1 ≤ ENNReal.ofReal (α + 2))]
    [Fact (1 ≤ ENNReal.ofReal (strichartzExponent E α))] {T : ℝ}
    {v w : Lp (Lp ℂ R (volume : Measure E)) Q (volume.restrict (Ioc 0 T))}
    {Φ Ψ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
      (volume.restrict (Ioc 0 T))}
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (v s x))
    (hΨ : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume,
      Ψ s x = Semilinear.powerNonlinearity μ (α + 1) (w s x))
    {b : ℝ≥0∞} (hb : ‖v‖ₑ + ‖w‖ₑ ≤ b) :
    ‖Φ - Ψ‖ₑ ≤ ENNReal.ofReal (|μ| * (α + 1)) * ENNReal.ofReal T ^ (1 - finrank ℝ E * α / 4) *
      b ^ α * ‖v - w‖ₑ := by
  have h := NLS.eNorm_sub_le_of_ae_eq_powerNonlinearity hα hE hd ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable v) (Lp.aestronglyMeasurable w) hΦ hΨ
  have hn (z : Lp (Lp ℂ R (volume : Measure E)) Q (volume.restrict (Ioc 0 T))) :
      eLpNorm (fun t ↦ eLpNorm (z t) R volume) Q (volume.restrict (Ioc 0 T)) = ‖z‖ₑ :=
    eLpNorm_eLpNorm_eq_eNorm_of_ae_eq (ae_of_all _ fun _ ↦ .rfl)
  have hsub : eLpNorm (fun t ↦ eLpNorm ((⇑v - ⇑w) t) R volume) Q (volume.restrict (Ioc 0 T)) =
      ‖v - w‖ₑ := by
    refine eLpNorm_eLpNorm_eq_eNorm_of_ae_eq ?_
    filter_upwards [Lp.coeFn_sub v w] with t ht
    rw [ht]
  rw [hn, hn, hsub, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at h
  exact h.trans (by gcongr)

/-- The zero element represents the nonlinearity of the zero element. -/
private theorem ae_ae_zero_eq_powerNonlinearity [Fact (1 ≤ ENNReal.ofReal (α + 2))] {T : ℝ} :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume,
      (0 : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
        (volume.restrict (Ioc 0 T))) s x = Semilinear.powerNonlinearity μ (α + 1)
          ((0 : Lp (Lp ℂ R (volume : Measure E)) Q (volume.restrict (Ioc 0 T))) s x) := by
  filter_upwards [
    Lp.ae_ae_eq_zero ℂ (R).conjExponent (volume : Measure E) (Q).conjExponent
      (volume.restrict (Ioc 0 T)) 2,
    Lp.ae_ae_eq_zero ℂ R (volume : Measure E) Q (volume.restrict (Ioc 0 T)) 2] with s hΦ hv
  filter_upwards [hΦ, hv, Lp.coeFn_zero ℂ 2 volume] with x h₁ h₂ h₀
  rw [h₁, h₂, Pi.zero_apply, h₀]
  exact (Semilinear.powerNonlinearity_zero _ _).symm

/-! ### Local and global existence -/

/-- **Local existence with a Strichartz bound.** For `α > 0` in dimension `d ≥ 1` with `dα < 4`,
and every bound `m`, there are `T > 0` and a finite `b` such that every `u₀ ∈ L²` with `‖u₀‖₂ ≤ m`
is the initial value of a solution on `[0, T)` whose norm in `L^q(0, T; L^{α+2})` is at most `b`:
the fixed point of the Duhamel map lies in the ball on which that map contracts. -/
private theorem exists_pos_forall_exists_isNLSSolution_eLpNorm_le (μ : ℝ) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α < 4) (m : ℝ) :
    ∃ T > 0, ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ u₀ : Lp ℂ 2 (volume : Measure E), ‖u₀‖ ≤ m →
      ∃ u : ℝ → Lp ℂ 2 (volume : Measure E), u 0 = u₀ ∧ IsNLSSolution μ α T u ∧
        eLpNorm (fun t ↦ eLpNorm (u t) R volume) Q (volume.restrict (Ioc 0 T)) ≤ b := by
  have hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4 := by nlinarith
  obtain ⟨hq, hn, hqr, _, _⟩ := admissible_ofReal_strichartzExponent hα hE hαd
  have : Fact (1 ≤ R) := ⟨one_le_two.trans (two_lt_ofReal_add_two hα).le⟩
  have : Fact (1 ≤ Q) := ⟨one_le_two.trans hq⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_duhamel_le (E := E) hα hE hαd
  set θ := 1 - finrank ℝ E * α / 4
  set K := ENNReal.ofReal (|μ| * (α + 1))
  set b : ℝ≥0∞ := 2 * (2 * (C * ENNReal.ofReal m))
  set A : ℝ≥0∞ := C * K * b ^ α
  -- A time `T > 0` with `A T^θ < 1/2`; this is where `dα < 4`, that is `θ > 0`, is used.
  obtain ⟨T, hT, hTA⟩ : ∃ T : ℝ, 0 < T ∧ A * ENNReal.ofReal T ^ θ < 2⁻¹ := by
    have hθ : θ ≠ 0 := by simp only [θ]; linarith
    obtain ⟨T, hT, hTA⟩ := ENNReal.exists_nnreal_pos_mul_rpow_lt (K := A) (c := 2⁻¹)
      (by finiteness) (by simp) hθ
    exact ⟨T, hT, by rwa [ENNReal.ofReal_coe_nnreal]⟩
  refine ⟨T, hT, 2 * (C * ENNReal.ofReal m), by finiteness, fun u₀ hu₀ ↦ ?_⟩
  choose Φ hΦ F hF using fun v ↦ exists_ae_eq_duhamel (E := E) μ hα hE hd (T := T) u₀ v
  -- `F` is the Duhamel map and `Φ` the nonlinearity; the contraction needs their estimates.
  obtain ⟨y, ⟨hyb, hy⟩, -⟩ := existsUnique_isFixedPt_of_eNorm_sub_le (F := F) (Φ := Φ) (C := C)
    (a := ENNReal.ofReal m) (K := K * ENNReal.ofReal T ^ θ * b ^ α) (fun v _ ↦ by
      rw [← eLpNorm_eLpNorm_eq_eNorm_of_ae_eq (hF v)]
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((hC u₀ measurableSet_Ioc _).1.trans ?_)
      rw [← ofReal_norm]
      gcongr)
    (fun v w _ _ ↦ by
      rw [← eLpNorm_eLpNorm_eq_eNorm_of_ae_eq (Lp.ae_ae_eq_sub (hF v) (hF w))]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((hC u₀ measurableSet_Ioc _).2 _))
    (fun v hv ↦ by
      simpa only [sub_zero] using eNorm_sub_le_of_ae_eq hα hE hd.le (hΦ v)
        (ae_ae_zero_eq_powerNonlinearity (μ := μ)) (b := b) (by
          rw [eNorm_zero, add_zero]
          exact hv.trans (le_mul_of_one_le_left zero_le (by norm_num))))
    (fun v w hv hw ↦ eNorm_sub_le_of_ae_eq hα hE hd.le (hΦ v) (hΦ w)
      ((add_le_add hv hw).trans_eq (two_mul _).symm))
    (hTA.le.trans_eq' (by simp only [A]; ring))
  -- The fixed point `y = F y` is represented by Duhamel's formula with forcing `Φ y`, which
  -- therefore represents the nonlinearity of that formula.
  obtain ⟨h0, hsol⟩ := eq_and_isNLSSolution_of_ae_eq_powerNonlinearity (μ := μ) hα hE hαd hq hn
    hqr u₀ (Φ y) (by
      filter_upwards [hΦ y, hF y] with s hs hFs
      rw [hy.eq] at hFs
      filter_upwards [hs, hFs] with x hx hx'
      rw [hx, hx'])
  refine ⟨_, h0, hsol, (eLpNorm_eLpNorm_eq_eNorm_of_ae_eq ?_).trans_le hyb⟩
  filter_upwards [hF y] with t ht
  rwa [hy.eq] at ht

/-- **Local existence below the mass-critical power.** For `α > 0` in dimension `d ≥ 1` with
`dα < 4`, and every bound `m`, there is `T > 0` such that every `u₀ ∈ L²` with `‖u₀‖₂ ≤ m` is the
initial value of a solution of `i∂ₜu + Δu = μ|u|^α u` on `[0, T)`. So the existence time depends on
the initial value only through its norm. -/
theorem exists_pos_forall_exists_isNLSSolution_of_mul_lt_four (μ : ℝ) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α < 4) (m : ℝ) :
    ∃ T > 0, ∀ u₀ : Lp ℂ 2 (volume : Measure E), ‖u₀‖ ≤ m →
      ∃ u : ℝ → Lp ℂ 2 (volume : Measure E), u 0 = u₀ ∧ IsNLSSolution μ α T u := by
  obtain ⟨T, hT, _, _, h⟩ := exists_pos_forall_exists_isNLSSolution_eLpNorm_le (E := E) μ hα hE hd m
  exact ⟨T, hT, fun u₀ hu₀ ↦ (h u₀ hu₀).imp fun _ hu ↦ ⟨hu.1, hu.2.1⟩⟩

/-- **Tsutsumi's theorem: global existence and uniqueness in `L²` below the mass-critical
power.** For `α > 0` in dimension `d ≥ 1` with `dα < 4`, and every coupling `μ`, every `u₀ ∈ L²` is
the initial value of a global solution `u` of `i∂ₜu + Δu = μ|u|^α u`, a solution on `[0, T)` for
every `T`. It conserves its mass, `‖u(t)‖₂ = ‖u₀‖₂` for every `t ≥ 0`, and every solution on any
`[0, T)` with initial value `u₀` agrees with `u` on `[0, T)`. For continuous dependence on `u₀` see
`TauCeti.tendsto_iSup_enorm_sub_of_mul_lt_four` and
`TauCeti.tendsto_eLpNorm_eLpNorm_sub_of_mul_lt_four`. -/
theorem existsUnique_isNLSSolution_of_mul_lt_four (μ : ℝ) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α < 4) (u₀ : Lp ℂ 2 (volume : Measure E)) :
    ∃ u : ℝ → Lp ℂ 2 (volume : Measure E), u 0 = u₀ ∧ (∀ T, IsNLSSolution μ α T u) ∧
      (∀ t, 0 ≤ t → ‖u t‖ = ‖u₀‖) ∧
      ∀ (T : ℝ) (v : ℝ → Lp ℂ 2 (volume : Measure E)), IsNLSSolution μ α T v → v 0 = u₀ →
        EqOn v u (Ico 0 T) := by
  obtain ⟨τ, hτ, hloc⟩ :=
    exists_pos_forall_exists_isNLSSolution_of_mul_lt_four (E := E) μ hα hE hd ‖u₀‖
  -- By mass conservation every restart has existence time `τ`, so gluing at `τ / 2` before the end
  -- extends a solution on `[0, τ + n τ / 2)` to `[0, τ + (n + 1) τ / 2)`.
  have hstep (n : ℕ) :
      ∃ u : ℝ → Lp ℂ 2 (volume : Measure E), u 0 = u₀ ∧ IsNLSSolution μ α (τ + n * (τ / 2)) u := by
    induction n with
    | zero => simpa using hloc u₀ le_rfl
    | succ n ih =>
      obtain ⟨u, hu0, hu⟩ := ih
      have ht₀ : τ + n * (τ / 2) - τ / 2 ∈ Ico 0 (τ + n * (τ / 2)) :=
        ⟨by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)], by linarith⟩
      obtain ⟨v, hv0, hv⟩ := hloc (u (τ + n * (τ / 2) - τ / 2))
        (by rw [hu.norm_eq_of_mul_le_four hα hE hd.le ht₀, hu0])
      refine ⟨_, ?_, (hu.glue_of_mul_le_four hv hα hE hd.le ht₀.2 hv0).mono (le_of_eq ?_)⟩
      · simp [ht₀.1, hu0]
      · push_cast
        ring
  -- So every `[0, T)` carries a solution from `u₀`, and by uniqueness these agree.
  have hex (T : ℝ) : ∃ u : ℝ → Lp ℂ 2 (volume : Measure E), u 0 = u₀ ∧ IsNLSSolution μ α T u := by
    obtain ⟨n, hn⟩ := exists_nat_ge (T / (τ / 2))
    obtain ⟨u, hu0, hu⟩ := hstep n
    rw [div_le_iff₀ (by positivity)] at hn
    exact ⟨u, hu0, hu.mono (by linarith)⟩
  choose W hW0 hW using hex
  have hagree (T T' : ℝ) : EqOn (W T) (W T') (Ico 0 (min T T')) :=
    ((hW T).mono (min_le_left _ _)).eqOn_of_mul_le_four hα hE hd.le
      ((hW T').mono (min_le_right _ _)) ((hW0 T).trans (hW0 T').symm)
  set u : ℝ → Lp ℂ 2 (volume : Measure E) := fun t ↦ W (t + 1) t
  have hu0 : u 0 = u₀ := hW0 _
  have hsol (T : ℝ) : IsNLSSolution μ α T u :=
    (hW T).congr fun t ht ↦ hagree T (t + 1) ⟨ht.1, lt_min ht.2 (by linarith)⟩
  refine ⟨u, hu0, hsol, fun t ht ↦ ?_, fun T v hv hv0 ↦ ?_⟩
  · rw [(hsol (t + 1)).norm_eq_of_mul_le_four hα hE hd.le ⟨ht, by linarith⟩, hu0]
  · exact hv.eqOn_of_mul_le_four hα hE hd.le (hsol T) (hv0.trans hu0.symm)

/-! ### Continuous dependence on the initial value -/

/-- **An a priori Strichartz bound.** For `α > 0` in dimension `d ≥ 1` with `dα < 4`, and every
bound `m`, there are `T₀ > 0` and a finite `b` such that every solution `u` on `[0, T)` with
`‖u(0)‖₂ ≤ m` has norm at most `b` in `L^q(0, t; L^{α+2})` for every `t < min T T₀`. By uniqueness
`u` is the solution of the local existence theorem there. -/
private theorem exists_pos_forall_eLpNorm_eLpNorm_le (μ : ℝ) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α < 4) (m : ℝ) :
    ∃ T₀ > 0, ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ (T : ℝ) (u : ℝ → Lp ℂ 2 (volume : Measure E)),
      IsNLSSolution μ α T u → ‖u 0‖ ≤ m → ∀ t < T, t < T₀ →
        eLpNorm (fun s ↦ eLpNorm (u s) R volume) Q (volume.restrict (Ioc 0 t)) ≤ b := by
  obtain ⟨T₀, hT₀, b, hb, hloc⟩ :=
    exists_pos_forall_exists_isNLSSolution_eLpNorm_le (E := E) μ hα hE hd m
  refine ⟨T₀, hT₀, b, hb, fun T u hu hu0 t htT htT₀ ↦ ?_⟩
  obtain ⟨w, hw0, hw, hwb⟩ := hloc (u 0) hu0
  have heq : EqOn u w (Ico 0 (min T T₀)) :=
    (hu.mono (min_le_left _ _)).eqOn_of_mul_le_four hα hE hd.le (hw.mono (min_le_right _ _))
      hw0.symm
  calc eLpNorm (fun s ↦ eLpNorm (u s) R volume) Q (volume.restrict (Ioc 0 t))
      = eLpNorm (fun s ↦ eLpNorm (w s) R volume) Q (volume.restrict (Ioc 0 t)) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [heq ⟨hs.1.le, lt_min (hs.2.trans_lt htT) (hs.2.trans_lt htT₀)⟩]
    _ ≤ eLpNorm (fun s ↦ eLpNorm (w s) R volume) Q (volume.restrict (Ioc 0 T₀)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (Ioc_subset_Ioc_right htT₀.le) le_rfl)
    _ ≤ b := hwb

/-- **The difference of two solutions.** For two solutions `u` and `v` on `[0, T)` and `t < T`,
there are representatives `Φ` and `Ψ` of the nonlinearities in `L^{q'}(0, t; L^{(α+2)'})` such that
`u(s) - v(s) = S(s)(u(0) - v(0)) - i ∫₀ˢ S(s - σ)(Φ - Ψ)(σ) dσ` for `s ∈ [0, t]` and

`‖Φ - Ψ‖ ≤ |μ| (α + 1) t^{1 - dα/4} (‖u‖ + ‖v‖)^α ‖u - v‖`,

with the norms of `L^q(0, t; L^{α+2})` on the right. -/
private theorem exists_eqOn_sub_and_eNorm_sub_le (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) {T t : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : IsNLSSolution μ α T u) (hv : IsNLSSolution μ α T v) (ht : t < T) :
    ∃ Φ Ψ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent
        (volume.restrict (Ioc 0 t)),
      (∀ s ∈ Icc 0 t, u s - v s = schrodingerPropagator ℂ s (u 0 - v 0) -
        Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent (Ioc 0 t) (Φ - Ψ) s) ∧
      ‖Φ - Ψ‖ₑ ≤ ENNReal.ofReal (|μ| * (α + 1)) * ENNReal.ofReal t ^ (1 - finrank ℝ E * α / 4) *
        (eLpNorm (fun s ↦ eLpNorm (u s) R volume) Q (volume.restrict (Ioc 0 t)) +
          eLpNorm (fun s ↦ eLpNorm (v s) R volume) Q (volume.restrict (Ioc 0 t))) ^ α *
        eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) := by
  obtain ⟨Φ, hΦ, hΦu⟩ := (isNLSSolution_iff_exists_duhamel_of_mul_le_four hα hE hd).1 hu t ht
  obtain ⟨Ψ, hΨ, hΨv⟩ := (isNLSSolution_iff_exists_duhamel_of_mul_le_four hα hE hd).1 hv t ht
  refine ⟨Φ, Ψ, fun s hs ↦ ?_, ?_⟩
  · rw [hΦu hs, hΨv hs]
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, smul_sub]
    abel
  have hcont (w : ℝ → Lp ℂ 2 (volume : Measure E)) (hw : IsNLSSolution μ α T w) :
      AEStronglyMeasurable w (volume.restrict (Ioc 0 t)) :=
    (hw.continuousOn.mono (show Ioc 0 t ⊆ Ico 0 T from fun s hs ↦ ⟨hs.1.le, hs.2.trans_lt ht⟩))
      |>.aestronglyMeasurable measurableSet_Ioc
  have hN := NLS.eNorm_sub_le_of_ae_eq_powerNonlinearity hα hE hd ENNReal.ofNat_ne_top
    (hcont u hu) (hcont v hv) hΦ hΨ
  rwa [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hN

/-- **The difference estimate under a smallness condition.** Let `C` be a constant of the
Strichartz estimate at the pair `(q, α + 2)` and `C₃` one of the energy estimate for the retarded
integral. If two solutions `u` and `v` on `[0, T)` and `0 ≤ t < T` satisfy
`C |μ| (α + 1) t^{1 - dα/4} (‖u‖ + ‖v‖)^α ≤ 1/2`, with the norms of `L^q(0, t; L^{α+2})`, then
`‖u(t) - v(t)‖₂ ≤ (1 + C₃) ‖u(0) - v(0)‖₂` and `‖u - v‖_{L^q(0, t; L^{α+2})} ≤ 2C ‖u(0) - v(0)‖₂`.

With the representatives `Φ` and `Ψ` of `exists_eqOn_sub_and_eNorm_sub_le`, the Strichartz
estimate bounds the norm `X` of `u - v` by `C (‖u(0) - v(0)‖₂ + ‖Φ - Ψ‖)`, and the nonlinear
estimate with the smallness condition gives `C ‖Φ - Ψ‖ ≤ X / 2`, hence
`‖Φ - Ψ‖ ≤ ‖u(0) - v(0)‖₂`. -/
private theorem norm_sub_le_and_eLpNorm_le_of_le (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) {C C₃ : ℝ≥0}
    (hC : ∀ (f : Lp ℂ 2 (volume : Measure E)) {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent (volume.restrict I),
        eLpNorm (fun t ↦ eLpNorm ((schrodingerPropagator ℂ t f -
          Complex.I • schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ t :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) R volume) Q volume ≤ C * (‖f‖ₑ + ‖Φ‖ₑ))
    (hC₃ : ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ (R).conjExponent (volume : Measure E)) (Q).conjExponent (volume.restrict I),
        ‖schrodingerRetardedL (Q).conjExponent (R).conjExponent I Φ‖ ≤ C₃ * ‖Φ‖)
    {T t : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)} (hu : IsNLSSolution μ α T u)
    (hv : IsNLSSolution μ α T v) (ht : 0 ≤ t) (htT : t < T)
    (hsmall : C * ENNReal.ofReal (|μ| * (α + 1)) * ENNReal.ofReal t ^ (1 - finrank ℝ E * α / 4) *
      (eLpNorm (fun s ↦ eLpNorm (u s) R volume) Q (volume.restrict (Ioc 0 t)) +
        eLpNorm (fun s ↦ eLpNorm (v s) R volume) Q (volume.restrict (Ioc 0 t))) ^ α ≤ 2⁻¹) :
    ‖u t - v t‖ ≤ (1 + C₃) * ‖u 0 - v 0‖ ∧
      eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) ≤
        2 * C * ‖u 0 - v 0‖ₑ := by
  obtain ⟨Φ, Ψ, hdiff, hN⟩ := exists_eqOn_sub_and_eNorm_sub_le hα hE hd hu hv htT
  set f := u 0 - v 0
  -- The Strichartz estimate for `X`, the norm of `u - v` in `L^q(0, t; L^{α+2})`.
  set X := eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t))
  have hX : X ≤ C * (‖f‖ₑ + ‖Φ - Ψ‖ₑ) := by
    refine (eLpNorm_congr_ae ?_).trans_le ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hC f measurableSet_Ioc (Φ - Ψ)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Pi.sub_apply, hdiff s (Ioc_subset_Icc_self hs)]
  -- `‖Φ - Ψ‖ ≤ ‖f‖₂ / 2 + ‖Φ - Ψ‖ / 2`, so `‖Φ - Ψ‖ ≤ ‖f‖₂`.
  have hY : 2⁻¹ * ‖Φ - Ψ‖ₑ + 2⁻¹ * ‖Φ - Ψ‖ₑ ≤ 2⁻¹ * ‖f‖ₑ + 2⁻¹ * ‖Φ - Ψ‖ₑ := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, ← mul_add]
    refine (hN.trans (mul_le_mul' le_rfl hX)).trans ?_
    calc _ = C * ENNReal.ofReal (|μ| * (α + 1)) * ENNReal.ofReal t ^ (1 - finrank ℝ E * α / 4) *
          (eLpNorm (fun s ↦ eLpNorm (u s) R volume) Q (volume.restrict (Ioc 0 t)) +
            eLpNorm (fun s ↦ eLpNorm (v s) R volume) Q (volume.restrict (Ioc 0 t))) ^ α *
          (‖f‖ₑ + ‖Φ - Ψ‖ₑ) := by ring
      _ ≤ 2⁻¹ * (‖f‖ₑ + ‖Φ - Ψ‖ₑ) := by gcongr
  replace hY : ‖Φ - Ψ‖ₑ ≤ ‖f‖ₑ :=
    (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1
      ((ENNReal.add_le_add_iff_right (by finiteness)).1 hY)
  refine ⟨?_, hX.trans ((mul_le_mul' le_rfl (add_le_add le_rfl hY)).trans_eq (by ring))⟩
  -- The energy estimate for the retarded integral.
  rw [hdiff t ⟨ht, le_rfl⟩]
  calc _ ≤ ‖schrodingerPropagator ℂ t f‖ + ‖Complex.I •
        schrodingerRetardedL (Q).conjExponent (R).conjExponent (Ioc 0 t) (Φ - Ψ) t‖ :=
        norm_sub_le _ _
    _ ≤ ‖f‖ + C₃ * ‖Φ - Ψ‖ := by
        simp only [norm_smul, Complex.norm_I, one_mul, norm_phasePropagator_apply]
        gcongr
        exact (BoundedContinuousFunction.norm_coe_le_norm _ t).trans (hC₃ measurableSet_Ioc _)
    _ ≤ ‖f‖ + C₃ * ‖f‖ := by grw [eNorm_le_iff_norm_le.1 hY]
    _ = (1 + C₃) * ‖f‖ := by ring

/-- **Lipschitz dependence on a short interval.** For `α > 0` in dimension `d ≥ 1` with `dα < 4`,
and every bound `m`, there are `τ > 0` and `L` such that two solutions `u` and `v` on `[0, T)` with
`‖u(0)‖₂ ≤ m` and `‖v(0)‖₂ ≤ m` satisfy, for every `t ≤ τ` in `[0, T)`,
`‖u(t) - v(t)‖₂ ≤ L ‖u(0) - v(0)‖₂` and `‖u - v‖_{L^q(0, t; L^{α+2})} ≤ L ‖u(0) - v(0)‖₂`.
With the a priori bound `b` on the norms of `u` and `v` in `L^q(0, t; L^{α+2})`, the smallness
condition of `norm_sub_le_and_eLpNorm_le_of_le` holds once
`C |μ| (α + 1) τ^{1 - dα/4} (2b)^α ≤ 1/2`, and such a `τ > 0` exists because the exponent
`1 - dα/4` is positive exactly when `dα < 4`. -/
private theorem exists_pos_forall_norm_sub_le (μ : ℝ) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α < 4) (m : ℝ) :
    ∃ τ > 0, ∃ L : ℝ, ∀ (T : ℝ) (u v : ℝ → Lp ℂ 2 (volume : Measure E)),
      IsNLSSolution μ α T u → IsNLSSolution μ α T v → ‖u 0‖ ≤ m → ‖v 0‖ ≤ m →
        ∀ t ∈ Icc 0 τ, t < T → ‖u t - v t‖ ≤ L * ‖u 0 - v 0‖ ∧
          eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) ≤
            ENNReal.ofReal L * ‖u 0 - v 0‖ₑ := by
  have hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4 := by nlinarith
  obtain ⟨hq, hn, hqr, _, _⟩ := admissible_ofReal_strichartzExponent hα hE hαd
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_duhamel_le (E := E) hα hE hαd
  obtain ⟨C₃, hC₃⟩ := exists_norm_schrodingerRetardedL_le (E := E) (p₁ := (Q).conjExponent)
    (r₁' := (R).conjExponent) hE hq hn hqr
  obtain ⟨T₀, hT₀, b, hb, hbound⟩ := exists_pos_forall_eLpNorm_eLpNorm_le (E := E) μ hα hE hd m
  have hθ : 0 < 1 - finrank ℝ E * α / 4 := by linarith
  obtain ⟨τ', hτ', hτ'A⟩ := ENNReal.exists_nnreal_pos_mul_rpow_lt
    (K := C * ENNReal.ofReal (|μ| * (α + 1)) * (b + b) ^ α) (c := 2⁻¹) (ENNReal.mul_ne_top
      (by finiteness) (ENNReal.rpow_ne_top_of_nonneg hα.le (by finiteness))) (by simp) hθ.ne'
  refine ⟨min (τ' : ℝ) (T₀ / 2), lt_min hτ' (by positivity), 1 + C₃ + 2 * C,
    fun T u v hu hv hu0 hv0 t ht htT ↦ ?_⟩
  have htT₀ : t < T₀ := ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hT₀))
  obtain ⟨h₁, h₂⟩ := norm_sub_le_and_eLpNorm_le_of_le hα hE hd.le (fun f _ hI Φ ↦ (hC f hI Φ).1)
    hC₃ hu hv ht.1 htT (by
      calc _ ≤ C * ENNReal.ofReal (|μ| * (α + 1)) * (τ' : ℝ≥0∞) ^ (1 - finrank ℝ E * α / 4) *
            (b + b) ^ α := by
            gcongr
            · rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (ht.2.trans (min_le_left _ _))
            · exact hbound T u hu hu0 t htT htT₀
            · exact hbound T v hv hv0 t htT htT₀
        _ = C * ENNReal.ofReal (|μ| * (α + 1)) * (b + b) ^ α *
            (τ' : ℝ≥0∞) ^ (1 - finrank ℝ E * α / 4) := by ring
        _ ≤ 2⁻¹ := hτ'A.le)
  have h2C : (2 : ℝ≥0∞) * C = ENNReal.ofReal (2 * C) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_nonneg C])
    (norm_nonneg _)), h₂.trans ?_⟩
  rw [h2C]
  gcongr
  linarith [NNReal.coe_nonneg C₃]

/-- **Restarting the short-interval estimate.** Suppose that the conclusion of
`exists_pos_forall_norm_sub_le` holds with step `τ` and constant `L` for initial values of norm at
most `m`. Let `u` and `v` be solutions on `[0, T)` with `‖u(0)‖₂ ≤ m` and `‖v(0)‖₂ ≤ m`, and let
`0 ≤ a ≤ t ≤ a + τ` with `t < T`. Then `‖u(t) - v(t)‖₂ ≤ L ‖u(a) - v(a)‖₂`, and the norm of
`u - v` in `L^q(0, t; L^{α+2})` is at most its norm in `L^q(0, a; L^{α+2})` plus
`L ‖u(a) - v(a)‖₂`. The restarts `u(· + a)` and `v(· + a)` are solutions, and by mass conservation
their initial values have norm at most `m`. -/
private theorem norm_sub_le_and_eLpNorm_le_add (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) {m τ L : ℝ}
    (hL : ∀ (T : ℝ) (u v : ℝ → Lp ℂ 2 (volume : Measure E)),
      IsNLSSolution μ α T u → IsNLSSolution μ α T v → ‖u 0‖ ≤ m → ‖v 0‖ ≤ m →
        ∀ t ∈ Icc 0 τ, t < T → ‖u t - v t‖ ≤ L * ‖u 0 - v 0‖ ∧
          eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) ≤
            ENNReal.ofReal L * ‖u 0 - v 0‖ₑ)
    {T a t : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)} (hu : IsNLSSolution μ α T u)
    (hv : IsNLSSolution μ α T v) (hu0 : ‖u 0‖ ≤ m) (hv0 : ‖v 0‖ ≤ m) (ha : 0 ≤ a)
    (hat : a ≤ t) (htτ : t ≤ a + τ) (htT : t < T) :
    ‖u t - v t‖ ≤ L * ‖u a - v a‖ ∧
      eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) ≤
        eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 a)) +
          ENNReal.ofReal L * ‖u a - v a‖ₑ := by
  have hQ : 1 ≤ Q := one_le_two.trans (two_le_ofReal_strichartzExponent hα hE (by nlinarith))
  have haT : a ∈ Ico 0 T := ⟨ha, hat.trans_lt htT⟩
  obtain ⟨hsup, hLq⟩ := hL (T - a) _ _ (hu.comp_add_const_of_mul_le_four hα hE hd ha)
    (hv.comp_add_const_of_mul_le_four hα hE hd ha)
    (by rwa [zero_add, hu.norm_eq_of_mul_le_four hα hE hd haT])
    (by rwa [zero_add, hv.norm_eq_of_mul_le_four hα hE hd haT]) (t - a)
    ⟨by linarith, by linarith⟩ (by linarith)
  simp only [sub_add_cancel, zero_add] at hsup hLq
  refine ⟨hsup, ?_⟩
  -- Split `(0, t]` at `a` and translate the second piece back to `(0, t - a]`.
  set g := fun s ↦ eLpNorm ((u - v) s) R volume
  have htr := eLpNorm_comp_add_right_restrict_preimage (mu := volume) (p := Q) g a (Ioc a t)
  rw [preimage_add_const_Ioc, sub_self] at htr
  calc eLpNorm g Q (volume.restrict (Ioc 0 t))
      ≤ eLpNorm g Q (volume.restrict (Ioc 0 a) + volume.restrict (Ioc a t)) := by
        refine eLpNorm_mono_measure _ ?_
        rw [← Ioc_union_Ioc_eq_Ioc ha hat]
        exact Measure.restrict_union_le _ _
    _ ≤ eLpNorm g Q (volume.restrict (Ioc 0 a)) + eLpNorm g Q (volume.restrict (Ioc a t)) :=
        eLpNorm_add_measure_le g hQ
    _ ≤ _ := by
        rw [← htr]
        gcongr
        exact hLq

/-- **Lipschitz dependence on the initial value, in both norms.** For `α > 0` in dimension `d ≥ 1`
with `dα < 4`, every bound `m` and every `T`, there is `L` such that any two solutions `u` and `v`
on `[0, T)` with `‖u(0)‖₂ ≤ m` and `‖v(0)‖₂ ≤ m` satisfy, for every `t ∈ [0, T)`,
`‖u(t) - v(t)‖₂ ≤ L ‖u(0) - v(0)‖₂` and `‖u - v‖_{L^q(0, t; L^{α+2})} ≤ L ‖u(0) - v(0)‖₂`.
With `τ` and `L₀` from the short-interval estimate `exists_pos_forall_norm_sub_le`, restarted at
the times `k τ`, the first is bounded by `max(L₀, 1)^k ‖u(0) - v(0)‖₂` and the second by
`k max(L₀, 1)^k ‖u(0) - v(0)‖₂` for `t ≤ k τ`. -/
private theorem exists_forall_norm_sub_le_and_eLpNorm_le (μ : ℝ) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α < 4) (m T : ℝ) :
    ∃ L : ℝ, ∀ u v : ℝ → Lp ℂ 2 (volume : Measure E), IsNLSSolution μ α T u →
      IsNLSSolution μ α T v → ‖u 0‖ ≤ m → ‖v 0‖ ≤ m →
        ∀ t ∈ Ico 0 T, ‖u t - v t‖ ≤ L * ‖u 0 - v 0‖ ∧
          eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) ≤
            ENNReal.ofReal L * ‖u 0 - v 0‖ₑ := by
  obtain ⟨τ, hτ, L, hL⟩ := exists_pos_forall_norm_sub_le (E := E) μ hα hE hd m
  set L' := max L 1
  have hL' : 1 ≤ L' := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_ge (T / τ)
  refine ⟨n * L' ^ n + L' ^ n, fun u v hu hv hu0 hv0 ↦ ?_⟩
  have key (k : ℕ) : ∀ t ∈ Ico 0 T, t ≤ k * τ → ‖u t - v t‖ ≤ L' ^ k * ‖u 0 - v 0‖ ∧
      eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) ≤
        ENNReal.ofReal (k * L' ^ k) * ‖u 0 - v 0‖ₑ := by
    induction k with
    | zero =>
      intro t ht htk
      obtain rfl : t = 0 := le_antisymm (by simpa using htk) ht.1
      simp
    | succ k ih =>
      intro t ht htk
      have hpow : L' ^ k ≤ L' ^ (k + 1) := pow_le_pow_right₀ hL' k.le_succ
      by_cases hkt : t ≤ k * τ
      · obtain ⟨h₁, h₂⟩ := ih t ht hkt
        exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr; linarith)⟩
      have ha : 0 ≤ (k : ℝ) * τ := by positivity
      obtain ⟨iha₁, iha₂⟩ := ih _ ⟨ha, (not_le.1 hkt).trans ht.2⟩ le_rfl
      obtain ⟨h₁, h₂⟩ := norm_sub_le_and_eLpNorm_le_add hα hE hd.le hL hu hv hu0 hv0 ha
        (not_le.1 hkt).le (by push_cast at htk; linarith) ht.2
      have hua : ‖u (k * τ) - v (k * τ)‖ₑ ≤ ENNReal.ofReal (L' ^ k) * ‖u 0 - v 0‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal iha₁
      refine ⟨h₁.trans ?_, h₂.trans ?_⟩
      · calc L * ‖u (k * τ) - v (k * τ)‖ ≤ L' * (L' ^ k * ‖u 0 - v 0‖) :=
            mul_le_mul (le_max_left _ _) iha₁ (norm_nonneg _) (zero_le_one.trans hL')
          _ = L' ^ (k + 1) * ‖u 0 - v 0‖ := by ring
      calc _ ≤ ENNReal.ofReal (k * L' ^ k) * ‖u 0 - v 0‖ₑ +
            ENNReal.ofReal L' * (ENNReal.ofReal (L' ^ k) * ‖u 0 - v 0‖ₑ) := by
            gcongr
            exact le_max_left _ _
        _ = ENNReal.ofReal (k * L' ^ k + L' ^ (k + 1)) * ‖u 0 - v 0‖ₑ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
              ← ENNReal.ofReal_add (by positivity) (by positivity), pow_succ' L' k]
        _ ≤ ENNReal.ofReal ((k + 1 : ℕ) * L' ^ (k + 1)) * ‖u 0 - v 0‖ₑ := by
            gcongr
            push_cast
            nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  intro t ht
  obtain ⟨h₁, h₂⟩ := key n t ht (((div_le_iff₀ hτ).1 hn).trans' ht.2.le)
  have hn0 : 0 ≤ n * L' ^ n := by positivity
  have hLn : 0 ≤ L' ^ n := by positivity
  exact ⟨h₁.trans (by gcongr; linarith), h₂.trans (by gcongr; linarith)⟩

/-- **Lipschitz dependence on the initial value below the mass-critical power.** For `α > 0` in
dimension `d ≥ 1` with `dα < 4`, every coupling `μ`, every bound `m` and every `T`, there is `L`
such that any two solutions `u` and `v` of `i∂ₜu + Δu = μ|u|^α u` on `[0, T)` with `‖u(0)‖₂ ≤ m`
and `‖v(0)‖₂ ≤ m` satisfy

`‖u(t) - v(t)‖₂ ≤ L ‖u(0) - v(0)‖₂` for every `t ∈ [0, T)`.

So on bounded sets of `L²` the flow of Tsutsumi's theorem is Lipschitz into the curves on
`[0, T)` with the supremum norm. -/
theorem exists_forall_norm_sub_le_of_mul_lt_four (μ : ℝ) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α < 4) (m T : ℝ) :
    ∃ L : ℝ, ∀ u v : ℝ → Lp ℂ 2 (volume : Measure E), IsNLSSolution μ α T u →
      IsNLSSolution μ α T v → ‖u 0‖ ≤ m → ‖v 0‖ ≤ m →
        ∀ t ∈ Ico 0 T, ‖u t - v t‖ ≤ L * ‖u 0 - v 0‖ :=
  (exists_forall_norm_sub_le_and_eLpNorm_le μ hα hE hd m T).imp fun _ h u v hu hv hu0 hv0 t ht ↦
    (h u v hu hv hu0 hv0 t ht).1

/-- **Lipschitz dependence on the initial value in `L^q L^{α+2}` below the mass-critical power.**
For `α > 0` in dimension `d ≥ 1` with `dα < 4`, with `q = 4(α + 2)/(dα)`, every coupling `μ`,
every bound `m` and every `T`, there is `L` such that any two solutions `u` and `v` of
`i∂ₜu + Δu = μ|u|^α u` on `[0, T)` with `‖u(0)‖₂ ≤ m` and `‖v(0)‖₂ ≤ m` satisfy

`‖u - v‖_{L^q(0, t; L^{α+2})} ≤ L ‖u(0) - v(0)‖₂` for every `t ∈ [0, T)`. -/
theorem exists_forall_eLpNorm_eLpNorm_sub_le_of_mul_lt_four (μ : ℝ) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α < 4) (m T : ℝ) :
    ∃ L : ℝ, ∀ u v : ℝ → Lp ℂ 2 (volume : Measure E), IsNLSSolution μ α T u →
      IsNLSSolution μ α T v → ‖u 0‖ ≤ m → ‖v 0‖ ≤ m → ∀ t ∈ Ico 0 T,
        eLpNorm (fun s ↦ eLpNorm ((u - v) s) R volume) Q (volume.restrict (Ioc 0 t)) ≤
          ENNReal.ofReal L * ‖u 0 - v 0‖ₑ :=
  (exists_forall_norm_sub_le_and_eLpNorm_le μ hα hE hd m T).imp fun _ h u v hu hv hu0 hv0 t ht ↦
    (h u v hu hv hu0 hv0 t ht).2

/-- **Continuous dependence on the initial value below the mass-critical power.** For `α > 0` in
dimension `d ≥ 1` with `dα < 4`, let `v` and `uᵢ` be solutions of `i∂ₜu + Δu = μ|u|^α u` on
`[0, T)`. If `uᵢ(0) → v(0)` in `L²`, then `uᵢ → v` uniformly on `[0, T)`:

`sup_{t ∈ [0, T)} ‖uᵢ(t) - v(t)‖₂ → 0`.

For the global solutions of `TauCeti.existsUnique_isNLSSolution_of_mul_lt_four` this is continuous
dependence in `C([0, T]; L²)` for every `T`. -/
theorem tendsto_iSup_enorm_sub_of_mul_lt_four {ι : Type*} {l : Filter ι} (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α < 4) {T : ℝ}
    {u : ι → ℝ → Lp ℂ 2 (volume : Measure E)} {v : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : ∀ i, IsNLSSolution μ α T (u i)) (hv : IsNLSSolution μ α T v)
    (h0 : Tendsto (fun i ↦ u i 0) l (𝓝 (v 0))) :
    Tendsto (fun i ↦ ⨆ t ∈ Ico 0 T, ‖u i t - v t‖ₑ) l (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_forall_norm_sub_le_of_mul_lt_four μ hα hE hd (‖v 0‖ + 1) T
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal (L * ‖u i 0 - v 0‖)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_iff_norm_sub_tendsto_zero.1 h0).const_mul L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h0.norm.eventually (eventually_le_nhds (lt_add_one _))] with i hi
  refine iSup₂_le fun t ht ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hL (u i) v (hu i) hv hi (by linarith) t ht)

/-- **Continuous dependence on the initial value in `L^q L^{α+2}` below the mass-critical power.**
For `α > 0` in dimension `d ≥ 1` with `dα < 4` and `q = 4(α + 2)/(dα)`, let `v` and `uᵢ` be
solutions of `i∂ₜu + Δu = μ|u|^α u` on `[0, T)`. If `uᵢ(0) → v(0)` in `L²`, then
`‖uᵢ - v‖_{L^q(0, t; L^{α+2})} → 0` for every `t ∈ [0, T)`. -/
theorem tendsto_eLpNorm_eLpNorm_sub_of_mul_lt_four {ι : Type*} {l : Filter ι} (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α < 4) {T t : ℝ} (ht : t ∈ Ico 0 T)
    {u : ι → ℝ → Lp ℂ 2 (volume : Measure E)} {v : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hu : ∀ i, IsNLSSolution μ α T (u i)) (hv : IsNLSSolution μ α T v)
    (h0 : Tendsto (fun i ↦ u i 0) l (𝓝 (v 0))) :
    Tendsto (fun i ↦ eLpNorm (fun s ↦ eLpNorm ((u i - v) s) R volume) Q
      (volume.restrict (Ioc 0 t))) l (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_forall_eLpNorm_eLpNorm_sub_le_of_mul_lt_four μ hα hE hd (‖v 0‖ + 1) T
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal L * ‖u i 0 - v 0‖ₑ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (tendsto_iff_eNorm_sub_tendsto_zero.1 h0) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h0.norm.eventually (eventually_le_nhds (lt_add_one _))] with i hi
  exact hL (u i) v (hu i) hv hi (by linarith) t ht

end TauCeti
