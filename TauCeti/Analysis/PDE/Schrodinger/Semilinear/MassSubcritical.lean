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
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.LpValuedRepresentative
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Global existence and uniqueness in `L²` below the mass-critical power

For `α > 0` in dimension `d ≥ 1` with `dα < 4`, every `u₀ ∈ L²` is the initial value of a
unique global solution of the nonlinear Schrödinger equation `i∂ₜu + Δu = μ|u|^α u`
(`TauCeti.IsNLSSolution`), and that solution conserves its mass `‖u(t)‖₂²`
(`TauCeti.existsUnique_isNLSSolution_of_mul_lt_four`). This is Tsutsumi's theorem.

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

## References

* Y. Tsutsumi, *L²-solutions for nonlinear Schrödinger equations and nonlinear groups*,
  Funkcial. Ekvac. 30 (1987), 115–125, Theorem 1.1.
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Theorem 4.6.1 and its proof, (4.6.6)–(4.6.7).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module NLS Filter
open scoped ENNReal NNReal Topology InnerProductSpace SchwartzMap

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
  filter_upwards [Lp.coeFn_zero (E := Lp ℂ (R).conjExponent (volume : Measure E))
      (p := (Q).conjExponent) (μ := volume.restrict (Ioc 0 T)),
    Lp.coeFn_zero (E := Lp ℂ R (volume : Measure E)) (p := Q)
      (μ := volume.restrict (Ioc 0 T))] with s h₁ h₂
  rw [h₁, h₂, Pi.zero_apply, Pi.zero_apply]
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := (R).conjExponent) (μ := (volume : Measure E)),
    Lp.coeFn_zero (E := ℂ) (p := R) (μ := (volume : Measure E))] with x h₃ h₄
  rw [h₃, h₄]
  exact (Semilinear.powerNonlinearity_zero _ _).symm

/-! ### Local and global existence -/

/-- **Local existence below the mass-critical power.** For `α > 0` in dimension `d ≥ 1` with
`dα < 4`, and every bound `m`, there is `T > 0` such that every `u₀ ∈ L²` with `‖u₀‖₂ ≤ m` is the
initial value of a solution of `i∂ₜu + Δu = μ|u|^α u` on `[0, T)`. So the existence time depends on
the initial value only through its norm. -/
theorem exists_pos_forall_exists_isNLSSolution_of_mul_lt_four (μ : ℝ) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α < 4) (m : ℝ) :
    ∃ T > 0, ∀ u₀ : Lp ℂ 2 (volume : Measure E), ‖u₀‖ ≤ m →
      ∃ u : ℝ → Lp ℂ 2 (volume : Measure E), u 0 = u₀ ∧ IsNLSSolution μ α T u := by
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
  obtain ⟨T, hTA, hT⟩ : ∃ T : ℝ, A * ENNReal.ofReal T ^ θ < 2⁻¹ ∧ 0 < T := by
    have hθ : 0 < θ := by simp only [θ]; linarith
    have hlim : Tendsto (fun T : ℝ ↦ A * ENNReal.ofReal T ^ θ) (𝓝 0) (𝓝 0) := by
      have h := ((ENNReal.continuous_rpow_const (y := θ)).comp
        ENNReal.continuous_ofReal).tendsto 0
      simp only [Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hθ] at h
      simpa using ENNReal.Tendsto.const_mul h (.inr (by finiteness))
    exact (((hlim.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨T, hT, fun u₀ hu₀ ↦ ?_⟩
  choose Φ hΦ F hF using fun v ↦ exists_ae_eq_duhamel (E := E) μ hα hE hd (T := T) u₀ v
  -- `F` is the Duhamel map and `Φ` the nonlinearity; the contraction needs their estimates.
  obtain ⟨y, ⟨-, hy⟩, -⟩ := existsUnique_isFixedPt_of_eNorm_sub_le (F := F) (Φ := Φ) (C := C)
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
  exact ⟨_, h0, hsol⟩

/-- **Tsutsumi's theorem: global existence and uniqueness in `L²` below the mass-critical
power.** For `α > 0` in dimension `d ≥ 1` with `dα < 4`, and every coupling `μ`, every `u₀ ∈ L²` is
the initial value of a global solution `u` of `i∂ₜu + Δu = μ|u|^α u`, a solution on `[0, T)` for
every `T`. It conserves its mass, `‖u(t)‖₂ = ‖u₀‖₂` for every `t ≥ 0`, and every solution on any
`[0, T)` with initial value `u₀` agrees with `u` on `[0, T)`. Continuous dependence on `u₀` is not
part of this statement. -/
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

end TauCeti
