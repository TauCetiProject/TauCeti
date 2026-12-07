/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.PDE.Incompressible.MildSolution.Strong
import TauCeti.Analysis.PDE.Incompressible.WeakStrongUniqueness
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo

/-!
# Leray's lower bound on the blow-up rate

Let `E` have dimension three and `ν > 0`. Let `u` be a strong solution of the Navier–Stokes
equations with no force and initial value `u₀ ∈ H¹_σ(E)` on `(0, T')` for every `T' < T*`, and
suppose that `T*` is a blow-up time: the gradient of `u` is not in `L^∞(0, T*; L²)`. Then
`‖∇u(t)‖₂⁴ ≥ c ν³ / (T* - t)` for almost every `t ∈ (0, T*)`, and `T* ‖∇u₀‖₂⁴ ≥ c ν³`, with a
constant `c > 0` independent of `ν`, `u₀` and `T*`. This is Leray's lower bound
(Ozanski–Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern review of
"Sur le mouvement d'un liquide visqueux emplissant l'espace"*, Corollaries 3.11 and 3.12, p. 35,
at `ν = 1`). In the form `‖∇u(t)‖₂ ≥ c ν^{3/4} (T* - t)^{-1/4}` it is
`TauCeti.exists_mul_rpow_le_sqrt_gradientForm`. Here `‖∇v‖₂²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal.

As a consequence `∫₀^{T*} ‖∇u(t)‖₂⁴ dt = ∞`, since `(T* - t)⁻¹` is not integrable near `T*`: a
strong solution whose gradient lies in `L⁴(0, T*; L²)` does not blow up at `T*`
(`TauCeti.not_integrableOn_gradientForm_sq`).

The proof does not integrate the differential inequality for `‖∇u‖₂²`. If
`(T* - t) ‖∇u(t)‖₂⁴ < c ν³` at a time `t` from which `u` restarts as a strong solution, then the
existence theorem for initial values in `H¹_σ`
(`TauCeti.exists_isNavierStokesStrongSolution_of_mul_gradientForm_sq_le`) gives a strong solution
from `u(t)` on an interval longer than `(t, T*)`. By weak–strong uniqueness
(`TauCeti.IsNavierStokesStrongSolution.ae_eq_of_isLerayHopfSolution`) it agrees with `u` on
`(t, T*)`, so the gradient of `u` is bounded there, and on `(0, t]` it is bounded because `u` is a
strong solution on `(0, T')` for every `T' < T*`. The constant `c` is the one of the existence
theorem.

## Main statements

* `TauCeti.exists_mul_pow_three_le_mul_gradientForm_sq`: `c ν³ ≤ T* ‖∇u₀‖₂⁴` and
  `c ν³ ≤ (T* - t) ‖∇u(t)‖₂⁴` for almost every `t ∈ (0, T*)`.
* `TauCeti.exists_mul_rpow_le_sqrt_gradientForm`: `c ν^{3/4} (T* - t)^{-1/4} ≤ ‖∇u(t)‖₂`.
* `TauCeti.not_integrableOn_gradientForm_sq`: `t ↦ ‖∇u(t)‖₂⁴` is not integrable on `(0, T*)`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter SolenoidalW1p
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : ℝ}

/-- **No blow-up after a time of small enstrophy.** Let `c` be a constant for the existence of
strong solutions with initial values in `H¹_σ`, as in
`TauCeti.exists_isNavierStokesStrongSolution_of_mul_gradientForm_sq_le`. If `u` is a strong
solution with no force and initial value `v₀` on `(t₀, T')` for every `T' ∈ (t₀, T)`, and
`(T - t₀) ‖∇v₀‖₂⁴ < c ν³`, then the gradient of `u` lies in `L^∞(t₀, T; L²)`. -/
private theorem memLp_weakFDerivL_top_of_mul_gradientForm_sq_lt (hE : finrank ℝ E = 3) {c : ℝ}
    (hc : ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ (u₀ : SolenoidalW1p E 2 (volume : Measure E)) (T : ℝ),
      0 < T → T * gradientForm volume u₀ u₀ ^ 2 ≤ c * ν ^ 3 →
      ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
        IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume u₀) 0 T v)
    (hν : 0 < ν) {v₀ : SolenoidalW1p E 2 (volume : Measure E)} {t₀ T : ℝ} (hT : t₀ < T)
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hu : ∀ T' ∈ Ioo t₀ T, IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) t₀ T' u)
    (hsmall : (T - t₀) * gradientForm volume v₀ v₀ ^ 2 < c * ν ^ 3) :
    MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo t₀ T)) := by
  set y := gradientForm volume v₀ v₀ ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  -- A length `S > T - t₀` that is still small enough for the existence theorem.
  set δ := c * ν ^ 3 - (T - t₀) * y
  have hδ : 0 < δ := sub_pos.2 hsmall
  set S := T - t₀ + δ / (y + 1)
  have hS : T - t₀ < S := lt_add_of_pos_right _ (div_pos hδ (by linarith))
  have hSy : S * y ≤ c * ν ^ 3 := by
    have : δ / (y + 1) * y ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc S * y = (T - t₀) * y + δ / (y + 1) * y := by ring
      _ ≤ (T - t₀) * y + δ := by linarith
      _ = c * ν ^ 3 := by ring
  obtain ⟨w, hw⟩ := hc hν v₀ S (by linarith) hSy
  have hw' : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) t₀ (S + t₀)
      fun t ↦ w (t - t₀) := by
    simpa only [zero_add, Pi.zero_def] using hw.comp_sub_right t₀
  have hTS : T ≤ S + t₀ := by linarith
  -- By weak–strong uniqueness the translated solution agrees with `u` on `(t₀, T)`.
  have huw : u =ᵐ[volume.restrict (Ioo t₀ T)] fun t ↦ w (t - t₀) :=
    ae_restrict_Ioo_of_forall_lt (P := fun t ↦ u t = w (t - t₀)) fun T' hT' ↦
      (hw'.mono (hT'.2.le.trans hTS)).ae_eq_of_isLerayHopfSolution hE hν
        ((hu T' hT').isLerayHopfSolution hE integrableOn_zero) integrableOn_zero
  exact (hw'.mono hTS).memLp_weakFDerivL_top.ae_eq (huw.mono fun t ht ↦ by simp only [ht])

/-- A strong solution with no force on `(0, T')` for every `T' < T` restarts, from almost every
`t ∈ (0, T)`, as a strong solution on `(t, T')` for every `T' ∈ (t, T)`. -/
private theorem ae_forall_isNavierStokesStrongSolution {T : ℝ}
    {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hu : ∀ T' < T, IsNavierStokesStrongSolution ν 0 u₀ 0 T' u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ T' ∈ Ioo t T,
      IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume (u t)) t T' u := by
  have h (n : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioo 0 (T - 1 / (n + 1)) →
      IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume (u t)) t (T - 1 / (n + 1)) u :=
    (ae_restrict_iff' measurableSet_Ioo).1
      ((hu _ (sub_lt_self _ Nat.one_div_pos_of_nat)).ae_isNavierStokesStrongSolution
        integrableOn_zero)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.2 h] with t ht htI T' hT'
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hT'.2)
  have hT'n : T' ≤ T - 1 / (n + 1) := by linarith
  exact (ht n ⟨htI.1, hT'.1.trans_le hT'n⟩).mono hT'n

/-- If the gradient of `u` is not in `L^∞(0, T; L²)`, then `T > 0`. -/
private theorem pos_of_not_memLp {T : ℝ} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hblow : ¬MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo 0 T))) :
    0 < T := by
  by_contra! hT
  rw [Ioo_eq_empty (not_lt.2 hT), Measure.restrict_empty] at hblow
  exact hblow memLp_measure_zero

variable (E) in
/-- **Leray's lower bound on the blow-up rate.** Let `E` have dimension three. There is a constant
`c > 0`, independent of `ν`, `u₀` and `T`, with the following property. Let `ν > 0` and let `u` be
a strong solution with no force and initial value `u₀ ∈ H¹_σ(E)` on `(0, T')` for every `T' < T`
whose gradient is not in `L^∞(0, T; L²)`. Then `c ν³ ≤ T ‖∇u₀‖₂⁴`, that is,
`T ≥ c ν³ ‖∇u₀‖₂⁻⁴`, and `c ν³ ≤ (T - t) ‖∇u(t)‖₂⁴` for almost every `t ∈ (0, T)`. Here `‖∇v‖₂²`
is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. (Ozanski–Pooley, Corollaries 3.11 and
3.12, p. 35, at `ν = 1`.) -/
theorem exists_mul_pow_three_le_mul_gradientForm_sq (hE : finrank ℝ E = 3) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ (u₀ : SolenoidalW1p E 2 (volume : Measure E)) (T : ℝ)
      (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)),
      (∀ T' < T, IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume u₀) 0 T' u) →
      ¬MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo 0 T)) →
      c * ν ^ 3 ≤ T * gradientForm volume u₀ u₀ ^ 2 ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          c * ν ^ 3 ≤ (T - t) * gradientForm volume (u t) (u t) ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_isNavierStokesStrongSolution_of_mul_gradientForm_sq_le E hE
  refine ⟨c, hc, fun ν hν u₀ T u hu hblow ↦ ⟨?_, ?_⟩⟩
  · by_contra! hlt
    exact hblow (memLp_weakFDerivL_top_of_mul_gradientForm_sq_lt hE h hν (pos_of_not_memLp hblow)
      (fun T' hT' ↦ hu T' hT'.2) (by simpa using hlt))
  · filter_upwards [ae_forall_isNavierStokesStrongSolution hu, ae_restrict_mem measurableSet_Ioo]
      with t ht htI
    by_contra! hlt
    refine hblow ?_
    -- The gradient is bounded on `(t, T)` by the extension, and on `(0, (t + T) / 2)` because `u`
    -- is a strong solution there.
    have hm : t < (t + T) / 2 := by linarith [htI.2]
    have h₁ := memLp_weakFDerivL_top_of_mul_gradientForm_sq_lt hE h hν htI.2 ht hlt
    have h₀ := (hu ((t + T) / 2) (by linarith [htI.2])).memLp_weakFDerivL_top
    refine (h₀.add_measure h₁).mono_measure ((Measure.restrict_mono (fun s hs ↦ ?_) le_rfl).trans
      (Measure.restrict_union_le _ _))
    rcases lt_or_ge s ((t + T) / 2) with hs' | hs'
    · exact .inl ⟨hs.1, hs'⟩
    · exact .inr ⟨hm.trans_le hs', hs.2⟩

variable (E) in
/-- **Leray's lower bound on the blow-up rate, as a bound for `‖∇u(t)‖₂`.** Let `E` have
dimension three. There is a constant `c > 0`, independent of `ν`, `u₀` and `T`, with the following
property. Let `ν > 0` and let `u` be a strong solution with no force and initial value
`u₀ ∈ H¹_σ(E)` on `(0, T')` for every `T' < T` whose gradient is not in `L^∞(0, T; L²)`. Then
`‖∇u(t)‖₂ ≥ c ν^{3/4} (T - t)^{-1/4}` for almost every `t ∈ (0, T)`. Here `‖∇u(t)‖₂` is the square
root of `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. (Ozanski–Pooley, Corollary 3.11,
p. 35, at `ν = 1`.) -/
theorem exists_mul_rpow_le_sqrt_gradientForm (hE : finrank ℝ E = 3) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ (u₀ : SolenoidalW1p E 2 (volume : Measure E)) (T : ℝ)
      (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)),
      (∀ T' < T, IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume u₀) 0 T' u) →
      ¬MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo 0 T)) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        c * ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ) ≤ √(gradientForm volume (u t) (u t)) := by
  obtain ⟨c, hc, h⟩ := exists_mul_pow_three_le_mul_gradientForm_sq E hE
  refine ⟨c ^ (1 / 4 : ℝ), by positivity, fun ν hν u₀ T u hu hblow ↦ ?_⟩
  filter_upwards [(h hν u₀ T u hu hblow).2, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hTt : 0 < T - t := sub_pos.2 htI.2
  have hy := gradientForm_self_nonneg (μ := (volume : Measure E)) (u t)
  refine le_of_pow_le_pow_left₀ four_ne_zero (Real.sqrt_nonneg _) ?_
  have h4 {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 4 = x ^ (4 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Nat.cast_ofNat]
  rw [mul_pow, mul_pow, h4 hc.le, h4 hν.le, h4 hTt.le,
    show √(gradientForm volume (u t) (u t)) ^ 4 = (√(gradientForm volume (u t) (u t)) ^ 2) ^ 2 by
      ring, Real.sq_sqrt hy, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
    show (4 : ℝ) * (3 / 4) = (3 : ℕ) by norm_num, show (4 : ℝ) * -(1 / 4) = -1 by norm_num,
    Real.rpow_one, Real.rpow_natCast, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hTt]
  linarith

variable (E) in
/-- **The continuation criterion for strong solutions.** Let `E` have dimension three, `ν > 0`, and
let `u` be a strong solution with no force and initial value `u₀ ∈ H¹_σ(E)` on `(0, T')` for every
`T' < T` whose gradient is not in `L^∞(0, T; L²)`. Then `∫₀ᵀ ‖∇u(t)‖₂⁴ dt = ∞`: the function
`t ↦ ‖∇u(t)‖₂⁴` is not integrable on `(0, T)`. Here `‖∇u(t)‖₂²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. This follows from
`TauCeti.exists_mul_pow_three_le_mul_gradientForm_sq`, since `(T - t)⁻¹` is not integrable on
`(0, T)`. -/
theorem not_integrableOn_gradientForm_sq (hE : finrank ℝ E = 3) (hν : 0 < ν)
    {u₀ : SolenoidalW1p E 2 (volume : Measure E)} {T : ℝ}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hu : ∀ T' < T, IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume u₀) 0 T' u)
    (hblow : ¬MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo 0 T))) :
    ¬IntegrableOn (fun t ↦ gradientForm volume (u t) (u t) ^ 2) (Ioo 0 T) := by
  obtain ⟨c, hc, h⟩ := exists_mul_pow_three_le_mul_gradientForm_sq E hE
  have hT := pos_of_not_memLp hblow
  have hcν : 0 < c * ν ^ 3 := by positivity
  intro hint
  -- `(t - T)⁻¹` would be integrable on `(0, T)`, as it is bounded by `‖∇u(t)‖₂⁴ / (c ν³)`.
  have hinv : IntegrableOn (fun t ↦ (t - T)⁻¹) (Ioo 0 T) := by
    refine (hint.div_const (c * ν ^ 3)).mono'
      (measurable_id.sub measurable_const).inv.aestronglyMeasurable ?_
    filter_upwards [(h hν u₀ T u hu hblow).2, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hTt : 0 < T - t := sub_pos.2 htI.2
    rw [norm_inv, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hTt, le_div_iff₀ hcν,
      inv_mul_eq_div, div_le_iff₀ hTt]
    linarith
  rcases intervalIntegrable_sub_inv_iff.1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hinv) with h0 | hmem
  · exact hT.ne h0
  · exact hmem right_mem_uIcc

end TauCeti
