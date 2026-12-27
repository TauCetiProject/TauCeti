/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
-- `TauCeti.Analysis.SpecialFunctions.Pow.Integral` is imported privately: it supplies the
-- substitution `TauCeti.setLIntegral_comp_mul_left_mul_rpow`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_add_rpow_neg_mul_rpow`.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Beta integrals as lower integrals

`TauCeti.integral_rpow_mul_one_add_rpow` evaluates Euler's second beta integral
`∫₀^∞ x ^ (a - 1) (1 + x) ^ (-(a + b)) dx = Β(a, b)` as a Bochner integral. Layer cake arguments
in `ℝ≥0∞` need it as a lower integral and with the shift `1` replaced by an arbitrary scale
`l > 0`: substituting `t = l x` gives

`∫₀^∞ (l + t) ^ (-p) t ^ (s - 1) dt = Β(s, p - s) l ^ (s - p)` for `0 < s < p`.

This is the integral to which the layer cake formula reduces the moment `∫ (g - l)₊ ^ s dμ` of
the part of a function above the height `l`, when the superlevel sets of `g` decay like
`t ^ (-p)`.

Euler's first beta integral
`∫_c^w (s - c) ^ (a - 1) (w - s) ^ (b - 1) ds = Β(a, b) (w - c) ^ (a + b - 1)` gives, by Tonelli's
theorem and the substitution `w = s + t`, the **beta convolution** of two powers against any
measurable `g ≥ 0`:

`∫₀^∞ ∫₀^∞ s ^ (a - 1) t ^ (b - 1) g(s + t) dt ds = Β(a, b) ∫₀^∞ w ^ (a + b - 1) g(w) dw`.

It is the identity behind semigroup laws `I^a I^b = I^{a+b}` of fractional integrals of
nonnegative functions, with no integrability hypotheses; for instance it composes two averages
of the heat semigroup in the composition formula for Riesz kernels.

## Main statements

* `TauCeti.lintegral_ofReal_add_rpow_neg_mul_rpow`: Euler's second beta integral at scale `l`, as
  a lower integral.
* `TauCeti.lintegral_Ioo_sub_rpow_mul_sub_rpow`: Euler's beta integral on an interval, as a lower
  integral.
* `TauCeti.lintegral_rpow_mul_rpow_mul_add`: the beta convolution of two powers.
* `TauCeti.lintegral_pi_one_add_sum_rpow`: the multivariate Dirichlet–Beta integral on `(0, ∞)^ι`.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- **Euler's second beta integral at scale `l`**, as a lower integral: for `0 < s < p` and
`l > 0`,

`∫₀^∞ (l + t) ^ (-p) t ^ (s - 1) dt = Β(s, p - s) l ^ (s - p)`. -/
theorem lintegral_ofReal_add_rpow_neg_mul_rpow {s p l : ℝ} (hs : 0 < s) (hsp : s < p)
    (hl : 0 < l) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1)) =
      ENNReal.ofReal (beta s (p - s) * l ^ (s - p)) := by
  -- At unit scale this is `TauCeti.integral_rpow_mul_one_add_rpow`.
  have hunit : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 + x) ^ (-p)) * ENNReal.ofReal (x ^ (s - 1)) =
      ENNReal.ofReal (beta s (p - s)) := by
    have hint := integrableOn_rpow_mul_one_add_rpow hs (sub_pos.2 hsp)
    rw [add_sub_cancel] at hint
    rw [← integral_rpow_mul_one_add_rpow hs (sub_pos.2 hsp), add_sub_cancel,
      ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx : 0 < x := hx
      positivity
  -- The substitution `t = l x` costs the factor `l ^ (-s)`.
  have hscale := setLIntegral_comp_mul_left_mul_rpow (fun t => ENNReal.ofReal ((l + t) ^ (-p))) hl
    (S := Ioi 0) (T := Ioi 0) (fun x => by simp [mul_pos_iff_of_pos_left hl]) (s - 1)
  have hleft : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((l + l * x) ^ (-p)) *
      ENNReal.ofReal (x ^ (s - 1)) =
        ENNReal.ofReal (l ^ (-p)) * ENNReal.ofReal (beta s (p - s)) := by
    rw [← hunit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    rw [show l + l * x = l * (1 + x) by ring, Real.mul_rpow hl.le (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [hleft, sub_add_cancel] at hscale
  have hinv : ENNReal.ofReal (l ^ s) * ENNReal.ofReal (l ^ (-s)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl]
    simp
  calc _ = ENNReal.ofReal (l ^ s) * (ENNReal.ofReal (l ^ (-s)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by
      rw [← hscale, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [sub_eq_add_neg s p, Real.rpow_add hl]
      ring

/-- **Euler's beta integral on an interval**, as a lower integral: for `0 < a`, `0 < b` and
`c < w`, `∫_c^w (s - c) ^ (a - 1) (w - s) ^ (b - 1) ds = Β(a, b) (w - c) ^ (a + b - 1)`. -/
theorem lintegral_Ioo_sub_rpow_mul_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c w : ℝ}
    (hcw : c < w) :
    ∫⁻ s in Ioo c w, ENNReal.ofReal ((s - c) ^ (a - 1)) * ENNReal.ofReal ((w - s) ^ (b - 1)) =
      ENNReal.ofReal (beta a b * (w - c) ^ (a + b - 1)) := by
  rw [← integral_Ioo_sub_rpow_mul_sub_rpow ha hb hcw,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb c w)]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.2 hs.1).le _)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.2 hs.1).le _)
      (Real.rpow_nonneg (sub_pos.2 hs.2).le _)

/-- **The beta convolution of two powers**, as a lower integral: for `0 < a`, `0 < b` and a
measurable `g : ℝ → ℝ≥0∞`,

`∫₀^∞ ∫₀^∞ s ^ (a - 1) t ^ (b - 1) g(s + t) dt ds = Β(a, b) ∫₀^∞ w ^ (a + b - 1) g(w) dw`.

No integrability is assumed: both sides may be infinite. This is the identity behind the
semigroup laws of fractional integrals of nonnegative functions. -/
theorem lintegral_rpow_mul_rpow_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (a - 1)) * ENNReal.ofReal (t ^ (b - 1)) * g (s + t) =
      ENNReal.ofReal (beta a b) * ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (a + b - 1)) * g w := by
  -- The integrand in the variables `(s, w) = (s, s + t)`, supported on `s < w`.
  set F : ℝ → ℝ → ℝ≥0∞ := fun s w ↦
    ENNReal.ofReal (s ^ (a - 1)) * ENNReal.ofReal ((w - s) ^ (b - 1)) * g w with hF
  set K : ℝ → ℝ → ℝ≥0∞ := fun s w ↦ if s < w then F s w else 0 with hK
  have hKm : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  -- For fixed `s > 0`, the substitution `w = t + s` in the inner integral.
  have hleft : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (a - 1)) * ENNReal.ofReal (t ^ (b - 1)) * g (s + t) =
        ∫⁻ w in Ioi (0 : ℝ), K s w := by
    intro s (hs : 0 < s)
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun t ↦ t + s) (fun t _ ↦ ((hasDerivAt_id t).add_const s).hasDerivWithinAt)
      (add_left_injective s).injOn (F s)
    rw [image_add_const_Ioi, zero_add] at hsub
    have hKs : K s = (Ioi s).indicator (F s) := by
      ext w
      simp only [hK, indicator_apply, mem_Ioi]
    rw [hKs, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left hs.le, hsub]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hF, abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_right, add_comm s t]
  -- For fixed `w > 0`, the inner integral over `0 < s < w` is Euler's beta integral.
  have hright : ∀ w ∈ Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s w =
      ENNReal.ofReal (beta a b) * (ENNReal.ofReal (w ^ (a + b - 1)) * g w) := by
    intro w (hw : 0 < w)
    have hKw : (fun s ↦ K s w) = (Iio w).indicator (fun s ↦ F s w) := by
      ext s
      simp only [hK, indicator_apply, mem_Iio]
    rw [hKw, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_mul_const _ (by fun_prop), ← mul_assoc,
      ← ENNReal.ofReal_mul (beta_pos ha hb).le]
    simpa only [sub_zero] using congrArg (· * g w) (lintegral_Ioo_sub_rpow_mul_sub_rpow ha hb hw)
  calc _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), K s w :=
        setLIntegral_congr_fun measurableSet_Ioi hleft
    _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s w :=
        lintegral_lintegral_swap hKm.aemeasurable
    _ = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (beta a b) *
          (ENNReal.ofReal (w ^ (a + b - 1)) * g w) :=
        setLIntegral_congr_fun measurableSet_Ioi hright
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem lintegral_pi_fin_one_add_sum_rpow : ∀ {n : ℕ} {α : Fin n → ℝ} {s : ℝ},
    (∀ i, 0 < α i) → ∑ i, α i < s →
    ∫⁻ u in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        ENNReal.ofReal ((1 + ∑ i, u i) ^ (-s)) * ∏ i : Fin n, ENNReal.ofReal (u i ^ (α i - 1)) =
      ENNReal.ofReal ((∏ i, Real.Gamma (α i)) * Real.Gamma (s - ∑ i, α i) / Real.Gamma s)
  | 0, _, s, _, hs => by
    simp [div_self (Real.Gamma_pos_of_pos (by simpa using hs)).ne', volume_pi,
      Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi)]
  | n + 1, α, s, hα, hs => by
    have hfin : Measurable (fun u : Fin (n + 1) → ℝ ↦ ENNReal.ofReal ((1 + ∑ i, u i) ^ (-s)) *
        ∏ i : Fin (n + 1), ENNReal.ofReal (u i ^ (α i - 1))) :=
      (((measurable_const.add (Finset.measurable_sum _ fun i _ ↦
        measurable_pi_apply i)).pow_const _).ennreal_ofReal).mul
          (Finset.measurable_prod _ fun i _ ↦ ((measurable_pi_apply i).pow_const _).ennreal_ofReal)
    have hsum' : ∑ j : Fin n, α j.succ < s - α 0 := by rw [Fin.sum_univ_succ] at hs; linarith
    have has : α 0 < s := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n) _ ↦ (hα j.succ).le]
    rw [volume_pi, Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi),
      lintegral_pi_fin_succ_eq_lintegral_lintegral_finCons _ hfin.aemeasurable,
      ← Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi), ← volume_pi,
      setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi)
        (g := fun u ↦ ENNReal.ofReal (beta (α 0) (s - α 0)) *
          (ENNReal.ofReal ((1 + ∑ j, u j) ^ (-(s - α 0))) *
            ∏ j : Fin n, ENNReal.ofReal (u j ^ (α j.succ - 1)))) fun u hu ↦ by
          have hA : 0 < 1 + ∑ j : Fin n, u j := by
            linarith [Finset.sum_nonneg (s := Finset.univ)
              fun (j : Fin n) _ ↦ (hu j (mem_univ j)).le]
          simp_rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
            show ∀ t : ℝ, 1 + (t + ∑ j : Fin n, u j) = (1 + ∑ j : Fin n, u j) + t by intro; ring,
            ← mul_assoc]
          rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top),
            lintegral_ofReal_add_rpow_neg_mul_rpow (hα 0) has hA,
            ENNReal.ofReal_mul (beta_pos (hα 0) (sub_pos.2 has)).le, ← neg_sub s (α 0),
            mul_assoc],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_pi_fin_one_add_sum_rpow (fun j ↦ hα j.succ) hsum',
      ← ENNReal.ofReal_mul (beta_pos (hα 0) (sub_pos.2 has)).le]
    congr 1; rw [beta, add_sub_cancel, Fin.prod_univ_succ, Fin.sum_univ_succ, sub_sub]
    have hG := (Real.Gamma_pos_of_pos (sub_pos.2 has)).ne'; field_simp

/-- **Multivariate Dirichlet–Beta integral on `(0, ∞)^ι`**, as a lower integral: for a finite index
type `ι`, exponents `α i > 0`, and `∑ i, α i < s`,

`∫_{(0, ∞)^ι} (1 + ∑ u_i)^(-s) ∏ u_i^(α_i - 1) du = (∏ Γ(α_i)) Γ(s - ∑ α_i) / Γ(s)`. -/
theorem lintegral_pi_one_add_sum_rpow {ι : Type*} [Fintype ι] {α : ι → ℝ} {s : ℝ}
    (hα : ∀ i, 0 < α i) (hs : ∑ i, α i < s) :
    ∫⁻ u in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)),
        ENNReal.ofReal ((1 + ∑ i, u i) ^ (-s)) * ∏ i : ι, ENNReal.ofReal (u i ^ (α i - 1)) =
      ENNReal.ofReal ((∏ i, Real.Gamma (α i)) * Real.Gamma (s - ∑ i, α i) / Real.Gamma s) := by
  let e := Fintype.equivFin ι
  rw [volume_pi, Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi),
    ← lintegral_pi_comp_equiv (fun _ : Fin (Fintype.card ι) ↦ volume.restrict (Ioi (0 : ℝ))) e,
    ← Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi), ← volume_pi]
  have hsum : ∑ j : Fin (Fintype.card ι), α (e.symm j) = ∑ i : ι, α i :=
    e.symm.sum_comp α
  have hprod : ∏ j : Fin (Fintype.card ι), Real.Gamma (α (e.symm j)) = ∏ i : ι, Real.Gamma (α i) :=
    e.symm.prod_comp (fun i ↦ Real.Gamma (α i))
  rw [← hsum, ← hprod, ← lintegral_pi_fin_one_add_sum_rpow (fun j ↦ hα (e.symm j)) (hsum.symm ▸ hs)]
  refine lintegral_congr fun x ↦ ?_
  have h1 : ∑ i : ι, x (e i) = ∑ j : Fin (Fintype.card ι), x j := e.sum_comp x
  have h2 : ∏ i : ι, ENNReal.ofReal (x (e i) ^ (α i - 1)) =
      ∏ j : Fin (Fintype.card ι), ENNReal.ofReal (x j ^ (α (e.symm j) - 1)) := by
    simpa [Equiv.apply_symm_apply] using
      (e.symm.prod_comp fun i ↦ ENNReal.ofReal (x (e i) ^ (α i - 1))).symm
  rw [h1, h2]

end TauCeti
