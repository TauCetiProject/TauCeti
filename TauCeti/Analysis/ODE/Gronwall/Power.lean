/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# The differential inequality `y' ≤ C yᵖ`

Let `y` be a positive function, continuous on `[a, b]` and with a right derivative `y'` at every
point of `(a, b)`, such that `y' ≤ C yᵖ` there. For an exponent `p ≠ 1`, the primitive
`Φ(y) = y ^ (1 - p) / (1 - p)` of `y ^ (-p)` satisfies `(Φ ∘ y)' = y' y ^ (-p) ≤ C`, so

`y b ^ (1 - p) / (1 - p) - y a ^ (1 - p) / (1 - p) ≤ C (b - a)`

(`TauCeti.rpow_one_sub_div_sub_le_of_deriv_le_mul_rpow`). This is the differential form of
Bihari's nonlinear Grönwall inequality for a power nonlinearity; neither the sign of `C` nor that
of `y'` matters. All derivatives in this file are right derivatives, so `y` may have corners, as
for instance a maximum of finitely many differentiable energies does.

If `y` is only nonnegative and `p ≥ 1`, then once `y` vanishes it stays zero
(`TauCeti.eq_zero_of_deriv_le_mul_rpow`). For a superlinear power `p > 1` the inequality reads
`y a ^ (1 - p) - (p - 1) C (b - a) ≤ y b ^ (1 - p)`, and it has two consequences used in the
energy method for evolution equations, where `y ≥ 0` is a norm of the solution, which may vanish.

* **Bounds before blow-up.** Let `p = q + 1` with `q ≥ 0`, and let `y ≥ 0` be continuous on
  `[a, b]` with `y' ≤ C y ^ (q + 1)` on `(a, b)`. If `q C (b - a) y a ^ q < 1`, then
  `y b ^ q ≤ y a ^ q / (1 - q C (b - a) y a ^ q)`
  (`TauCeti.rpow_le_div_one_sub_of_deriv_le_mul_rpow`, and
  `TauCeti.pow_le_div_one_sub_of_deriv_le_mul_pow` for a natural number `q = n`). For `n = 1`
  this is the Riccati bound `y b ≤ y a / (1 - C (b - a) y a)`. For `C > 0` and `y a > 0` it bounds
  an `Hˢ` energy on those intervals `[a, b]`, of length less than `1 / (C y a)`, on which the
  energy is known to satisfy the differential inequality.
* **Blow-up rates.** If `y ≥ 0` is continuous on `[t, T)`, satisfies `y' ≤ C yᵖ` on `(t, T)` and is
  unbounded on `[t, T)`, then it is positive on `[t, T)`
  (`TauCeti.pos_of_deriv_le_mul_rpow_of_not_bddAbove`) and
  `y t ^ (1 - p) ≤ (p - 1) C (T - t)`
  (`TauCeti.rpow_one_sub_le_of_deriv_le_mul_rpow_of_not_bddAbove`). So `y t` is at least the value
  at `t` of the solution of `z' = C zᵖ` that blows up at `T`, so `y` cannot blow up more slowly
  than that solution, and a small value `y t` forces a late blow-up time `T`. For `p = n + 1`
  this is `1 / (n C (T - t)) ≤ y t ^ n`
  (`TauCeti.inv_le_pow_of_deriv_le_mul_pow_of_not_bddAbove`); for `n = 2` and `y = ‖∇u‖₂²`
  along a Navier–Stokes solution, whose enstrophy satisfies `y' ≤ C ν⁻³ y³`, it is Leray's
  lower bound on the rate of blow-up.

For `C > 0` the explicit solution `z t = (C (T - t))⁻¹` of `z' = C z²` on `(-∞, T)` attains both
bounds for `n = 1`, so their constants are optimal.

## Main results

* `TauCeti.rpow_one_sub_div_sub_le_of_deriv_le_mul_rpow`: the comparison for every `p ≠ 1`.
* `TauCeti.rpow_one_sub_sub_mul_le_of_deriv_le_mul_rpow`: its form for `p > 1`.
* `TauCeti.eq_zero_of_deriv_le_mul_rpow`: zero persistence for `p ≥ 1`.
* `TauCeti.pos_of_deriv_le_mul_rpow_of_not_bddAbove`: positivity before blow-up for `p ≥ 1`.
* `TauCeti.rpow_one_sub_le_of_deriv_le_mul_rpow_of_not_bddAbove`: the blow-up rate for `p > 1`.
* `TauCeti.rpow_le_div_one_sub_of_deriv_le_mul_rpow`: the bound before blow-up for `p = q + 1`.
* `TauCeti.pow_le_div_one_sub_of_deriv_le_mul_pow`: the bound before blow-up for `p = n + 1`.
* `TauCeti.inv_le_pow_of_deriv_le_mul_pow_of_not_bddAbove`: the blow-up rate for `p = n + 1`.
* `TauCeti.mul_sub_lt_of_sq_le_mul_hasDerivAt`: a function with `φ ^ 2 ≤ ν φ'` on `[a, b]`,
  `ν > 0`, satisfies `φ a (b - a) < ν`, the comparison with the Riccati solutions `ν / (c - s)`.

## References

* I. Bihari, *A generalization of a lemma of Bellman and its application to uniqueness problems
  of differential equations*, Acta Math. Acad. Sci. Hungar. 7 (1956), 81–94.
* W. S. Ozanski and B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
  modern review of "Sur le mouvement d'un liquide visqueux emplissant l'espace"*, in Partial
  Differential Equations in Fluid Mechanics, LMS Lecture Note Series 452 (2018), Corollaries
  3.11 and 3.12.
-/

public section

open Set

namespace TauCeti

variable {y y' : ℝ → ℝ} {C p : ℝ}

/-- **Bihari's inequality for a power nonlinearity.** If a positive function `y`, continuous on
`[a, b]`, satisfies `y' ≤ C yᵖ` in the interior for an exponent `p ≠ 1`, where `y'` is the right
derivative of `y`, then the primitive `y ^ (1 - p) / (1 - p)` of `y ^ (-p)` grows by at most
`C (b - a)` from `a` to `b`. -/
theorem rpow_one_sub_div_sub_le_of_deriv_le_mul_rpow {a b : ℝ} (hab : a ≤ b) (hp : p ≠ 1)
    (hy : ContinuousOn y (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < y t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ioo a b, y' t ≤ C * y t ^ p) :
    y b ^ (1 - p) / (1 - p) - y a ^ (1 - p) / (1 - p) ≤ C * (b - a) := by
  have hq : 1 - p ≠ 0 := sub_ne_zero.2 hp.symm
  have hexp : 1 - p - 1 = -p := by ring
  -- The function `t ↦ y t ^ (1 - p) / (1 - p)` has the right derivative `y' y ^ (-p) ≤ C`.
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun t ↦ y t ^ (1 - p) / (1 - p)) (g' := fun t ↦ y' t * y t ^ (-p)) (φ := fun _ ↦ C) hab
    ((hy.rpow_const fun t ht ↦ Or.inl (hpos t ht).ne').div_const _) (fun t ht ↦ ?_)
    continuousOn_const.integrableOn_Icc fun t ht ↦ ?_
  · simpa [mul_comm] using h
  all_goals have hyt := hpos t (Ioo_subset_Icc_self ht)
  · convert ((hy' t ht).Ioi_of_Ici.rpow_const (p := 1 - p) (Or.inl hyt.ne')).div_const (1 - p)
      using 1
    rw [hexp]
    field_simp
  · calc y' t * y t ^ (-p) ≤ C * y t ^ p * y t ^ (-p) := by
          gcongr
          exact hle t ht
      _ = C := by
          rw [mul_assoc, ← Real.rpow_add hyt]
          simp

/-- **Bihari's inequality for a superlinear power.** If a positive function `y`, continuous on
`[a, b]`, has a right derivative `y' ≤ C yᵖ` in the interior with `p > 1`, then
`y a ^ (1 - p) - (p - 1) C (b - a) ≤ y b ^ (1 - p)`. -/
theorem rpow_one_sub_sub_mul_le_of_deriv_le_mul_rpow {a b : ℝ} (hab : a ≤ b) (hp : 1 < p)
    (hy : ContinuousOn y (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < y t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ioo a b, y' t ≤ C * y t ^ p) :
    y a ^ (1 - p) - (p - 1) * C * (b - a) ≤ y b ^ (1 - p) := by
  have h := rpow_one_sub_div_sub_le_of_deriv_le_mul_rpow hab hp.ne' hy hpos hy' hle
  rw [← sub_div, div_le_iff_of_neg (by linarith)] at h
  linarith

/-- **Zero persistence for `y' ≤ C yᵖ`.** If a nonnegative function `y`, continuous on `[a, b]`,
has a right derivative `y' ≤ C yᵖ` on `(a, b)` with `p ≥ 1` and vanishes at some `c ∈ [a, b]`,
then it vanishes on `[c, b]`. -/
theorem eq_zero_of_deriv_le_mul_rpow {a b c : ℝ} (hp : 1 ≤ p)
    (hy : ContinuousOn y (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ioo a b, y' t ≤ C * y t ^ p) (hc : c ∈ Icc a b) (hyc : y c = 0) :
    ∀ t ∈ Icc c b, y t = 0 := by
  intro t ht
  -- Since `y ≤ M` on `[a, b]`, the inequality is linear: `y' ≤ K y` with `K = |C| M ^ (p - 1)`.
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hy
  have hM0 : 0 ≤ M := (hnonneg c hc).trans (hM (mem_image_of_mem y hc))
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ s ∈ Ioo a b, y' s ≤ K * y s := by
    refine ⟨|C| * M ^ (p - 1), by positivity, fun s hs ↦ ?_⟩
    have hs' := Ioo_subset_Icc_self hs
    have hys := hnonneg s hs'
    have hyM : y s ≤ M := hM (mem_image_of_mem y hs')
    calc y' s ≤ C * y s ^ p := hle s hs
      _ ≤ |C| * y s ^ p := by
          gcongr
          exact le_abs_self C
      _ = |C| * y s ^ (p - 1) * y s := by
          rw [mul_assoc, ← Real.rpow_add_one' hys (by linarith), sub_add_cancel]
      _ ≤ |C| * M ^ (p - 1) * y s := by
          gcongr
  -- Integrate it from `c`, where `y` vanishes, and apply Grönwall's inequality.
  have hycb : ContinuousOn y (Icc c b) := hy.mono (Icc_subset_Icc_left hc.1)
  have hint : ∀ s ∈ Icc c b, y s ≤ 0 + K * ∫ r in c..s, y r := fun s hs ↦ by
    have hsub : Icc c s ⊆ Icc c b := Icc_subset_Icc_right hs.2
    have hsub' : Ioo c s ⊆ Ioo a b := Ioo_subset_Ioo hc.1 hs.2
    simpa [hyc] using intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.1
      (hycb.mono hsub) (fun r hr ↦ (hy' r (hsub' hr)).Ioi_of_Ici)
      ((hycb.mono hsub).const_mul K).integrableOn_Icc fun r hr ↦ hK r (hsub' hr)
  refine le_antisymm ?_ (hnonneg t ⟨hc.1.trans ht.1, ht.2⟩)
  simpa using le_mul_exp_of_le_add_mul_integral hycb.integrableOn_Icc hK0
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hint) ht (hint t ht)

/-- **Positivity before blow-up for `y' ≤ C yᵖ`.** If a nonnegative function `y`, continuous on
`[t, T)`, has a right derivative `y' ≤ C yᵖ` on `(t, T)` with `p ≥ 1` and is unbounded on
`[t, T)`, then it is positive on `[t, T)`. -/
theorem pos_of_deriv_le_mul_rpow_of_not_bddAbove {t T s : ℝ} (hp : 1 ≤ p)
    (hy : ContinuousOn y (Ico t T)) (hnonneg : ∀ s ∈ Ico t T, 0 ≤ y s)
    (hy' : ∀ s ∈ Ioo t T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ∈ Ioo t T, y' s ≤ C * y s ^ p)
    (hunb : ¬BddAbove (y '' Ico t T)) (hs : s ∈ Ico t T) : 0 < y s := by
  refine (hnonneg s hs).lt_of_ne fun hys ↦ hunb ?_
  -- Otherwise `y` is bounded on the compact interval `[t, s]` and vanishes on `[s, T)`.
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hy.mono (Icc_subset_Ico_right hs.2))
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases le_total r s with hrs | hsr
  · exact le_max_of_le_left (hM ⟨r, ⟨hr.1, hrs⟩, rfl⟩)
  have hsub : Icc s r ⊆ Ico t T := Icc_subset_Ico hs.1 hr.2
  have hsub' : Ioo s r ⊆ Ioo t T := Ioo_subset_Ioo hs.1 hr.2.le
  rw [eq_zero_of_deriv_le_mul_rpow hp (hy.mono hsub) (fun u hu ↦ hnonneg u (hsub hu))
    (fun u hu ↦ hy' u (hsub' hu)) (fun u hu ↦ hle u (hsub' hu)) (left_mem_Icc.2 hsr) hys.symm
    r (right_mem_Icc.2 hsr)]
  exact le_max_right M 0

/-- **The blow-up rate for `y' ≤ C yᵖ`.** If a nonnegative function `y`, continuous on `[t, T)`,
has a right derivative `y' ≤ C yᵖ` on `(t, T)` with `p > 1` and is unbounded on `[t, T)`, then
`y t ^ (1 - p) ≤ (p - 1) C (T - t)`: `y t` is at least the value at `t` of the solution
`((p - 1) C (T - s)) ^ (-1 / (p - 1))` of `z' = C zᵖ` that blows up at `T`. Such a `y` is
positive on `[t, T)` by `pos_of_deriv_le_mul_rpow_of_not_bddAbove`. -/
theorem rpow_one_sub_le_of_deriv_le_mul_rpow_of_not_bddAbove {t T : ℝ} (hp : 1 < p)
    (hy : ContinuousOn y (Ico t T)) (hnonneg : ∀ s ∈ Ico t T, 0 ≤ y s)
    (hy' : ∀ s ∈ Ioo t T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ∈ Ioo t T, y' s ≤ C * y s ^ p) (hunb : ¬BddAbove (y '' Ico t T)) :
    y t ^ (1 - p) ≤ (p - 1) * C * (T - t) := by
  have hq : 1 - p < 0 := by linarith
  have hpos := fun s (hs : s ∈ Ico t T) ↦
    pos_of_deriv_le_mul_rpow_of_not_bddAbove hp.le hy hnonneg hy' hle hunb hs
  have ht : t ∈ Ico t T :=
    left_mem_Ico.2 (nonempty_Ico.1 (nonempty_of_not_bddAbove hunb).of_image)
  by_contra! hlt
  -- Otherwise `y ^ (1 - p)` stays above `m > 0` on `[t, T)`, so `y` stays below `m ^ (1 - p)⁻¹`.
  set m := y t ^ (1 - p) - max 0 ((p - 1) * C * (T - t)) with hm_def
  have hm : 0 < m := by
    have := Real.rpow_pos_of_pos (hpos t ht) (1 - p)
    rw [hm_def, sub_pos, max_lt_iff]
    exact ⟨this, hlt⟩
  refine hunb ⟨m ^ (1 - p)⁻¹, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  refine (Real.le_rpow_inv_iff_of_neg (hpos r hr) hm hq).2 ?_
  have hsub : Icc t r ⊆ Ico t T := Icc_subset_Ico_right hr.2
  have hcomp := rpow_one_sub_sub_mul_le_of_deriv_le_mul_rpow hr.1 hp (hy.mono hsub)
    (fun s hs ↦ hpos s (hsub hs)) (fun s hs ↦ hy' s (Ioo_subset_Ioo_right hr.2.le hs))
    (fun s hs ↦ hle s (Ioo_subset_Ioo_right hr.2.le hs))
  have hmax : (p - 1) * C * (r - t) ≤ max 0 ((p - 1) * C * (T - t)) := by
    rcases le_total 0 C with hC | hC
    · exact le_max_of_le_right
        (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (mul_nonneg (by linarith) hC))
    · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hC) (by linarith [hr.1]))
  linarith

/-- The exponent `1 - p` of the comparison, for `p = q + 1`. -/
private theorem rpow_one_sub_add_one {x q : ℝ} (hx : 0 ≤ x) : x ^ (1 - (q + 1)) = (x ^ q)⁻¹ := by
  rw [← Real.rpow_neg hx, sub_add_cancel_right]

/-- **The bound before blow-up for `y' ≤ C y^{q+1}`.** If a nonnegative function `y`, continuous
on `[a, b]`, has a right derivative `y' ≤ C y^{q+1}` in the interior with `q ≥ 0`, and
`q C (b - a) y a ^ q < 1`, then `y b ^ q ≤ y a ^ q / (1 - q C (b - a) y a ^ q)`. The function `y`
may vanish, as a norm can. For `q = 0` both sides are `1`. -/
theorem rpow_le_div_one_sub_of_deriv_le_mul_rpow {a b q : ℝ} (hab : a ≤ b) (hq : 0 ≤ q)
    (hy : ContinuousOn y (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ioo a b, y' t ≤ C * y t ^ (q + 1)) (hlt : q * C * (b - a) * y a ^ q < 1) :
    y b ^ q ≤ y a ^ q / (1 - q * C * (b - a) * y a ^ q) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  by_cases hpos : ∀ t ∈ Icc a b, 0 < y t
  · have h := rpow_one_sub_sub_mul_le_of_deriv_le_mul_rpow hab (lt_add_of_pos_left 1 hq) hy hpos
      hy' hle
    rw [rpow_one_sub_add_one (hnonneg a ha), rpow_one_sub_add_one (hnonneg b hb),
      add_sub_cancel_right] at h
    have hA := Real.rpow_pos_of_pos (hpos a ha) q
    have hB := Real.rpow_pos_of_pos (hpos b hb) q
    rw [le_div_iff₀ (by linarith)]
    -- Multiply `(y a ^ q)⁻¹ - q C (b - a) ≤ (y b ^ q)⁻¹` by `y a ^ q * y b ^ q`.
    have := mul_le_mul_of_nonneg_left h (mul_pos hA hB).le
    field_simp at this
    linarith
  -- Otherwise `y` vanishes somewhere in `[a, b]`, hence at `b`.
  push Not at hpos
  obtain ⟨c, hc, hyc⟩ := hpos
  rw [eq_zero_of_deriv_le_mul_rpow (le_add_of_nonneg_left hq.le) hy hnonneg hy' hle hc
    (le_antisymm hyc (hnonneg c hc)) b (right_mem_Icc.2 hc.2), Real.zero_rpow hq.ne']
  exact div_nonneg (Real.rpow_nonneg (hnonneg a ha) q) (by linarith)

/-- **The bound before blow-up for `y' ≤ C yⁿ⁺¹`.** If a nonnegative function `y`, continuous
on `[a, b]`, has a right derivative `y' ≤ C yⁿ⁺¹` in the interior, and
`n C (b - a) y a ^ n < 1`, then `y b ^ n ≤ y a ^ n / (1 - n C (b - a) y a ^ n)`. For `n = 1` this
is the Riccati bound `y b ≤ y a / (1 - C (b - a) y a)`. -/
theorem pow_le_div_one_sub_of_deriv_le_mul_pow {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ioo a b, y' t ≤ C * y t ^ (n + 1)) (hlt : n * C * (b - a) * y a ^ n < 1) :
    y b ^ n ≤ y a ^ n / (1 - n * C * (b - a) * y a ^ n) := by
  simpa using rpow_le_div_one_sub_of_deriv_le_mul_rpow (q := n) hab n.cast_nonneg hy hnonneg hy'
    (fun t ht ↦ by exact_mod_cast hle t ht) (by simpa using hlt)

/-- **The blow-up rate for `y' ≤ C yⁿ⁺¹`.** If a nonnegative function `y`, continuous on
`[t, T)`, has a right derivative `y' ≤ C yⁿ⁺¹` on `(t, T)` and is unbounded on `[t, T)`, then
`1 / (n C (T - t)) ≤ y t ^ n`. For `n = 2` this is Leray's lower bound on the rate of blow-up of
the enstrophy. For `n = 0` both sides are trivial, `0 ≤ 1`. -/
theorem inv_le_pow_of_deriv_le_mul_pow_of_not_bddAbove {t T : ℝ} {n : ℕ}
    (hy : ContinuousOn y (Ico t T)) (hnonneg : ∀ s ∈ Ico t T, 0 ≤ y s)
    (hy' : ∀ s ∈ Ioo t T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hle : ∀ s ∈ Ioo t T, y' s ≤ C * y s ^ (n + 1)) (hunb : ¬BddAbove (y '' Ico t T)) :
    (n * C * (T - t))⁻¹ ≤ y t ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have ht : t ∈ Ico t T :=
    left_mem_Ico.2 (nonempty_Ico.1 (nonempty_of_not_bddAbove hunb).of_image)
  have hp : (1 : ℝ) < n + 1 := lt_add_of_pos_left 1 (Nat.cast_pos.2 hn)
  have hle' : ∀ s ∈ Ioo t T, y' s ≤ C * y s ^ ((n : ℝ) + 1) := fun s hs ↦ by
    exact_mod_cast hle s hs
  have hyt := pos_of_deriv_le_mul_rpow_of_not_bddAbove hp.le hy hnonneg hy' hle' hunb ht
  have h := rpow_one_sub_le_of_deriv_le_mul_rpow_of_not_bddAbove hp hy hnonneg hy' hle' hunb
  rw [rpow_one_sub_add_one hyt.le, Real.rpow_natCast, add_sub_cancel_right] at h
  exact inv_le_of_inv_le₀ (pow_pos hyt n) h

/-- **A Riccati differential inequality.** Let `φ` be continuous on `[a, b]`, with derivative
`φ' s` at every `s ∈ (a, b)`, and suppose `φ s ^ 2 ≤ ν * φ' s` on `(a, b)` for a constant
`ν > 0`. Then `φ a * (b - a) < ν`. -/
theorem mul_sub_lt_of_sq_le_mul_hasDerivAt {φ φ' : ℝ → ℝ} {a b ν : ℝ} (hab : a ≤ b)
    (hν : 0 < ν) (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt φ (φ' s) s) (h : ∀ s ∈ Ioo a b, φ s ^ 2 ≤ ν * φ' s) :
    φ a * (b - a) < ν := by
  rcases le_or_gt (φ a) 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.2 hab)).trans_lt hν
  -- `φ` is nondecreasing, hence positive on `[a, b]`.
  have hmono : MonotoneOn φ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Icc] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hderiv s hs).deriv]
      exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h s hs)) hν
  have hpos : ∀ s ∈ Icc a b, 0 < φ s := fun s hs ↦
    ha.trans_le (hmono (left_mem_Icc.2 hab) hs hs.1)
  -- Apply Bihari's power inequality to the time-reversed function, with exponent `2`.
  have hrev : ∀ s ∈ Icc a b, a + b - s ∈ Icc a b := fun s hs ↦ by
    constructor <;> linarith [hs.1, hs.2]
  have hrev' : ∀ s ∈ Ioo a b, a + b - s ∈ Ioo a b := fun s hs ↦ by
    constructor <;> linarith [hs.1, hs.2]
  have hle := rpow_one_sub_div_sub_le_of_deriv_le_mul_rpow
    (y := fun s ↦ φ (a + b - s)) (y' := fun s ↦ -φ' (a + b - s))
    (p := 2) (C := -ν⁻¹) hab (by norm_num)
    (hcont.comp (continuous_const.sub continuous_id).continuousOn hrev)
    (fun s hs ↦ hpos _ (hrev s hs))
    (fun s hs ↦ by
      simpa only [Function.comp_def, mul_neg_one] using ((hderiv _ (hrev' s hs)).comp s
        ((hasDerivAt_id s).const_sub (a + b))).hasDerivWithinAt)
    (fun s hs ↦ by
      -- The bound `-φ' ≤ -ν⁻¹ * φ ^ 2` is `h` rearranged.
      rw [Real.rpow_two, neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ hν]
      exact h _ (hrev' s hs))
  -- With `p = 2` the primitive `y ^ (1 - p) / (1 - p)` is `-y⁻¹`.
  have hexp : (1 : ℝ) - 2 = -1 := by norm_num
  simp only [add_sub_cancel_right, add_sub_cancel_left, hexp, Real.rpow_neg_one, div_neg,
    div_one] at hle
  have key : (b - a) / ν + (φ b)⁻¹ ≤ (φ a)⁻¹ := by
    rw [div_eq_inv_mul]
    linarith
  have hb := inv_pos.2 (hpos b (right_mem_Icc.2 hab))
  have hlt : (b - a) / ν < (φ a)⁻¹ := by linarith
  rw [div_lt_iff₀ hν, inv_mul_eq_div, lt_div_iff₀ ha] at hlt
  rwa [mul_comm]

end TauCeti
