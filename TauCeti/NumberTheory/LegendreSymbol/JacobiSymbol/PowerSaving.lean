/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ExceptionalGap
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ProgressionCancellation
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.PairUniqueness
import TauCeti.NumberTheory.MulChar.Real
import TauCeti.NumberTheory.PrimeCounting.ExceptionalWindow
import TauCeti.NumberTheory.PrimeCounting.WindowBudget

/-!
# Power savings for Jacobi sums over prime progressions

In a square-root prime window, a Jacobi sum exceeding a prescribed relative power saving
must have a surviving correction from an exceptional zero above the common cutoff for all
short refinements of the progression. The cutoff is independent of the particular Jacobi
modulus. This isolates the term to which one applies Landau–Page across different moduli.

The argument is the exceptional-term comparison in Levent Alpöge's
[formalization of Dirichlet GRH](https://github.com/leanprover-community/riemann-hypothesis),
using relative prime-counting estimates of the form in P. X. Gallagher, *A large sieve density
estimate near σ = 1*, Invent. Math. 11 (1970), 329–339. The endpoint estimates are inputs.
-/

public section

open Chebyshev DirichletCharacter Filter Finset Real TauCeti.Real

namespace TauCeti

open scoped Classical in
private theorem eventually_abs_sum_jacobiSym_le_of_endpoint_errors :
    ∀ᶠ U : ℝ in atTop,
      ∀ {m s : ℕ} [NeZero m] [NeZero s], Odd s → s ≠ 1 → Squarefree s → s.Coprime m →
      ∀ (χ : DirichletCharacter ℝ (m * s)) (a : (ZMod m)ˣ) {c β γ v w e D : ℝ},
      β ∈ Set.Icc (1 / 2 : ℝ) 1 → γ ∈ Set.Icc (1 / 2 : ℝ) 1 → |v| ≤ 1 → w ≤ 1 →
      0 ≤ e → e ≤ 1 / 5 →
      (v ≠ 0 → IsExceptionalPair (χ.ringHomComp Complex.ofRealHom) c β) →
      (0 < w → ∃ φ : DirichletCharacter ℂ m, φ.IsExceptionalPair c γ) →
      Set.Subsingleton {p : DirichletCharacter ℂ (m * s) × ℝ | p.1.IsExceptionalPair c p.2} →
      log (m * s : ℕ) / c ≤ log U →
      let E := fun x : ℝ ↦ (logIntegral x - w * logIntegral (x ^ γ)) / (m.totient : ℝ)
      let F := fun (x : ℝ) (b : (ZMod (m * s))ˣ) ↦
        (logIntegral x - (v * logIntegral (x ^ β)) * χ b) / ((m * s).totient : ℝ)
      let P := (Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊).filter
        (fun p : ℕ ↦ (p : ZMod m) = (a : ZMod m))
      let J := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
      (∀ {x : ℝ}, √U ≤ x → ∀ {M : ℕ}, M = m ∨ M = m * s →
        D * (exp (-(c * log x / log M)) + exp (-(c * √(log x)))) ≤ e) →
      (∀ x ∈ ({√U, U} : Set ℝ), |(primeCountAP m a x : ℝ) - E x| ≤
        D * (exp (-(c * log x / log m)) + exp (-(c * √(log x)))) * E x) →
      (∀ x ∈ ({√U, U} : Set ℝ), ∀ b : (ZMod (m * s))ˣ, ZMod.unitsMap (dvd_mul_right m s) b = a →
        |(primeCountAP (m * s) b x : ℝ) - F x b| ≤
          D * (exp (-(c * log x / log (m * s : ℕ))) + exp (-(c * √(log x)))) * F x b) →
      |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤
        (3 * e / (1 - e) + (if (J * χ).FactorsThrough m then 24 * |v| * U ^ (β - 1) else 0)) *
          P.card := by
  filter_upwards [eventually_abs_sum_primesLE_sdiff_filter_jacobiSym_le_of_relative_error,
    eventually_ge_atTop (16 : ℝ)] with U hbound hU
  intro m s _ _ hs hs₁ hsq hsm χ a c β γ v w e D hβ hγ hv hw he he' hfine hcoarse huniq hgap E F
    _ _ herr hE hF
  have hfour : 4 ≤ √U := le_sqrt_of_sq_le (by norm_num; exact hU)
  have hsU : √U ≤ U := sqrt_le_self_iff.mpr (.inr (by linarith))
  have hxlarge {x : ℝ} (hx : x ∈ ({√U, U} : Set ℝ)) : √U ≤ x := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    exact hx.elim (fun h ↦ h.ge) (fun h ↦ h ▸ hsU)
  have hmain {x r t : ℝ} (hx : √U ≤ x) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1) (ht : t ≤ 1) :
      0 ≤ logIntegral x - t * logIntegral (x ^ r) := by
    have hx₄ := hfour.trans hx
    have hl : 2 ≤ x ^ r := by
      calc
        2 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx₄)
        _ = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
        _ ≤ x ^ r := rpow_le_rpow_of_exponent_le (by linarith) hr.1
    have hb := mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow (by linarith) hr.2 hl ht
    exact (by positivity [sub_nonneg.mpr hr.2, log_nonneg (by linarith : 1 ≤ x)] :
      0 ≤ x * (min 1 ((1 - r) * log x) / 2) / log x).trans hb
  have hsmall {x : ℝ} (hx : x ∈ ({√U, U} : Set ℝ)) :
      |(primeCountAP m a x : ℝ) - E x| ≤ E x / 5 := by
    have hEn : 0 ≤ E x := div_nonneg (hmain (hxlarge hx) hγ hw) (Nat.cast_nonneg _)
    exact ((hE x hx).trans (mul_le_mul_of_nonneg_right (herr (hxlarge hx) (.inl rfl)) hEn)).trans
      ((mul_le_mul_of_nonneg_right he' hEn).trans_eq (by ring))
  refine hbound hs hs₁ hsq hsm χ a he (he'.trans_lt (by norm_num)) hβ.1 hγ hw
    (by linarith [neg_le_of_abs_le (hsmall (x := U) (by simp))])
    (by linarith [le_of_abs_le (hsmall (x := √U) (by simp))]) ?_ ?_
  · intro x hx b hb
    have hu : |χ b| = 1 := by simpa only [Real.norm_eq_abs] using MulChar.norm_apply_unit χ b
    have hvb : v * χ b ≤ 1 := (le_abs_self _).trans (by rwa [abs_mul, hu, mul_one])
    have hFn : 0 ≤ F x b := div_nonneg (by
      simpa only [mul_assoc, mul_comm (logIntegral (x ^ β))] using
        hmain (hxlarge hx) hβ hvb) (Nat.cast_nonneg _)
    exact (hF x hx b hb).trans (mul_le_mul_of_nonneg_right (herr (hxlarge hx) (.inr rfl)) hFn)
  · intro hJ hv₀ hw₀
    obtain ⟨φ, hφ⟩ := hcoarse hw₀
    exact one_le_gap_mul_log_of_jacobi_correction hs hs₁ hsq hsm hφ (hfine hv₀) huniq hJ hgap

open scoped Classical in
private theorem abs_sum_jacobiSym_le_of_correction_le {m s : ℕ} [NeZero s]
    (χ : DirichletCharacter ℝ (m * s)) (P : Finset ℕ) {e v U β R : ℝ}
    (he : e ≤ 1 / 16) (hR : 0 ≤ R) (heR : 16 * e = R)
    (hbound : |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤
      (3 * e / (1 - e) + (if ((jacobiChar ℝ s).changeLevel (dvd_mul_left s m) * χ).FactorsThrough m
        then 24 * |v| * U ^ (β - 1) else 0)) * P.card)
    (hcorrection : ((jacobiChar ℝ s).changeLevel (dvd_mul_left s m) * χ).FactorsThrough m →
      v ≠ 0 → 24 * |v| * U ^ (β - 1) ≤ R / 2) :
    |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤ R * P.card := by
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hehalf : 3 * e / (1 - e) ≤ R / 2 := by
    have he₀ : 0 ≤ e := by linarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : 0 < 1 - e), ← heR]
    nlinarith only [he₀, mul_nonneg he₀ (sub_nonneg.mpr he)]
  split_ifs with hJ
  · by_cases hv₀ : v = 0
    · simpa only [hv₀, abs_zero, mul_zero, zero_mul, add_zero] using hehalf.trans
        (by linarith : R / 2 ≤ R)
    linarith only [hehalf, hcorrection hJ hv₀]
  · linarith only [hehalf, hR]

/-- The window-budget scale separation with constant at least `1` puts `U` above `Y`. -/
private theorem le_of_mul_log_mul_add_log_le_log {C Y U : ℝ} {m : ℕ} (hC : 1 ≤ C)
    (hY : 0 < Y) (hlogY : 1 ≤ log Y) (hU : 0 < U)
    (hsize : C * log Y * (log m + log Y) ≤ log U) : Y ≤ U := by
  have hm := log_natCast_nonneg m
  refine (log_le_log_iff hY hU).mp <| calc
    log Y ≤ log Y * (log m + log Y) := le_mul_of_one_le_right (by linarith) (by linarith)
    _ ≤ C * (log Y * (log m + log Y)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hC
    _ = C * log Y * (log m + log Y) := (mul_assoc ..).symm
    _ ≤ log U := hsize

/-- Under the window-budget scale separation with constant `1 / c`, the logarithm of any
refined modulus `M ≤ m * Y ^ A` is at most `c * log U`, the size needed for non-depletion. -/
private theorem log_div_le_log_of_mul_log_le_log {A c Y U M : ℝ} {m : ℕ} (hc : 0 < c)
    (hY : 1 ≤ Y) (hlogY : 1 ≤ log Y) (hM : 1 < M) (hMY : M ≤ m * Y ^ A) (hU : 0 < U)
    (hsize : 2 * max 1 A * (1 / c) * log Y * (log m + log Y) ≤ log U) :
    log M / c ≤ log U := by
  have hlogU : 0 ≤ log U := hsize.trans' <| by
    have := log_natCast_nonneg m
    positivity
  have hsU : √U ≤ U := sqrt_le_self_iff.mpr (.inr ((log_nonneg_iff hU).mp hlogU))
  have hb := mul_log_mul_max_log_le_log (A := A) (C := 1 / c) (V := U) (by positivity)
    hY (zero_lt_one.trans hM) hMY hU hsU hsize
  have hlogM : 0 ≤ log M := log_nonneg hM.le
  calc
    log M / c = (1 / c) * log M := by ring
    _ ≤ (1 / c) * (log Y * max (log M) (log Y)) :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
        (le_mul_of_one_le_left (hlogM.trans (le_max_left _ _)) hlogY)) (by positivity)
    _ ≤ _ := by simpa only [mul_assoc] using hb

/-- A relative error of at most `y / (16 * max D 1)`, scaled by `D`, is at most `y / 16`. -/
private theorem mul_le_div_of_le_div_mul_max {D t y : ℝ} (ht : 0 ≤ t)
    (hty : t ≤ 1 / (16 * max D 1) * y) : D * t ≤ y / 16 := by
  have hD : 0 < max D 1 := zero_lt_one.trans_le (le_max_right ..)
  calc
    D * t ≤ max D 1 * t := mul_le_mul_of_nonneg_right (le_max_left ..) ht
    _ ≤ max D 1 * (1 / (16 * max D 1) * y) := mul_le_mul_of_nonneg_left hty hD.le
    _ = y / 16 := by field_simp

/-- An error bound valid for every modulus in `(1, m * Y ^ A]` covers both the coarse modulus `m`
and its refinement `m * s`. -/
private theorem mul_error_le_of_modulus_le {m s : ℕ} [NeZero s] {A Y U D c e : ℝ}
    (hm : (2 : ℝ) ≤ m) (hM : 1 < ((m * s : ℕ) : ℝ)) (hMY : ((m * s : ℕ) : ℝ) ≤ m * Y ^ A)
    (hrel : ∀ {M x : ℝ}, 1 < M → M ≤ m * Y ^ A → √U ≤ x →
      D * (exp (-(c * log x / log M)) + exp (-(c * √(log x)))) ≤ e) {x : ℝ} (hx : √U ≤ x)
    {M : ℕ} (hMm : M = m ∨ M = m * s) :
    D * (exp (-(c * log x / log M)) + exp (-(c * √(log x)))) ≤ e := by
  rcases hMm with rfl | rfl
  · exact hrel (by linarith)
      ((Nat.cast_le.mpr (Nat.le_mul_of_pos_right M (NeZero.pos s))).trans hMY) hx
  · exact hrel hM hMY hx

open scoped Classical in
/-- Relative prime-counting estimates at `√U` and `U` give the Jacobi sum on a reduced class
modulo `m` a relative saving `Y ^ (-B)`, unless the exceptional character modulo `m * s` both
survives Jacobi averaging and has a zero above `1 - κ / log (m * Y ^ A)`. The threshold and the
required separation of `log U` from `log Y * (log m + log Y)` are uniform over `s ≤ Y ^ A`.

The coefficient `v` is zero when there is no fine correction. A positive coarse correction
`w` requires a coarse exceptional pair; a nonpositive correction does not deplete the count.
The width `c` of the exceptional-pair convention can be any positive width below `c₀`, while
`κ` is the separately chosen width of the common cutoff. -/
theorem exists_eventually_abs_sum_primesLE_sdiff_filter_jacobiSym_le_or_isExceptionalPair
    {κ : ℝ} (hκ : 0 < κ) (A B D : ℝ) :
    ∃ c₀ > (0 : ℝ), ∀ {c : ℝ}, 0 < c → c ≤ c₀ → ∃ C ≥ (1 : ℝ), ∀ᶠ Y : ℝ in atTop,
      ∀ {m s : ℕ} [NeZero m] [NeZero s], 2 ≤ m → Odd s → s ≠ 1 → Squarefree s → s.Coprime m →
      (s : ℝ) ≤ Y ^ A → ∀ {U : ℝ}, 0 < U → C * log Y * (log m + log Y) ≤ log U →
      ∀ (χ : DirichletCharacter ℝ (m * s)) (a : (ZMod m)ˣ) {β γ v w : ℝ},
      β ∈ Set.Icc (1 / 2 : ℝ) 1 → γ ∈ Set.Icc (1 / 2 : ℝ) 1 → |v| ≤ 1 → w ≤ 1 →
      (v ≠ 0 → IsExceptionalPair (χ.ringHomComp Complex.ofRealHom) c β) →
      (0 < w → ∃ φ : DirichletCharacter ℂ m, φ.IsExceptionalPair c γ) →
      let E := fun x : ℝ ↦ (logIntegral x - w * logIntegral (x ^ γ)) / (m.totient : ℝ)
      let F := fun (x : ℝ) (b : (ZMod (m * s))ˣ) ↦
        (logIntegral x - (v * logIntegral (x ^ β)) * χ b) / ((m * s).totient : ℝ)
      let P := (Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊).filter
        (fun p : ℕ ↦ (p : ZMod m) = (a : ZMod m))
      (∀ x ∈ ({√U, U} : Set ℝ), |(primeCountAP m a x : ℝ) - E x| ≤
        D * (exp (-(c * log x / log m)) + exp (-(c * √(log x)))) * E x) →
      (∀ x ∈ ({√U, U} : Set ℝ), ∀ b : (ZMod (m * s))ˣ, ZMod.unitsMap (dvd_mul_right m s) b = a →
        |(primeCountAP (m * s) b x : ℝ) - F x b| ≤
          D * (exp (-(c * log x / log (m * s : ℕ))) + exp (-(c * √(log x)))) * F x b) →
      |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤ Y ^ (-B) * P.card ∨
        v ≠ 0 ∧ ((jacobiChar ℝ s).changeLevel (dvd_mul_left s m) * χ).FactorsThrough m ∧
          IsExceptionalPair (χ.ringHomComp Complex.ofRealHom) c β ∧
          1 - κ / log ((m : ℝ) * Y ^ A) < β := by
  obtain ⟨c₀, hc₀, _, huniq⟩ := LFunctions.exists_isExceptionalPair_subsingleton
  refine ⟨c₀, hc₀, fun {c} hc hwidth ↦ ?_⟩
  -- Choose uniform margins for the relative errors, the cutoff term, and non-depletion.
  let B' := max B 0
  let D' := max D 1
  obtain ⟨C₁, hC₁, herror⟩ :=
    exists_eventually_exp_neg_mul_log_div_add_exp_neg_mul_sqrt_log_le_mul_rpow
      hc (show 0 < 1 / (16 * D') by positivity) A B'
  obtain ⟨C₂, _, hterm⟩ := exists_eventually_mul_rpow_sub_one_le_mul_rpow_of_le_exceptional_cutoff
    hκ (show 0 < (1 / 2 : ℝ) by norm_num) A B' 24
  obtain ⟨T, hT⟩ := eventually_abs_sum_jacobiSym_le_of_endpoint_errors.exists_forall_of_atTop
  let C := max (max C₁ C₂) (2 * max 1 A * (1 / c))
  have hC : 1 ≤ C := hC₁.trans (le_max_left C₁ C₂ |>.trans (le_max_left ..))
  refine ⟨C, hC, ?_⟩
  filter_upwards [herror, hterm, eventually_ge_atTop (max T 16),
    tendsto_log_atTop.eventually_ge_atTop 1] with Y herr hterm hY hlogY
  intro m s _ _ hm hs hs₁ hsq hsm hsA U hU hscale χ a β γ v w hβ hγ hv hw hfine hcoarse E F P hE hF
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by have := NeZero.pos s; omega)
  have hM : 1 < ((m * s : ℕ) : ℝ) := by push_cast; nlinarith
  have hMY : ((m * s : ℕ) : ℝ) ≤ (m : ℝ) * Y ^ A := by push_cast; gcongr
  have hmY : 1 < (m : ℝ) * Y ^ A := hM.trans_le hMY
  have hY₁ : 1 ≤ Y := by linarith [le_max_right T (16 : ℝ)]
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY₁
  have hsizes {K : ℝ} (hK : K ≤ C) : K * log Y * (log m + log Y) ≤ log U :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
      (by positivity [log_natCast_nonneg m])).trans hscale
  have hYU : Y ≤ U := le_of_mul_log_mul_add_log_le_log hC hY₀ hlogY hU hscale
  let e := Y ^ (-B') / 16
  have he : 0 ≤ e := by positivity
  have he₁ : e ≤ 1 / 16 := by
    simpa only [e, rpow_zero] using div_le_div_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hY₁ (neg_nonpos.mpr (le_max_right B 0)))
      (by norm_num : (0 : ℝ) ≤ 16)
  -- Use the same error tolerance for the coarse and refined main terms.
  have hrel {M x : ℝ} (hM : 1 < M) (hMY : M ≤ (m : ℝ) * Y ^ A) (hx : √U ≤ x) :
      D * (exp (-(c * log x / log M)) + exp (-(c * √(log x)))) ≤ e :=
    mul_le_div_of_le_div_mul_max (by positivity)
      (herr m M U x hM hMY hU hx (hsizes (le_max_left C₁ C₂ |>.trans (le_max_left ..))))
  -- Non-depletion applies at the largest of the two moduli.
  have hgap : log (m * s : ℕ) / c ≤ log U :=
    log_div_le_log_of_mul_log_le_log hc hY₁ hlogY hM hMY hU (hsizes (le_max_right ..))
  have hbound := hT U ((le_max_left T 16).trans (hY.trans hYU)) hs hs₁ hsq hsm χ a
    hβ hγ hv hw he (he₁.trans (by norm_num)) hfine hcoarse (huniq hwidth _) hgap
    (mul_error_le_of_modulus_le hm₂ hM hMY hrel) hE hF
  -- If the exceptional alternative fails, each contribution costs at most half the budget.
  by_contra! hbad
  apply hbad.1.not_ge
  have hre : 16 * e = Y ^ (-B') := by dsimp only [e]; ring
  refine (abs_sum_jacobiSym_le_of_correction_le χ P he₁ (by positivity) hre hbound ?_).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hY₁ (neg_le_neg (le_max_left B 0)))
      (Nat.cast_nonneg _))
  intro hJ hv₀
  have hterm' := hterm m ((m : ℝ) * Y ^ A) U β hmY le_rfl hU
    (hsizes ((le_max_right C₁ C₂).trans (le_max_left ..))) (hbad.2 hv₀ hJ (hfine hv₀))
  have habs : 24 * |v| * U ^ (β - 1) ≤ 24 * U ^ (β - 1) := by gcongr; linarith
  linarith only [habs, hterm']

end TauCeti
