/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Asymptotics of extended natural numbers between two ceilings

Hitting times, mixing times and other first times take values in `ℕ∞`, and bounds for them often
have the form `⌈a - w⌉₊ ≤ T ≤ ⌈a + w⌉₊` with a real main term `a` and a smaller real error `w`. If
`a → ∞` and `w = o(a)`, then `T` is eventually finite and asymptotically equivalent to `a`
(`Asymptotics.isEquivalent_toNat_of_ceil_le_of_le_ceil`). A frequent case is `a = (x / b) log x`
with an error of order `x` (`Asymptotics.isEquivalent_toNat_div_mul_log`).
-/

public section

open Filter

namespace Asymptotics

/-- If an `ℕ∞`-valued function `T` lies between `⌈a - w⌉₊` and `⌈a + w⌉₊`, where `a → ∞` and
`w = o(a)`, then `T` is asymptotically equivalent to `a`. -/
theorem isEquivalent_toNat_of_ceil_le_of_le_ceil {ι : Type*} {f : Filter ι} {T : ι → ℕ∞}
    {a w : ι → ℝ} (ha : Tendsto a f atTop) (hw : w =o[f] a)
    (h₁ : ∀ᶠ i in f, (⌈a i - w i⌉₊ : ℕ∞) ≤ T i) (h₂ : ∀ᶠ i in f, T i ≤ ⌈a i + w i⌉₊) :
    (fun i ↦ ((T i).toNat : ℝ)) ~[f] a := by
  have hone : (fun _ ↦ 1 : ι → ℝ) =o[f] a :=
    (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp ha)))
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) (hw.norm_left.add hone)
  filter_upwards [h₁, h₂, ha.eventually_ge_atTop 0] with i h₁ h₂ ha₀
  -- `T i` is a natural number `m`, and `|m - a i| ≤ |w i| + 1`.
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h₂)
  rw [← hm, Nat.cast_le] at h₁ h₂
  have hlow : a i - w i ≤ m := Nat.ceil_le.1 h₁
  have hupp : (m : ℝ) ≤ a i + |w i| + 1 :=
    (Nat.cast_le.2 (h₂.trans (Nat.ceil_le_ceil (by gcongr; exact le_abs_self _)))).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  rw [Pi.sub_apply, ← hm, ENat.toNat_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |w i| + 1), abs_le]
  constructor <;> linarith [le_abs_self (w i)]

/-- If an `ℕ∞`-valued function `T` is `(x / b) log x` up to an error of `C x` and rounding, where
`x → ∞` and `b > 0`, then `T` is asymptotically equivalent to `(x / b) log x`. -/
theorem isEquivalent_toNat_div_mul_log {ι : Type*} {f : Filter ι} {T : ι → ℕ∞} {x : ι → ℝ}
    {b C : ℝ} (hx : Tendsto x f atTop) (hb : 0 < b)
    (h₁ : ∀ᶠ i in f, (⌈x i / b * Real.log (x i) - C * x i⌉₊ : ℕ∞) ≤ T i)
    (h₂ : ∀ᶠ i in f, T i ≤ ⌈x i / b * Real.log (x i) + C * x i⌉₊) :
    (fun i ↦ ((T i).toNat : ℝ)) ~[f] fun i ↦ x i / b * Real.log (x i) := by
  refine isEquivalent_toNat_of_ceil_le_of_le_ceil
    ((hx.atTop_div_const hb).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hx)) ?_ h₁ h₂
  have h := (isBigO_refl x f).mul_isLittleO
    ((Real.isLittleO_const_log_atTop (c := 1)).comp_tendsto hx)
  simpa [Function.comp_def, div_eq_inv_mul, mul_assoc] using
    (h.const_mul_left C).const_mul_right (inv_ne_zero hb.ne')

end Asymptotics
