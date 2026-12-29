/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Algebra.ContinuedFractions.BackwardRecurrence
import TauCeti.Algebra.ContinuedFractions.Head
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Relations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.ParameterRatio
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.Order.Filter.AtTopBot.Parity

/-!
# The continued fraction of a ratio of Kummer functions

Let `𝐌(a, b, z)` be Olver's regularized Kummer function `Complex.regularizedHGFun {a} {b} z`, so
that `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. If `b` is not a nonpositive integer and
`𝐌(a + 1, b + 1, z) ≠ 0`, then (DLMF 13.5.1)

`M(a, b, z) / M(a + 1, b + 1, z) = 1 + u₁ z / (1 + u₂ z / (1 + ⋯))`,

with (DLMF 13.5.2)

`u_{2m+1} = (a - b - m) / ((b + 2m) (b + 2m + 1))`,
`u_{2m} = (a + m) / ((b + 2m - 1) (b + 2m))`.

Put `F(n) = M(a + ⌈n/2⌉, b + n, z)`. Two contiguous relations give
`F(n) = F(n + 1) + u_{n+1} z F(n + 2)`, and `F(n) → e^{z/2}`, since the ratio of the parameters
tends to `1/2`. The value of the fraction follows by
`TauCeti.tendsto_convs_contFrac_of_backward_of_tendsto_div`. The partial numerators may vanish, so
the terminating cases `a = -1, -2, …`, `a - b = 0, 1, …` and `z = 0` are included.

## Main results

* `Complex.tendsto_convs_regularizedHGFun_div`: the convergents of the fraction tend to
  `𝐌(a, b, z) / (b 𝐌(a + 1, b + 1, z)) = M(a, b, z) / M(a + 1, b + 1, z)`.

## References

* NIST Digital Library of Mathematical Functions, §13.5, <https://dlmf.nist.gov/13.5>.
* W. Gautschi, *Computational aspects of three-term recurrence relations*, SIAM Rev. 9 (1967),
  24–82.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §13.3, pp. 341–342.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.5,
  pp. 97–98.

The sequence `F` and its limit follow B. Braams, `lean-DLMF`, files
`DLMF/Confluent/KummerContinuedFractions.lean` and `DLMF/Confluent/ContinuedFractions.lean`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter TauCeti
open scoped Topology

namespace Complex

/-- The solution `F(n) = M(a + ⌈n/2⌉, b + n, z)` of the backward recurrence of the fraction. -/
private noncomputable def kummerContFracSol (a b z : ℂ) (n : ℕ) : ℂ :=
  Gamma (b + n) * regularizedHGFun {a + ((n + 1) / 2 : ℕ)} {b + n} z

/-- The partial numerators `u_{k+1} z` of the fraction. -/
private noncomputable def kummerContFracPartNum (a b z : ℂ) (k : ℕ) : ℂ :=
  (if k % 2 = 0 then a - b - (k / 2 : ℕ) else a + ((k + 1) / 2 : ℕ)) /
    ((b + k) * (b + k + 1)) * z

/-- The values of `F` at the even indices. -/
private theorem kummerContFracSol_two_mul (a b z : ℂ) (m : ℕ) :
    kummerContFracSol a b z (2 * m) =
      Gamma (b + 2 * m) * regularizedHGFun {a + m} {b + 2 * m} z := by
  have h : (2 * m + 1) / 2 = m := by omega
  simp only [kummerContFracSol, h, Nat.cast_mul, Nat.cast_ofNat]

/-- The values of `F` at the odd indices. -/
private theorem kummerContFracSol_two_mul_add_one (a b z : ℂ) (m : ℕ) :
    kummerContFracSol a b z (2 * m + 1) =
      Gamma (b + 2 * m + 1) * regularizedHGFun {a + m + 1} {b + 2 * m + 1} z := by
  have h : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [kummerContFracSol, h]
  push_cast
  simp only [add_assoc]

/-- The contiguous relations `F(n) = F(n + 1) + u_{n+1} z F(n + 2)`. -/
private theorem kummerContFracSol_eq_add {a b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (z : ℂ) (n : ℕ) :
    kummerContFracSol a b z n = kummerContFracSol a b z (n + 1) +
      kummerContFracPartNum a b z n * kummerContFracSol a b z (n + 2) := by
  have h₀ : b + n ≠ 0 := by simpa using add_natCast_ne_neg_natCast hb n 0
  have h₁ : b + n ≠ -1 := by simpa using add_natCast_ne_neg_natCast hb n 1
  have h₂ : (b + n) * (b + n + 1) ≠ 0 := mul_ne_zero h₀ fun h => h₁ (eq_neg_of_add_eq_zero_left h)
  rw [← sub_eq_iff_eq_add', kummerContFracPartNum, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff h₂, mul_comm]
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have hm : 2 * m / 2 = m := by omega
    have hrel := Gamma_mul_regularizedHGFun_singleton_sub_mul_add_one_left (a + m) h₀ h₁ z
    rw [ite_eq_left (by omega), hm, kummerContFracSol_two_mul, kummerContFracSol_two_mul_add_one,
      show 2 * m + 2 = 2 * (m + 1) by ring, kummerContFracSol_two_mul]
    push_cast at hrel ⊢
    linear_combination (norm := ring_nf) hrel
  · have hm : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hrel := Gamma_mul_regularizedHGFun_singleton_sub_mul (a + m + 1) h₀ h₁ z
    rw [ite_eq_right (by omega), hm, kummerContFracSol_two_mul_add_one,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, kummerContFracSol_two_mul,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, kummerContFracSol_two_mul_add_one]
    push_cast at hrel ⊢
    linear_combination (norm := ring_nf) hrel

/-- `F(n) → e^{z/2}`: along the even and the odd indices the ratio of the parameters tends to
`1/2`. -/
private theorem tendsto_kummerContFracSol (a b z : ℂ) :
    Tendsto (kummerContFracSol a b z) atTop (𝓝 (exp (1 / 2 * z))) := by
  have key (a b : ℂ) : Tendsto (fun m : ℕ =>
      Gamma (b + 2 * m) * regularizedHGFun {a + m} {b + 2 * m} z) atTop
        (𝓝 (exp (1 / 2 * z))) := by
    refine tendsto_Gamma_mul_regularizedHGFun_singleton_exp ?_ ?_ ?_ z
    · exact (tendsto_const_add_cobounded b).comp
        ((tendsto_mul_left_cobounded two_ne_zero).comp tendsto_natCast_atTop_cobounded)
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-b.re)]
        with m hm
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
      linarith [m.cast_nonneg (α := ℝ)]
    · simpa only [one_mul] using
        tendsto_add_mul_div_add_mul_atTop_nhds a b 1 (d := (2 : ℂ)) two_ne_zero
  refine tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one
    ((key a b).congr fun m => (kummerContFracSol_two_mul a b z m).symm)
    ((key (a + 1) (b + 1)).congr fun m => ?_)
  rw [kummerContFracSol_two_mul_add_one, add_right_comm a, add_right_comm b]

/-- **The continued fraction of a ratio of Kummer functions** (DLMF 13.5.1, with the partial
numerators 13.5.2): if `b` is not a nonpositive integer and `𝐌(a + 1, b + 1, z) ≠ 0`, the
convergents of `1 + u₁ z / (1 + u₂ z / (1 + ⋯))` tend to
`𝐌(a, b, z) / (b 𝐌(a + 1, b + 1, z)) = M(a, b, z) / M(a + 1, b + 1, z)`. Vanishing partial
numerators are allowed, so terminating fractions are included. -/
theorem tendsto_convs_regularizedHGFun_div {a b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) {z : ℂ}
    (hz : regularizedHGFun {a + 1} {b + 1} z ≠ 0) :
    Tendsto (fun n => (⟨1, Stream'.Seq.ofStream fun k : ℕ =>
        ⟨(if k % 2 = 0 then (a - b - (k / 2 : ℕ)) else (a + ((k + 1) / 2 : ℕ))) /
          ((b + k) * (b + k + 1)) * z, 1⟩⟩ : GenContFract ℂ).convs n) atTop
      (𝓝 (regularizedHGFun {a} {b} z / (b * regularizedHGFun {a + 1} {b + 1} z))) := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hG : Gamma b ≠ 0 := Gamma_ne_zero hb
  have hF₀ : kummerContFracSol a b z 0 = Gamma b * regularizedHGFun {a} {b} z := by
    simp [kummerContFracSol]
  have hF₁ : kummerContFracSol a b z 1 = b * Gamma b * regularizedHGFun {a + 1} {b + 1} z := by
    simp [kummerContFracSol, Gamma_add_one _ hb0]
  have hF₁0 : kummerContFracSol a b z 1 ≠ 0 := hF₁ ▸ mul_ne_zero (mul_ne_zero hb0 hG) hz
  have hlim := tendsto_kummerContFracSol a b z
  obtain ⟨hdens, hconvs⟩ := tendsto_convs_contFrac_of_backward_of_tendsto_div
    (a := fun n => kummerContFracPartNum a b z (n - 1)) (b := fun _ => 1)
    (g := fun n => kummerContFracSol a b z (n + 1))
    (fun n => by simpa using kummerContFracSol_eq_add hb z (n + 1)) hF₁0 <| by
      simpa [exp_ne_zero, Pi.div_def, add_assoc] using (hlim.comp (tendsto_add_atTop_nat 2)).div
        (hlim.comp (tendsto_add_atTop_nat 1)) (exp_ne_zero _)
  have hval : 1 + kummerContFracPartNum a b z 0 * kummerContFracSol a b z 2 /
      kummerContFracSol a b z 1 =
        regularizedHGFun {a} {b} z / (b * regularizedHGFun {a + 1} {b + 1} z) := by
    rw [one_add_div hF₁0, ← kummerContFracSol_eq_add hb z 0, hF₀, hF₁]
    field_simp
  rw [← hval]
  refine (hconvs.const_add 1).congr' (hdens.mono fun n hn => ?_)
  simp only [contFrac_def, add_tsub_cancel_right, kummerContFracPartNum] at hn ⊢
  exact (GenContFract.convs_mk_eq_head_add 1 _ hn).symm

end Complex
