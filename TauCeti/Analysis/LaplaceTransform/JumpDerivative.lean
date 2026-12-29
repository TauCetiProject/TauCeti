/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# The Laplace transform of the derivative of a function with jumps

Let `f` be, on `(0, ∞)`, a primitive of `g` plus finitely many jumps: `j i` at the point `a i ≥ 0`.
If the Laplace integrals of `f` and `g` converge absolutely at `s`, then

`∫₀^∞ e^(-s t) g(t) dt = s ∫₀^∞ e^(-s t) f(t) dt - f(0+) - ∑ᵢ e^(-s aᵢ) jᵢ`,

where a jump at `0` is counted separately from the constant `f(0+)` of the primitive. There is no
condition on the sign of `Re s` and no growth condition on `f`. The second form of the rule is for a
function that agrees with a primitive of `g` on each interval of a partition
`0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_m < ∞`; the jump at an interior point of the partition is the difference of the
one-sided limits.

## Main results

* `TauCeti.hasLaplace_deriv_of_primitive_add_jumps`: the rule for a primitive plus jumps.
* `TauCeti.hasLaplace_deriv_of_piecewise_primitive`: the rule for a piecewise primitive.

## References

* NIST *Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/1.14.iii>, equation
  1.14.28.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The step `j` at `a ≥ 0`, multiplied by `e^((s - 1) (t - a))`, has the Laplace transform
`e^(-s a) j` at `s`. -/
private theorem hasLaplace_indicator_Ici_cexp_smul {a : ℝ} (ha : 0 ≤ a) (s : ℂ) (j : E) :
    HasLaplace ((Ici a).indicator fun t ↦ Complex.exp ((s - 1) * (t - a : ℝ)) • j) s
      (Complex.exp (-s * a) • j) :=
  (hasLaplace_cexp_mul_smul_const_iff.2
    ⟨.inr (by simp), by simp⟩ : HasLaplace (fun t : ℝ ↦ Complex.exp ((s - 1) * t) • j) s j)
    |>.indicator_Ici_comp_sub_right ha

/-- The step at `a ≥ 0` multiplied by `e^(w (t - a))` is the step plus `w` times the primitive of
that product. -/
private theorem indicator_Ici_cexp_smul_eq {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (j : E) (t : ℝ) :
    (Ici a).indicator (fun t ↦ Complex.exp (w * (t - a : ℝ)) • j) t =
      (Ici a).indicator (fun _ ↦ j) t +
        ∫ u in (0 : ℝ)..t, w • (Ici a).indicator (fun t ↦ Complex.exp (w * (t - a : ℝ)) • j) u := by
  rcases lt_or_ge t a with hta | hat
  · have h0 : ∫ u in (0 : ℝ)..t,
        w • (Ici a).indicator (fun t ↦ Complex.exp (w * (t - a : ℝ)) • j) u = 0 :=
      (intervalIntegral.integral_congr_uIoo fun u hu ↦ by
        rw [indicator_of_notMem (notMem_Ici.2 (hu.2.trans_le (sup_le ha hta.le))), smul_zero]).trans
        intervalIntegral.integral_zero
    rw [h0, indicator_of_notMem (notMem_Ici.2 hta), indicator_of_notMem (notMem_Ici.2 hta),
      add_zero]
  · have hset : (Ioc 0 t ∩ Ici a : Set ℝ) =ᵐ[volume] Ioc a t := by
      simpa only [Ioc_inter_Ioi, max_eq_right ha] using
        (Filter.EventuallyEqSet.refl _ (Ioc 0 t)).inter (Ioi_ae_eq_Ici (a := a)).symm
    have hexp : w * ∫ u in a..t, Complex.exp (w * (u - a : ℝ)) =
        Complex.exp (w * (t - a : ℝ)) - 1 := by
      rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ Complex.exp (w * u)),
        ← intervalIntegral.integral_const_mul]
      simpa [neg_eq_iff_eq_neg] using intervalIntegral_const_mul_cexp_neg_mul (-w) (a - a) (t - a)
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_of_le (ha.trans hat),
      setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset,
      ← intervalIntegral.integral_of_le hat, intervalIntegral.integral_smul_const, smul_smul,
      hexp, indicator_of_mem (mem_Ici.2 hat), indicator_of_mem (mem_Ici.2 hat)]
    module

/-- **The Laplace transform of the derivative of a function with jumps.** Let
`f(t) = c + ∫₀ᵗ g(x) dx + ∑_{i ∈ u, a i ≤ t} j i` for almost every `t > 0`, with `a i ≥ 0`. If the
Laplace integral of `f` converges absolutely at `s`, with value `z`, and that of `g` converges
absolutely at `s`, then the latter has the value `s z - c - ∑_{i ∈ u} e^(-s a i) j i`. -/
theorem hasLaplace_deriv_of_primitive_add_jumps {ι : Type*} {u : Finset ι} {a : ι → ℝ}
    (ha : ∀ i ∈ u, 0 ≤ a i) {j : ι → E} {c : E} {f g : ℝ → E} {s : ℂ} {z : E}
    (hfg : ∀ᵐ t ∂volume.restrict (Ioi 0),
      f t = c + (∫ x in (0 : ℝ)..t, g x) + ∑ i ∈ u, (Ici (a i)).indicator (fun _ ↦ j i) t)
    (hf : HasLaplace f s z)
    (hg : Integrable (fun t : ℝ ↦ Complex.exp (-s * t) • g t) (volume.restrict (Ioi 0))) :
    HasLaplace g s (s • z - c - ∑ i ∈ u, Complex.exp (-s * a i) • j i) := by
  -- `e i` is the `i`th step times an exponential chosen so that its transform is `e^(-s a i) j i`
  set e : ι → ℝ → E := fun i ↦
    (Ici (a i)).indicator fun t ↦ Complex.exp ((s - 1) * (t - a i : ℝ)) • j i with he
  have hsum : HasLaplace (fun t ↦ ∑ i ∈ u, e i t) s (∑ i ∈ u, Complex.exp (-s * a i) • j i) :=
    hasLaplace_sum fun i hi ↦ hasLaplace_indicator_Ici_cexp_smul (ha i hi) s (j i)
  -- `f - ∑ i, e i` has no jumps: it is a primitive of `h`
  set h : ℝ → E := fun t ↦ g t - (s - 1) • ∑ i ∈ u, e i t with hh
  have hint : Integrable (fun t : ℝ ↦ Complex.exp (-s * t) • h t) (volume.restrict (Ioi 0)) :=
    (hg.hasLaplace.fun_sub (hsum.fun_const_smul (s - 1))).integrable
  have hprim : ∀ t, 0 ≤ t → ∫ x in (0 : ℝ)..t, h x =
      (∫ x in (0 : ℝ)..t, g x) + ∑ i ∈ u, (Ici (a i)).indicator (fun _ ↦ j i) t -
        ∑ i ∈ u, e i t := by
    intro t ht
    have hge := intervalIntegrable_of_integrableOn_cexp_neg_mul_smul_Ioi hg ht
    have hei : ∀ i ∈ u, IntervalIntegrable (fun x ↦ (s - 1) • e i x) volume 0 t := fun i hi ↦
      (intervalIntegrable_of_integrableOn_cexp_neg_mul_smul_Ioi
        (hasLaplace_indicator_Ici_cexp_smul (ha i hi) s (j i)).integrable ht).smul _
    have hes : IntervalIntegrable (fun x ↦ ∑ i ∈ u, (s - 1) • e i x) volume 0 t := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum u hei
    simp only [hh, Finset.smul_sum]
    rw [intervalIntegral.integral_sub hge hes, intervalIntegral.integral_finsetSum hei,
      add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    simp only [he]
    rw [indicator_Ici_cexp_smul_eq (ha i hi), sub_add_cancel_left]
  have hG : HasLaplace (fun t ↦ c + ∫ x in (0 : ℝ)..t, h x) s
      (z - ∑ i ∈ u, Complex.exp (-s * a i) • j i) := by
    refine (hf.fun_sub hsum).congr_ae ?_
    filter_upwards [hfg, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    rw [ht, hprim t (le_of_lt ht0)]
    abel
  have hL := (hasLaplace_deriv_of_primitive (fun t _ ↦ by simp) hG hint).fun_add
    (hsum.fun_const_smul (s - 1))
  simp only [hh, sub_add_cancel, intervalIntegral.integral_same, add_zero] at hL
  convert hL using 1
  module

/-- **The Laplace transform of the derivative of a piecewise primitive.** Let
`0 = t 0 ≤ t 1 ≤ ⋯ ≤ t m`, and put `t (m + 1) = ∞`. For every `k ≤ m` let `φ k` be a primitive of
`g` on the finite part of `[t k, t (k + 1)]`, and let `f = φ k` almost everywhere on
`(t k, t (k + 1))`; for `t k < t (k + 1)` the one-sided limits of `φ k` at the endpoints are its
values there. If the Laplace integral of `f` converges absolutely at `s`, with value `z`, and that
of `g` converges absolutely at `s`, then the latter has the value
`s z - φ 0 0 - ∑_{k < m} e^(-s t (k + 1)) (φ (k + 1) (t (k + 1)) - φ k (t (k + 1)))`. -/
theorem hasLaplace_deriv_of_piecewise_primitive {m : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht : MonotoneOn t (Iic m)) {φ : ℕ → ℝ → E} {f g : ℝ → E} {s : ℂ} {z : E}
    (hφ : ∀ k ≤ m, ∀ x, t k ≤ x → (k < m → x ≤ t (k + 1)) →
      φ k x = φ k (t k) + ∫ y in (t k)..x, g y)
    (hfφ : ∀ k ≤ m, ∀ᵐ x, t k < x → (k < m → x < t (k + 1)) → f x = φ k x)
    (hf : HasLaplace f s z)
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (-s * x) • g x) (volume.restrict (Ioi 0))) :
    HasLaplace g s (s • z - φ 0 0 - ∑ k ∈ Finset.range m,
      Complex.exp (-s * t (k + 1)) • (φ (k + 1) (t (k + 1)) - φ k (t (k + 1)))) := by
  have hnonneg : ∀ k ≤ m, 0 ≤ t k := fun k hk ↦
    ht0 ▸ ht (mem_Iic.2 m.zero_le) (mem_Iic.2 hk) k.zero_le
  have hgi : ∀ x, 0 ≤ x → IntervalIntegrable g volume 0 x := fun x hx ↦
    intervalIntegrable_of_integrableOn_cexp_neg_mul_smul_Ioi hg hx
  -- `φ k` is the primitive of `g` from `0`, plus the jumps at `t 1, …, t k`
  have hval : ∀ k ≤ m, ∀ x, t k ≤ x → (k < m → x ≤ t (k + 1)) →
      φ k x = φ 0 0 + (∫ y in (0 : ℝ)..x, g y) +
        ∑ i ∈ Finset.range k, (φ (i + 1) (t (i + 1)) - φ i (t (i + 1))) := by
    intro k
    induction k with
    | zero =>
      intro hk x hx hx'
      simpa [ht0] using hφ 0 hk x hx hx'
    | succ k ih =>
      intro hk x hx hx'
      have hkm : k ≤ m := k.le_succ.trans hk
      have htk : t k ≤ t (k + 1) := ht (mem_Iic.2 hkm) (mem_Iic.2 hk) k.le_succ
      have h0 := hnonneg (k + 1) hk
      rw [hφ (k + 1) hk x hx hx', Finset.sum_range_succ, ih hkm _ htk fun _ ↦ le_rfl,
        ← intervalIntegral.integral_add_adjacent_intervals (hgi _ h0)
          ((hgi _ h0).symm.trans (hgi _ (h0.trans hx)))]
      abel
  refine hasLaplace_deriv_of_primitive_add_jumps
    (fun k hk ↦ hnonneg (k + 1) (Finset.mem_range.1 hk)) ?_ hf hg
  have hne : ∀ᵐ x, ∀ k, x ≠ t k := ae_all_iff.2 fun k ↦ Measure.ae_ne volume (t k)
  have hall : ∀ᵐ x, ∀ k ≤ m, t k < x → (k < m → x < t (k + 1)) → f x = φ k x :=
    ae_all_iff.2 fun k ↦ Filter.eventually_imp_distrib_left.2 (hfφ k)
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_of_ae hall,
    ae_restrict_mem measurableSet_Ioi] with x hxt hfx hx0
  -- the interval of the partition that contains `x`
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image {i ∈ Finset.range (m + 1) | t i < x} id
    ⟨0, by simpa [ht0] using hx0⟩
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, id] at hk hmax
  obtain ⟨hk, hkx⟩ := hk
  have hlt : ∀ i ≤ m, k < i → x < t i := fun i hi hki ↦
    lt_of_le_of_ne (not_lt.1 fun h ↦ (hmax i ⟨hi, h⟩).not_gt hki) (hxt i)
  rw [hfx k hk hkx fun h ↦ hlt (k + 1) h k.lt_succ_self,
    hval k hk x hkx.le fun h ↦ (hlt (k + 1) h k.lt_succ_self).le]
  -- the jumps in `(0, x]` are those at `t 1, …, t k`
  refine congrArg _ ((Finset.sum_congr rfl fun i hi ↦ ?_).trans
    (Finset.sum_subset (Finset.range_subset_range.2 hk) fun i hi hik ↦ ?_))
  · have hik : i + 1 ≤ k := Finset.mem_range.1 hi
    have hix : t (i + 1) ≤ x := (ht (mem_Iic.2 (hik.trans hk)) (mem_Iic.2 hk) hik).trans hkx.le
    rw [indicator_of_mem (mem_Ici.2 hix)]
  · have hki : k < i + 1 := Nat.lt_succ_of_le (not_lt.1 fun h ↦ hik (Finset.mem_range.2 h))
    exact indicator_of_notMem
      (fun h ↦ (hlt (i + 1) (Finset.mem_range.1 hi) hki).not_ge (mem_Ici.1 h)) _

end TauCeti
