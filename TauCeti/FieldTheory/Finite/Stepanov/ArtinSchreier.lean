/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.FieldTheory.Finite.Stepanov.Trace.PointCount
import TauCeti.FieldTheory.Finite.ArtinSchreier

/-!
# Stepanov's bound for the Artin–Schreier equation `y ^ q - y = f(x)`

Let `F` be a finite field with `q` elements, let `E/F` be a finite extension with `Q` elements,
and let `f ∈ E[X]` have degree `m` coprime to `q`. The Artin–Schreier curve
`y ^ q - y = f(x)` has `Q + O(√Q)` points over `E`, with an implied constant depending only on
`q` and `m`:

`|#{(x, y) ∈ E² : y ^ q - y = f(x)} - Q| ≤ 2 q² (2 q m + m + 1) √Q`
(`Polynomial.abs_card_filter_pow_sub_eq_eval_sub_le`).

The bound is uniform over all finite extensions of `F`. It is the input that the power-sum
lemma turns into Weil's bound `|∑_x ψ(f(x))| ≤ (m - 1) √q` for additive character sums: the
deviation of the point count from `Q` is the sum, over the nontrivial additive characters `ψ_t`
of `F`, of the lifted sums `∑_{x ∈ E} ψ_t(Tr_{E/F} f(x))`.

## Main results

* `Polynomial.card_filter_trace_eval_eq_le`: if `[E : F] = n + 1`, every fiber
  `{x ∈ E : Tr_{E/F}(f(x)) = b}` has at most `q ^ n + 2 (2 q m + m + 1) √(q ^ n)` points.
* `Polynomial.abs_card_filter_trace_eval_eq_sub_le`: each fiber differs from `q ^ n` by at most
  `2 (q - 1) (2 q m + m + 1) √(q ^ n)`.
* `Polynomial.card_filter_pow_sub_eq_eval_eq_mul_card_filter_trace`: the point count of
  `y ^ q - y = f(x)` is `q` times the size of the fiber over `0`.
* `Polynomial.abs_card_filter_pow_sub_eq_eval_sub_le`: the point count of `y ^ q - y = f(x)`
  over every finite extension `E` of `F`.

## Implementation notes

The upper bound is `Polynomial.mul_card_filter_trace_eval_eq_le` with the parameters
`t = ⌊√(q ^ n)⌋`, `M = q t`, `J = t + 2 q m + 2` and `D = q ^ n - 1`, which give
`t · #{x : Tr(f(x)) = b} ≤ q ^ n (t + 2 q m + m + 1)`. The `q` fibers partition `E`, which has
`q ^ (n + 1)` elements, so the upper bounds for the other `q - 1` fibers give the lower bound.
Finally, `y ^ q - y = c` has `q` solutions if `Tr_{E/F}(c) = 0` and none otherwise
(`TauCeti.FiniteField.natCard_pow_card_sub_eq`), so the point count is `q` times the size of the
fiber over `0`. When `q ^ n < 4`, the trivial bound `#E ≤ 3 q` already gives the fiber bound.

## References

* S. A. Stepanov, *An elementary method in the theory of congruences for a prime modulus*,
  Acta Arith. 17 (1970), 231–247.
* W. M. Schmidt, *Zur Methode von Stepanov*, Acta Arith. 24 (1973), 347–367.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter II.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

variable (F : Type*) [Field F] {E : Type*} [Field E] [Fintype E] [Algebra F E]

/-- The parameters `M = q t`, `J = t + 2 q m + 2` and `D` with `2 ≤ t` and `t² ≤ D + 1`
satisfy the counting condition of the interpolation step. -/
private theorem sum_range_lt_of_mul_self_le {q m D t : ℕ} (hq : 0 < q) (ht : 2 ≤ t)
    (htD : t * t ≤ D + 1) :
    ∑ ℓ ∈ range (q * t), (ℓ * m + D + (t + (2 * q * m + 2))) <
      q * (t + (2 * q * m + 2)) * (D + 1) := by
  -- Each of the `q t` terms is at most `q t m + D + t + 2 q m + 2`.
  have hsum : ∑ ℓ ∈ range (q * t), (ℓ * m + D + (t + (2 * q * m + 2))) ≤
      q * t * (q * t * m + D + (t + (2 * q * m + 2))) := by
    refine (sum_le_sum fun ℓ hℓ ↦ ?_).trans_eq (by rw [sum_const, card_range, smul_eq_mul])
    have := Nat.mul_le_mul_right m (mem_range.1 hℓ).le
    omega
  refine hsum.trans_lt ?_
  -- After cancelling `q`, compare `q m t² + t² + 2 q m t + t` with `(2 q m + 2) (D + 1)`.
  have h1 : (q * m + 1) * (t * t) ≤ (q * m + 1) * (D + 1) := Nat.mul_le_mul_left _ htD
  have h2 : (q * m + 1) * (2 * t) ≤ (q * m + 1) * (t * t) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t ht)
  have h3 : t * (q * t * m + D + (t + (2 * q * m + 2))) < (t + (2 * q * m + 2)) * (D + 1) := by
    nlinarith
  calc q * t * (q * t * m + D + (t + (2 * q * m + 2)))
      = q * (t * (q * t * m + D + (t + (2 * q * m + 2)))) := by ring
    _ < q * ((t + (2 * q * m + 2)) * (D + 1)) := Nat.mul_lt_mul_of_pos_left h3 hq
    _ = q * (t + (2 * q * m + 2)) * (D + 1) := by ring

/-- If `t X ≤ K (t + c)` with `t = ⌊√K⌋ ≥ 1`, then `X ≤ K + 2 c √K`, because `√K ≤ 2 t`. -/
private theorem le_add_two_mul_sqrt_of_mul_le {K t c : ℕ} {X : ℝ} (ht : 1 ≤ t)
    (hKt : K < (t + 1) ^ 2) (h : (t : ℝ) * X ≤ K * (t + c)) :
    X ≤ K + 2 * c * √K := by
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr := Real.mul_self_sqrt hK0
  have hr0 := Real.sqrt_nonneg (K : ℝ)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsr : √(K : ℝ) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (K : ℝ) ≤ (t + 1) ^ 2 := by exact_mod_cast hKt.le
    nlinarith
  -- `K ≤ 2 t √K`, so `K c ≤ t (2 c √K)`.
  have hc : (K : ℝ) * c ≤ t * (2 * c * √K) := by
    have := mul_le_mul_of_nonneg_left hsr hr0
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < t)
  nlinarith

/-- If `N ≤ q K` with `1 ≤ K ≤ 3` and `m ≥ 1`, then `N ≤ K + 2 (2 q m + m + 1) √K`: the
trivial bound already has the required shape. -/
private theorem le_add_mul_sqrt_of_le_mul {q m K : ℕ} {N : ℝ} (hm : 1 ≤ m) (hK1 : 1 ≤ K)
    (hK3 : K ≤ 3) (hN : N ≤ q * K) :
    N ≤ K + 2 * (2 * q * m + m + 1) * √K := by
  have hs : (1 : ℝ) ≤ √K := Real.one_le_sqrt.2 (by exact_mod_cast hK1)
  have hK3' : (K : ℝ) ≤ 3 := by exact_mod_cast hK3
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc0 : (0 : ℝ) ≤ 2 * q * m + m + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hc0, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- The right side of the Stepanov bound with `M = q t`, `J = t + 2 q m + 2` and `D = K - 1`
over a field with `q K` elements is at most `q K (t + 2 q m + m + 1)` when `m ≥ 1`. -/
private theorem mul_le_mul_of_mul_le_add {q m K t N : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (h : q * t * N ≤ K - 1 + (q - 1) * (m * K) + (t + (2 * q * m + 2) - 1) * (q * K)) :
    t * N ≤ K * (t + (2 * q * m + m + 1)) := by
  -- Since `m ≥ 1`, the first two terms add up to at most `q K m`.
  have h1 : K - 1 + (q - 1) * (m * K) ≤ q * (K * m) := by
    have : (q - 1) * (m * K) + m * K = q * (K * m) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]; ring
    have : K ≤ m * K := Nat.le_mul_of_pos_left K hm
    omega
  have h2 : (t + (2 * q * m + 2) - 1) * (q * K) = q * (K * (t + (2 * q * m + 1))) := by
    rw [show t + (2 * q * m + 2) - 1 = t + (2 * q * m + 1) by omega]; ring
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < q)
  calc q * (t * N) = q * t * N := by ring
    _ ≤ _ := h
    _ ≤ q * (K * m) + q * (K * (t + (2 * q * m + 1))) := by rw [h2]; omega
    _ = q * (K * (t + (2 * q * m + m + 1))) := by ring

/-- **Stepanov's upper bound for trace fibers.** Let `E/F` be an extension of degree `n + 1` of
a field with `q` elements, and let `f` over `E` have degree `m` coprime to `q`. For every
`b ∈ F`, the number of `x ∈ E` with `Tr_{E/F}(f(x)) = b` is at most
`q ^ n + 2 (2 q m + m + 1) √(q ^ n)`. -/
theorem card_filter_trace_eval_eq_le [DecidableEq F] (f : E[X]) (b : F) {n : ℕ}
    (hn : Module.finrank F E = n + 1) (hcop : (Nat.card F).Coprime f.natDegree) :
    (#{x | Algebra.trace F E (f.eval x) = b} : ℝ) ≤
      (Nat.card F : ℝ) ^ n + 2 * (2 * Nat.card F * f.natDegree + f.natDegree + 1) *
        √((Nat.card F : ℝ) ^ n) := by
  have : Finite F := .of_injective _ (algebraMap F E).injective
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hm : 0 < f.natDegree := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.coprime_zero_right] at hcop
    omega
  have hE : Nat.card E = Nat.card F * Nat.card F ^ n := by
    let := Fintype.ofFinite F
    simpa only [Nat.card_eq_fintype_card, hn, pow_succ'] using
      (Module.card_eq_pow_finrank (K := F) (V := E))
  by_cases hK : 4 ≤ Nat.card F ^ n
  swap
  · -- For `q ^ n ≤ 3` the trivial bound `#{x | Tr(f(x)) = b} ≤ #E ≤ 3 q` suffices.
    have hN : #{x | Algebra.trace F E (f.eval x) = b} ≤ Nat.card F * Nat.card F ^ n :=
      (card_le_univ _).trans_eq (Nat.card_eq_fintype_card.symm.trans hE)
    have h := le_add_mul_sqrt_of_le_mul (q := Nat.card F) (m := f.natDegree)
      (K := Nat.card F ^ n) (N := (#{x | Algebra.trace F E (f.eval x) = b} : ℝ)) hm
      (Nat.one_le_pow _ _ (by omega)) (by omega) (by exact_mod_cast hN)
    push_cast at h
    exact h
  have ht : 2 ≤ Nat.sqrt (Nat.card F ^ n) := Nat.le_sqrt'.2 hK
  have htK : Nat.sqrt (Nat.card F ^ n) * Nat.sqrt (Nat.card F ^ n) ≤ Nat.card F ^ n := by
    rw [← pow_two]; exact Nat.sqrt_le' _
  have hKt := Nat.lt_succ_sqrt' (Nat.card F ^ n)
  -- Stepanov's bound with `t = ⌊√K⌋`, `M = q t`, `J = t + 2 q m + 2` and `D = K - 1`.
  have hmain := mul_card_filter_trace_eval_eq_le F f b hn rfl hcop (D := Nat.card F ^ n - 1)
    (J := Nat.sqrt (Nat.card F ^ n) + (2 * Nat.card F * f.natDegree + 2))
    (M := Nat.card F * Nat.sqrt (Nat.card F ^ n)) (by omega)
    (sum_range_lt_of_mul_self_le (by omega) ht (by rw [Nat.sub_add_cancel (by omega)]; exact htK))
  rw [hE] at hmain
  simp only [← Nat.cast_pow]
  generalize Nat.card F ^ n = K at *
  generalize Nat.sqrt K = t at *
  generalize Nat.card F = q at *
  generalize f.natDegree = m at *
  generalize #{x | Algebra.trace F E (f.eval x) = b} = N at *
  have hle := mul_le_mul_of_mul_le_add hq.le hm hmain
  have h := le_add_two_mul_sqrt_of_mul_le (c := 2 * q * m + m + 1) (X := N) (by omega) hKt
    (by exact_mod_cast hle)
  push_cast at h
  exact h

/-- **Stepanov's bound for trace fibers.** Let `E/F` be an extension of degree `n + 1` of a
field with `q` elements, and let `f` over `E` have degree `m` coprime to `q`. For every
`b ∈ F`, the number of `x ∈ E` with `Tr_{E/F}(f(x)) = b` differs from `q ^ n` by at most
`2 (q - 1) (2 q m + m + 1) √(q ^ n)`. -/
theorem abs_card_filter_trace_eval_eq_sub_le [DecidableEq F] (f : E[X]) (b : F) {n : ℕ}
    (hn : Module.finrank F E = n + 1) (hcop : (Nat.card F).Coprime f.natDegree) :
    |(#{x | Algebra.trace F E (f.eval x) = b} : ℝ) - (Nat.card F : ℝ) ^ n| ≤
      2 * (Nat.card F - 1) * (2 * Nat.card F * f.natDegree + f.natDegree + 1) *
        √((Nat.card F : ℝ) ^ n) := by
  classical
  have : Finite F := .of_injective _ (algebraMap F E).injective
  let := Fintype.ofFinite F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hup (b' : F) := card_filter_trace_eval_eq_le F f b' hn hcop
  -- The `q` fibers partition `E`, which has `q ^ (n + 1)` elements.
  have hfib : Nat.card F ^ (n + 1) = #{x | Algebra.trace F E (f.eval x) = b} +
      ∑ b' ∈ univ.erase b, #{x | Algebra.trace F E (f.eval x) = b'} := by
    rw [add_sum_erase univ (fun b' ↦ #{x | Algebra.trace F E (f.eval x) = b'}) (mem_univ b),
      ← hn, Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank (K := F) (V := E),
      ← card_univ]
    exact card_eq_sum_card_fiberwise fun _ _ ↦ mem_coe.2 (mem_univ _)
  -- The other `q - 1` fibers satisfy the upper bound.
  have hrest : ∑ b' ∈ univ.erase b, (#{x | Algebra.trace F E (f.eval x) = b'} : ℝ) ≤
      (Nat.card F - 1) * ((Nat.card F : ℝ) ^ n + 2 * (2 * Nat.card F * f.natDegree +
        f.natDegree + 1) * √((Nat.card F : ℝ) ^ n)) := by
    refine (sum_le_card_nsmul _ _ _ fun b' _ ↦ hup b').trans_eq ?_
    rw [card_erase_of_mem (mem_univ b), card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      Nat.cast_sub hq.le, Nat.cast_one]
  have hfib' : (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ n =
      #{x | Algebra.trace F E (f.eval x) = b} +
        ∑ b' ∈ univ.erase b, (#{x | Algebra.trace F E (f.eval x) = b'} : ℝ) := by
    rw [← pow_succ']; exact_mod_cast hfib
  have hb := hup b
  generalize ∑ b' ∈ univ.erase b, (#{x | Algebra.trace F E (f.eval x) = b'} : ℝ) = S at *
  generalize (#{x | Algebra.trace F E (f.eval x) = b} : ℝ) = X at *
  have hq' : (1 : ℝ) ≤ Nat.card F - 1 := by
    have : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast hq
    linarith
  have hU : 0 ≤ 2 * (2 * (Nat.card F : ℝ) * f.natDegree + f.natDegree + 1) *
      √((Nat.card F : ℝ) ^ n) := by positivity
  have := mul_le_mul_of_nonneg_right hq' hU
  rw [abs_le]
  constructor <;> nlinarith

/-- The point count of `y ^ q - y = f(x)` over `E` is `q` times the number of `x ∈ E` with
`Tr_{E/F}(f(x)) = 0`. -/
theorem card_filter_pow_sub_eq_eval_eq_mul_card_filter_trace [DecidableEq F] [DecidableEq E]
    (f : E[X]) :
    #{z : E × E | z.2 ^ Nat.card F - z.2 = f.eval z.1} =
      Nat.card F * #{x | Algebra.trace F E (f.eval x) = 0} := by
  classical
  have : Finite F := .of_injective _ (algebraMap F E).injective
  let := Fintype.ofFinite F
  rw [card_filter, Fintype.sum_prod_type, card_filter, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [← card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := F), TauCeti.FiniteField.natCard_pow_card_sub_eq]
  split_ifs <;> simp

/-- **Stepanov's bound for Artin–Schreier curves.** Let `F` be a field with `q` elements, let
`E` be a finite extension of `F` with `Q` elements, and let `f` over `E` have degree `m`
coprime to `q`. The number of pairs `(x, y) ∈ E²` with `y ^ q - y = f(x)` differs from `Q` by
at most `2 q² (2 q m + m + 1) √Q`. The constant does not depend on `E`. -/
theorem abs_card_filter_pow_sub_eq_eval_sub_le [DecidableEq E] (f : E[X])
    (hcop : (Nat.card F).Coprime f.natDegree) :
    |(#{z : E × E | z.2 ^ Nat.card F - z.2 = f.eval z.1} : ℝ) - Nat.card E| ≤
      2 * Nat.card F ^ 2 * (2 * Nat.card F * f.natDegree + f.natDegree + 1) *
        √(Nat.card E) := by
  classical
  have : Finite F := .of_injective _ (algebraMap F E).injective
  -- Write `[E : F] = n + 1`, so that `#E = q K` with `K = q ^ n`.
  have hcard : Nat.card E = Nat.card F ^ Module.finrank F E := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank F E = n + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h ↦ ?_)
    rw [h, pow_zero] at hcard
    exact Finite.one_lt_card.ne' hcard
  rw [hn, pow_succ'] at hcard
  rw [card_filter_pow_sub_eq_eval_eq_mul_card_filter_trace]
  have hfib := abs_card_filter_trace_eval_eq_sub_le F f 0 hn hcop
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  generalize #{x | Algebra.trace F E (f.eval x) = 0} = N at *
  generalize Nat.card F = q at *
  generalize f.natDegree = m at *
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq1
  have hEr : (Nat.card E : ℝ) = q * (q : ℝ) ^ n := by rw [hcard]; push_cast; ring
  have hK1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
  have hsE : √((q : ℝ) ^ n) ≤ √(Nat.card E) :=
    Real.sqrt_le_sqrt (by rw [hEr]; nlinarith)
  -- The fiber over `0` is `K + O(√K)`; multiply by `q`.
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hqq : q * (2 * (q - 1)) ≤ 2 * (q : ℝ) ^ 2 := by nlinarith
  calc |((q * N : ℕ) : ℝ) - Nat.card E| = q * |(N : ℝ) - (q : ℝ) ^ n| := by
        rw [hEr, Nat.cast_mul, ← mul_sub, abs_mul, abs_of_nonneg hq0]
    _ ≤ q * (2 * (q - 1) * (2 * q * m + m + 1) * √((q : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left hfib hq0
    _ = q * (2 * (q - 1)) * ((2 * q * m + m + 1) * √((q : ℝ) ^ n)) := by ring
    _ ≤ 2 * (q : ℝ) ^ 2 * ((2 * q * m + m + 1) * √(Nat.card E)) := by gcongr
    _ = _ := by ring

end Polynomial
