/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
public import Mathlib.Algebra.Module.LinearMap.End

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Shift
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# Families killed by the large divided powers of a lowering operator

Let `F₀, F₁, F₂, …` be operators on a `ℤ[v, v⁻¹]`-module `N` that multiply like divided powers,
`Fᵢ Fⱼ = [i + j choose i] F_(i+j)`. Let `w` be an integer and `(g_n)` a family in `N`, `n ∈ ℤ`, with
`g_n = 0` for `n ≥ M`. In rank one, a vector `g` of weight `w` of a module induced from the Borel
subalgebra is such a family, and the divided power `F^(r)` sends it to the family

`(F^(r) g)_(c+r) = ∑_{s ≤ r} [w + c choose r - s] F_s g_(c+s)`.

This file proves that `F^(r) g = 0` for all large `r` if and only if the finitely many conditions

`∑_s (-1)^s v^(s (-w-c-1)) F_s g_(c+s) = 0`, for `c < -w` and `c < M`,

hold; for `c ≥ M` the sum is zero. The conditions are linear in `g`, and their left-hand sides, the
residues of `g`, are defined for every `g`. So the vectors killed by the large divided powers are
the kernel of a map between functors that are exact in `N`.

If `F_s x_n = [n choose s] x_(n-s)` for elements `x₀, x₁, …` of `N`, as in the module induced from a
character of the torus to the Borel subalgebra, then the residues can be prescribed: every choice
of multiples of the `x_(c-c₀)`, `c < -w`, is the family of residues of a family `(g_n)` with `g_n` a
multiple of `x_(n-c₀)`.

All coefficients are in `ℤ[v, v⁻¹]`, so the results hold at every specialization of `v`.

## Main definitions

* `TauCeti.loweringString`: the elements `(F^(r) g)_(c+r)`.
* `TauCeti.loweringResidue`: the residues of `g`.

## Main results

* `TauCeti.loweringString_eq_sum_loweringResidue`: `F^(r) g` for large `r` in terms of the residues.
* `TauCeti.forall_loweringResidue_eq_zero_iff`: `F^(r) g = 0` for all large `r` if and only if the
  residues are zero for `c < -w`.
* `TauCeti.exists_loweringResidue_eq`: the residues can be prescribed.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

variable {N : Type*} [AddCommGroup N] [Module ℤ[T;T⁻¹] N]

/-- The component at `c + r` of `F^(r) g`, for a family `g` of weight `w`:
`∑_{s ≤ r} [w + c choose r - s] F_s g_(c+s)`. -/
noncomputable def loweringString (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w c : ℤ) (r : ℕ) :
    N :=
  ∑ s ∈ range (r + 1), signedLaurentQuantumBinomial (w + c) (r - s) • F s (g (c + s))

/-- The sum `∑_s (-1)^s v^(s (-w-c-1)) F_s g_(c+s)` over `s < M - c`. If `g_n = 0` for `n ≥ M`, the
other terms are `0`. -/
noncomputable def loweringResidue (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w M c : ℤ) : N :=
  ∑ s ∈ range (M - c).toNat, ((-1) ^ s * T (s * (-w - c - 1)) : ℤ[T;T⁻¹]) • F s (g (c + s))

theorem loweringString_def (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w c : ℤ) (r : ℕ) :
    loweringString F g w c r =
      ∑ s ∈ range (r + 1), signedLaurentQuantumBinomial (w + c) (r - s) • F s (g (c + s)) := (rfl)

theorem loweringResidue_def (F : ℕ → Module.End ℤ[T;T⁻¹] N) (g : ℤ → N) (w M c : ℤ) :
    loweringResidue F g w M c = ∑ s ∈ range (M - c).toNat,
      ((-1) ^ s * T (s * (-w - c - 1)) : ℤ[T;T⁻¹]) • F s (g (c + s)) := (rfl)

omit [Module ℤ[T;T⁻¹] N] in
/-- Two initial sums of a sequence agree if both contain all its nonzero terms. -/
private theorem sum_range_eq_sum_range {f : ℕ → N} {k l : ℕ} (hk : ∀ s, k ≤ s → f s = 0)
    (hl : ∀ s, l ≤ s → f s = 0) : ∑ s ∈ range k, f s = ∑ s ∈ range l, f s :=
  (eventually_constant_sum hk (le_max_left k l)).symm.trans
    (eventually_constant_sum hl (le_max_right k l))

/-- An element killed by `[n choose a]` for all large `n` is zero. -/
private theorem eq_zero_of_laurentQuantumBinomial_smul_eq_zero {y : N} (a n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → laurentQuantumBinomial n a • y = 0) : y = 0 := by
  by_contra hy
  let I : Ideal ℤ[T;T⁻¹] := LinearMap.ker (LinearMap.toSpanSingleton ℤ[T;T⁻¹] N y)
  have hI : I ≠ ⊤ := fun hI => hy (by
    simpa [I] using (Ideal.eq_top_iff_one I).1 hI)
  have : Nontrivial (ℤ[T;T⁻¹] ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  obtain ⟨n, hn, hne⟩ := exists_algebraMap_laurentQuantumBinomial_ne_zero
    (R := ℤ[T;T⁻¹] ⧸ I) a n₀
  exact hne (Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [I] using h n hn))

/-! ### The families killed by almost all divided powers -/

section Kernel

variable {F : ℕ → Module.End ℤ[T;T⁻¹] N} {g : ℤ → N} {w M : ℤ}

/-- The components of `F^(r) g` at `c + r` with `c ≥ -w` are `0` for large `r`. -/
theorem loweringString_eq_zero (hg : ∀ n, M ≤ n → g n = 0) {c : ℤ} (hc : 0 ≤ w + c) {r : ℕ}
    (hr : M + w ≤ r) : loweringString F g w c r = 0 := by
  rw [loweringString_def]
  refine sum_eq_zero fun s hs => ?_
  have hs := mem_range.mp hs
  rcases le_or_gt M (c + s) with h | h
  · rw [hg _ h, map_zero, smul_zero]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc
    rw [hn, signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_eq_zero_of_lt (by omega),
      zero_smul]

/-- The component of `F^(r) g` at `c + r` with `c = -w-a-1`, as a sum over an arbitrary range that
contains all the nonzero terms. -/
private theorem loweringString_eq_sum (hg : ∀ n, M ≤ n → g n = 0) {c : ℤ} {a r L : ℕ}
    (hc : w + c = -((a : ℤ) + 1)) (hr : M + w ≤ r) (hL : M ≤ c + L) :
    loweringString F g w c r = (-1 : ℤ[T;T⁻¹]) ^ r • ∑ s ∈ range L,
      ((-1) ^ s * signedLaurentQuantumBinomial ((a + r : ℕ) - s) a) • F s (g (c + s)) := by
  -- `[-(a+1) choose r-s] = (-1)^(r-s) [a+r-s choose a]` for `s ≤ r`, and the right-hand side is
  -- `0` for `r < s ≤ a + r`.
  have h (s : ℕ) (hs : L ≤ s) :
      ((-1) ^ s * signedLaurentQuantumBinomial ((a + r : ℕ) - s) a) • F s (g (c + s)) = 0 := by
    rw [hg _ (by omega), map_zero, smul_zero]
  have h' (s : ℕ) (hs : r + 1 ≤ s) :
      ((-1) ^ s * signedLaurentQuantumBinomial ((a + r : ℕ) - s) a) • F s (g (c + s)) = 0 := by
    rcases le_or_gt M (c + s) with h1 | h1
    · rw [hg _ h1, map_zero, smul_zero]
    · rw [show ((a + r : ℕ) - s : ℤ) = (a + r - s : ℕ) by omega,
        signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_eq_zero_of_lt (by omega),
        mul_zero, zero_smul]
  rw [← sum_range_eq_sum_range h' h, loweringString_def, smul_sum]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hs))
  rw [hc, signedLaurentQuantumBinomial_neg_succ, smul_smul, Nat.add_sub_cancel_left,
    show ((a + (s + t) : ℕ) - s : ℤ) = (a + t : ℕ) by push_cast; ring,
    signedLaurentQuantumBinomial_natCast,
    ← laurentQuantumBinomial_symm (Nat.le_add_left t a), Nat.add_sub_cancel, ← mul_assoc,
    pow_add, mul_right_comm ((-1 : ℤ[T;T⁻¹]) ^ s), ← pow_add, ← two_mul, pow_mul]
  simp

variable (hF : ∀ i j, F i * F j = laurentQuantumBinomial (i + j) i • F (i + j))

include hF

/-- `∑_s (-1)^s v^(s e) [s choose i] F_s g_(c+s)` is `Fᵢ` of a residue, up to a unit. -/
private theorem sum_laurentQuantumBinomial_smul (hg : ∀ n, M ≤ n → g n = 0) {c : ℤ} {i L : ℕ}
    (hL : M ≤ c + L) {e : ℤ} (he : e = -w - (c + i) - 1) :
    ∑ s ∈ range L, ((-1) ^ s * T (s * e) * laurentQuantumBinomial s i : ℤ[T;T⁻¹]) •
        F s (g (c + s)) =
      ((-1) ^ i * T (i * e) : ℤ[T;T⁻¹]) • F i (loweringResidue F g w M (c + i)) := by
  have h0 (s : ℕ) (hs : M ≤ c + s) :
      ((-1) ^ s * T (s * e) * laurentQuantumBinomial s i : ℤ[T;T⁻¹]) • F s (g (c + s)) = 0 := by
    rw [hg _ hs, map_zero, smul_zero]
  rw [sum_range_eq_sum_range (l := i + (M - (c + i)).toNat) (fun s hs => h0 s (by omega))
    (fun s hs => h0 s (by omega)), sum_range_add, sum_eq_zero fun s hs => ?_, zero_add,
    loweringResidue_def, map_sum, smul_sum]
  · refine sum_congr rfl fun t _ => ?_
    have hFF (y : N) : F i (F t y) = laurentQuantumBinomial (i + t) i • F (i + t) y := by
      rw [← mul_apply_eq_comp, hF, LinearMap.smul_apply]
    rw [map_smul, hFF, smul_smul, smul_smul, ← he,
      show c + i + t = c + (i + t : ℕ) by push_cast; ring,
      show ((i + t : ℕ) * e : ℤ) = i * e + t * e by push_cast; ring, T_add, pow_add]
    congr 1
    ring
  · rw [laurentQuantumBinomial_eq_zero_of_lt (mem_range.mp hs), mul_zero, zero_smul]

/-- For large `r` and `c = -w-a-1`, the component of `F^(r) g` at `c + r` is
`(-1)^r ∑_{i ≤ a} v^(i (a + r - i + 1)) [a + r - i choose a - i] Fᵢ ρ_(c+i)`, where `ρ` denotes the
residues of `g`. -/
theorem loweringString_eq_sum_loweringResidue (hg : ∀ n, M ≤ n → g n = 0) {c : ℤ} {a r : ℕ}
    (hc : w + c = -((a : ℤ) + 1)) (hr : M + w ≤ r) :
    loweringString F g w c r = (-1 : ℤ[T;T⁻¹]) ^ r • ∑ i ∈ range (a + 1),
      (T (i * (a + r - i + 1)) * laurentQuantumBinomial (a + r - i) (a - i) : ℤ[T;T⁻¹]) •
        F i (loweringResidue F g w M (c + i)) := by
  have hL : M ≤ c + (M - c).toNat := by omega
  rw [loweringString_eq_sum hg hc hr hL]
  congr 1
  conv_lhs =>
    enter [2, s]
    rw [signedLaurentQuantumBinomial_sub, mul_sum, sum_smul]
  simp only [signedLaurentQuantumBinomial_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have key := congrArg (((-1) ^ i * T (i * ((a + r : ℕ) - a + 1)) *
    laurentQuantumBinomial (a + r - i) (a - i) : ℤ[T;T⁻¹]) • ·)
    (sum_laurentQuantumBinomial_smul (w := w) (c := c) (i := i) (e := a - i) hF hg hL (by omega))
  simp only [smul_sum, smul_smul] at key
  refine (sum_congr rfl fun s _ => ?_).trans (key.trans ?_)
  · rw [show ((a + r : ℕ) - i : ℤ) = (a + r - i : ℕ) by omega,
      signedLaurentQuantumBinomial_natCast, T_add]
    congr 1
    ring
  · congr 1
    rw [show (i * (a + r - i + 1) : ℤ) = i * ((a + r : ℕ) - a + 1) + i * (a - i) by
      push_cast; ring, T_add]
    have h1 : ((-1 : ℤ[T;T⁻¹]) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    linear_combination (T (i * ((a + r : ℕ) - a + 1)) * T (i * (a - i)) *
      laurentQuantumBinomial (a + r - i) (a - i) : ℤ[T;T⁻¹]) * h1

/-- `F₀` fixes the residues, which are sums of elements in the images of the `F_s`. -/
private theorem apply_zero_loweringResidue (c : ℤ) :
    F 0 (loweringResidue F g w M c) = loweringResidue F g w M c := by
  rw [loweringResidue_def, map_sum]
  refine sum_congr rfl fun s _ => ?_
  have h := LinearMap.congr_fun (hF 0 s) (g (c + s))
  rw [mul_apply_eq_comp, laurentQuantumBinomial_zero_right, one_smul, zero_add] at h
  rw [map_smul, h]

/-- **The families killed by almost all divided powers.** Let `Fᵢ Fⱼ = [i + j choose i] F_(i+j)`,
and let `g_n = 0` for `n ≥ M`. Then `F^(r) g = 0` for all large `r` if and only if the
residue `∑_s (-1)^s v^(s (-w-c-1)) F_s g_(c+s)` is `0` for every `c < -w`. -/
theorem forall_loweringResidue_eq_zero_iff (hg : ∀ n, M ≤ n → g n = 0) :
    (∀ c, w + c < 0 → loweringResidue F g w M c = 0) ↔
      ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ c, loweringString F g w c r = 0 := by
  refine ⟨fun h => ⟨(M + w).toNat, fun r hr c => ?_⟩, fun ⟨r₀, h⟩ => ?_⟩
  · rcases lt_or_ge (w + c) 0 with hc | hc
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, w + c = -((a : ℤ) + 1) := ⟨(-(w + c) - 1).toNat, by omega⟩
      rw [loweringString_eq_sum_loweringResidue hF hg ha (by omega), sum_eq_zero fun i hi => ?_,
        smul_zero]
      have hi := mem_range.mp hi
      rw [h _ (by omega), map_zero, smul_zero]
    · exact loweringString_eq_zero hg hc (by omega)
  · have key (a : ℕ) : ∀ c, w + c = -((a : ℤ) + 1) → loweringResidue F g w M c = 0 := by
      induction a using Nat.strong_induction_on with
      | _ a ih =>
      intro c hc
      refine eq_zero_of_laurentQuantumBinomial_smul_eq_zero a (a + r₀ + (M + w).toNat)
        fun n hn => ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
      have hr := loweringString_eq_sum_loweringResidue hF hg hc (r := r) (by omega)
      rw [h r (by omega), sum_range_succ', sum_eq_zero fun i hi => ?_, zero_add] at hr
      · have hr := congrArg ((-1 : ℤ[T;T⁻¹]) ^ r • ·) hr
        simpa [smul_smul, ← mul_assoc, ← mul_pow, apply_zero_loweringResidue hF] using hr.symm
      · have hi := mem_range.mp hi
        rw [ih (a - (i + 1)) (by omega) (c + (i + 1 : ℕ)) (by omega), map_zero, smul_zero]
    intro c hc
    exact key (-(w + c) - 1).toNat c (by omega)

end Kernel

/-! ### Prescribed residues -/

section Surjective

variable {F : ℕ → Module.End ℤ[T;T⁻¹] N} {x : ℕ → N}


/-- The residue at `c₀ + k` of the family `g_(c₀+n) = l_n x_n`. -/
private theorem loweringResidue_eq_smul
    (hx : ∀ s n, F s (x n) = laurentQuantumBinomial n s • x (n - s)) {w c₀ : ℤ}
    {l : ℕ → ℤ[T;T⁻¹]} {g : ℤ → N} (hg : ∀ n : ℕ, g (c₀ + n) = l n • x n) (L k : ℕ) :
    loweringResidue F g w (c₀ + L) (c₀ + k) = (∑ s ∈ range (L - k),
      (-1) ^ s * T (s * (-w - (c₀ + k) - 1)) * l (k + s) * laurentQuantumBinomial (k + s) k) •
        x k := by
  rw [loweringResidue_def, sum_smul, show (c₀ + L - (c₀ + k)).toNat = L - k by omega]
  refine sum_congr rfl fun s _ => ?_
  rw [show c₀ + k + s = c₀ + (k + s : ℕ) by push_cast; ring, hg, map_smul, hx, smul_smul, smul_smul,
    Nat.add_sub_cancel, ← laurentQuantumBinomial_symm (Nat.le_add_left s k), Nat.add_sub_cancel]

/-- For units `u_k`, `k < K`, the equations `∑_s u_k^s l_(k+s) [k + s choose k] = a_k` have a
solution `(l_n)` with finite support in `n ≥ m`. -/
private theorem exists_sum_pow_mul_laurentQuantumBinomial_eq {u : ℕ → ℤ[T;T⁻¹]} {K : ℕ}
    (hu : ∀ k < K, IsUnit (u k)) (a : ℕ → ℤ[T;T⁻¹]) (m : ℕ) :
    ∃ (L : ℕ) (l : ℕ → ℤ[T;T⁻¹]), (∀ n, L ≤ n → l n = 0) ∧ (∀ n, n < m → l n = 0) ∧
      ∀ k < K, ∑ s ∈ range (L - k), u k ^ s * l (k + s) * laurentQuantumBinomial (k + s) k =
        a k := by
  -- The rows `(u_k^n [n choose k])_k` with `n` large span, so they give the vector of the
  -- `u_k^k a_k`.
  have hv : (fun k : Fin K => u k ^ (k : ℕ) * a k) ∈
      Submodule.span ℤ[T;T⁻¹] ((fun (n : ℕ) (k : Fin K) => u k ^ n *
        algebraMap ℤ[T;T⁻¹] ℤ[T;T⁻¹] (laurentQuantumBinomial n k)) '' Set.Ici m) := by
    rw [span_laurentQuantumBinomial_row_eq_top _ hu]
    exact Submodule.mem_top
  obtain ⟨l, hl, hlv⟩ := (Finsupp.mem_span_image_iff_linearCombination ℤ[T;T⁻¹]).1 hv
  obtain ⟨L, hL⟩ := l.support.exists_nat_subset_range
  have hL0 (n : ℕ) (hn : L ≤ n) : l n = 0 := by
    by_contra h
    exact absurd (mem_range.1 (hL (Finsupp.mem_support_iff.2 h))) (not_lt.2 hn)
  refine ⟨L, l, hL0, fun n hn => ?_, fun k hk => ?_⟩
  · by_contra h
    exact absurd ((Finsupp.mem_supported ℤ[T;T⁻¹] l).1 hl (Finsupp.mem_support_iff.2 h))
      (not_le.2 hn)
  have h1 := congrFun hlv ⟨k, hk⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l
    (hL.trans (range_mono (Nat.le_add_left L k))) _ (by simp), Finset.sum_apply] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self_apply] at h1
  rw [sum_range_eq_sum_range (l := k + (L - k)) (fun n hn => by rw [hL0 n (by omega), zero_mul])
    (fun n hn => by rw [hL0 n (by omega), zero_mul]), sum_range_add, sum_eq_zero fun n hn => by
      rw [laurentQuantumBinomial_eq_zero_of_lt (mem_range.1 hn), mul_zero, mul_zero],
    zero_add] at h1
  -- Compare the two sums after multiplication by the unit `u_k^k`.
  refine ((hu k hk).pow k).mul_right_inj.1 ?_
  rw [← h1, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [pow_add]
  ring

/-- Let `F_s x_n = [n choose s] x_(n-s)`. For every family `y_c`, `c₀ ≤ c < -w`, with `y_c` a
multiple of `x_(c-c₀)`, there are `M` and a family `g` with residues `y_c`, such that `g_n = 0`
unless `max c₀ m ≤ n < M`, and `g_(c₀+n)` is a multiple of `x_n`. -/
theorem exists_loweringResidue_eq
    (hx : ∀ s n, F s (x n) = laurentQuantumBinomial n s • x (n - s)) {w c₀ : ℤ} {y : ℤ → N}
    (hy : ∀ k : ℕ, w + (c₀ + k) < 0 → y (c₀ + k) ∈ Submodule.span ℤ[T;T⁻¹] {x k}) (m : ℤ) :
    ∃ (M : ℤ) (g : ℤ → N), (∀ n, M ≤ n → g n = 0) ∧ (∀ n, n < c₀ → g n = 0) ∧
      (∀ n, n < m → g n = 0) ∧ (∀ n : ℕ, g (c₀ + n) ∈ Submodule.span ℤ[T;T⁻¹] {x n}) ∧
        ∀ k : ℕ, w + (c₀ + k) < 0 → loweringResidue F g w M (c₀ + k) = y (c₀ + k) := by
  have hy' (k : ℕ) : ∃ a : ℤ[T;T⁻¹], w + (c₀ + k) < 0 → a • x k = y (c₀ + k) := by
    by_cases hk : w + (c₀ + k) < 0
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hy k hk)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose a ha using hy'
  obtain ⟨L, l, hL, hm, hl⟩ := exists_sum_pow_mul_laurentQuantumBinomial_eq
    (u := fun k => -T (-w - (c₀ + k) - 1)) (K := (-w - c₀).toNat)
    (fun k _ => (isUnit_T _).neg) a (m - c₀).toNat
  let g (n : ℤ) : N := if c₀ ≤ n then l (n - c₀).toNat • x (n - c₀).toNat else 0
  have hg (n : ℕ) : g (c₀ + n) = l n • x n := by simp [g]
  have hg0 (n : ℤ) (h : c₀ ≤ n → l (n - c₀).toNat = 0) : g n = 0 := by
    by_cases hn : c₀ ≤ n
    · simp [g, h hn]
    · exact ite_eq_right hn
  refine ⟨c₀ + L, g, fun n hn => hg0 n fun _ => hL _ (by omega),
    fun n hn => hg0 n fun h => absurd h (by omega), fun n hn => hg0 n fun _ => hm _ (by omega),
    fun n => ?_, fun k hk => ?_⟩
  · rw [hg]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [loweringResidue_eq_smul hx hg, ← ha k hk, ← hl k (by omega)]
    simp only [neg_pow (T _ : ℤ[T;T⁻¹]), T_pow]

end Surjective

end TauCeti
