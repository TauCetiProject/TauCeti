/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Combinatorics.BooleanFunction.Degree
public import TauCeti.Combinatorics.DecisionTree.Sensitivity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.MvPolynomial.BooleanCube
import TauCeti.Combinatorics.BooleanFunction.Basic

/-!
# Huang's theorem on induced subgraphs of the cube and the sensitivity theorem

The inputs `x : Fin n → Bool` are the vertices of the cube `{0, 1}ⁿ`, and the neighbours of `x`
are the inputs `flipBlock x {i}` that differ from `x` in exactly one variable `i`. This file
proves that a set `H` of more than half of the vertices, that is `2 ^ n < 2 * #H`, contains a
vertex with at least `√n` neighbours in `H`. For `n = 0` the statement says `0 ≤ 0`.

The proof uses the signed adjacency operator `A` of the cube on the real functions on the
inputs, `(A v) x = ∑ i, (-1) ^ #{j < i | x j} * v (flipBlock x {i})`. It satisfies `A² = n`:
the two paths of length two between inputs that differ in the variables `i < k` carry opposite
signs. Hence `(A - √n) (A + √n) = 0`, and by rank-nullity the kernels of `A - √n` and of
`A + √n` have dimensions that add up to at least `2 ^ n`. One of them, `E`, has dimension at
least `2 ^ (n - 1)`, so `E` contains a nonzero function `v` that vanishes outside `H`. At an input
`x` where `|v x|` is largest, `x ∈ H` and
`√n * |v x| = |(A v) x| ≤ #{i | flipBlock x {i} ∈ H} * |v x|`.

The **sensitivity theorem** follows: the degree of a Boolean function `f` is at most the square of
its sensitivity. For `f` not constant, take a monomial of largest degree in the multilinear
polynomial that represents `f` and set the other variables to `false`. The number of inputs on which
the result agrees with the parity function is not half of all inputs, so Huang's theorem applies to
the larger of the two classes. This reduction to induced subgraphs of the cube is due to
Gotsman and Linial, who conjectured the bound.

## Main statements

* `TauCeti.exists_sqrt_le_card_flipBlock_mem`: a set of more than half of the inputs contains an
  input with at least `√n` neighbours in the set.
* `TauCeti.exactDegree_le_sensitivity_sq`: the sensitivity theorem, `deg(f) ≤ s(f)²`.

## References

* Hao Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Annals of Mathematics 190 (2019), 949–955; arXiv:1907.00847, version 1, Theorem 1.1 (p. 1)
  and Lemma 2.2 (p. 3), whose recursive matrices are the operator here up to the order of the
  coordinates, and Theorem 1.4.
* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Lemma 4.
* Craig Gotsman and Nathan Linial, *The equivalence of two problems on the cube*,
  J. Combin. Theory Ser. A 61 (1992), 142–146.
-/

public section

open Finset Module MvPolynomial

namespace TauCeti

variable {n : ℕ}

/-- The sign `(-1) ^ #{j < i | x j}` of the edge between `x` and its neighbour in direction `i`
in the signed adjacency operator of the cube, as a product of the spins `spin x j` for `j < i`. -/
private noncomputable def cubeSign (i : Fin n) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ Iio i, spin x j

/-- The square of a cube sign is `1`. -/
private theorem cubeSign_mul_self (i : Fin n) (x : Fin n → Bool) :
    cubeSign i x * cubeSign i x = 1 := by
  rw [cubeSign, ← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ spin_mul_spin x j

/-- A cube sign has absolute value `1`. -/
private theorem abs_cubeSign (i : Fin n) (x : Fin n → Bool) : |cubeSign i x| = 1 := by
  rw [cubeSign, abs_prod]
  exact prod_eq_one fun j _ ↦ abs_spin x j

/-- Flipping a variable `i ≥ k` does not change the sign in direction `k`. -/
private theorem cubeSign_bitFlip_of_le {i k : Fin n} (h : k ≤ i) (x : Fin n → Bool) :
    cubeSign k (bitFlip i x) = cubeSign k x :=
  prod_congr rfl fun j hj ↦ by
    rw [spin_bitFlip_of_ne ((mem_Iio.1 hj).trans_le h).ne]

/-- Flipping a variable `i < k` changes the sign in direction `k`. -/
private theorem cubeSign_bitFlip_of_lt {i k : Fin n} (h : i < k) (x : Fin n → Bool) :
    cubeSign k (bitFlip i x) = -cubeSign k x := by
  have hi : i ∈ Iio k := mem_Iio.2 h
  rw [cubeSign, cubeSign, ← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hi, spin_bitFlip_self,
    prod_congr rfl fun j hj ↦ spin_bitFlip_of_ne (ne_of_mem_erase hj) x, neg_mul]

/-- The signed adjacency operator of the cube:
`(A v) x = ∑ i, cubeSign i x * v (bitFlip i x)`. -/
private noncomputable def signedAdj (n : ℕ) : Module.End ℝ ((Fin n → Bool) → ℝ) where
  toFun v x := ∑ i, cubeSign i x * v (bitFlip i x)
  map_add' v w := by
    ext x
    simp [mul_add, sum_add_distrib]
  map_smul' c v := by
    ext x
    simp [mul_sum, mul_left_comm]

/-- The value of the signed adjacency operator at an input. -/
private theorem signedAdj_apply (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    signedAdj n v x = ∑ i, cubeSign i x * v (bitFlip i x) :=
  rfl

/-- The two paths of length two from `x` that flip two different variables carry opposite
signs. -/
private theorem cubeSign_mul_cubeSign_bitFlip_comm {i k : Fin n} (h : i ≠ k)
    (x : Fin n → Bool) :
    cubeSign k x * cubeSign i (bitFlip k x) = -(cubeSign i x * cubeSign k (bitFlip i x)) := by
  rcases h.lt_or_gt with h | h
  · rw [cubeSign_bitFlip_of_le h.le, cubeSign_bitFlip_of_lt h]
    ring
  · rw [cubeSign_bitFlip_of_lt h, cubeSign_bitFlip_of_le h.le]
    ring

/-- The signed adjacency operator squares to `n`. -/
private theorem signedAdj_signedAdj (v : (Fin n → Bool) → ℝ) :
    signedAdj n (signedAdj n v) = (n : ℝ) • v := by
  ext x
  simp only [signedAdj_apply, mul_sum, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
  -- The terms of the two orders of a pair of distinct flips cancel.
  have hoff := sum_sum_erase_eq_zero (M := ℝ) univ
    (f := fun i k ↦ cubeSign i x * cubeSign k (bitFlip i x) * v (bitFlip k (bitFlip i x)))
    fun i _ k _ h ↦ by
      have hflip : bitFlip k (bitFlip i x) = bitFlip i (bitFlip k x) := by
        rw [← Equiv.Perm.mul_apply, (commute_bitFlip k i).eq, Equiv.Perm.mul_apply]
      rw [cubeSign_mul_cubeSign_bitFlip_comm h.symm, hflip]
      ring
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sub_eq_zero] at hoff
  rw [hoff]
  simp [cubeSign_bitFlip_of_le le_rfl, cubeSign_mul_self]

/-- For `c = √n` or `c = -√n`, the kernel of `A - c` has at least half the dimension `2 ^ n` of
the space of real functions on the inputs. -/
private theorem exists_two_pow_le_two_mul_finrank_ker :
    ∃ c : ℝ, |c| = √(n : ℝ) ∧
      2 ^ n ≤ 2 * finrank ℝ (LinearMap.ker (signedAdj n - c • LinearMap.id)) := by
  set A := signedAdj n
  set c := √(n : ℝ)
  have hcomp : (A - c • LinearMap.id) ∘ₗ (A + c • LinearMap.id) = 0 := by
    have hc : c * c = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, signedAdj_signedAdj,
      LinearMap.zero_apply, A, ← hc]
    module
  have hrank := (A + c • LinearMap.id).finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono (LinearMap.range_le_ker_iff.2 hcomp)
  rw [finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    at hrank
  by_cases h : 2 ^ n ≤ 2 * finrank ℝ (LinearMap.ker (A - c • LinearMap.id))
  · exact ⟨c, abs_of_nonneg (Real.sqrt_nonneg _), h⟩
  · refine ⟨-c, by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)], ?_⟩
    have hneg : A - (-c) • LinearMap.id = A + c • LinearMap.id := by
      ext v x
      simp
    rw [hneg]
    omega

/-- **Huang's theorem.** A set `H` of more than half of the inputs on `n` variables contains an
input `x` with at least `√n` neighbours `flipBlock x {i}` in `H`. -/
theorem exists_sqrt_le_card_flipBlock_mem (H : Finset (Fin n → Bool)) (hH : 2 ^ n < 2 * #H) :
    ∃ x ∈ H, √(n : ℝ) ≤ (#{i | flipBlock x {i} ∈ H} : ℝ) := by
  obtain ⟨c, hc, hE⟩ := exists_two_pow_le_two_mul_finrank_ker (n := n)
  set E := LinearMap.ker (signedAdj n - c • LinearMap.id)
  -- The restriction of the functions of `E` to the inputs outside `H`.
  set R := (LinearMap.funLeft ℝ ℝ (Subtype.val : {y // y ∉ H} → Fin n → Bool)) ∘ₗ E.subtype
  have hcard : Fintype.card {y // y ∉ H} + #H = 2 ^ n := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel H.card_le_univ]
    simp
  have hlt : finrank ℝ ({y // y ∉ H} → ℝ) < finrank ℝ E := by
    rw [finrank_fintype_fun_eq_card]
    omega
  obtain ⟨⟨v, hvE⟩, hvR, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := R) hlt)
  have hv0 : v ≠ 0 := fun h ↦ hv0 (by simp [h])
  have hvH : ∀ y ∉ H, v y = 0 := fun y hy ↦ by
    simpa [R] using congr_fun (LinearMap.mem_ker.1 hvR) ⟨y, hy⟩
  have hAv : signedAdj n v = c • v := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hvE
    exact hvE
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun y ↦ |v y|) univ_nonempty
  have hxpos : 0 < |v x| := by
    by_contra! h
    exact hv0 (funext fun y ↦ abs_nonpos_iff.1 ((hx y (mem_univ y)).trans h))
  have hxH : x ∈ H := by
    by_contra h
    simp [hvH x h] at hxpos
  refine ⟨x, hxH, le_of_mul_le_mul_right ?_ hxpos⟩
  calc √(n : ℝ) * |v x| = |signedAdj n v x| := by
        rw [hAv, Pi.smul_apply, smul_eq_mul, abs_mul, hc]
    _ ≤ ∑ i, |v (bitFlip i x)| := by
        rw [signedAdj_apply]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
        rw [abs_mul, abs_cubeSign, one_mul]
    _ = ∑ i with flipBlock x {i} ∈ H, |v (bitFlip i x)| := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [flipBlock_singleton] at h
          simp [hvH _ h]
    _ ≤ ∑ i with flipBlock x {i} ∈ H, |v x| := sum_le_sum fun i _ ↦ hx _ (mem_univ _)
    _ = (#{i | flipBlock x {i} ∈ H} : ℝ) * |v x| := by
        rw [sum_const, nsmul_eq_mul]

/-- If `∑ z, (-1)^(|z| + g z)` is not `0` for a Boolean function `g` on `m` variables, where `|z|`
is the number of variables that are `true` in the input `z`, then `m ≤ s(g)²`. -/
private theorem le_sensitivity_sq_of_sum_ne_zero {m : ℕ} {g : (Fin m → Bool) → Bool}
    (h : ∑ z, (∏ i, spin z i) * boolSign (g z) ≠ 0) : m ≤ sensitivity g ^ 2 := by
  -- The summands are the signs of bits `σ z`; one bit `b` occurs at more than half of the inputs.
  choose σ hσ using show ∀ z, ∃ b, (∏ i, spin z i) * boolSign (g z) = boolSign b from fun z ↦
    ⟨xor (parityFn m z) (g z), by simp [parityFn_eq_decide, spin_eq_boolSign, prod_boolSign]⟩
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m < 2 * #{z | σ z = b} := by
    by_contra! hle
    have hcard : #{z | σ z = true} + #{z | σ z = false} = 2 ^ m := by
      simpa using card_filter_add_card_filter_not (s := univ) (σ · = true)
    have heq : #{z | σ z = false} = #{z | σ z = true} := by linarith [hle true, hle false]
    exact h (by simp_rw [hσ, boolSign_def, sum_ite]; simp [heq])
  obtain ⟨z, hz, hle⟩ := exists_sqrt_le_card_flipBlock_mem _ hb
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← Real.sqrt_le_left (Nat.cast_nonneg _)]
  refine hle.trans (Nat.cast_le.2 ((card_le_card fun i hi ↦ ?_).trans
    (sensitivityAt_eq_card.ge.trans (sensitivityAt_le_sensitivity g z))))
  simp only [mem_filter, mem_univ, true_and, flipBlock_singleton] at hi hz ⊢
  intro hg
  have hflip := hσ (bitFlip i z)
  cases b <;> norm_num [prod_spin_bitFlip, hg, hi, hσ z, hz] at hflip

/-- If `p` has degree at most `1` in each variable and represents `f`, then the coefficient of
`∏ i, X (e i)` in `p` is `(-1)^m / 2 * ∑ z, (-1)^|z| * (1 - (-1)^(f z'))`, where `|z|` is the number
of variables that are `true` in `z`, and `z'` is `z` extended by `false` off the image of `e`. -/
private theorem coeff_indicator_map_eq_sum_spin {ι : Type*} {m : ℕ} {f : (ι → Bool) → Bool}
    {p : MvPolynomial ι ℝ} (hp : p ∈ restrictDegree ι ℝ 1) (hpf : ExactlyRepresents p f)
    (e : Fin m ↪ ι) : p.coeff (Finsupp.indicator (univ.map e) fun _ _ ↦ 1) = (-1) ^ m / 2 *
      ∑ z, (∏ i, spin z i) * (1 - boolSign (f (Function.extend e z fun _ ↦ false))) := by
  classical
  rw [coeff_indicator_eq_sum_powerset_eval hp, mul_sum]
  -- The input `z` corresponds to the set of the variables `e i` with `z i = true`.
  refine (sum_nbij' (fun z ↦ ({i | z i = true} : Finset _).map e) (fun T i ↦ decide (e i ∈ T))
    (fun z _ ↦ mem_powerset.2 (map_subset_map.2 (subset_univ _))) (fun _ _ ↦ mem_univ _)
    (fun z _ ↦ by simp) (fun T hT ↦ ?_) fun z _ ↦ ?_).symm
  · obtain ⟨U, -, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hT)
    simp
  · have hz : Set.indicator (({i | z i = true} : Finset _).map e : Set ι) (1 : ι → ℝ) =
        bit (Function.extend e z fun _ ↦ false) := funext fun j ↦ by
      rcases em (∃ i, e i = j) with ⟨i, rfl⟩ | hj
      · simp [Set.indicator, bit_def, e.injective.extend_apply]
      · simp [Set.indicator, not_exists.1 hj]
    have hsign : (-1 : ℝ) ^ (m - #{i | z i = true}) = (-1) ^ m * ∏ i, spin z i := by
      simp [spin_eq_boolSign, prod_boolSign, pow_sub₀, card_finset_fin_le, ← inv_pow]
    rw [card_map, card_map, card_fin, hsign]
    rw [hz, hpf.eval_bit, ← bit_def f, bit_eq_one_sub_spin_div_two, spin_eq_boolSign f]
    ring

/-- **The sensitivity theorem**: a Boolean function `f` has degree at most `sensitivity f ^ 2`. -/
theorem exactDegree_le_sensitivity_sq (f : (Fin n → Bool) → Bool) :
    exactDegree f ≤ sensitivity f ^ 2 := by
  rcases eq_or_ne (exactDegree f) 0 with h0 | h0
  · simp [h0]
  obtain ⟨p, hp, hd, hpf⟩ := exists_mem_restrictDegree_totalDegree_eq_exactDegree f
  obtain ⟨m, hm, hmd⟩ := exists_mem_eq_sup p.support
    (support_nonempty.2 fun h ↦ h0 (by rw [← hd, h, totalDegree_zero])) fun s ↦ s.sum fun _ k ↦ k
  have hm1 : ∀ i ∈ m.support, m i = 1 := fun i hi ↦ by
    grind [(mem_restrictDegree _ _ _).1 hp m hm i]
  have hcard : exactDegree f = #m.support := by
    rw [← hd, totalDegree, hmd, Finsupp.sum, sum_congr rfl hm1, card_eq_sum_ones]
  rw [hcard] at h0 ⊢
  obtain ⟨e, he⟩ : ∃ e : Fin #m.support ↪ Fin n, Finsupp.indicator (univ.map e) (fun _ _ ↦ 1) = m :=
    ⟨(m.support.orderEmbOfFin rfl).toEmbedding, Finsupp.ext fun i ↦ by
      grind [Finsupp.indicator_apply, map_orderEmbOfFin_univ]⟩
  refine (le_sensitivity_sq_of_sum_ne_zero fun h ↦ mem_support_iff.1 hm ?_).trans
    (Nat.pow_le_pow_left (sensitivity_extend_le (e := e) (a := fun _ ↦ false)) 2)
  have hsum : ∑ z : Fin #m.support → Bool, ∏ i, spin z i = 0 := by
    simp [spin_eq_boolSign, ← Fintype.prod_sum fun _ ↦ boolSign, h0]
  rw [← he, coeff_indicator_map_eq_sum_spin hp hpf]
  simp_rw [mul_sub, mul_one, sum_sub_distrib, hsum, h, sub_zero, mul_zero]

end TauCeti
