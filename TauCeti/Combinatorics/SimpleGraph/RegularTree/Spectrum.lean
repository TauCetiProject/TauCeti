/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjacencyOperator
public import TauCeti.Combinatorics.SimpleGraph.RegularTree
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Data.Set.Finite.List
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Finsupp
import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

/-!
# The spectrum of the regular tree

For `k ≥ 2` the adjacency operator of the `k`-regular tree on `ℓ²` has norm `2√(k - 1)` and
spectrum the interval `[-2√(k - 1), 2√(k - 1)]`. The norm is strictly smaller than the degree `k`
when `k ≥ 3`. This is the interval that contains the nontrivial eigenvalues of a `k`-regular
Ramanujan graph.

## Main results

* `TauCeti.sum_neighborFinset_regularTree`: a sum over the neighbours of a reduced word `x` is the
  sum over the letters `a` of the value at `prepend a x`.
* `TauCeti.card_length_eq_succ`: there are `k (k - 1) ^ n` vertices at height `n + 1`.
* `TauCeti.norm_adjacencyCLM_regularTree`: the adjacency operator has norm `2√(k - 1)`.
* `TauCeti.spectrum_adjacencyCLM_regularTree`: its spectrum is `[-2√(k - 1), 2√(k - 1)]`.

## Implementation notes

Write `q = k - 1` and `|x|` for the length of the word `x`. The upper bound for the norm is the
weighted Schur test with the weight `q^(-|x|/2)`. For the lower bound, and for the inclusion of the
interval in the spectrum, let `‖z‖ = 1`. The radial function `(z / √q)^|x|` solves the eigenvalue
equation for `√q (z + z⁻¹)` at every vertex but the root. Cut off at height `R`, its squared norm
is at least `R`, while the residual of the eigenvalue equation lives at the three heights `0`,
`R - 1` and `R` and is bounded independently of `R`. So `√q (z + z⁻¹)` is an approximate
eigenvalue.

## References

* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser (1994), Proposition 4.5.2, for the norm.
* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354.
-/

public section

open Finset SimpleGraph
open LinearAlgebra.FreeProduct.ReducedWord (prepend prepend_left_injective prepend_prepend
  toList_prepend_of_head?_eq toList_prepend_of_head?_ne)

namespace TauCeti

variable {k : ℕ}

/-- A sum over the neighbours of a reduced word is a sum over the letters. -/
theorem sum_neighborFinset_regularTree {M : Type*} [AddCommMonoid M] (x : RegularTreeVertex k)
    (f : RegularTreeVertex k → M) :
    ∑ y ∈ (regularTree k).neighborFinset x, f y = ∑ a, f (prepend a x) := by
  classical
  have h : (regularTree k).neighborFinset x = univ.image fun a ↦ prepend a x := by
    ext y
    simp
  rw [h, sum_image (prepend_left_injective x).injOn]

/-- Of the `k` neighbours of a word of length `n + 1`, one has length `n` and `k - 1` have length
`n + 2`. -/
private theorem sum_comp_length_prepend {M : Type*} [AddCommMonoid M] {x : RegularTreeVertex k}
    {n : ℕ} (hx : x.toList.length = n + 1) (F : ℕ → M) :
    ∑ a, F (prepend a x).toList.length = F n + (k - 1) • F (n + 2) := by
  obtain ⟨b, t, hbt⟩ := List.exists_cons_of_length_eq_add_one hx
  have hb : x.toList.head? = some b := by simp [hbt]
  have ht : t.length = n := by simpa [hbt] using hx
  rw [← add_sum_erase _ _ (mem_univ b), toList_prepend_of_head?_eq hb, hbt, List.tail_cons, ht,
    sum_congr rfl (g := fun _ ↦ F (n + 2)), sum_const, card_erase_of_mem (mem_univ b), card_univ,
    Fintype.card_fin]
  intro a ha
  rw [toList_prepend_of_head?_ne (by simpa [hb] using (ne_of_mem_erase ha).symm), List.length_cons,
    hx]

private theorem sum_comp_length_prepend_of_length_eq_zero {M : Type*} [AddCommMonoid M]
    {x : RegularTreeVertex k} (hx : x.toList.length = 0) (F : ℕ → M) :
    ∑ a, F (prepend a x).toList.length = k • F 1 := by
  have h (a : Fin k) : (prepend a x).toList.length = 1 := by
    rw [toList_prepend_of_head?_ne (by simp [List.length_eq_zero_iff.1 hx]), List.length_cons, hx]
  simp [h]

/-! ### Counting the vertices at a given height -/

private theorem finite_length_eq (k n : ℕ) :
    {x : RegularTreeVertex k | x.toList.length = n}.Finite :=
  (List.finite_length_eq (Fin k) n).preimage fun _ _ _ _ h ↦
    LinearAlgebra.FreeProduct.ReducedWord.ext h

/-- The vertices of the regular tree at height `n`. -/
private noncomputable def level (k n : ℕ) : Finset (RegularTreeVertex k) :=
  (finite_length_eq k n).toFinset

@[simp]
private theorem mem_level {n : ℕ} {x : RegularTreeVertex k} :
    x ∈ level k n ↔ x.toList.length = n := by
  simp [level]

/-- Double counting of the edges between two consecutive levels. -/
private theorem card_level_succ_eq_sum (k n : ℕ) :
    #(level k (n + 1)) =
      ∑ x ∈ level k n, ∑ a, if (prepend a x).toList.length = n + 1 then 1 else 0 := by
  have h : #(level k (n + 1)) =
      ∑ y ∈ level k (n + 1), ∑ a, if (prepend a y).toList.length = n then 1 else 0 := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun y hy ↦ ?_
    simp [sum_comp_length_prepend (mem_level.1 hy) fun m ↦ if m = n then 1 else 0]
  rw [h, sum_comm, sum_comm (s := level k n)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← card_filter, ← card_filter]
  refine card_nbij' (prepend a) (prepend a) ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn]

private theorem card_level_zero (k : ℕ) : #(level k 0) = 1 :=
  card_eq_one.2 ⟨regularTreeRoot k, by ext x; simp⟩

private theorem card_level_succ (k n : ℕ) : #(level k (n + 1)) = k * (k - 1) ^ n := by
  induction n with
  | zero =>
    rw [card_level_succ_eq_sum, sum_congr rfl fun x hx ↦
      sum_comp_length_prepend_of_length_eq_zero (mem_level.1 hx) fun m ↦ if m = 0 + 1 then 1 else 0]
    simp [card_level_zero]
  | succ n ih =>
    rw [card_level_succ_eq_sum, sum_congr rfl fun x hx ↦
      sum_comp_length_prepend (mem_level.1 hx) fun m ↦ if m = n + 1 + 1 then 1 else 0]
    simp [ih, pow_succ, mul_assoc, show n ≠ n + 1 + 1 by omega]

/-- There are `k (k - 1) ^ n` vertices of the `k`-regular tree at height `n + 1`. -/
theorem card_length_eq_succ (k n : ℕ) :
    Nat.card {x : RegularTreeVertex k // x.toList.length = n + 1} = k * (k - 1) ^ n := by
  rw [← card_level_succ]
  exact Nat.subtype_card _ fun x ↦ mem_level

/-- A sum of a radial function over the vertices at the heights in `T`. -/
private theorem sum_biUnion_level (T : Finset ℕ) (φ : ℕ → ℝ) [DecidableEq (RegularTreeVertex k)] :
    ∑ x ∈ T.biUnion (level k), φ x.toList.length = ∑ n ∈ T, #(level k n) * φ n := by
  rw [sum_biUnion fun m _ n _ hmn ↦ disjoint_left.2 fun x hm hn ↦
    hmn ((mem_level.1 hm).symm.trans (mem_level.1 hn))]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_congr rfl fun x hx ↦ by rw [mem_level.1 hx], sum_const, nsmul_eq_mul]

/-- Between `q ^ n` and `2 q ^ n` vertices have height `n`, for `q = k - 1`. -/
private theorem card_level_mem_Icc (hk : 2 ≤ k) (n : ℕ) :
    (#(level k n) : ℝ) ∈ Set.Icc (((k : ℝ) - 1) ^ n) (2 * ((k : ℝ) - 1) ^ n) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  cases n with
  | zero => simp [card_level_zero]
  | succ n =>
    have hq : 0 ≤ ((k : ℝ) - 1) ^ n := pow_nonneg (by linarith) n
    rw [card_level_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one,
      pow_succ']
    constructor <;> nlinarith

/-! ### The upper bound -/

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem norm_adjacencyCLM_regularTree_le (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) :
    ‖(regularTree k).adjacencyCLM 𝕜 hG‖ ≤ 2 * √((k : ℝ) - 1) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < √((k : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hsq : √((k : ℝ) - 1) * √((k : ℝ) - 1) = k - 1 := Real.mul_self_sqrt (by linarith)
  set s := √((k : ℝ) - 1)
  refine norm_adjacencyCLM_le_of_sum_le hG (by positivity) (w := fun x ↦ s⁻¹ ^ x.toList.length)
    (fun x ↦ by positivity) fun x ↦ ?_
  rw [sum_neighborFinset_regularTree]
  rcases hx : x.toList.length with - | n
  · rw [sum_comp_length_prepend_of_length_eq_zero hx (s⁻¹ ^ ·), nsmul_eq_mul, pow_one, pow_zero,
      mul_one, ← div_eq_mul_inv, div_le_iff₀ hs]
    linarith
  · rw [sum_comp_length_prepend hx (s⁻¹ ^ ·), nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
      ← hsq]
    linarith [show s⁻¹ ^ n + s * s * s⁻¹ ^ (n + 2) = 2 * s * s⁻¹ ^ (n + 1) by
      linear_combination s⁻¹ ^ n * (s * s⁻¹ - 1) * mul_inv_cancel₀ hs.ne']

/-! ### Approximate eigenvectors -/

/-- The profile `n ↦ (z / u) ^ n`, cut off at height `m + 2`. -/
private noncomputable def profile (z u : 𝕜) (m n : ℕ) : 𝕜 :=
  if n < m + 2 then (z / u) ^ n else 0

/-- The residual of the eigenvalue equation at a vertex of positive height. -/
private theorem norm_profile_residual_succ_le {z u : 𝕜} (hz : ‖z‖ = 1) (hu : 1 ≤ ‖u‖) (m n : ℕ) :
    ‖profile z u m n + u * u * profile z u m (n + 2) -
        u * (z + z⁻¹) * profile z u m (n + 1)‖ ≤
      if n + 1 ∈ ({0, m + 1, m + 2} : Finset ℕ) then 2 * ‖u‖ * ‖u‖⁻¹ ^ (n + 1) else 0 := by
  have hz0 : z * z⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hz]))
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have huz : u * (z / u) = z := mul_div_cancel₀ z hu0
  have hn : ‖(z / u) ^ n‖ = ‖u‖⁻¹ ^ n := by simp [hz]
  have hle : ‖u‖⁻¹ ^ n ≤ 2 * ‖u‖ * ‖u‖⁻¹ ^ (n + 1) := by
    have h0 : 0 ≤ ‖u‖⁻¹ ^ n := by positivity
    linarith [show ‖u‖ * ‖u‖⁻¹ ^ (n + 1) = ‖u‖⁻¹ ^ n by
      linear_combination ‖u‖⁻¹ ^ n * mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0)]
  simp only [profile]
  rcases lt_trichotomy n m with h | rfl | h
  · have h2 : (z / u) ^ n + u * u * (z / u) ^ (n + 2) - u * (z + z⁻¹) * (z / u) ^ (n + 1) = 0 := by
      linear_combination (z / u) ^ n * (u * (z / u) - z⁻¹) * huz - (z / u) ^ n * hz0
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by simp; omega), h2, norm_zero]
  · have h2 : (z / u) ^ n + u * u * 0 - u * (z + z⁻¹) * (z / u) ^ (n + 1) =
        -(z ^ 2 * (z / u) ^ n) := by
      linear_combination -(z / u) ^ n * (z + z⁻¹) * huz - (z / u) ^ n * hz0
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by simp), h2, norm_neg, norm_mul, hn, norm_pow, hz, one_pow, one_mul]
    exact hle
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h'
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by simp), mul_zero, mul_zero, add_zero, sub_zero, hn]
      exact hle
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by simp; omega)]
      simp

/-- The residual of the eigenvalue equation at the root. -/
private theorem norm_profile_residual_zero_le {z u : 𝕜} (hz : ‖z‖ = 1) (hu : 1 ≤ ‖u‖) (m : ℕ) :
    ‖(u * u + 1) * profile z u m 1 - u * (z + z⁻¹) * profile z u m 0‖ ≤ 2 * ‖u‖ := by
  have huz : u * (z / u) = z := mul_div_cancel₀ z (norm_ne_zero_iff.1 (by linarith))
  have h2 : (u * u + 1) * (z / u) ^ 1 - u * (z + z⁻¹) * (z / u) ^ 0 = z / u - u * z⁻¹ := by
    linear_combination u * huz
  rw [profile, profile, ite_eq_left (by omega), ite_eq_left (by omega), h2]
  refine (norm_sub_le _ _).trans ?_
  have := inv_le_one_of_one_le₀ hu
  simp only [norm_div, norm_mul, norm_inv, hz, inv_one, mul_one, one_div]
  linarith

/-- The radial test function with the given profile. -/
private noncomputable def testVector (k : ℕ) (z u : 𝕜) (m : ℕ) :
    lp (fun _ : RegularTreeVertex k ↦ 𝕜) 2 :=
  ⟨fun x ↦ profile z u m x.toList.length, Function.HasFiniteSupport.memℓp
    (((Set.finite_Iio (m + 2)).biUnion fun n _ ↦ finite_length_eq k n).subset fun x hx ↦ by
      simpa [profile] using fun h : m + 2 ≤ _ ↦ hx (ite_eq_right (by omega))) 2⟩

private theorem testVector_apply (z u : 𝕜) (m : ℕ) (x : RegularTreeVertex k) :
    testVector k z u m x = profile z u m x.toList.length :=
  rfl

private theorem le_norm_sq_testVector (hk : 2 ≤ k) {z u : 𝕜} (hz : ‖z‖ = 1)
    (hu : ‖u‖ ^ 2 = k - 1) (m : ℕ) : (m : ℝ) + 2 ≤ ‖testVector k z u m‖ ^ 2 := by
  classical
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  calc (m : ℝ) + 2 = ∑ _n ∈ range (m + 2), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ range (m + 2), #(level k n) * ‖profile z u m n‖ ^ 2 := by
        refine sum_le_sum fun n hn ↦ ?_
        have hq : 0 < ((k : ℝ) - 1) ^ n := pow_pos (by linarith) n
        rw [profile, ite_eq_left (mem_range.1 hn), norm_pow, norm_div, hz, one_div, ← pow_mul,
          mul_comm n, pow_mul, inv_pow, hu, inv_pow, ← div_eq_mul_inv, one_le_div hq]
        exact (card_level_mem_Icc hk n).1
    _ = ∑ x ∈ (range (m + 2)).biUnion (level k), ‖testVector k z u m x‖ ^ 2 :=
        (sum_biUnion_level _ fun n ↦ ‖profile z u m n‖ ^ 2).symm
    _ ≤ ‖testVector k z u m‖ ^ 2 :=
        sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (lp.hasSum_norm_sq _)

private theorem norm_adjacencyCLM_testVector_sub_apply_le (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) {z u : 𝕜} (hz : ‖z‖ = 1)
    (hu : u * u = k - 1) (hu1 : 1 ≤ ‖u‖) (m : ℕ) (x : RegularTreeVertex k) :
    ‖((regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
        (u * (z + z⁻¹)) • testVector k z u m) x‖ ≤
      if x.toList.length ∈ ({0, m + 1, m + 2} : Finset ℕ) then
        2 * ‖u‖ * ‖u‖⁻¹ ^ x.toList.length else 0 := by
  have hsum : ((regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
        (u * (z + z⁻¹)) • testVector k z u m) x =
      ∑ a, profile z u m (prepend a x).toList.length -
        u * (z + z⁻¹) * profile z u m x.toList.length := by
    simp [adjacencyCLM_apply, sum_neighborFinset_regularTree, testVector_apply]
  rw [hsum]
  rcases hx : x.toList.length with - | n
  · rw [sum_comp_length_prepend_of_length_eq_zero hx, nsmul_eq_mul,
      show (k : 𝕜) = u * u + 1 by rw [hu]; ring]
    simpa using norm_profile_residual_zero_le hz hu1 m
  · rw [sum_comp_length_prepend hx, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, ← hu]
    exact norm_profile_residual_succ_le hz hu1 m n

private theorem norm_sq_adjacencyCLM_testVector_sub_le (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) {z u : 𝕜} (hz : ‖z‖ = 1)
    (hu : u * u = k - 1) (hu2 : ‖u‖ ^ 2 = k - 1) (m : ℕ) :
    ‖(regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
        (u * (z + z⁻¹)) • testVector k z u m‖ ^ 2 ≤ 24 * ((k : ℝ) - 1) := by
  classical
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu1 : 1 ≤ ‖u‖ := by nlinarith [norm_nonneg u]
  set T : Finset ℕ := {0, m + 1, m + 2}
  set g := (regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
    (u * (z + z⁻¹)) • testVector k z u m
  have hg := norm_adjacencyCLM_testVector_sub_apply_le hk hG hz hu hu1 m
  have hsum : ‖g‖ ^ 2 = ∑ x ∈ T.biUnion (level k), ‖g x‖ ^ 2 := by
    refine (lp.hasSum_norm_sq g).unique (hasSum_sum_of_ne_finset_zero fun x hx ↦ ?_)
    have h0 := hg x
    rw [ite_eq_right fun h ↦ hx (mem_biUnion.2 ⟨_, h, mem_level.2 rfl⟩)] at h0
    rw [norm_le_zero_iff.1 h0, norm_zero, zero_pow two_ne_zero]
  calc ‖g‖ ^ 2
      ≤ ∑ x ∈ T.biUnion (level k), (2 * ‖u‖ * ‖u‖⁻¹ ^ x.toList.length) ^ 2 := by
        rw [hsum]
        refine sum_le_sum fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        obtain ⟨n, hn, hxn⟩ := mem_biUnion.1 hx
        exact (hg x).trans_eq (ite_eq_left ((mem_level.1 hxn).symm ▸ hn))
    _ = ∑ n ∈ T, #(level k n) * (2 * ‖u‖ * ‖u‖⁻¹ ^ n) ^ 2 :=
        sum_biUnion_level T fun n ↦ (2 * ‖u‖ * ‖u‖⁻¹ ^ n) ^ 2
    _ ≤ ∑ _n ∈ T, 8 * ((k : ℝ) - 1) := by
        refine sum_le_sum fun n _ ↦ ?_
        have hq : 0 < ((k : ℝ) - 1) ^ n := pow_pos (by linarith) n
        rw [mul_pow, mul_pow, hu2, ← pow_mul, mul_comm n, pow_mul, inv_pow, hu2, inv_pow]
        calc (#(level k n) : ℝ) * (2 ^ 2 * (k - 1) * (((k : ℝ) - 1) ^ n)⁻¹)
            ≤ 2 * ((k : ℝ) - 1) ^ n * (2 ^ 2 * (k - 1) * (((k : ℝ) - 1) ^ n)⁻¹) := by
              have : (0 : ℝ) ≤ k - 1 := by linarith
              gcongr
              exact (card_level_mem_Icc hk n).2
          _ = 8 * ((k : ℝ) - 1) := by
              field_simp
              ring
    _ ≤ 24 * ((k : ℝ) - 1) := by
        have hT : (#T : ℝ) ≤ 3 := by exact_mod_cast card_le_three
        rw [sum_const, nsmul_eq_mul]
        nlinarith

/-- For `‖z‖ = 1` the scalar `√(k - 1) (z + z⁻¹)` is an approximate eigenvalue. -/
private theorem mem_approximatePointSpectrum (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) {z : 𝕜} (hz : ‖z‖ = 1) :
    ((√((k : ℝ) - 1) : ℝ) : 𝕜) * (z + z⁻¹) ∈
      ((regularTree k).adjacencyCLM 𝕜 hG).approximatePointSpectrum := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq : √((k : ℝ) - 1) * √((k : ℝ) - 1) = k - 1 := Real.mul_self_sqrt (by linarith)
  have hu : ((√((k : ℝ) - 1) : ℝ) : 𝕜) * ((√((k : ℝ) - 1) : ℝ) : 𝕜) = k - 1 := by
    rw [← RCLike.ofReal_mul, hsq]
    simp
  have hu2 : ‖((√((k : ℝ) - 1) : ℝ) : 𝕜)‖ ^ 2 = k - 1 := by
    rw [RCLike.norm_ofReal, sq_abs, sq, hsq]
  set u : 𝕜 := ((√((k : ℝ) - 1) : ℝ) : 𝕜)
  by_contra h
  obtain ⟨c, hc, hle⟩ := (ContinuousLinearMap.notMem_approximatePointSpectrum_iff _ _).1 h
  obtain ⟨m, hm⟩ := exists_nat_gt (24 * ((k : ℝ) - 1) / c ^ 2)
  rw [div_lt_iff₀ (by positivity)] at hm
  have h1 := pow_le_pow_left₀ (by positivity) (hle (testVector k z u m)) 2
  have h2 := norm_sq_adjacencyCLM_testVector_sub_le hk hG hz hu hu2 m
  have h3 := le_norm_sq_testVector hk hz hu2 m
  rw [mul_pow] at h1
  nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left h3 (sq_nonneg c)]

/-! ### The norm and the spectrum -/

/-- **The norm of the adjacency operator of the `k`-regular tree** is `2√(k - 1)`, for `k ≥ 2`. -/
theorem norm_adjacencyCLM_regularTree (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) :
    ‖(regularTree k).adjacencyCLM 𝕜 hG‖ = 2 * √((k : ℝ) - 1) := by
  refine (norm_adjacencyCLM_regularTree_le hk hG).antisymm ?_
  have h := spectrum.norm_le_norm_of_mem
    (ContinuousLinearMap.approximatePointSpectrum_subset_spectrum _
      (mem_approximatePointSpectrum (𝕜 := 𝕜) hk hG (z := 1) norm_one))
  rw [inv_one, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), one_add_one_eq_two,
    RCLike.norm_ofNat] at h
  linarith

/-- **The spectrum of the adjacency operator of the `k`-regular tree** is the interval
`[-2√(k - 1), 2√(k - 1)]`, for `k ≥ 2`. -/
theorem spectrum_adjacencyCLM_regularTree (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) :
    spectrum ℂ ((regularTree k).adjacencyCLM ℂ hG) =
      Complex.ofReal '' Set.Icc (-(2 * √((k : ℝ) - 1))) (2 * √((k : ℝ) - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < √((k : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · have hre := (isSelfAdjoint_adjacencyCLM hG).mem_spectrum_eq_re hz
    have hle := spectrum.norm_le_norm_of_mem hz
    rw [norm_adjacencyCLM_regularTree hk, hre, Complex.norm_real, Real.norm_eq_abs, abs_le] at hle
    exact ⟨z.re, hle, hre.symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t / (2 * √((k : ℝ) - 1)) ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_one (by positivity)]
      exact ⟨by linarith [ht.1], ht.2⟩
    have h := ContinuousLinearMap.approximatePointSpectrum_subset_spectrum _
      (mem_approximatePointSpectrum hk hG
        (Complex.norm_exp_ofReal_mul_I (Real.arccos (t / (2 * √((k : ℝ) - 1))))))
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos,
      Real.cos_arccos ht'.1 ht'.2] at h
    convert h using 1
    -- The coercion `ℝ → ℂ` in `h` is `RCLike.ofReal`; read it as `Complex.ofReal`.
    change (t : ℂ) =
      Complex.ofReal √((k : ℝ) - 1) * (2 * Complex.ofReal (t / (2 * √((k : ℝ) - 1))))
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have := Complex.ofReal_ne_zero.2 hs.ne'
    field_simp

end TauCeti
