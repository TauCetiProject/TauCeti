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
import TauCeti.Combinatorics.SimpleGraph.Degree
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

* `TauCeti.norm_adjacencyCLM_regularTree`: the adjacency operator has norm `2√(k - 1)`.
* `TauCeti.spectrum_adjacencyCLM_regularTree`: its spectrum is `[-2√(k - 1), 2√(k - 1)]`.
* `TauCeti.exists_adjacencyOperator_regularTree`: the two together, for an operator given by sums
  over the neighbour sets.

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
open LinearAlgebra.FreeProduct.ReducedWord (prepend)

namespace TauCeti

variable {k : ℕ}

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
  · rw [sum_comp_length_prepend_of_length_eq_succ hx (s⁻¹ ^ ·), nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, ← hsq]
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
    simp [h2, h, h.ne, show n < m + 2 by omega, show n + 1 < m + 2 by omega,
      show n ≠ m + 1 by omega]
  · have h2 : (z / u) ^ n - u * (z + z⁻¹) * (z / u) ^ (n + 1) = -(z ^ 2 * (z / u) ^ n) := by
      linear_combination -(z / u) ^ n * (z + z⁻¹) * huz - (z / u) ^ n * hz0
    simpa [h2, hz] using hle
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h'
    · simpa [hz] using hle
    · simp [show ¬n < m + 2 by omega, show ¬n < m by omega, show ¬n + 1 < m + 2 by omega,
        show n ≠ m by omega, show n ≠ m + 1 by omega]

/-- The residual of the eigenvalue equation at the root. -/
private theorem norm_profile_residual_zero_le {z u : 𝕜} (hz : ‖z‖ = 1) (hu : 1 ≤ ‖u‖) (m : ℕ) :
    ‖(u * u + 1) * profile z u m 1 - u * (z + z⁻¹) * profile z u m 0‖ ≤ 2 * ‖u‖ := by
  have huz : u * (z / u) = z := mul_div_cancel₀ z (norm_ne_zero_iff.1 (by linarith))
  have h2 : (u * u + 1) * (z / u) ^ 1 - u * (z + z⁻¹) * (z / u) ^ 0 = z / u - u * z⁻¹ := by
    linear_combination u * huz
  simp only [profile, show 1 < m + 2 by omega, show 0 < m + 2 by omega, ↓reduceIte, h2]
  refine (norm_sub_le _ _).trans ?_
  have := inv_le_one_of_one_le₀ hu
  simp only [norm_div, norm_mul, norm_inv, hz, inv_one, mul_one, one_div]
  linarith

/-- The radial test function with the given profile. -/
private noncomputable def testVector (k : ℕ) (z u : 𝕜) (m : ℕ) :
    lp (fun _ : RegularTreeVertex k ↦ 𝕜) 2 :=
  ⟨fun x ↦ profile z u m x.toList.length, Function.HasFiniteSupport.memℓp
    (((range (m + 2)).biUnion (regularTreeSphere k)).finite_toSet.subset fun x hx ↦ by
      simpa [profile] using fun h : m + 2 ≤ _ ↦ hx (ite_eq_right (by omega))) 2⟩

private theorem testVector_apply (z u : 𝕜) (m : ℕ) (x : RegularTreeVertex k) :
    testVector k z u m x = profile z u m x.toList.length :=
  rfl

/-- A square root `u` of `k - 1` has `‖u‖ ^ 2 = k - 1`. -/
private theorem norm_sq_eq_of_mul_self_eq (hk : 2 ≤ k) {u : 𝕜} (hu : u * u = k - 1) :
    ‖u‖ ^ 2 = k - 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [sq, ← norm_mul, hu, show (k : 𝕜) - 1 = ((k - 1 : ℝ) : 𝕜) by simp, RCLike.norm_ofReal,
    abs_of_nonneg (by linarith)]

private theorem le_norm_sq_testVector (hk : 2 ≤ k) {z u : 𝕜} (hz : ‖z‖ = 1)
    (hu : u * u = k - 1) (m : ℕ) : (m : ℝ) + 2 ≤ ‖testVector k z u m‖ ^ 2 := by
  classical
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  calc (m : ℝ) + 2 = ∑ _n ∈ range (m + 2), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ range (m + 2), #(regularTreeSphere k n) * ‖profile z u m n‖ ^ 2 := by
        refine sum_le_sum fun n hn ↦ ?_
        have hq : 0 < ((k : ℝ) - 1) ^ n := pow_pos (by linarith) n
        have hprofile : ‖profile z u m n‖ ^ 2 = (((k : ℝ) - 1) ^ n)⁻¹ := by
          rw [← norm_sq_eq_of_mul_self_eq hk hu]
          simp [profile, mem_range.1 hn, hz]
          ring
        have hcard : ((k : ℝ) - 1) ^ n ≤ #(regularTreeSphere k n) := by
          rw [← Nat.cast_pred (by omega)]
          exact_mod_cast pow_le_card_regularTreeSphere k n
        rwa [hprofile, ← div_eq_mul_inv, one_le_div hq]
    _ = ∑ x ∈ (range (m + 2)).biUnion (regularTreeSphere k), ‖testVector k z u m x‖ ^ 2 := by
        simp [testVector_apply, sum_biUnion_regularTreeSphere _ fun n ↦ ‖profile z u m n‖ ^ 2]
    _ ≤ ‖testVector k z u m‖ ^ 2 :=
        sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (lp.hasSum_norm_sq _)

private theorem norm_adjacencyCLM_testVector_sub_apply_le (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) {z u : 𝕜} (hz : ‖z‖ = 1)
    (hu : u * u = k - 1) (m : ℕ) (x : RegularTreeVertex k) :
    ‖((regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
        (u * (z + z⁻¹)) • testVector k z u m) x‖ ≤
      if x.toList.length ∈ ({0, m + 1, m + 2} : Finset ℕ) then
        2 * ‖u‖ * ‖u‖⁻¹ ^ x.toList.length else 0 := by
  have hsum : ((regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
        (u * (z + z⁻¹)) • testVector k z u m) x =
      ∑ a, profile z u m (prepend a x).toList.length -
        u * (z + z⁻¹) * profile z u m x.toList.length := by
    simp [adjacencyCLM_apply, sum_neighborFinset_regularTree, testVector_apply]
  have hu1 : 1 ≤ ‖u‖ := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [norm_nonneg u, norm_sq_eq_of_mul_self_eq hk hu]
  rw [hsum]
  rcases hx : x.toList.length with - | n
  · rw [sum_comp_length_prepend_of_length_eq_zero hx, nsmul_eq_mul,
      show (k : 𝕜) = u * u + 1 by rw [hu]; ring]
    simpa using norm_profile_residual_zero_le hz hu1 m
  · rw [sum_comp_length_prepend_of_length_eq_succ hx, nsmul_eq_mul, Nat.cast_sub (by omega),
      Nat.cast_one, ← hu]
    exact norm_profile_residual_succ_le hz hu1 m n

private theorem norm_sq_adjacencyCLM_testVector_sub_le (hk : 2 ≤ k)
    (hG : BddAbove (Set.range ((regularTree k).degree ·))) {z u : 𝕜} (hz : ‖z‖ = 1)
    (hu : u * u = k - 1) (m : ℕ) :
    ‖(regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
        (u * (z + z⁻¹)) • testVector k z u m‖ ^ 2 ≤ 24 * ((k : ℝ) - 1) := by
  classical
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set T : Finset ℕ := {0, m + 1, m + 2}
  set g := (regularTree k).adjacencyCLM 𝕜 hG (testVector k z u m) -
    (u * (z + z⁻¹)) • testVector k z u m
  have hg := norm_adjacencyCLM_testVector_sub_apply_le hk hG hz hu m
  have hsum : ‖g‖ ^ 2 = ∑ x ∈ T.biUnion (regularTreeSphere k), ‖g x‖ ^ 2 := by
    refine (lp.hasSum_norm_sq g).unique (hasSum_sum_of_ne_finset_zero fun x hx ↦ ?_)
    have h0 := hg x
    rw [ite_eq_right fun h ↦ hx (mem_biUnion.2 ⟨_, h, mem_regularTreeSphere.2 rfl⟩)] at h0
    rw [norm_le_zero_iff.1 h0, norm_zero, zero_pow two_ne_zero]
  calc ‖g‖ ^ 2
      ≤ ∑ x ∈ T.biUnion (regularTreeSphere k), (2 * ‖u‖ * ‖u‖⁻¹ ^ x.toList.length) ^ 2 := by
        rw [hsum]
        refine sum_le_sum fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        obtain ⟨n, hn, hxn⟩ := mem_biUnion.1 hx
        exact (hg x).trans_eq (ite_eq_left ((mem_regularTreeSphere.1 hxn).symm ▸ hn))
    _ = ∑ n ∈ T, #(regularTreeSphere k n) * (2 * ‖u‖ * ‖u‖⁻¹ ^ n) ^ 2 := by
        rw [sum_biUnion_regularTreeSphere T fun n ↦ (2 * ‖u‖ * ‖u‖⁻¹ ^ n) ^ 2]
        simp only [nsmul_eq_mul]
    _ ≤ ∑ _n ∈ T, 8 * ((k : ℝ) - 1) := by
        refine sum_le_sum fun n _ ↦ ?_
        have hq : 0 < ((k : ℝ) - 1) ^ n := pow_pos (by linarith) n
        have hcard : (#(regularTreeSphere k n) : ℝ) ≤ 2 * ((k : ℝ) - 1) ^ n := by
          rw [← Nat.cast_pred (by omega)]
          exact_mod_cast card_regularTreeSphere_le hk n
        calc #(regularTreeSphere k n) * (2 * ‖u‖ * ‖u‖⁻¹ ^ n) ^ 2
            ≤ 2 * ((k : ℝ) - 1) ^ n * (2 * ‖u‖ * ‖u‖⁻¹ ^ n) ^ 2 := by gcongr
          _ = 8 * ((k : ℝ) - 1) * (((k : ℝ) - 1) ^ n * (((k : ℝ) - 1) ^ n)⁻¹) := by
              rw [← norm_sq_eq_of_mul_self_eq hk hu]
              ring
          _ = 8 * ((k : ℝ) - 1) := by rw [mul_inv_cancel₀ hq.ne', mul_one]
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
  set u : 𝕜 := ((√((k : ℝ) - 1) : ℝ) : 𝕜)
  by_contra h
  obtain ⟨c, hc, hle⟩ := (ContinuousLinearMap.notMem_approximatePointSpectrum_iff _ _).1 h
  obtain ⟨m, hm⟩ := exists_nat_gt (24 * ((k : ℝ) - 1) / c ^ 2)
  rw [div_lt_iff₀ (by positivity)] at hm
  have h1 := pow_le_pow_left₀ (by positivity) (hle (testVector k z u m)) 2
  have h2 := norm_sq_adjacencyCLM_testVector_sub_le hk hG hz hu m
  have h3 := le_norm_sq_testVector hk hz hu m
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
      Real.cos_arccos ht'.1 ht'.2, RCLike.ofReal_eq_complex_ofReal] at h
    convert h using 1
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have := Complex.ofReal_ne_zero.2 hs.ne'
    field_simp

/-- **The adjacency operator of the `k`-regular tree**, for `k ≥ 2`: summing over the neighbours of
a vertex is a bounded operator on `ℓ²`, of norm `r = 2√(k - 1)` and spectrum `[-r, r]`. The operator
is `SimpleGraph.adjacencyCLM`. -/
theorem exists_adjacencyOperator_regularTree (hk : 2 ≤ k) :
    ∃ A : lp (fun _ : RegularTreeVertex k ↦ ℂ) 2 →L[ℂ] lp (fun _ : RegularTreeVertex k ↦ ℂ) 2,
      (∀ f x, A f x = ∑' y : (regularTree k).neighborSet x, f y) ∧
      ‖A‖ = 2 * √((k : ℝ) - 1) ∧
      spectrum ℂ A = Complex.ofReal '' Set.Icc (-(2 * √((k : ℝ) - 1))) (2 * √((k : ℝ) - 1)) :=
  have hG := (isRegularOfDegree_regularTree k).bddAbove_range_degree
  ⟨(regularTree k).adjacencyCLM ℂ hG, adjacencyCLM_apply_eq_tsum hG,
    norm_adjacencyCLM_regularTree hk hG, spectrum_adjacencyCLM_regularTree hk hG⟩

end TauCeti
