/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import TauCeti.Dynamics.Cocycle.LyapunovExponent
public import TauCeti.Dynamics.Cocycle.Oseledets.TwoSided
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Analysis.Asymptotics.LogRate
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Dynamics.Cocycle.Oseledets.Pointwise

/-!
# Oseledets' theorem for constant diagonal and unipotent generators

For the constant generator `diag(c)` with nonzero entries, over any map, the slow subspace `V_t` is
spanned by the coordinate vectors with `log |c i| ≤ t`, and the Oseledets space `E_t` by those with
`log |c i| = t`. For `diag(2, 1/2)` the Lyapunov exponents are `log 2` and `-log 2`, the vector
`(1, 1)` grows at the top rate although it is not an eigenvector, the dimension of `V_t` is `0`, `1`
or `2`, and the Oseledets spaces are the two coordinate axes.

For an operator `N` with `N² = 0` the powers `(1 + N)^n = 1 + n N` and their inverses grow at most
linearly, so every nonzero vector has the exact rate `0` under the constant generator `1 + N`. The
Jordan block `!![1, 1; 0, 1]` is of this form: both exponents are `0` and `E_0` is the whole plane,
although every eigenvector lies on the first axis. The slow subspaces and the Oseledets spaces are
not eigenspaces.

## Main definitions

* `TauCeti.Examples.diagGenerator`: the operator `diag(c)` of `EuclideanSpace ℝ ι`.
* `TauCeti.Examples.jordanBlock`: the operator with matrix `!![1, 1; 0, 1]`.

## Main results

* `TauCeti.Examples.slowSubspace_diagGenerator`, `TauCeti.Examples.oseledetsSpace_diagGenerator`,
  `TauCeti.Examples.tendsto_log_norm_cocycle_diagGenerator`: the subspaces and the growth rates for
  `diag(c)`.
* `TauCeti.Examples.lyapunovExponent_diagGenerator_two_half`,
  `TauCeti.Examples.finrank_slowSubspace_diagGenerator_two_half`,
  `TauCeti.Examples.oseledetsSpace_diagGenerator_two_half`: the case of `diag(2, 1/2)`.
* `TauCeti.Examples.tendsto_log_norm_cocycle_one_add`, `TauCeti.Examples.slowSubspace_one_add`,
  `TauCeti.Examples.oseledetsSpace_one_add`: the growth rates and the subspaces for `1 + N`.
* `TauCeti.Examples.lyapunovExponent_jordanBlock`, `TauCeti.Examples.slowSubspace_jordanBlock`,
  `TauCeti.Examples.oseledetsSpace_jordanBlock`, `TauCeti.Examples.jordanBlock_apply_eq_smul_iff`:
  the case of the Jordan block, and its eigenvectors.
-/

public section

open Filter Module Matrix Topology ContinuousLinearMap
open scoped Ring

namespace TauCeti.Examples

section Diagonal

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → ℝ}

/-- The operator `diag(c)` of `EuclideanSpace ℝ ι`. -/
noncomputable def diagGenerator (c : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  toEuclideanCLM (𝕜 := ℝ) (diagonal c)

variable (c) in
/-- The coordinates of `diag(c) v`. -/
theorem diagGenerator_apply (v : EuclideanSpace ℝ ι) (i : ι) :
    diagGenerator c v i = c i * v i := by
  rw [diagGenerator, ofLp_toEuclideanCLM, mulVec_diagonal]

variable (c) in
/-- The powers of `diag(c)`. -/
theorem diagGenerator_pow (n : ℕ) : diagGenerator c ^ n = diagGenerator (c ^ n) := by
  rw [diagGenerator, diagGenerator, ← map_pow, diagonal_pow]

/-- The inverse of `diag(c)` for nonzero entries. -/
theorem ringInverse_diagGenerator (hc : ∀ i, c i ≠ 0) :
    (diagGenerator c)⁻¹ʳ = diagGenerator c⁻¹ := by
  have h (d e : ι → ℝ) (hde : ∀ i, d i * e i = 1) : diagGenerator d * diagGenerator e = 1 := by
    rw [diagGenerator, diagGenerator, ← map_mul, diagonal_mul_diagonal, funext hde]
    exact (congrArg _ diagonal_one).trans (map_one _)
  exact Ring.inverse_unit (⟨diagGenerator c, diagGenerator c⁻¹,
    h _ _ fun i ↦ mul_inv_cancel₀ (hc i), h _ _ fun i ↦ inv_mul_cancel₀ (hc i)⟩ : Units _)

/-- The vectors of the coordinate axes are eigenvectors of `diag(c)`. -/
theorem diagGenerator_single (i : ι) (a : ℝ) :
    diagGenerator c (EuclideanSpace.single i a) = c i • EuclideanSpace.single i a := by
  ext j
  rw [diagGenerator_apply]
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- For nonzero entries, a vector lies in the slow subspace `V_t` of the constant generator
`diag(c)` exactly when `log |c i| ≤ t` for all its nonzero coordinates `i`. -/
theorem mem_slowSubspace_diagGenerator_iff (hc : ∀ i, c i ≠ 0) (T : Ω → Ω) (x : Ω) {t : ℝ}
    {v : EuclideanSpace ℝ ι} : v ∈ slowSubspace (fun _ ↦ diagGenerator c) T x t ↔
      ∀ i, v i ≠ 0 → Real.log |c i| ≤ t := by
  have hsingle (i : ι) (hi : v i ≠ 0) :
      EuclideanSpace.single i (v i) ∈ slowSubspace (fun _ ↦ diagGenerator c) T x t ↔
        Real.log |c i| ≤ t :=
    mem_slowSubspace_const_iff_of_apply_eq_smul (diagGenerator_single i (v i)) (hc i)
      (by simpa using hi) T x
  constructor
  · -- The `i`-th coordinate of an orbit is at most its norm.
    intro hv i hi
    refine (hsingle i hi).1 (mem_slowSubspace_iff.2 fun ε hε ↦ ?_)
    obtain ⟨C, hC⟩ := mem_slowSubspace_iff.1 hv ε hε
    refine ⟨C, fun n ↦ le_trans ?_ (hC n)⟩
    rw [cocycle_const, diagGenerator_pow, diagGenerator_single, norm_smul,
      PiLp.norm_single, ← norm_mul, ← diagGenerator_apply]
    exact PiLp.norm_apply_le _ i
  · intro h
    have hsum : ∑ i, EuclideanSpace.single i (v i) = v := by
      ext j
      simp [Finset.sum_apply]
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : v i = 0
    · convert Submodule.zero_mem _
      exact (PiLp.single_eq_zero_iff 2 i).2 hi
    · exact (hsingle i hi).2 (h i hi)

/-- For nonzero entries, the slow subspace `V_t` of the constant generator `diag(c)` is spanned by
the coordinate vectors with index `i` such that `log |c i| ≤ t`. -/
theorem slowSubspace_diagGenerator (hc : ∀ i, c i ≠ 0) (T : Ω → Ω) (x : Ω) (t : ℝ) :
    slowSubspace (fun _ ↦ diagGenerator c) T x t =
      (EuclideanSpace.basisFun ι ℝ).spanIndices {i | Real.log |c i| ≤ t} := by
  ext v
  simp [mem_slowSubspace_diagGenerator_iff hc, not_imp_comm]

/-- For nonzero entries, the Oseledets space `E_t` of the constant generator `diag(c)` is spanned by
the coordinate vectors with index `i` such that `log |c i| = t`. -/
theorem oseledetsSpace_diagGenerator [MeasurableSpace Ω] (hc : ∀ i, c i ≠ 0) (T : Ω ≃ᵐ Ω) (x : Ω)
    (t : ℝ) : oseledetsSpace (fun _ ↦ diagGenerator c) T x t =
      (EuclideanSpace.basisFun ι ℝ).spanIndices {i | Real.log |c i| = t} := by
  have hback : backwardGenerator (fun _ ↦ diagGenerator c) T = fun _ ↦ diagGenerator c⁻¹ :=
    funext fun y ↦ by rw [backwardGenerator_apply, ringInverse_diagGenerator hc]
  ext v
  rw [mem_oseledetsSpace_iff, hback, mem_slowSubspace_diagGenerator_iff hc,
    mem_slowSubspace_diagGenerator_iff (c := c⁻¹) fun i ↦ inv_ne_zero (hc i), ← forall_and,
    OrthonormalBasis.mem_spanIndices_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← imp_and, Pi.inv_apply, abs_inv, Real.log_inv, neg_le_neg_iff, ← le_antisymm_iff]
  simp [not_imp_comm]

/-- For nonzero entries, a vector `v` grows under the constant generator `diag(c)` at the exact rate
`log |c i|`, where `i` is an index with `v i ≠ 0` for which `|c i|` is largest. -/
theorem tendsto_log_norm_cocycle_diagGenerator (hc : ∀ i, c i ≠ 0) (T : Ω → Ω) (x : Ω)
    {v : EuclideanSpace ℝ ι} {i : ι} (hi : v i ≠ 0) (hmax : ∀ j, v j ≠ 0 → |c j| ≤ |c i|) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle (fun _ ↦ diagGenerator c) T n x v‖) atTop
      (𝓝 (Real.log |c i|)) := by
  have hci : 0 < |c i| := abs_pos.2 (hc i)
  have hvi : 0 < |v i| := abs_pos.2 hi
  have hle (n : ℕ) : |c i| ^ n * |v i| ≤ ‖cocycle (fun _ ↦ diagGenerator c) T n x v‖ := by
    have h := PiLp.norm_apply_le (diagGenerator (c ^ n) v) i
    rwa [diagGenerator_apply, Real.norm_eq_abs, abs_mul, Pi.pow_apply, abs_pow,
      ← diagGenerator_pow, ← cocycle_const (diagGenerator c) T n x] at h
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ eventually_lt_of_mem_slowSubspace
    (fun n ↦ (by positivity : 0 < |c i| ^ n * |v i|).trans_le (hle n))
    ((mem_slowSubspace_diagGenerator_iff hc T x).2 fun j hj ↦
      Real.log_le_log (abs_pos.2 (hc j)) (hmax j hj)) hb⟩
  have hlim : Tendsto (fun n : ℕ ↦ Real.log |c i| + Real.log |v i| / n) atTop
      (𝓝 (Real.log |c i|)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log |v i|)).const_add (Real.log |c i|)
  filter_upwards [hlim.eventually_const_lt hb, eventually_ne_atTop 0] with n hn hn0
  refine hn.trans_le (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (hle n)) (by positivity)))
  rw [Real.log_mul (by positivity) hvi.ne', Real.log_pow]
  field_simp

section TwoHalf

variable (T : Ω → Ω) (x : Ω)

private theorem two_half_ne_zero : ∀ i, (![2, 1 / 2] : Fin 2 → ℝ) i ≠ 0 := by
  simp [Fin.forall_fin_two]

private theorem log_abs_two_half (i : Fin 2) :
    Real.log |(![2, 1 / 2] : Fin 2 → ℝ) i| = if i = 0 then Real.log 2 else -Real.log 2 := by
  fin_cases i <;> simp [Real.log_inv]

/-- For the constant generator `diag(2, 1/2)` the vector `(1, 1)` grows at the rate `log 2`,
although it is not an eigenvector. -/
theorem tendsto_log_norm_diagGenerator_two_half_one_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      ‖cocycle (fun _ ↦ diagGenerator ![2, 1 / 2]) T n x (WithLp.toLp 2 ![1, 1])‖) atTop
        (𝓝 (Real.log 2)) := by
  simpa using tendsto_log_norm_cocycle_diagGenerator two_half_ne_zero T x
    (v := WithLp.toLp 2 ![1, 1]) (i := 0) (by simp) (by norm_num [Fin.forall_fin_two])

/-- For the constant generator `diag(2, 1/2)` the vector `(0, 1)` grows at the rate `-log 2`. -/
theorem tendsto_log_norm_diagGenerator_two_half_zero_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
      ‖cocycle (fun _ ↦ diagGenerator ![2, 1 / 2]) T n x (WithLp.toLp 2 ![0, 1])‖) atTop
        (𝓝 (-Real.log 2)) := by
  simpa using tendsto_log_norm_cocycle_diagGenerator two_half_ne_zero T x
    (v := WithLp.toLp 2 ![0, 1]) (i := 1) (by simp) (by norm_num [Fin.forall_fin_two])

/-- The Lyapunov exponents of the constant generator `diag(2, 1/2)` are `log 2` and `-log 2`. -/
theorem lyapunovExponent_diagGenerator_two_half :
    lyapunovExponent (fun _ ↦ diagGenerator ![2, 1 / 2]) T 0 x = Real.log 2 ∧
      lyapunovExponent (fun _ ↦ diagGenerator ![2, 1 / 2]) T 1 x = -Real.log 2 := by
  have hnorm (n : ℕ) : ‖diagGenerator ![2, 1 / 2] ^ n‖ = 2 ^ n := by
    have h : ((![2, 1 / 2] : Fin 2 → ℝ) ^ n) = ![2 ^ n, (1 / 2) ^ n] := by
      ext i
      fin_cases i <;> rfl
    have hle : ((2 : ℝ) ^ n)⁻¹ ≤ 2 ^ n := (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans
      (one_le_pow₀ one_le_two)
    rw [diagGenerator_pow, diagGenerator, l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal, h]
    simp [Pi.norm_def, Fin.univ_succ, hle]
  have h1 : lyapunovSum (fun _ ↦ diagGenerator ![2, 1 / 2]) T 1 x = Real.log 2 := by
    refine lyapunovSum_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [wedgeNorm_one, cocycle_const, hnorm, Real.log_pow,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  have h2 : lyapunovSum (fun _ ↦ diagGenerator ![2, 1 / 2]) T 2 x = 0 := by
    have h := lyapunovSum_const_finrank (diagGenerator ![2, 1 / 2]) T x
    have hdet := det_toEuclideanCLM (𝕜 := ℝ) (diagonal ![2, 1 / 2])
    rw [ContinuousLinearMap.det, det_diagonal] at hdet
    rw [finrank_euclideanSpace_fin, diagGenerator, hdet] at h
    simpa [diagGenerator] using h
  exact ⟨by rw [lyapunovExponent_zero, h1], by rw [lyapunovExponent_def, h2, h1, zero_sub]⟩

/-- For the constant generator `diag(2, 1/2)` the slow subspace `V_t` has dimension `0` for
`t < -log 2`, dimension `1` for `-log 2 ≤ t < log 2`, and dimension `2` for `log 2 ≤ t`. -/
theorem finrank_slowSubspace_diagGenerator_two_half (t : ℝ) :
    finrank ℝ (slowSubspace (fun _ ↦ diagGenerator ![2, 1 / 2]) T x t) =
      if t < -Real.log 2 then 0 else if t < Real.log 2 then 1 else 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [slowSubspace_diagGenerator two_half_ne_zero, OrthonormalBasis.finrank_spanIndices_set,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_two,
    log_abs_two_half, log_abs_two_half]
  simp only [↓reduceIte, one_ne_zero]
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- For the constant generator `diag(2, 1/2)` the Oseledets space at `log 2` is the first axis, that
at `-log 2` is the second axis, and `E_t` is zero for all other `t`. -/
theorem oseledetsSpace_diagGenerator_two_half [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) :
    oseledetsSpace (fun _ ↦ diagGenerator ![2, 1 / 2]) T x (Real.log 2) =
        Submodule.span ℝ {EuclideanSpace.single 0 1} ∧
      oseledetsSpace (fun _ ↦ diagGenerator ![2, 1 / 2]) T x (-Real.log 2) =
        Submodule.span ℝ {EuclideanSpace.single 1 1} ∧
      ∀ t, t ≠ Real.log 2 → t ≠ -Real.log 2 →
        oseledetsSpace (fun _ ↦ diagGenerator ![2, 1 / 2]) T x t = ⊥ := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h (t : ℝ) (s : Set (Fin 2))
      (hs : ∀ i : Fin 2, (if i = 0 then Real.log 2 else -Real.log 2) = t ↔ i ∈ s) :
      oseledetsSpace (fun _ ↦ diagGenerator ![2, 1 / 2]) T x t =
        Submodule.span ℝ (EuclideanSpace.basisFun (Fin 2) ℝ '' s) := by
    rw [oseledetsSpace_diagGenerator two_half_ne_zero, OrthonormalBasis.spanIndices_eq_span]
    simp only [log_abs_two_half, hs, Set.ofPred_mem_eq]
  refine ⟨(h _ {0} ?_).trans (by simp), (h _ {1} ?_).trans (by simp), fun t h₁ h₂ ↦
    (h t ∅ ?_).trans (by simp)⟩
  · simpa [Fin.forall_fin_two] using by linarith
  · simpa [Fin.forall_fin_two] using by linarith
  · simp [Fin.forall_fin_two, h₁.symm, h₂.symm]

end TwoHalf

end Diagonal

section Unipotent

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : E →L[ℝ] E}

private theorem one_add_pow_of_mul_self_eq_zero (hN : N * N = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + (n : ℝ) • N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, smul_mul_assoc, mul_add, mul_one, hN, add_zero,
      Nat.cast_succ, add_smul, one_smul]
    abel

private theorem one_add_mul_one_sub (hN : N * N = 0) (a : ℝ) :
    (1 - a • N) * (1 + a • N) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hN, smul_zero, add_zero,
    add_sub_cancel_right]

private theorem norm_one_add_smul_le (a : ℝ) (v : E) :
    ‖(1 + a • N) v‖ ≤ (1 + |a| * ‖N‖) * ‖v‖ := by
  rw [_root_.add_apply, one_apply_eq_self, smul_apply, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (N.le_opNorm v) (abs_nonneg a)

/-- For `N² = 0`, the norm of every orbit of `1 + N` is within linear factors of its initial
value. -/
private theorem norm_cocycle_one_add_bounds (hN : N * N = 0) (T : Ω → Ω) (x : Ω) (n : ℕ) (v : E) :
    ‖cocycle (fun _ ↦ 1 + N) T n x v‖ ≤ (1 + n * ‖N‖) * ‖v‖ ∧
      ‖v‖ ≤ (1 + n * ‖N‖) * ‖cocycle (fun _ ↦ 1 + N) T n x v‖ := by
  rw [cocycle_const, one_add_pow_of_mul_self_eq_zero hN]
  refine ⟨by simpa using norm_one_add_smul_le (N := N) n v, ?_⟩
  have h := norm_one_add_smul_le (N := N) (-n) ((1 + (n : ℝ) • N) v)
  rwa [neg_smul, ← sub_eq_add_neg, ← mul_apply_eq_comp, one_add_mul_one_sub hN,
    one_apply_eq_self, abs_neg, Nat.abs_cast] at h

/-- A sequence within linear factors of a positive constant has exponential rate `0`. -/
private theorem tendsto_inv_mul_log_zero_of_linear_bounds {a : ℕ → ℝ} {b K : ℝ} (hb : 0 < b)
    (hK : 0 ≤ K) (h : ∀ n : ℕ, a n ≤ (1 + n * K) * b ∧ b ≤ (1 + n * K) * a n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (a n)) atTop (𝓝 0) := by
  refine tendsto_inv_mul_log_of_forall_exists_eventually fun ε hε ↦ ?_
  set C := max 1 (K / ε)
  have hexp (n : ℕ) : 1 + n * K ≤ C * Real.exp (n * ε) := by
    have hKC : n * K ≤ n * (C * ε) := by gcongr; exact (div_le_iff₀ hε).1 (le_max_right _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    linarith [le_max_left 1 (K / ε)]
  refine ⟨C * max b b⁻¹, by positivity, .of_forall fun n ↦ ?_⟩
  have ha : 0 < a n := pos_of_mul_pos_right (hb.trans_le (h n).2) (by positivity)
  rw [zero_add, zero_sub, mul_neg, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  constructor
  · calc a n ≤ C * Real.exp (n * ε) * b := (h n).1.trans (by gcongr; exact hexp n)
      _ = C * b * Real.exp (n * ε) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc 1 = b⁻¹ * b := (inv_mul_cancel₀ hb.ne').symm
      _ ≤ max b b⁻¹ * (C * Real.exp (n * ε) * a n) := by
        gcongr
        exacts [le_max_right _ _, (h n).2.trans (by gcongr; exact hexp n)]
      _ = _ := by ring

/-- For `N² = 0`, every nonzero vector has the exact growth rate `0` under the constant generator
`1 + N`. -/
theorem tendsto_log_norm_cocycle_one_add (hN : N * N = 0) (T : Ω → Ω) (x : Ω) {v : E}
    (hv : v ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle (fun _ ↦ 1 + N) T n x v‖) atTop
      (𝓝 0) :=
  tendsto_inv_mul_log_zero_of_linear_bounds (norm_pos_iff.2 hv) (norm_nonneg N)
    fun n ↦ norm_cocycle_one_add_bounds hN T x n v

/-- For `N² = 0`, the operator norm of the powers of `1 + N` has exponential rate `0`. -/
private theorem tendsto_log_opNorm_cocycle_one_add [Nontrivial E] (hN : N * N = 0) (T : Ω → Ω)
    (x : Ω) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle (fun _ ↦ 1 + N) T n x‖) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine tendsto_inv_mul_log_zero_of_linear_bounds one_pos (norm_nonneg N) fun n ↦ ⟨?_, ?_⟩
  · rw [mul_one]
    exact opNorm_le_bound _ (by positivity) fun w ↦ (norm_cocycle_one_add_bounds hN T x n w).1
  · refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv)
    calc 1 * ‖v‖ ≤ (1 + n * ‖N‖) * ‖cocycle (fun _ ↦ 1 + N) T n x v‖ := by
          rw [one_mul]
          exact (norm_cocycle_one_add_bounds hN T x n v).2
      _ ≤ (1 + n * ‖N‖) * (‖cocycle (fun _ ↦ 1 + N) T n x‖ * ‖v‖) := by
          gcongr
          exact le_opNorm _ v
      _ = _ := (mul_assoc _ _ _).symm

/-- For `N² = 0`, the slow subspace `V_t` of the constant generator `1 + N` is zero for `t < 0` and
the whole space for `0 ≤ t`. -/
theorem slowSubspace_one_add (hN : N * N = 0) (T : Ω → Ω) (x : Ω) (t : ℝ) :
    slowSubspace (fun _ ↦ 1 + N) T x t = if t < 0 then ⊥ else ⊤ := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hunit : IsUnit (1 + N) := IsNilpotent.isUnit_one_add ⟨2, by rw [sq, hN]⟩
    rw [mem_slowSubspace_iff_of_tendsto (norm_cocycle_apply_pos (fun _ ↦ hunit) hv)
      (tendsto_log_norm_cocycle_one_add hN T x hv)]
    split_ifs with ht <;> simp [hv, ht, not_lt.1]

variable [MeasurableSpace Ω]

private theorem backwardGenerator_one_add (hN : N * N = 0) (T : Ω ≃ᵐ Ω) :
    backwardGenerator (fun _ ↦ 1 + N) T = fun _ ↦ 1 + -N := by
  have hunit : IsUnit (1 + N) := IsNilpotent.isUnit_one_add ⟨2, by rw [sq, hN]⟩
  have hinv := one_add_mul_one_sub hN 1
  rw [one_smul, sub_eq_add_neg] at hinv
  funext y
  rw [backwardGenerator_apply]
  exact (left_inv_eq_right_inv hinv (Ring.mul_inverse_cancel _ hunit)).symm

/-- For `N² = 0`, the Oseledets space `E_t` of the constant generator `1 + N` is the whole space for
`t = 0` and zero for all other `t`. -/
theorem oseledetsSpace_one_add (hN : N * N = 0) (T : Ω ≃ᵐ Ω) (x : Ω) (t : ℝ) :
    oseledetsSpace (fun _ ↦ 1 + N) T x t = if t = 0 then ⊤ else ⊥ := by
  rw [oseledetsSpace_def, backwardGenerator_one_add hN, slowSubspace_one_add hN,
    slowSubspace_one_add (by rw [neg_mul_neg, hN])]
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [h, h.ne]
  · simp
  · simp [h, h.ne']

end Unipotent

section JordanBlock

variable {Ω : Type*}

/-- The operator of `EuclideanSpace ℝ (Fin 2)` with matrix `!![1, 1; 0, 1]`. -/
noncomputable def jordanBlock : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toEuclideanCLM (𝕜 := ℝ) !![1, 1; 0, 1]

/-- The Jordan block is `1 + N` for the operator `N` with matrix `!![0, 1; 0, 0]`. -/
theorem jordanBlock_eq_one_add :
    jordanBlock = 1 + toEuclideanCLM (𝕜 := ℝ) !![0, 1; 0, 0] := by
  rw [jordanBlock, ← map_one (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)), ← map_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The nilpotent part of the Jordan block has square zero. -/
theorem toEuclideanCLM_nilpotent_mul_self :
    toEuclideanCLM (𝕜 := ℝ) !![0, 1; 0, 0] * toEuclideanCLM (𝕜 := ℝ) !![0, 1; 0, 0] = 0 := by
  rw [← map_mul, ← map_zero (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The eigenvectors of the Jordan block `!![1, 1; 0, 1]` are the nonzero vectors of the first
axis, all with eigenvalue `1`. -/
theorem jordanBlock_apply_eq_smul_iff {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {a : ℝ} :
    jordanBlock v = a • v ↔ a = 1 ∧ v 1 = 0 := by
  have h : jordanBlock v = a • v ↔ v 0 + v 1 = a * v 0 ∧ v 1 = a * v 1 := by
    simp [PiLp.ext_iff, Fin.forall_fin_two, jordanBlock, mulVec, dotProduct, Fin.sum_univ_two]
  rw [h]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, by rintro ⟨rfl, h1⟩; simp [h1]⟩
  have hv1 : v 1 = 0 := by
    by_contra hne
    rw [mul_right_cancel₀ hne ((one_mul _).trans h1).symm, one_mul, add_eq_left] at h0
    exact hne h0
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i <;> simp [h, hv1])
  rw [hv1, add_zero] at h0
  exact ⟨mul_right_cancel₀ hv0 (h0.symm.trans (one_mul _).symm), hv1⟩

/-- Both Lyapunov exponents of the constant generator `!![1, 1; 0, 1]` are `0`. -/
theorem lyapunovExponent_jordanBlock (T : Ω → Ω) (x : Ω) {i : ℕ} (hi : i < 2) :
    lyapunovExponent (fun _ ↦ jordanBlock) T i x = 0 := by
  have h1 : lyapunovSum (fun _ ↦ jordanBlock) T 1 x = 0 := by
    refine lyapunovSum_eq_of_tendsto ?_
    simp only [wedgeNorm_one, jordanBlock_eq_one_add]
    exact tendsto_log_opNorm_cocycle_one_add toEuclideanCLM_nilpotent_mul_self T x
  have h2 : lyapunovSum (fun _ ↦ jordanBlock) T 2 x = 0 := by
    have h := lyapunovSum_const_finrank jordanBlock T x
    have hdet := det_toEuclideanCLM (𝕜 := ℝ) !![1, 1; 0, 1]
    rw [ContinuousLinearMap.det, det_fin_two_of] at hdet
    rw [finrank_euclideanSpace_fin, jordanBlock, hdet] at h
    simpa [jordanBlock] using h
  interval_cases i
  · rw [lyapunovExponent_zero, h1]
  · rw [lyapunovExponent_def, h2, h1, sub_zero]

/-- Every nonzero vector has growth rate `0` under the Jordan block, eigenvector or not. -/
theorem tendsto_log_norm_cocycle_jordanBlock (T : Ω → Ω) (x : Ω) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle (fun _ ↦ jordanBlock) T n x v‖) atTop
      (𝓝 0) := by
  simp only [jordanBlock_eq_one_add]
  exact tendsto_log_norm_cocycle_one_add toEuclideanCLM_nilpotent_mul_self T x hv

/-- The slow subspace `V_t` of the Jordan block is zero for `t < 0` and the whole plane for
`0 ≤ t`. -/
theorem slowSubspace_jordanBlock (T : Ω → Ω) (x : Ω) (t : ℝ) :
    slowSubspace (fun _ ↦ jordanBlock) T x t = if t < 0 then ⊥ else ⊤ := by
  simp only [jordanBlock_eq_one_add]
  exact slowSubspace_one_add toEuclideanCLM_nilpotent_mul_self T x t

/-- The Oseledets space `E_t` of the Jordan block is the whole plane for `t = 0` and zero for all
other `t`. -/
theorem oseledetsSpace_jordanBlock [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) (x : Ω) (t : ℝ) :
    oseledetsSpace (fun _ ↦ jordanBlock) T x t = if t = 0 then ⊤ else ⊥ := by
  simp only [jordanBlock_eq_one_add]
  exact oseledetsSpace_one_add toEuclideanCLM_nilpotent_mul_self T x t

end JordanBlock

end TauCeti.Examples
