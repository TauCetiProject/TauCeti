/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.Equations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# The positive solution of the Nahm equations

For a positive definite real matrix `A` indexed by a finite type `ι`, the unsigned Nahm equations
`1 - x i = ∏ j, x j ^ A i j` have exactly one solution `x` in the open unit cube `(0, 1) ^ ι`
(`TauCeti.existsUnique_nahmEq`, a lemma of Vlasenko and Zwegers). The entries of `A` need not be
rational, and uniqueness only needs `A` positive semidefinite. This *positive solution*
`TauCeti.nahmSolution A` governs the asymptotics of the Nahm sum of `A` as `q → 1`, and its
coordinates carry the Bloch class and the dilogarithm value attached to `A`.

## Main definitions

* `TauCeti.nahmSolution A`: the positive solution of the unsigned Nahm equations of `A`.

## Main results

* `TauCeti.NahmEq.unique`: for positive semidefinite `A` the unsigned Nahm equations have at most
  one solution.
* `TauCeti.exists_nahmEq`: for positive definite `A` they have a solution.
* `TauCeti.existsUnique_nahmEq`: existence and uniqueness together.
* `TauCeti.nahmEq_nahmSolution`, `TauCeti.NahmEq.eq_nahmSolution`: the positive solution solves
  the equations, and every solution is the positive solution;
  `TauCeti.nahmEq_iff_eq_nahmSolution_of_existsUnique` characterises it whenever the equations
  have exactly one solution.
* `TauCeti.nahmSolution_reindex`: the positive solution is covariant under permutations of the
  coordinates.
* `TauCeti.nahmSolution_one`, `TauCeti.nahmSolution_two`: for the scalar matrices `1` and `2` the
  positive solution is constant, equal to `1 / 2` and to the inverse `φ⁻¹` of the golden ratio.
* `TauCeti.nahmSolution_half`, `TauCeti.nahmSolution_map_half`: for the `1 × 1` matrix `1 / 2`,
  real or rational, the positive solution is `1 - φ⁻¹ = φ⁻²`, and
  `TauCeti.positiveRootLift_two_nahmSolution_map_half`: its nonnegative square root is `φ⁻¹`.

## Implementation notes

Write `x = exp (-s)` with `s` in the open positive orthant. By
`TauCeti.nahmEq_iff_log_one_sub_eq` the equations become `A s + log (1 - exp (-s)) = 0`, the
equations for a critical point of the *Nahm potential*
`V(s) = sᵀ A s / 2 + ∑ i, Li₂(exp (-s i))`, whose partial derivatives are
`(A s) i + log (1 - exp (-s i))`.

* For uniqueness, if `x` and `y` are solutions then `u = log x` and `v = log y` satisfy
  `(u - v)ᵀ A (u - v) = ∑ i, (u i - v i) (log (1 - x i) - log (1 - y i))`. Every term on the
  right is at most zero, as `log` is increasing and `t ↦ log (1 - t)` is decreasing, while the
  left side is at least zero. So every term vanishes, which forces `x i = y i`.
* For existence, `V` is continuous, since `Li₂` is continuous along the real line, and coercive
  on the closed orthant `0 ≤ s`, since `Li₂(exp (-t)) ≥ 0` for `t ≥ 0` and
  `‖s‖ ^ 2 ≤ (sᵀ A s) trace A⁻¹`. So `V` has a minimum on the closed orthant. The derivative
  `log (1 - exp (-t))` of `t ↦ Li₂(exp (-t))` tends to `-∞` as `t → 0⁺`, so by the strict
  first-derivative test moving a vanishing coordinate inward decreases `V`: the minimum lies in
  the open orthant, where the partial derivatives of `V` vanish.

## References

* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Lemma 2.1.
* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1.
* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §3A.
-/

public section

open Filter Matrix Set Topology

namespace TauCeti

open Polylog

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {x y : ι → ℝ}

/-! ### Uniqueness -/

/-- **Uniqueness of the positive solution.** For a positive semidefinite real matrix `A` the
unsigned Nahm equations have at most one solution in the open unit cube. -/
theorem NahmEq.unique (hA : A.PosSemidef) (hx : NahmEq A x) (hy : NahmEq A y) : x = y := by
  rw [nahmEq_iff_log_one_sub_eq] at hx hy
  set u : ι → ℝ := fun j ↦ Real.log (x j)
  set v : ι → ℝ := fun j ↦ Real.log (y j)
  -- `log` increases and `t ↦ log (1 - t)` decreases on `(0, 1)`, so every term is `≤ 0`.
  have hanti : AntivaryOn Real.log (fun t ↦ Real.log (1 - t)) (Ioo 0 1) :=
    (Real.strictMonoOn_log.monotoneOn.mono Ioo_subset_Ioi_self).antivaryOn
      fun _ _ _ hb hab ↦ Real.log_le_log (sub_pos.2 hb.2) (by linarith)
  have hterm (i : ι) : (u - v) i * (A *ᵥ u - A *ᵥ v) i ≤ 0 := by
    simpa only [Pi.sub_apply, ← hx.2 i, ← hy.2 i] using
      hanti.sub_mul_sub_nonpos (hy.1 i) (hx.1 i)
  -- The terms sum to `(u - v)ᵀ A (u - v) ≥ 0`, so each of them vanishes.
  have hsum : ∑ i, (u - v) i * (A *ᵥ u - A *ᵥ v) i = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ ↦ hterm i) <| by
      simpa [mulVec_sub, dotProduct] using hA.dotProduct_mulVec_nonneg (u - v)
  funext i
  rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hterm i).1 hsum i
    (Finset.mem_univ i)) with h | h
  · exact Real.log_injOn_pos (hx.1 i).1 (hy.1 i).1 (sub_eq_zero.1 h)
  · rw [Pi.sub_apply, ← hx.2 i, ← hy.2 i, sub_eq_zero] at h
    linarith [Real.log_injOn_pos (sub_pos.2 (hx.1 i).2) (sub_pos.2 (hy.1 i).2) h]

/-! ### The one-variable term of the Nahm potential -/

/-- The function `t ↦ Li₂(exp (-t))`, the one-variable term of the Nahm potential. -/
private noncomputable def dilogExpNeg (t : ℝ) : ℝ :=
  (polylog 2 (Real.exp (-t) : ℂ)).re

private lemma continuous_dilogExpNeg : Continuous dilogExpNeg :=
  Complex.continuous_re.comp ((continuous_polylog_ofReal le_rfl).comp (by fun_prop))

private lemma dilogExpNeg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ dilogExpNeg t :=
  polylog_ofReal_re_nonneg 2 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))

/-- For `t > 0` the derivative of `t ↦ Li₂(exp (-t))` is `log (1 - exp (-t))`. -/
private lemma hasDerivAt_dilogExpNeg {t : ℝ} (ht : 0 < t) :
    HasDerivAt dilogExpNeg (Real.log (1 - Real.exp (-t))) t := by
  refine ((hasDerivAt_polylog_two_ofReal_re (sub_pos.1 (Real.one_sub_exp_neg_pos ht))
    (Real.exp_pos _).ne').comp t (hasDerivAt_neg t).exp).congr_deriv ?_
  field_simp

/-- Where `σ + t > 0`, the increment `t a + t² b / 2 + Li₂(e^{-(σ + t)}) - Li₂(e^{-σ})` of the Nahm
potential along a coordinate line has derivative `a + t b + log (1 - exp (-(σ + t)))` in `t`. -/
private lemma hasDerivAt_increment (a b : ℝ) {σ t : ℝ} (ht : 0 < σ + t) :
    HasDerivAt (fun t ↦ t * a + t ^ 2 * b / 2 + (dilogExpNeg (σ + t) - dilogExpNeg σ))
      (a + t * b + Real.log (1 - Real.exp (-(σ + t)))) t := by
  convert (((hasDerivAt_id' t).mul_const a).add
    (((hasDerivAt_pow 2 t).mul_const b).div_const 2)).add
    (((hasDerivAt_dilogExpNeg ht).comp_const_add σ t).sub_const (dilogExpNeg σ)) using 1
  push_cast
  ring

/-- If `t = 0` minimises the increment `t a + t² b / 2 + Li₂(e^{-(σ + t)}) - Li₂(e^{-σ})` of the
Nahm potential along a coordinate line over `t ≥ -σ`, then `σ > 0`. -/
private lemma pos_of_forall_nonneg {a b σ : ℝ} (hσ : 0 ≤ σ)
    (h : ∀ t, 0 ≤ σ + t → 0 ≤ t * a + t ^ 2 * b / 2 + (dilogExpNeg (σ + t) - dilogExpNeg σ)) :
    0 < σ := by
  refine hσ.lt_of_ne' fun hσ0 ↦ ?_
  subst hσ0
  -- The derivative `a + t b + log (1 - exp (-t))` of the increment tends to `-∞` as `t → 0⁺`, so
  -- the negated increment increases strictly just to the right of `0`.
  have hlim : Tendsto (fun t ↦ (a + t * b) + Real.log (1 - Real.exp (-t))) (𝓝[>] 0) atBot :=
    Tendsto.add_atBot (C := a + 0 * b) ((Continuous.tendsto (by fun_prop) 0).mono_left
      nhdsWithin_le_nhds) Real.tendsto_log_one_sub_exp_neg_nhdsGT_zero
  have hderiv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < deriv (-fun t ↦ t * a + t ^ 2 * b / 2 + (dilogExpNeg (0 + t) - dilogExpNeg 0)) t := by
    filter_upwards [hlim.eventually (eventually_lt_atBot 0), self_mem_nhdsWithin] with t ht ht0
    have h0t : (0 : ℝ) < 0 + t := by simpa using ht0
    rw [(hasDerivAt_increment a b h0t).neg.deriv]
    simp only [zero_add] at ht ⊢
    linarith
  have hc : ContinuousAt
      (-fun t ↦ t * a + t ^ 2 * b / 2 + (dilogExpNeg (0 + t) - dilogExpNeg 0)) 0 := by
    have := continuous_dilogExpNeg
    fun_prop
  obtain ⟨t, ht, ht0⟩ :=
    ((TauCeti.eventually_nhdsGT_lt_of_deriv_pos hc hderiv).and self_mem_nhdsWithin).exists
  have h0 := h t (by simpa using ht0.le)
  norm_num at ht h0
  linarith

/-- If `t = 0` minimises the increment `t a + t² b / 2 + Li₂(e^{-(σ + t)}) - Li₂(e^{-σ})` of the
Nahm potential along a coordinate line over `t ≥ -σ` and `σ > 0`, then its derivative
`a + log (1 - exp (-σ))` at `t = 0` vanishes. -/
private lemma add_log_one_sub_exp_neg_eq_zero {a b σ : ℝ} (hσ : 0 < σ)
    (h : ∀ t, 0 ≤ σ + t → 0 ≤ t * a + t ^ 2 * b / 2 + (dilogExpNeg (σ + t) - dilogExpNeg σ)) :
    a + Real.log (1 - Real.exp (-σ)) = 0 := by
  have hmin : IsLocalMin
      (fun t ↦ t * a + t ^ 2 * b / 2 + (dilogExpNeg (σ + t) - dilogExpNeg σ)) 0 := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.2 hσ)] with t ht
    simpa using h t (by linarith [mem_Ioi.1 ht])
  simpa using hmin.hasDerivAt_eq_zero (hasDerivAt_increment a b (by simpa using hσ))

/-! ### The Nahm potential and existence -/

/-- The Nahm potential `V(s) = sᵀ A s / 2 + ∑ i, Li₂(exp (-s i))`. Its critical points in the open
positive orthant are the points `s = -log x` for the solutions `x` of the unsigned Nahm
equations. -/
private noncomputable def nahmPotential (A : Matrix ι ι ℝ) (s : ι → ℝ) : ℝ :=
  s ⬝ᵥ A *ᵥ s / 2 + ∑ i, dilogExpNeg (s i)

private lemma continuous_nahmPotential (A : Matrix ι ι ℝ) : Continuous (nahmPotential A) := by
  have := continuous_dilogExpNeg
  unfold nahmPotential
  fun_prop

/-- The Nahm potential along the line through `s` in the direction of the `i`-th coordinate. -/
private lemma nahmPotential_add_smul_single [DecidableEq ι] (hA : A.IsSymm) (s : ι → ℝ) (i : ι)
    (t : ℝ) :
    nahmPotential A (s + t • Pi.single i 1) = nahmPotential A s +
      (t * (A *ᵥ s) i + t ^ 2 * A i i / 2 + (dilogExpNeg (s i + t) - dilogExpNeg (s i))) := by
  have h₁ : Pi.single i 1 ⬝ᵥ A *ᵥ s = (A *ᵥ s) i := single_one_dotProduct _ _
  have h₂ : s ⬝ᵥ A *ᵥ Pi.single i 1 = (A *ᵥ s) i := by
    rw [dotProduct_mulVec, dotProduct_single_one, ← mulVec_transpose, hA.eq]
  have h₃ : Pi.single i 1 ⬝ᵥ A *ᵥ Pi.single i (1 : ℝ) = A i i := by
    simp
  have hsum : ∑ j, dilogExpNeg ((s + t • Pi.single i 1 : ι → ℝ) j) =
      ∑ j, dilogExpNeg (s j) + (dilogExpNeg (s i + t) - dilogExpNeg (s i)) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  simp only [nahmPotential, hsum, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h₁, h₂, h₃]
  ring

/-- The Nahm potential of a positive definite matrix attains its minimum on the closed positive
orthant. -/
private lemma exists_isMinOn_nahmPotential (hA : A.PosDef) :
    ∃ s ∈ Ici (0 : ι → ℝ), IsMinOn (nahmPotential A) (Ici 0) s := by
  classical
  refine (continuous_nahmPotential A).continuousOn.exists_isMinOn' isClosed_Ici self_mem_Ici ?_
  rw [eventually_inf_principal]
  filter_upwards [(isCompact_closedBall (0 : ι → ℝ)
    √(2 * nahmPotential A 0 * A⁻¹.trace)).compl_mem_cocompact] with s hs hs0
  refine not_lt.1 fun hlt ↦ hs ?_
  have hq : s ⬝ᵥ A *ᵥ s ≤ 2 * nahmPotential A 0 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ dilogExpNeg_nonneg (hs0 j)
    rw [nahmPotential] at hlt
    linarith
  have hqT := mul_le_mul_of_nonneg_right hq hA.inv.posSemidef.trace_nonneg
  have hss := hA.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv s
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hsi : s i * s i ≤ s ⬝ᵥ s :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (s j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt ((sq (s i)).trans_le (hsi.trans (hss.trans hqT)))

/-- **Existence of the positive solution.** For a positive definite real matrix `A` the unsigned
Nahm equations have a solution in the open unit cube. -/
theorem exists_nahmEq (hA : A.PosDef) : ∃ x, NahmEq A x := by
  classical
  obtain ⟨s, hs, hmin⟩ := exists_isMinOn_nahmPotential hA
  -- Moving the `i`-th coordinate of the minimum `s` to `s i + t ≥ 0` does not decrease `V`.
  have key (i : ι) (t : ℝ) (ht : 0 ≤ s i + t) :
      0 ≤ t * (A *ᵥ s) i + t ^ 2 * A i i / 2 + (dilogExpNeg (s i + t) - dilogExpNeg (s i)) := by
    have hmem : s + t • Pi.single i 1 ∈ Ici (0 : ι → ℝ) := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa using ht
      · simpa [hj] using hs j
    have := isMinOn_iff.1 hmin _ hmem
    rw [nahmPotential_add_smul_single hA.isHermitian.isSymm] at this
    linarith
  have hpos (i : ι) : 0 < s i := pos_of_forall_nonneg (hs i) (key i)
  refine ⟨fun i ↦ Real.exp (-s i), nahmEq_iff_log_one_sub_eq.2
    ⟨fun i ↦ ⟨Real.exp_pos _, sub_pos.1 (Real.one_sub_exp_neg_pos (hpos i))⟩, fun i ↦ ?_⟩⟩
  have hAs : (A *ᵥ fun j ↦ Real.log (Real.exp (-s j))) i = -(A *ᵥ s) i := by
    simp [mulVec, dotProduct]
  rw [hAs]
  linarith [add_log_one_sub_exp_neg_eq_zero (hpos i) (key i)]

/-- **Existence and uniqueness of the positive solution** (Vlasenko–Zwegers). For a positive
definite real matrix `A` the unsigned Nahm equations `1 - x i = ∏ j, x j ^ A i j` have exactly
one solution in the open unit cube. -/
theorem existsUnique_nahmEq (hA : A.PosDef) : ∃! x, NahmEq A x :=
  let ⟨x, hx⟩ := exists_nahmEq hA
  ⟨x, hx, fun _ hy ↦ hy.unique hA.posSemidef hx⟩

/-! ### The positive solution -/

open scoped Classical in
/-- The *positive solution* of the unsigned Nahm equations of a real matrix `A`: the unique point
`x` of the open unit cube with `1 - x i = ∏ j, x j ^ A i j` when there is exactly one, as for
positive definite `A` (`TauCeti.nahmEq_nahmSolution`), and `0` otherwise. -/
noncomputable def nahmSolution (A : Matrix ι ι ℝ) : ι → ℝ :=
  if h : ∃! x, NahmEq A x then h.exists.choose else 0

/-- When the unsigned Nahm equations of `A` have exactly one solution, `TauCeti.nahmSolution A`
is that solution. -/
theorem nahmEq_nahmSolution_of_existsUnique (h : ∃! x, NahmEq A x) :
    NahmEq A (nahmSolution A) := by
  rw [nahmSolution, dite_eq_left h]
  exact h.exists.choose_spec

/-- When the unsigned Nahm equations of `A` do not have exactly one solution,
`TauCeti.nahmSolution A` is the junk value `0`. -/
@[simp]
theorem nahmSolution_of_not_existsUnique (h : ¬∃! x, NahmEq A x) : nahmSolution A = 0 := by
  rw [nahmSolution, dite_eq_right h]

/-- The coordinates of `TauCeti.nahmSolution A` are nonnegative, for every real matrix `A`: they
lie in the open unit cube or are the junk value `0`. -/
theorem nahmSolution_nonneg (A : Matrix ι ι ℝ) (i : ι) : 0 ≤ nahmSolution A i := by
  by_cases h : ∃! x, NahmEq A x
  · exact ((nahmEq_nahmSolution_of_existsUnique h).pos i).le
  · simp [nahmSolution_of_not_existsUnique h]

/-- The coordinates of `TauCeti.nahmSolution A` are less than `1`, for every real matrix `A`: they
lie in the open unit cube or are the junk value `0`. -/
theorem nahmSolution_lt_one (A : Matrix ι ι ℝ) (i : ι) : nahmSolution A i < 1 := by
  by_cases h : ∃! x, NahmEq A x
  · exact (nahmEq_nahmSolution_of_existsUnique h).lt_one i
  · simp [nahmSolution_of_not_existsUnique h]

/-- When the unsigned Nahm equations of `A` have exactly one solution, a point solves them exactly
when it is `TauCeti.nahmSolution A`. -/
theorem nahmEq_iff_eq_nahmSolution_of_existsUnique (h : ∃! y, NahmEq A y) :
    NahmEq A x ↔ x = nahmSolution A :=
  ⟨fun hx ↦ h.unique hx (nahmEq_nahmSolution_of_existsUnique h),
    fun hx ↦ hx ▸ nahmEq_nahmSolution_of_existsUnique h⟩

/-- The positive solution of a positive definite matrix solves its unsigned Nahm equations. -/
theorem nahmEq_nahmSolution (hA : A.PosDef) : NahmEq A (nahmSolution A) :=
  nahmEq_nahmSolution_of_existsUnique (existsUnique_nahmEq hA)

/-- A solution of the unsigned Nahm equations of a positive semidefinite matrix is its positive
solution. -/
theorem NahmEq.eq_nahmSolution (hA : A.PosSemidef) (h : NahmEq A x) : x = nahmSolution A :=
  (nahmEq_iff_eq_nahmSolution_of_existsUnique ⟨x, h, fun _ hy ↦ hy.unique hA h⟩).1 h

/-- For a positive definite matrix, a point solves the unsigned Nahm equations exactly when it is
the positive solution. -/
@[simp]
theorem nahmEq_iff_eq_nahmSolution (hA : A.PosDef) : NahmEq A x ↔ x = nahmSolution A :=
  nahmEq_iff_eq_nahmSolution_of_existsUnique (existsUnique_nahmEq hA)

/-- The positive solution is covariant under a simultaneous permutation of the rows and columns
of `A`. -/
@[simp]
theorem nahmSolution_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    nahmSolution (A.submatrix e.symm e.symm) = nahmSolution A ∘ e.symm := by
  -- By definition `e.arrowCongr (Equiv.refl ℝ)` sends `x` to `x ∘ e.symm`.
  have hiff : (∃! x, NahmEq A x) ↔ ∃! y, NahmEq (A.submatrix e.symm e.symm) y :=
    (e.arrowCongr (Equiv.refl ℝ)).existsUnique_congr fun _ ↦ (nahmEq_reindex_iff e).symm
  by_cases h : ∃! x, NahmEq A x
  · exact (hiff.1 h).unique (nahmEq_nahmSolution_of_existsUnique (hiff.1 h))
      ((nahmEq_reindex_iff e).2 (nahmEq_nahmSolution_of_existsUnique h))
  · rw [nahmSolution_of_not_existsUnique h, nahmSolution_of_not_existsUnique (mt hiff.2 h),
      Pi.zero_comp]

/-! ### Examples -/

/-- For an identity matrix the Nahm equations decouple into `1 - x i = x i`, so the positive
solution is `1 / 2` in every coordinate. -/
@[simp]
theorem nahmSolution_one [DecidableEq ι] : nahmSolution (1 : Matrix ι ι ℝ) = fun _ ↦ 1 / 2 := by
  have h : NahmEq (1 : Matrix ι ι ℝ) fun _ ↦ 1 / 2 := by
    refine nahmEq_iff.2 ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [one_apply_ne' hj]) (by simp)]
    norm_num
  exact (h.eq_nahmSolution PosSemidef.one).symm

open scoped goldenRatio in
/-- For the scalar matrix `2` the Nahm equations decouple into `1 - x i = x i ^ 2`, so the
positive solution is the inverse `φ⁻¹ = (√5 - 1) / 2` of the golden ratio in every coordinate. -/
@[simp]
theorem nahmSolution_two [DecidableEq ι] : nahmSolution (2 : Matrix ι ι ℝ) = fun _ ↦ φ⁻¹ := by
  have h₁ : 1 - φ⁻¹ = φ⁻¹ ^ (2 : ℝ) := by
    simpa using nahmEq_two_goldenRatio_inv.one_sub_eq 0
  have h : NahmEq (2 : Matrix ι ι ℝ) fun _ ↦ φ⁻¹ := by
    refine nahmEq_iff.2 ⟨fun _ ↦ ⟨nahmEq_two_goldenRatio_inv.pos 0,
      nahmEq_two_goldenRatio_inv.lt_one 0⟩, fun i ↦ ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [ofNat_apply, hj.symm]) (by simp)]
    simpa [ofNat_apply] using h₁
  exact (h.eq_nahmSolution (PosSemidef.ofNat 2)).symm

open scoped goldenRatio in
/-- For the `1 × 1` matrix `A = 1 / 2` the positive solution is `x = 1 - φ⁻¹ = φ⁻² = (3 - √5) / 2`,
the square of the inverse of the golden ratio. -/
theorem nahmSolution_half : nahmSolution !![(1 / 2 : ℝ)] = fun _ ↦ 1 - φ⁻¹ :=
  (nahmEq_half_one_sub_goldenRatio_inv.eq_nahmSolution
    ((Matrix.posDef_fin_one_iff _).2 (by norm_num)).posSemidef).symm

open scoped goldenRatio in
/-- The rational `1 × 1` matrix `A = 1 / 2` has the positive solution `1 - φ⁻¹ = φ⁻²`
(`TauCeti.nahmSolution_half`). -/
theorem nahmSolution_map_half :
    nahmSolution (!![(1 / 2 : ℚ)].map ((↑) : ℚ → ℝ)) = fun _ ↦ 1 - φ⁻¹ := by
  rw [← nahmSolution_half]
  congr 1
  ext i j
  fin_cases i
  fin_cases j
  simp

open scoped goldenRatio in
/-- For `A = 1 / 2` and `d = 2` the positive root lift of the positive solution `1 - φ⁻¹ = φ⁻²` is
its nonnegative square root `φ⁻¹`, not `-φ⁻¹`. -/
theorem positiveRootLift_two_nahmSolution_map_half :
    positiveRootLift 2 (nahmSolution (!![(1 / 2 : ℚ)].map ((↑) : ℚ → ℝ))) = fun _ ↦ φ⁻¹ := by
  rw [nahmSolution_map_half]
  ext
  simp only [positiveRootLift_apply]
  rw [Nat.cast_ofNat, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, sqrt_one_sub_inv_goldenRatio]

end TauCeti
