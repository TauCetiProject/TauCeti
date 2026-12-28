/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.Equations
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound
import TauCeti.NumberTheory.NahmSeries.Potential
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
* `TauCeti.nahmSolution_fromBlocks`: the positive solution of a block sum consists of those of the
  blocks.
* `TauCeti.nahmSolution_one`, `TauCeti.nahmSolution_two`: for the scalar matrices `1` and `2` the
  positive solution is constant, equal to `1 / 2` and to the inverse `φ⁻¹` of the golden ratio.
* `TauCeti.nahmSolution_half`, `TauCeti.nahmSolution_map_half`: for the `1 × 1` matrix `1 / 2`,
  real or rational, the positive solution is `1 - φ⁻¹ = φ⁻²`, and
  `TauCeti.positiveRootLift_two_nahmSolution_map_half`: its nonnegative square root is `φ⁻¹`.

## Implementation notes

Write `x = exp (-s)` with `s` in the open positive orthant. By
`TauCeti.nahmEq_exp_neg_iff` the equations become `A s + log (1 - exp (-s)) = 0`, the
equations for a critical point of the *Nahm potential* `TauCeti.nahmPotential`,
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

/-! ### Existence -/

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
    rw [nahmPotential_def] at hlt
    linarith
  have hqT := mul_le_mul_of_nonneg_right hq hA.inv.posSemidef.trace_nonneg
  have hss := hA.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv s
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hsi : s i * s i ≤ s ⬝ᵥ s :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (s j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt ((sq (s i)).trans_le (hsi.trans (hss.trans hqT)))

/-- A minimum of the Nahm potential of a symmetric matrix on the closed positive orthant lies in the
open orthant. -/
private lemma pos_of_isMinOn_nahmPotential (hA : A.IsSymm) {s : ι → ℝ} (hs : 0 ≤ s)
    (hmin : IsMinOn (nahmPotential A) (Ici 0) s) (i : ι) : 0 < s i := by
  classical
  refine (hs i).lt_of_ne' fun hsi ↦ ?_
  set g : ℝ → ℝ := fun t ↦ nahmPotential A (s + t • Pi.single i 1)
  have hg {t : ℝ} (ht : 0 < t) :
      HasDerivAt g ((A *ᵥ s) i + t * A i i + Real.log (1 - Real.exp (-t))) t := by
    simpa [hsi] using hasDerivAt_nahmPotential_add_smul_single hA (s := s) (i := i) (t := t)
      (by simpa [hsi] using ht)
  -- The derivative of `g` tends to `-∞` as `t → 0⁺`, so `-g` increases strictly just to the right
  -- of `0`.
  have hlim : Tendsto (fun t ↦ ((A *ᵥ s) i + t * A i i) + Real.log (1 - Real.exp (-t)))
      (𝓝[>] 0) atBot :=
    Tendsto.add_atBot (C := (A *ᵥ s) i + 0 * A i i)
      ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
      Real.tendsto_log_one_sub_exp_neg_nhdsGT_zero
  have hderiv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv (-g) t := by
    filter_upwards [hlim.eventually (eventually_lt_atBot 0), self_mem_nhdsWithin] with t ht ht0
    rw [(hg ht0).neg.deriv]
    exact neg_pos.2 ht
  have hc : Continuous g := (continuous_nahmPotential A).comp (by fun_prop)
  obtain ⟨t, ht, ht0⟩ := ((eventually_nhdsGT_lt_of_deriv_pos hc.neg.continuousAt hderiv).and
    self_mem_nhdsWithin).exists
  have hmem : s + t • Pi.single i 1 ∈ Ici (0 : ι → ℝ) :=
    add_nonneg hs (smul_nonneg (mem_Ioi.1 ht0).le (Pi.single_nonneg.2 zero_le_one))
  have hle : g 0 ≤ g t := by simpa [g] using isMinOn_iff.1 hmin _ hmem
  exact (neg_lt_neg_iff.1 ht).not_ge hle

/-- **Existence of the positive solution.** For a positive definite real matrix `A` the unsigned
Nahm equations have a solution in the open unit cube. -/
theorem exists_nahmEq (hA : A.PosDef) : ∃ x, NahmEq A x := by
  classical
  obtain ⟨s, hs, hmin⟩ := exists_isMinOn_nahmPotential hA
  have hsymm : A.IsSymm := hA.isHermitian.isSymm
  have hpos : ∀ i, 0 < s i := pos_of_isMinOn_nahmPotential hsymm hs hmin
  have hline := (hmin.isLocalMin (pi_Ici_mem_nhds hpos)).lineDeriv_eq_zero
  exact ⟨_, (nahmEq_exp_neg_iff_lineDeriv_eq_zero hsymm hpos).2 fun i ↦ congrFun hline _⟩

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

/-- If the unsigned Nahm equations of `A` and of `D` have exactly one solution each, then the
positive solution of the block sum of `A` and `D` consists of these two solutions. -/
theorem nahmSolution_fromBlocks {D : Matrix κ κ ℝ} (hA : ∃! x, NahmEq A x)
    (hD : ∃! y, NahmEq D y) :
    nahmSolution (fromBlocks A 0 0 D) = Sum.elim (nahmSolution A) (nahmSolution D) := by
  have h : NahmEq (fromBlocks A 0 0 D) (Sum.elim (nahmSolution A) (nahmSolution D)) :=
    nahmEq_fromBlocks_iff.2 ⟨nahmEq_nahmSolution_of_existsUnique hA,
      nahmEq_nahmSolution_of_existsUnique hD⟩
  refine ((nahmEq_iff_eq_nahmSolution_of_existsUnique ⟨_, h, fun z hz ↦ ?_⟩).1 h).symm
  obtain ⟨hl, hr⟩ := nahmEq_fromBlocks_iff.1 hz
  rw [← (nahmEq_iff_eq_nahmSolution_of_existsUnique hA).1 hl,
    ← (nahmEq_iff_eq_nahmSolution_of_existsUnique hD).1 hr, Sum.elim_comp_inl_inr]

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
