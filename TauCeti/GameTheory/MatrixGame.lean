/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.Order.SaddlePoint
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import TauCeti.GameTheory.Bimatrix.Approximate
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sion
import TauCeti.Order.ConditionallyCompleteLattice.Indexed

/-!
# The minimax theorem for matrix games

In a two-player zero-sum matrix game with payoff matrix `M : Matrix ι κ ℝ`, the row player
chooses a mixed strategy `x` over the rows and the column player a mixed strategy `y` over the
columns, and the expected payoff `Matrix.payoff M x y = x ⬝ᵥ (M *ᵥ y)` is paid by the column
player to the row player. Mixed strategies are the points of the probability simplex
`TauCeti.simplex`.

The payoff is bilinear (`Matrix.payoff_eq_toLinearMap₂'`) and the simplices are nonempty, convex
and compact, so Sion's theorem `Sion.exists_isSaddlePointOn` gives von Neumann's minimax theorem.

## Main results

* `Matrix.exists_saddle_point`: a saddle point of `Matrix.payoff M` on the product of the two
  simplices, in the orientation of `IsSaddlePointOn`, where the row strategy minimizes.
* `Matrix.exists_mixedNash`: a mixed Nash equilibrium of the zero-sum game, where the row player
  maximizes the payoff and the column player minimizes it.
* `Matrix.iSup_iInf_payoff_eq`: the minimax equality
  `⨆ x, ⨅ y, payoff M x y = ⨅ y, ⨆ x, payoff M x y`, the suprema and infima running over the
  simplices.
* `Matrix.iSup_iInf_payoff_eq_payoff`, `Matrix.iInf_iSup_payoff_eq_payoff`: this common value,
  the value of the game, is the payoff `payoff M a b` of every mixed Nash equilibrium `(a, b)`.
* `Matrix.abs_payoff_sub_iSup_iInf_le`: the payoff of a pair of mixed strategies whose duality gap
  is at most `ε` is within `ε` of the value of the game.
* `Matrix.isApproxNash_neg_of_payoff_sub_payoff_le`: such a pair is an `ε`-approximate Nash
  equilibrium of the bimatrix game `(M, -M)`.

## References

* J. Scambler, Mathlib pull request 39393, a formalization of von Neumann's minimax theorem
  for matrix games indexed by `Fin m` and `Fin n`. The names and orientations of `Matrix.payoff`,
  `Matrix.exists_saddle_point` and `Matrix.exists_mixedNash` follow it, with the index types
  generalized to arbitrary finite types.
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. **100** (1928), 295–320,
  Sections 2 and 3.
* M. Sion, *On general minimax theorems*, Pacific J. Math. **8** (1958), 171–176.
-/

public section

open Set TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The expected payoff -/

/-- The expected payoff `x ⬝ᵥ (M *ᵥ y)` of the matrix game `M` when the row player plays `x` and
the column player plays `y`. For mixed strategies, it is the expected value of `M i j` when the
row `i` and the column `j` are drawn independently from `x` and `y`. -/
noncomputable def payoff (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ y)

theorem payoff_def (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    M.payoff x y = x ⬝ᵥ (M *ᵥ y) :=
  (rfl)

/-- The payoff is the bilinear form of the matrix `M`. -/
theorem payoff_eq_toLinearMap₂' [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) (x : ι → ℝ)
    (y : κ → ℝ) :
    M.payoff x y = toLinearMap₂' ℝ M x y :=
  (toLinearMap₂'_apply' M x y).symm

/-- The payoff as the dot product of the row vector `x ᵥ* M` with `y`. -/
theorem payoff_eq_vecMul_dotProduct (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    M.payoff x y = (x ᵥ* M) ⬝ᵥ y :=
  dotProduct_mulVec x M y

/-- The payoff as the expected value `∑ i, ∑ j, x i * M i j * y j`. -/
theorem payoff_eq_sum (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    M.payoff x y = ∑ i, ∑ j, x i * M i j * y j := by
  simp only [payoff_def, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The payoff of the pure strategies `i` and `j` is the entry `M i j`. -/
theorem payoff_single_single [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    M.payoff (Pi.single i 1) (Pi.single j 1) = M i j := by
  simp [payoff_def]

/-- The payoff of the pure row strategy `i` against `y` is the entry `i` of `M *ᵥ y`. -/
@[simp]
theorem payoff_single_left [DecidableEq ι] (M : Matrix ι κ ℝ) (i : ι) (y : κ → ℝ) :
    M.payoff (Pi.single i 1) y = (M *ᵥ y) i := by
  rw [payoff_def, single_one_dotProduct]

/-- The payoff of `x` against the pure column strategy `j` is the entry `j` of `x ᵥ* M`. -/
@[simp]
theorem payoff_single_right [DecidableEq κ] (M : Matrix ι κ ℝ) (x : ι → ℝ) (j : κ) :
    M.payoff x (Pi.single j 1) = (x ᵥ* M) j := by
  rw [payoff_eq_vecMul_dotProduct, dotProduct_single_one]

/-- Negating the matrix exchanges the roles of gain and loss. -/
@[simp]
theorem payoff_neg (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    (-M).payoff x y = -M.payoff x y := by
  rw [payoff_def, payoff_def, neg_mulVec, dotProduct_neg]

/-- Transposing the matrix exchanges the roles of the two players. -/
@[simp]
theorem payoff_transpose (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    Mᵀ.payoff y x = M.payoff x y := by
  rw [payoff_def, payoff_def, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

@[simp]
theorem payoff_add_left (M : Matrix ι κ ℝ) (x x' : ι → ℝ) (y : κ → ℝ) :
    M.payoff (x + x') y = M.payoff x y + M.payoff x' y := by
  simp only [payoff_def, add_dotProduct]

@[simp]
theorem payoff_add_right (M : Matrix ι κ ℝ) (x : ι → ℝ) (y y' : κ → ℝ) :
    M.payoff x (y + y') = M.payoff x y + M.payoff x y' := by
  simp only [payoff_def, mulVec_add, dotProduct_add]

@[simp]
theorem payoff_smul_left (M : Matrix ι κ ℝ) (c : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    M.payoff (c • x) y = c * M.payoff x y := by
  simp only [payoff_def, smul_dotProduct, smul_eq_mul]

@[simp]
theorem payoff_smul_right (M : Matrix ι κ ℝ) (c : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    M.payoff x (c • y) = c * M.payoff x y := by
  simp only [payoff_def, mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp]
theorem payoff_zero_left (M : Matrix ι κ ℝ) (y : κ → ℝ) : M.payoff 0 y = 0 :=
  zero_dotProduct _

@[simp]
theorem payoff_zero_right (M : Matrix ι κ ℝ) (x : ι → ℝ) : M.payoff x 0 = 0 := by
  rw [payoff_def, mulVec_zero, dotProduct_zero]

@[simp]
theorem payoff_neg_left (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    M.payoff (-x) y = -M.payoff x y :=
  neg_dotProduct _ _

@[simp]
theorem payoff_neg_right (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    M.payoff x (-y) = -M.payoff x y := by
  rw [payoff_def, payoff_def, mulVec_neg, dotProduct_neg]

@[simp]
theorem payoff_sub_left (M : Matrix ι κ ℝ) (x x' : ι → ℝ) (y : κ → ℝ) :
    M.payoff (x - x') y = M.payoff x y - M.payoff x' y :=
  sub_dotProduct _ _ _

@[simp]
theorem payoff_sub_right (M : Matrix ι κ ℝ) (x : ι → ℝ) (y y' : κ → ℝ) :
    M.payoff x (y - y') = M.payoff x y - M.payoff x y' := by
  rw [payoff_def, payoff_def, payoff_def, mulVec_sub, dotProduct_sub]

@[simp]
theorem payoff_sum_left {α : Type*} (M : Matrix ι κ ℝ) (s : Finset α) (x : α → ι → ℝ)
    (y : κ → ℝ) : M.payoff (∑ a ∈ s, x a) y = ∑ a ∈ s, M.payoff (x a) y :=
  sum_dotProduct _ _ _

@[simp]
theorem payoff_sum_right {α : Type*} (M : Matrix ι κ ℝ) (x : ι → ℝ) (s : Finset α)
    (y : α → κ → ℝ) : M.payoff x (∑ a ∈ s, y a) = ∑ a ∈ s, M.payoff x (y a) := by
  simp only [payoff_def, mulVec_sum, dotProduct_sum]

/-- The payoff is jointly continuous in the two strategies. -/
@[fun_prop]
theorem continuous_payoff (M : Matrix ι κ ℝ) :
    Continuous fun p : (ι → ℝ) × (κ → ℝ) ↦ M.payoff p.1 p.2 := by
  simp only [payoff_def]
  fun_prop

/-! ### Saddle points and the value -/

/-- **von Neumann's minimax theorem**, in the orientation of `IsSaddlePointOn`: there are mixed
strategies `a` and `b` with `payoff M a y ≤ payoff M x b` for all mixed strategies `x` and `y`,
so that `a` minimizes `payoff M · b` and `b` maximizes `payoff M a ·`. -/
theorem exists_saddle_point [Nonempty ι] [Nonempty κ] (M : Matrix ι κ ℝ) :
    ∃ a ∈ simplex ι, ∃ b ∈ simplex κ, IsSaddlePointOn (simplex ι) (simplex κ) M.payoff a b := by
  have hx (y : κ → ℝ) : Continuous fun x ↦ M.payoff x y := by fun_prop
  have hy (x : ι → ℝ) : Continuous fun y ↦ M.payoff x y := by fun_prop
  refine Sion.exists_isSaddlePointOn (simplex_nonempty ι) (convex_simplex ι) (isCompact_simplex ι)
    (fun y _ ↦ (hx y).lowerSemicontinuous.lowerSemicontinuousOn _) (fun y _ ↦ ?_)
    (convex_simplex κ) (simplex_nonempty κ) (isCompact_simplex κ)
    (fun x _ ↦ (hy x).upperSemicontinuous.upperSemicontinuousOn _) (fun x _ ↦ ?_)
  · refine ConvexOn.quasiconvexOn ⟨convex_simplex ι, fun x _ x' _ s t _ _ _ ↦ ?_⟩
    simp only [payoff_add_left, payoff_smul_left, smul_eq_mul, le_refl]
  · refine ConcaveOn.quasiconcaveOn ⟨convex_simplex κ, fun y _ y' _ s t _ _ _ ↦ ?_⟩
    simp only [payoff_add_right, payoff_smul_right, smul_eq_mul, le_refl]

/-- **von Neumann's minimax theorem** for the row player maximizing the payoff: there are mixed
strategies `a` and `b` such that `a` is a best response to `b` and `b` is a best response to
`a`, that is, `(a, b)` is a mixed Nash equilibrium of the zero-sum game. -/
theorem exists_mixedNash [Nonempty ι] [Nonempty κ] (M : Matrix ι κ ℝ) :
    ∃ a ∈ simplex ι, ∃ b ∈ simplex κ,
      (∀ x ∈ simplex ι, M.payoff x b ≤ M.payoff a b) ∧
        ∀ y ∈ simplex κ, M.payoff a b ≤ M.payoff a y := by
  obtain ⟨a, ha, b, hb, h⟩ := (-M).exists_saddle_point
  have h' (x) (hx : x ∈ simplex ι) (y) (hy : y ∈ simplex κ) : M.payoff x b ≤ M.payoff a y := by
    simpa using h x hx y hy
  exact ⟨a, ha, b, hb, fun x hx ↦ h' x hx b hb, fun y hy ↦ h' a ha y hy⟩

private theorem bddBelow_range_payoff (M : Matrix ι κ ℝ) (x : ι → ℝ) :
    BddBelow (range fun y : simplex κ ↦ M.payoff x y) := by
  have := ((isCompact_simplex κ).image (by fun_prop : Continuous fun y ↦ M.payoff x y)).bddBelow
  rwa [image_eq_range] at this

private theorem bddAbove_range_payoff (M : Matrix ι κ ℝ) (y : κ → ℝ) :
    BddAbove (range fun x : simplex ι ↦ M.payoff x y) := by
  have := ((isCompact_simplex ι).image (by fun_prop : Continuous fun x ↦ M.payoff x y)).bddAbove
  rwa [image_eq_range] at this

/-- The maximin value `⨆ x, ⨅ y, payoff M x y` over the simplices is the payoff of every mixed
Nash equilibrium `(a, b)`. -/
theorem iSup_iInf_payoff_eq_payoff (M : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : a ∈ simplex ι) (hb : b ∈ simplex κ) (hab : ∀ x ∈ simplex ι, M.payoff x b ≤ M.payoff a b)
    (hba : ∀ y ∈ simplex κ, M.payoff a b ≤ M.payoff a y) :
    ⨆ x : simplex ι, ⨅ y : simplex κ, M.payoff x y = M.payoff a b :=
  TauCeti.ciSup_ciInf_eq_of_forall_le_of_forall_le (i₀ := ⟨a, ha⟩) (j₀ := ⟨b, hb⟩)
    (fun x ↦ bddBelow_range_payoff M x) (fun x ↦ hab x x.property) (fun y ↦ hba y y.property)

/-- The minimax value `⨅ y, ⨆ x, payoff M x y` over the simplices is the payoff of every mixed
Nash equilibrium `(a, b)`. -/
theorem iInf_iSup_payoff_eq_payoff (M : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : a ∈ simplex ι) (hb : b ∈ simplex κ) (hab : ∀ x ∈ simplex ι, M.payoff x b ≤ M.payoff a b)
    (hba : ∀ y ∈ simplex κ, M.payoff a b ≤ M.payoff a y) :
    ⨅ y : simplex κ, ⨆ x : simplex ι, M.payoff x y = M.payoff a b :=
  TauCeti.ciInf_ciSup_eq_of_forall_le_of_forall_le (i₀ := ⟨a, ha⟩) (j₀ := ⟨b, hb⟩)
    (fun y ↦ bddAbove_range_payoff M y) (fun x ↦ hab x x.property) (fun y ↦ hba y y.property)

/-- **The minimax equality** for matrix games: the maximin and minimax values over the simplices
agree. Their common value is the value of the game. -/
theorem iSup_iInf_payoff_eq (M : Matrix ι κ ℝ) :
    ⨆ x : simplex ι, ⨅ y : simplex κ, M.payoff x y =
      ⨅ y : simplex κ, ⨆ x : simplex ι, M.payoff x y := by
  -- Without actions, the simplex is empty and both sides are `0`.
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Real.iSup_of_isEmpty, Real.iInf_const_zero]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [Real.iInf_of_isEmpty, Real.iSup_const_zero]
  obtain ⟨a, ha, b, hb, hab, hba⟩ := M.exists_mixedNash
  rw [M.iSup_iInf_payoff_eq_payoff ha hb hab hba, M.iInf_iSup_payoff_eq_payoff ha hb hab hba]

/-! ### Pairs with small duality gap -/

/-- If the mixed strategies `a` and `b` have duality gap at most `ε`, that is,
`payoff M x b - payoff M a y ≤ ε` for all mixed strategies `x` and `y`, then `payoff M a b` is
within `ε` of the value of the game. -/
theorem abs_payoff_sub_iSup_iInf_le (M : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ} {ε : ℝ}
    (ha : a ∈ simplex ι) (hb : b ∈ simplex κ)
    (h : ∀ x ∈ simplex ι, ∀ y ∈ simplex κ, M.payoff x b - M.payoff a y ≤ ε) :
    |M.payoff a b - ⨆ x : simplex ι, ⨅ y : simplex κ, M.payoff x y| ≤ ε := by
  have := nonempty_of_mem_simplex ha
  have := nonempty_of_mem_simplex hb
  obtain ⟨p, hp, q, hq, hpq, hqp⟩ := M.exists_mixedNash
  rw [M.iSup_iInf_payoff_eq_payoff hp hq hpq hqp, abs_sub_le_iff]
  constructor
  · linarith [h a ha q hq, hpq a ha]
  · linarith [h p hp b hb, hqp b hb]

/-- If the mixed strategies `a` and `b` have duality gap at most `ε`, that is,
`payoff M x b - payoff M a y ≤ ε` for all mixed strategies `x` and `y`, then `(a, b)` is an
`ε`-approximate Nash equilibrium of the bimatrix game `(M, -M)`, in which the column player
receives `-payoff M a b`. -/
theorem isApproxNash_neg_of_payoff_sub_payoff_le (M : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    {ε : ℝ} (ha : a ∈ simplex ι) (hb : b ∈ simplex κ)
    (h : ∀ x ∈ simplex ι, ∀ y ∈ simplex κ, M.payoff x b - M.payoff a y ≤ ε) :
    IsApproxNash M (-M) ε a b := by
  simp only [payoff_def] at h
  refine isApproxNash_iff.2 ⟨ha, hb, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · linarith [h x hx b hb]
  · simp only [neg_mulVec, dotProduct_neg]
    linarith [h a ha y hy]

end Matrix
