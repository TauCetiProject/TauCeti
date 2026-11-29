/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Counting
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MatrixDomain
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.BlockBounds

/-!
# Poincaré series on products of the domains of `U(p, q)`

For `g • 0` the defect determinant is the inverse squared modulus of the lower-right block
determinant of `g`. Counting separated points in dyadic matrix boxes gives a bound uniform
in the base point for `s > 2 * f * (p + q)^2`, where `f` is the number of factors and `p, q`
are the block sizes. A discrete subgroup has positive entry separation. The uniform bound
can be used to estimate absolute integrability when unfolding over a fundamental domain.

## References

* Levent Alpöge, *Formalization of the Riemann hypothesis for Dirichlet L-functions*,
  `ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/`
  <https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005/src/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds>,
  in particular `SumBoundStatement.lean` (`SumBoundStatement`) and
  `SumBoundStatementPfC.lean` (`sumBd_sum`).
-/

public section

noncomputable section

open Matrix

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

private abbrev U (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] :=
  indefiniteUnitaryGroup p q ℂ

private abbrev BlockMat (p q : Type*) := Matrix (p ⊕ q) (p ⊕ q) ℂ

private abbrev matrix (g : U p q) : BlockMat p q := (g.val : BlockMat p q)

variable {F : Type*} [Fintype F]

/-- The potential on a product of the matrix domains, summed over its factors. -/
def productPotential (Z : F → IndefiniteUnitaryDomain p q) : ℝ :=
  -∑ k, Real.log ((1 - (Z k).val * (Z k).valᴴ).det).re

omit [DecidableEq q] in
/-- The potential is the negative sum of the logarithms of the defect determinants. -/
theorem productPotential_def (Z : F → IndefiniteUnitaryDomain p q) :
    productPotential Z = -∑ k, Real.log ((1 - (Z k).val * (Z k).valᴴ).det).re := by rfl

omit [DecidableEq q] in
@[simp]
theorem productPotential_zero : productPotential (0 : F → IndefiniteUnitaryDomain p q) = 0 := by
  simp [productPotential_def]

private def originWeight (s : ℝ) (g : U p q) : ℝ :=
  (Complex.normSq (matrix g).toBlocks₂₂.det)⁻¹ ^ s

private theorem originWeight_nonneg (s : ℝ) (g : U p q) : 0 ≤ originWeight s g :=
  Real.rpow_nonneg (inv_nonneg.mpr (Complex.normSq_nonneg _)) _

private theorem originWeight_le_one {s : ℝ} (hs : 0 ≤ s) (g : U p q) :
    originWeight s g ≤ 1 := by
  unfold originWeight
  rw [← Real.one_rpow s]
  refine Real.rpow_le_rpow (inv_nonneg.mpr (Complex.normSq_nonneg _)) ?_ hs
  simpa using (inv_le_inv₀ (zero_lt_one.trans_le (one_le_det_lowerRight g)) zero_lt_one).2
    (one_le_det_lowerRight g)

private theorem originWeight_le_of_large_entry {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R)
    (g : U p q) (i j : p ⊕ q) (h : R ≤ ‖matrix g i j‖) :
    originWeight s g ≤ (((Fintype.card p + Fintype.card q : ℕ) + 1 : ℝ) / R ^ 2) ^ s := by
  have hsq := (pow_le_pow_left₀ hR.le h 2).trans (entry_sq_le_det_lowerRight g i j)
  have hd := zero_lt_one.trans_le (one_le_det_lowerRight g)
  unfold originWeight
  refine Real.rpow_le_rpow (by positivity) ?_ hs
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hd).2 (by simpa only [Nat.cast_add] using hsq)

private theorem exists_dyadic_bound {ι : Type*} [Finite ι] (x : ι → ℂ) :
    ∃ j : ℕ, ∀ i, ‖x i‖ ≤ (2 : ℝ) ^ j := by
  let _ := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ i, ‖x i‖) (by norm_num : 1 < (2 : ℝ))
  exact ⟨j, fun i ↦ (Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k))
    (Finset.mem_univ i)).trans hj.le⟩

private theorem dyadic_decay {b : ℝ} (hb : 0 ≤ b) (j : ℕ) (s : ℝ) :
    (b / ((2 : ℝ) ^ j) ^ 2) ^ s = (4 * b) ^ s / ((4 : ℝ) ^ s) ^ (j + 1) := by
  have h₄ : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    exact (pow_right_comm (2 : ℝ) j 2).trans (by norm_num)
  rw [h₄, Real.div_rpow hb (by positivity), ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (4 : ℝ)),
    mul_comm (j : ℝ) s, Real.rpow_mul_natCast (by norm_num : 0 ≤ (4 : ℝ)), pow_succ,
    Real.mul_rpow (by norm_num) hb]
  field_simp

/-- A tuple outside every dyadic box of radius `2 ^ j'` with `j' < j` has weight decaying like
`4 ^ (-s * j)`. -/
private theorem prod_originWeight_le_of_forall_lt {s : ℝ} (hs : 0 ≤ s) (x : F → U p q)
    {j : ℕ} (hout : ∀ j' < j, ∃ k i l, (2 : ℝ) ^ j' < ‖matrix (x k) i l‖) :
    ∏ k, originWeight s (x k) ≤
      (4 * ((Fintype.card p + Fintype.card q : ℕ) + 1 : ℝ)) ^ s / ((4 : ℝ) ^ s) ^ j := by
  cases j with
  | zero =>
    have hB : 1 ≤ 4 * ((Fintype.card p + Fintype.card q : ℕ) + 1 : ℝ) := by
      have hn : (0 : ℝ) ≤ (Fintype.card p + Fintype.card q : ℕ) := by positivity
      linarith [hn]
    simpa using (Finset.prod_le_one₀ (fun _ _ ↦ originWeight_nonneg _ _)
      (fun k _ ↦ originWeight_le_one hs (x k))).trans (Real.one_le_rpow hB hs)
  | succ j =>
    obtain ⟨k, i, l, hkl⟩ := hout j j.lt_succ_self
    calc
      _ ≤ originWeight s (x k) := by
        simpa only [Finset.prod_singleton] using
          (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {k})
            (fun k' _ ↦ originWeight_nonneg s (x k'))
            (fun k' _ _ ↦ originWeight_le_one hs (x k')))
      _ ≤ ((((Fintype.card p + Fintype.card q : ℕ) : ℝ) + 1) / ((2 : ℝ) ^ j) ^ 2) ^ s :=
        originWeight_le_of_large_entry hs (by positivity) _ i l hkl.le
      _ = _ := dyadic_decay (by positivity) j s

private theorem dyadic_growth_mul_decay (A B D : ℝ) (j d : ℕ) :
    (A * (4 : ℝ) ^ j) ^ d * (B / D ^ j) =
      A ^ d * B * ((4 : ℝ) ^ d / D) ^ j := by
  rw [mul_pow, pow_right_comm (4 : ℝ) j d, div_pow]
  ring

private theorem summable_and_tsum_le_of_shell_bounds {α : Type*} (shell : α → ℕ)
    {w : α → ℝ} {bound : ℕ → ℝ} (hw : ∀ γ, 0 ≤ w γ) (hsum : Summable bound)
    (hb : ∀ j, 0 ≤ bound j)
    (hshell : ∀ (t : Finset α) j, ∑ γ ∈ t with shell γ = j, w γ ≤ bound j) :
    Summable w ∧ (∑' γ, w γ) ≤ ∑' j, bound j := by
  classical
  have hpartial (t : Finset α) : ∑ γ ∈ t, w γ ≤ ∑' j, bound j := by
    let J := t.image shell
    rw [← Finset.sum_fiberwise_of_maps_to (t := J) (fun γ hγ ↦ Finset.mem_image_of_mem shell hγ) w]
    exact (Finset.sum_le_sum fun j _ ↦ hshell t j).trans (hsum.sum_le_tsum J (fun j _ ↦ hb j))
  exact ⟨summable_of_sum_le hw hpartial, Real.tsum_le_of_sum_le hw hpartial⟩

private theorem exists_uniform_coset_sum_le (p q F : Type*) [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] [Fintype F] {s c : ℝ}
    (hs : 2 * (Fintype.card F : ℝ) * (Fintype.card p + Fintype.card q : ℝ) ^ 2 < s)
    (hc : 0 < c) :
    ∃ C : ℝ, ∀ (Γ : Subgroup (F → U p q)), EntrySeparated c Γ →
      ∀ G : F → U p q,
        Summable (fun γ : Γ ↦ ∏ k, originWeight s (γ.val k * G k)) ∧
        (∑' γ : Γ, ∏ k, originWeight s (γ.val k * G k)) ≤ C := by
  classical
  let n : ℝ := (Fintype.card p + Fintype.card q : ℕ)
  let d : ℕ := 2 * Fintype.card F * (Fintype.card p + Fintype.card q) ^ 2
  let A : ℝ := 2 * (n + 1) / c + 1
  let B : ℝ := 4 * (n + 1)
  let r : ℝ := (4 : ℝ) ^ d / (4 : ℝ) ^ s
  have hd : (d : ℝ) < s := by simpa [d] using hs
  have hs₀ : 0 ≤ s := (Nat.cast_nonneg d).trans hd.le
  have hr : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd
  let bound (j : ℕ) : ℝ := A ^ d * B ^ s * r ^ j
  have hsumBound : Summable bound :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ r) hr).mul_left _
  refine ⟨∑' j, bound j, fun Γ hΓ G ↦ ?_⟩
  let x (γ : Γ) (k : F) := γ.val k * G k
  let w (γ : Γ) := ∏ k, originWeight s (x γ k)
  have hw (γ : Γ) : 0 ≤ w γ := Finset.prod_nonneg fun _ _ ↦ originWeight_nonneg _ _
  let ι := F × (p ⊕ q) × (p ⊕ q)
  have hsome (γ : Γ) : ∃ j : ℕ, ∀ k i l, ‖matrix (x γ k) i l‖ ≤ (2 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := exists_dyadic_bound fun i : ι ↦ matrix (x γ i.1) i.2.1 i.2.2
    exact ⟨j, fun k i l ↦ hj (k, i, l)⟩
  -- Take the first dyadic box containing the tuple, so the preceding radius
  -- gives a lower bound on some entry in every shell after the first.
  let shell (γ : Γ) := Nat.find (hsome γ)
  have hbox (γ : Γ) : ∀ k i l, ‖matrix (x γ k) i l‖ ≤ (2 : ℝ) ^ shell γ :=
    Nat.find_spec (hsome γ)
  have hdecay (γ : Γ) : w γ ≤ B ^ s / ((4 : ℝ) ^ s) ^ shell γ :=
    prod_originWeight_le_of_forall_lt hs₀ (x γ) fun j hj ↦ by
      simpa only [not_forall, not_le] using Nat.find_min (hsome γ) hj
  have hshell (t : Finset Γ) (j : ℕ) : ∑ γ ∈ t with shell γ = j, w γ ≤ bound j := by
    have h₄ : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      exact (pow_right_comm (2 : ℝ) j 2).trans (by norm_num)
    let T := t.filter fun γ ↦ shell γ = j
    have hT (γ : Γ) (hγ : γ ∈ T) : shell γ = j := (Finset.mem_filter.mp hγ).2
    have hcard : (T.card : ℝ) ≤ (A * ((2 : ℝ) ^ j) ^ 2) ^ d :=
      card_coset_le hc (one_le_pow₀ (by norm_num)) hΓ G T fun γ hγ k i l ↦ by
        simpa only [hT γ hγ] using hbox γ k i l
    calc
      _ ≤ ∑ _γ ∈ T, B ^ s / ((4 : ℝ) ^ s) ^ j :=
        Finset.sum_le_sum fun γ hγ ↦ hT γ hγ ▸ hdecay γ
      _ = (T.card : ℝ) * (B ^ s / ((4 : ℝ) ^ s) ^ j) := by simp
      _ ≤ (A * ((2 : ℝ) ^ j) ^ 2) ^ d * (B ^ s / ((4 : ℝ) ^ s) ^ j) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = bound j := by
        rw [h₄]
        exact dyadic_growth_mul_decay A (B ^ s) ((4 : ℝ) ^ s) j d
  exact summable_and_tsum_le_of_shell_bounds shell hw hsumBound (fun _ ↦ by positivity) hshell

private theorem weight_eq_prod_originWeight (s : ℝ) (Z : F → IndefiniteUnitaryDomain p q)
    (G : F → U p q) (hG : ∀ k, G k • 0 = Z k) (g : F → U p q) :
    Real.exp (-s * productPotential (fun k ↦ g k • Z k)) =
      ∏ k, originWeight s (g k * G k) := by
  rw [productPotential_def, mul_neg, neg_mul, neg_neg, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [← hG k, ← mul_smul, det_defect_smul_zero]
  rw [originWeight, Real.rpow_def_of_pos
    (inv_pos.mpr (zero_lt_one.trans_le (one_le_det_lowerRight _))), mul_comm s]

private theorem exists_uniform_summable_bound (p q F : Type*) [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [Fintype F] {s c : ℝ}
    (hs : 2 * (Fintype.card F : ℝ) * (Fintype.card p + Fintype.card q : ℝ) ^ 2 < s)
    (hc : 0 < c) :
    ∃ C : ℝ, ∀ (Γ : Subgroup (F → U p q)), EntrySeparated c Γ →
      ∀ Z : F → IndefiniteUnitaryDomain p q,
        Summable (fun γ : Γ ↦ Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ∧
        (∑' γ : Γ, Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ≤ C := by
  obtain ⟨C, hC⟩ := exists_uniform_coset_sum_le p q F hs hc
  refine ⟨C, fun Γ hΓ Z ↦ ?_⟩
  choose G hG using fun k ↦ exists_smul_zero_eq (Z k)
  simp_rw [weight_eq_prod_originWeight s Z G hG]
  exact hC Γ hΓ G

/-- The Poincaré series of a subgroup with positive entry separation converges at every point
of the product domain when `s > 2 * f * (p + q)^2`, with `f` factors and block sizes `p, q`. -/
theorem summable_poincareSeries {s c : ℝ}
    (hs : 2 * (Fintype.card F : ℝ) * (Fintype.card p + Fintype.card q : ℝ) ^ 2 < s)
    (hc : 0 < c)
    {Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)}
    (hΓ : EntrySeparated c Γ) (Z : F → IndefiniteUnitaryDomain p q) :
    Summable (fun γ : Γ ↦ Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) := by
  obtain ⟨_, h⟩ := exists_uniform_summable_bound p q F hs hc
  exact (h Γ hΓ Z).1

/-- For fixed `s > 2 * f * (p + q)^2` and `c > 0`, one Poincaré-series bound works for every
subgroup with entry separation at least `c` and every point of the product domain. -/
theorem exists_uniform_poincareSeries_bound (p q F : Type*) [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] [Fintype F] {s c : ℝ}
    (hs : 2 * (Fintype.card F : ℝ) * (Fintype.card p + Fintype.card q : ℝ) ^ 2 < s)
    (hc : 0 < c) :
    ∃ C : ℝ, ∀ (Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)),
      EntrySeparated c Γ → ∀ Z : F → IndefiniteUnitaryDomain p q,
        (∑' γ : Γ, Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ≤ C := by
  obtain ⟨C, hC⟩ := exists_uniform_summable_bound p q F hs hc
  exact ⟨C, fun Γ hΓ Z ↦ (hC Γ hΓ Z).2⟩

/-- The Poincaré series of a discrete subgroup converges on the product domain when
`s > 2 * f * (p + q)^2`, with a bound uniform over the points of the domain.
Here `f` counts the factors and `p, q` are the block sizes. -/
theorem exists_poincareSeries_bound_of_discreteTopology {s : ℝ}
    (hs : 2 * (Fintype.card F : ℝ) * (Fintype.card p + Fintype.card q : ℝ) ^ 2 < s)
    (Γ : Subgroup (F → indefiniteUnitaryGroup p q ℂ)) [DiscreteTopology Γ] :
    ∃ C : ℝ, ∀ Z : F → IndefiniteUnitaryDomain p q,
      Summable (fun γ : Γ ↦ Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ∧
      (∑' γ : Γ, Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ≤ C := by
  obtain ⟨c, hc, hΓ⟩ := Γ.exists_entrySeparated
  obtain ⟨C, hC⟩ := exists_uniform_summable_bound p q F hs hc
  exact ⟨C, hC Γ hΓ⟩

end TauCeti.Matrix.indefiniteUnitaryGroup
