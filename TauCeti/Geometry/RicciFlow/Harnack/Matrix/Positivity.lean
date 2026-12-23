/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.ArraySymmetry
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# The matrix of Hamilton's quadratic form

The quadratic form has curvature, mixed three-tensor and two-tensor blocks.
The tensor square gives a nonnegative sharp reaction for a positive semidefinite block and skew
mixed-tensor and two-form coordinates. When the curvature and vector blocks are symmetric and
the curvature and mixed blocks have the first-pair skew symmetries, skew tests suffice to check
positive semidefiniteness. At a null direction both rows of a positive semidefinite block vanish.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators Kronecker
open Matrix

namespace TauCeti.RicciFlow.Harnack

variable {I : Type*}

variable [Fintype I]

/-- Swap the two-form indices in the mixed tensor-square contraction. -/
private lemma sharpMixed_swap_test_slots
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (P a c d * R b c e d) * -W e) =
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (R a c d e * P b c e) * W d) := by
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hU b a]
  ring

/-- Interchange the curvature pairs to compare the mixed contractions. -/
private lemma sharpMixed_swap_curvature_pairs
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (hR : ∀ a b c d, R a b c d = R c d a b) :
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      W a * (R a c b d * P e d c) * (-2 * U b e)) =
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (R a c d e * P b c e) * W d) := by
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hR d e a c]
  ring

/-- Reindex the final mixed term using pair symmetry and skewness. -/
private lemma sharpMixed_swap_pairs_and_test_slots
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (hR : ∀ a b c d, R a b c d = R c d a b)
    (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      -W b * (P c d a * R b a e d) * (-2 * U c e)) =
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (R a c d e * P b c e) * W d) := by
  conv_lhs =>
    enter [2, a, 2, b]
    rw [Finset.sum_comm_cycle]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm_pairs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hR d e a c, hU b a]
  ring

/-- Exchange the two mixed curvature and two-tensor terms. -/
private lemma sharpTwoTensor_swap_slots
    (R : I → I → I → I → ℝ) (M : I → I → ℝ) (W : I → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, -W b * (M a c * R b a d c) * -W d) =
    (∑ a, ∑ c, ∑ b, ∑ d, W a * (R a c b d * M c d) * W b) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Exchange the two squared three-tensor terms. -/
private lemma sharpThreeTensor_swap_slots
    (P : I → I → I → ℝ) (W : I → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, -W b * (P c d a * P b a d) * W c) =
    (∑ a, ∑ c, ∑ d, ∑ b, W a * (P a c d * P b d c) * -W b) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The part of Hamilton's algebraic reaction supplied by the tensor-square contraction. -/
noncomputable def hamiltonSharpReaction
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) : ℝ :=
  2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
    2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
    8 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, R a c d e * P c b e * U a b * W d) +
    4 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, ∑ f, R a c d e * R b c f e * U a b * U d f)

/-- The crossed curvature and mixed-tensor contractions in the sharp reaction. -/
lemma hamiltonSharpReaction_def
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) :
    hamiltonSharpReaction R P M U W =
      2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
      2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
      8 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, R a c d e * P c b e * U a b * W d) +
      4 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, ∑ f, R a c d e * R b c f e * U a b * U d f) := (rfl)

/-- The test matrix that contracts the tensor square of a Hamilton block. -/
private def sharpTest [DecidableEq I] (U : I → I → ℝ) (W : I → ℝ) :
    Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ :=
  Matrix.fromBlocks (Matrix.of fun ac bd ↦ if ac.2 = bd.2 then -2 * U ac.1 bd.1 else 0)
    (Matrix.of fun ac d ↦ if ac.2 = d then W ac.1 else 0)
    (Matrix.of fun c bd ↦ if c = bd.2 then -W bd.1 else 0) 0

/-- The trace of the sharp test against the Hamilton block gives the sharp reaction. -/
private lemma sharpTest_trace_eq [DecidableEq I]
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M U : I → I → ℝ) (W : I → ℝ)
    (hA : (hamiltonBlock R P M).IsHermitian)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a) :
    let A := hamiltonBlock R P M
    let K := sharpTest U W
    (K * A * Kᵀ * A).trace = hamiltonSharpReaction R P M U W := by
  dsimp only
  let A := hamiltonBlock R P M
  let K := sharpTest U W
  have hexpand : (K * A * Kᵀ * A).trace =
      ∑ i, ∑ k, ∑ j, ∑ l, K i k * (A i j * A k l) * K j l := by
    have htrace : Kᵀ.vec ⬝ᵥ (A ⊗ₖ A) *ᵥ Kᵀ.vec = (K * A * Kᵀ * A).trace := by
      simpa only [Matrix.transpose_transpose] using
        hA.isSymm.vec_dotProduct_kronecker_mulVec_vec Kᵀ A Kᵀ
    rw [← htrace]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.vec,
      Matrix.transpose_apply, Matrix.kronecker_apply, Finset.mul_sum, mul_assoc]
  rw [hexpand]
  simp only [A, K, sharpTest, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hamiltonBlock_inl_inl, hamiltonBlock_inl_inr, hamiltonBlock_inr_inl, hamiltonBlock_inr_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero, Finset.sum_ite_eq,
    Finset.sum_ite_irrel, Finset.mem_univ, ite_true, ite_self]
  -- The three other mixed blocks have test factors U and -W, W and U, and -W and U.
  -- Reindex each to the block with factors U and W.
  have hR := hamiltonBlock_swap_pairs_of_isHermitian R P M hA
  rw [sharpMixed_swap_test_slots R P U W hU]
  rw [sharpMixed_swap_curvature_pairs R P U W hR]
  rw [sharpMixed_swap_pairs_and_test_slots R P U W hR hU]
  -- Reindex the lower-left test block paired with itself (M times R), and paired
  -- with the upper-right test block (P times P).
  rw [sharpTwoTensor_swap_slots R M W]
  rw [sharpThreeTensor_swap_slots P W]
  have hquad (u v r s : ℝ) :
      -2 * u * (r * s) * (-2 * v) = 4 * (r * s * u * v) := by ring
  have hcross (a c b d e : I) :
      -2 * U a b * (R a c d e * P b c e) * W d =
        2 * (R a c d e * P c b e * U a b * W d) := by
    rw [hP b c e]
    ring
  have hlinear (a c b d : I) :
      W a * (R a c b d * M c d) * W b = R a c b d * M c d * W a * W b := by
    ring
  have hnegative (a c d b : I) :
      W a * (P a c d * P b d c) * -W b = -(P a c d * P b d c * W a * W b) := by
    ring
  simp_rw [hquad, hcross, hlinear, hnegative, ← Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hamiltonSharpReaction_def]
  ring

/-- The sharp reaction of a positive semidefinite Hamilton block is nonnegative when the mixed
tensor and the two-form test are skew in their ordered-pair coordinates. -/
lemma hamiltonSharpReaction_nonneg
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a)
    (hQ : (hamiltonBlock R P M).PosSemidef) :
    0 ≤ hamiltonSharpReaction R P M U W := by
  classical
  rw [← sharpTest_trace_eq R P M U W hQ.isHermitian hP hU]
  simpa only [Matrix.transpose_transpose] using
    hQ.trace_transpose_mul_mul_mul_nonneg hQ (sharpTest U W)ᵀ

/-- A positive semidefinite Hamilton block has a nonnegative quadratic on every pair of
ordered-pair and vector coefficients. -/
lemma hamiltonBlock_quadratic_nonneg_of_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hQ : (hamiltonBlock R P M).PosSemidef)
    (U : I → I → ℝ) (W : I → ℝ) :
    0 ≤ hamiltonBlockQuadratic R P M U W := by
  have h := hQ.dotProduct_mulVec_nonneg (Sum.elim (fun ac : I × I ↦ U ac.1 ac.2) W)
  simpa only [star_trivial, hamiltonBlock_quadratic_eq] using h

/-- Nonnegativity of the Hamilton quadratic is precisely block positive
semidefiniteness, provided the curvature and two-tensor blocks are symmetric. -/
lemma hamiltonBlock_posSemidef_iff_quadratic_nonneg
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hM : ∀ a b, M a b = M b a) :
    (hamiltonBlock R P M).PosSemidef ↔
    ∀ (U : I → I → ℝ) (W : I → ℝ), 0 ≤ hamiltonBlockQuadratic R P M U W := by
  constructor
  · exact fun hQ ↦ hamiltonBlock_quadratic_nonneg_of_posSemidef R P M hQ
  · intro hQ
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · rw [hamiltonBlock_def]
      apply Matrix.IsHermitian.fromBlocks
      · apply Matrix.IsHermitian.ext
        intro ac bd
        simpa only [star_trivial, Matrix.of_apply] using hR bd.1 bd.2 ac.1 ac.2
      · apply Matrix.ext
        intro a bd
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      · apply Matrix.IsHermitian.ext
        intro a b
        simpa only [star_trivial, Matrix.of_apply] using hM b a
    · intro z
      have hz : Sum.elim (fun ac : I × I ↦ z (.inl ac)) (fun a ↦ z (.inr a)) = z :=
        Sum.elim_comp_inl_inr z
      have h := hQ (fun a b ↦ z (.inl (a, b))) (fun a ↦ z (.inr a))
      rw [← hamiltonBlock_quadratic_eq] at h
      simpa only [star_trivial, hz] using h

/-- Antisymmetrizing the two-form coordinates preserves the Hamilton
quadratic. Thus the redundant full matrix coordinates do not strengthen its
positivity hypothesis. -/
lemma hamiltonBlock_quadratic_antisymmetrize_eq
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hP : ∀ a b c, P a b c = -P b a c) :
    let S := fun a b ↦ (U a b - U b a) / 2
    hamiltonBlockQuadratic R P M S W = hamiltonBlockQuadratic R P M U W := by
  dsimp only
  simp only [hamiltonBlockQuadratic_def]
  have hmixed (c : I) :
      (∑ a, ∑ b, P a b c * ((U a b - U b a) / 2) * W c) =
      ∑ a, ∑ b, P a b c * U a b * W c := by
    simpa only [Finset.sum_mul, Matrix.of_apply, Matrix.sub_apply, Matrix.transpose_apply,
      invOf_eq_inv, div_eq_mul_inv] using congrArg (fun z : ℝ ↦ z * W c)
        ((Matrix.of fun a b ↦ P a b c).sum_mul_antisymmetrize_eq_of_skew (Matrix.of U)
          (Matrix.ext fun a b ↦ hP b a c))
  have hmix :
      (∑ a, ∑ b, ∑ c, P a b c * ((U a b - U b a) / 2) * W c) =
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := by
    rw [Finset.sum_comm_cycle]
    simp_rw [hmixed]
    exact Finset.sum_comm_cycle.symm
  have hright (a b : I) :
      (∑ c, ∑ d, R a b c d * ((U a b - U b a) / 2) * ((U c d - U d c) / 2)) =
      ∑ c, ∑ d, R a b c d * ((U a b - U b a) / 2) * U c d := by
    let A := Matrix.of fun c d ↦ R a b c d * ((U a b - U b a) / 2)
    have hA : Aᵀ = -A := Matrix.ext fun c d ↦ by
      simp only [Matrix.transpose_apply, Matrix.neg_apply, A, Matrix.of_apply]
      rw [hlast a b d c, neg_mul]
    simpa only [A, Matrix.of_apply, Matrix.sub_apply, Matrix.transpose_apply,
      invOf_eq_inv, div_eq_mul_inv] using A.sum_mul_antisymmetrize_eq_of_skew (Matrix.of U) hA
  have hleft (c d : I) :
      (∑ a, ∑ b, R a b c d * ((U a b - U b a) / 2) * U c d) =
      ∑ a, ∑ b, R a b c d * U a b * U c d := by
    simpa only [Finset.sum_mul, Matrix.of_apply, Matrix.sub_apply, Matrix.transpose_apply,
      invOf_eq_inv, div_eq_mul_inv] using congrArg (fun z : ℝ ↦ z * U c d)
        ((Matrix.of fun a b ↦ R a b c d).sum_mul_antisymmetrize_eq_of_skew (Matrix.of U)
          (Matrix.ext fun a b ↦ hfirst b a c d))
  rw [hmix]
  congr 1
  simp_rw [hright]
  rw [Finset.sum_comm_pairs (f := fun a b c d ↦
    R a b c d * ((U a b - U b a) / 2) * U c d)]
  simp_rw [hleft]
  exact Finset.sum_comm_pairs

/-- For symmetric curvature and vector blocks with first-pair skew curvature and mixed tensors,
nonnegativity on skew tests implies block positive semidefiniteness. -/
lemma hamiltonBlock_posSemidef_of_skew_quadratic_nonneg
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hM : ∀ a b, M a b = M b a)
    (hQ : ∀ (U : I → I → ℝ) (W : I → ℝ), (∀ a b, U a b = -U b a) →
      0 ≤ hamiltonBlockQuadratic R P M U W) :
    (hamiltonBlock R P M).PosSemidef := by
  apply (hamiltonBlock_posSemidef_iff_quadratic_nonneg R P M hR hM).mpr
  intro U W
  have hlast := FourTensor.antisymm_last_of_antisymm_first_of_swap_pairs R hfirst hR
  have h := hQ (fun a b ↦ (U a b - U b a) / 2) W (by intros; ring)
  rwa [hamiltonBlock_quadratic_antisymmetrize_eq R P M U W hfirst hlast hP] at h

omit [Fintype I] in
/-- First Bianchi forces first-pair skewness in a positive semidefinite Hamilton block. -/
lemma hamiltonBlock_antisymm_first_of_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hQ : (hamiltonBlock R P M).PosSemidef)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (a b c d : I) : R a b c d = -R b a c d := by
  have hzero (x y z : I) : R x x y z = 0 := by
    have hdiag : R x x x x = 0 := by linarith only [hbianchi x x x x]
    have h := hQ.eq_zero_of_apply_self_eq_zero_left (a := .inl (x, x)) (b := .inl (y, z))
      (by simpa only [hamiltonBlock_inl_inl] using hdiag)
    simpa only [hamiltonBlock_inl_inl] using h
  have hpair := hamiltonBlock_swap_pairs_of_isHermitian R P M hQ.isHermitian
  have hi : R a b a b + R a b b a = 0 := by
    simpa only [hzero a b b, zero_add, ← hpair a b b a] using hbianchi a a b b
  have hj : R b a a b + R b a b a = 0 := by
    rw [add_comm, hpair b a a b]
    simpa only [hzero b a a, zero_add] using hbianchi b b a a
  have h := hQ.add_apply_eq_zero_of_two_rows (.inl (a, b)) (.inl (b, a)) (.inl (c, d))
    (by simpa only [hamiltonBlock_inl_inl] using hi)
    (by simpa only [hamiltonBlock_inl_inl] using hj)
  rw [eq_neg_iff_add_eq_zero, hpair a b c d, hpair b a c d]
  simpa only [hamiltonBlock_inl_inl] using h

omit [Fintype I] in
/-- The mixed block of a positive semidefinite Hamilton block is skew in its ordered pair
when the curvature block is skew in its first pair. -/
lemma hamiltonBlock_mixed_antisymm_of_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hQ : (hamiltonBlock R P M).PosSemidef) (a b c : I) : P a b c = -P b a c := by
  have hlast := FourTensor.antisymm_last_of_antisymm_first_of_swap_pairs R hfirst
    (hamiltonBlock_swap_pairs_of_isHermitian R P M hQ.isHermitian)
  have h := hQ.add_apply_eq_zero_of_two_rows (.inl (a, b)) (.inl (b, a)) (.inr c)
    (by simp only [hamiltonBlock_inl_inl, hlast a b b a, add_neg_cancel])
    (by simp only [hamiltonBlock_inl_inl, hlast b a b a, add_neg_cancel])
  simpa only [hamiltonBlock_inr_inl, eq_neg_iff_add_eq_zero] using h

/-- A null vector of the nonnegative Hamilton block annihilates both block
rows. These are the linear cancellation identities used at a first null
direction in the matrix maximum principle. -/
lemma hamiltonBlock_rows_eq_zero_of_quadratic_eq_zero
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hQ : (hamiltonBlock R P M).PosSemidef)
    (hnull : hamiltonBlockQuadratic R P M U W = 0) :
    (∀ a b, (∑ c, P a b c * W c) + (∑ c, ∑ d, R a b c d * U c d) = 0) ∧
    (∀ a, (∑ c, ∑ d, P c d a * U c d) + (∑ b, M a b * W b) = 0) := by
  let A := hamiltonBlock R P M
  let z : ((I × I) ⊕ I) → ℝ := Sum.elim (fun ac ↦ U ac.1 ac.2) W
  have hz : A *ᵥ z = 0 := by
    apply hQ.dotProduct_mulVec_zero_iff |>.mp
    simpa only [star_trivial, A, z, hamiltonBlock_quadratic_eq] using hnull
  dsimp only [A] at hz
  rw [hamiltonBlock_def, Matrix.fromBlocks_mulVec] at hz
  constructor
  · intro a b
    have h := congrFun hz (.inl (a, b))
    rw [add_comm]
    simpa only [z, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.of_apply, Function.comp_def, Pi.add_apply, Pi.zero_apply] using h
  · intro a
    have h := congrFun hz (.inr a)
    simpa only [z, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.of_apply, Function.comp_def, Pi.add_apply, Pi.zero_apply] using h

/-- For a null direction `(U, W)` of a positive semidefinite Hamilton block, the contractions
`∑ a, ∑ b, M a b * W a * W b` and `∑ a, ∑ b, ∑ c, P a b c * U a b * W c` sum to zero. -/
lemma hamiltonBlock_vector_contraction_eq_zero_of_quadratic_eq_zero
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hQ : (hamiltonBlock R P M).PosSemidef)
    (hnull : hamiltonBlockQuadratic R P M U W = 0) :
    (∑ a, ∑ b, M a b * W a * W b) +
      (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) = 0 := by
  have hz := (hamiltonBlock_rows_eq_zero_of_quadratic_eq_zero R P M U W hQ hnull).2
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun a _ ↦ congrArg (fun v : ℝ ↦ v * W a) (hz a))
  have hcross : (∑ a, ∑ c, ∑ d, P c d a * U c d * W a) =
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := Finset.sum_comm_cycle.symm
  have hmul (a b) : M a b * W b * W a = M a b * W a * W b := by ring
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, zero_mul,
    Finset.sum_const_zero, hcross, hmul] at hs
  linarith only [hs]

end TauCeti.RicciFlow.Harnack
