/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Contraction
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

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

/-- Hamilton's block matrix on ordered pair and vector coordinates. The curvature block
uses the convention `Ric a b = ∑ c, R a c b c`. -/
def hamiltonBlock (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M : I → I → ℝ) : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ :=
  Matrix.fromBlocks (Matrix.of fun ac bd ↦ R ac.1 ac.2 bd.1 bd.2)
    (Matrix.of fun ac d ↦ P ac.1 ac.2 d) (Matrix.of fun c bd ↦ P bd.1 bd.2 c) (Matrix.of M)

/-- The ordered-pair and vector matrix assembled from the three Hamilton tensors. -/
lemma hamiltonBlock_def (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ) :
    hamiltonBlock R P M =
      Matrix.fromBlocks (Matrix.of fun ab cd ↦ R ab.1 ab.2 cd.1 cd.2)
        (Matrix.of fun ab c ↦ P ab.1 ab.2 c) (Matrix.of fun a bc ↦ P bc.1 bc.2 a)
        (Matrix.of M) := (rfl)

/-- The ordered-pair blocks evaluate to the curvature tensor. -/
@[simp] lemma hamiltonBlock_inl_inl (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M : I → I → ℝ) (ab cd : I × I) :
    hamiltonBlock R P M (.inl ab) (.inl cd) = R ab.1 ab.2 cd.1 cd.2 := (rfl)

/-- The upper-right block evaluates to the three-tensor. -/
@[simp] lemma hamiltonBlock_inl_inr (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M : I → I → ℝ) (ab : I × I) (c : I) :
    hamiltonBlock R P M (.inl ab) (.inr c) = P ab.1 ab.2 c := (rfl)

/-- The lower-left block evaluates to the transposed three-tensor block. -/
@[simp] lemma hamiltonBlock_inr_inl (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M : I → I → ℝ) (a : I) (bc : I × I) :
    hamiltonBlock R P M (.inr a) (.inl bc) = P bc.1 bc.2 a := (rfl)

/-- The vector block evaluates to Hamilton's two-tensor. -/
@[simp] lemma hamiltonBlock_inr_inr (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M : I → I → ℝ) (a b : I) :
    hamiltonBlock R P M (.inr a) (.inr b) = M a b := (rfl)

/-- The curvature block of a positive semidefinite Hamilton block is symmetric in its pairs. -/
lemma hamiltonBlock_pair_symm_of_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hQ : (hamiltonBlock R P M).PosSemidef) (a b c d : I) :
    R a b c d = R c d a b := by
  simpa only [hamiltonBlock_inl_inl, star_trivial] using
    hQ.isHermitian.apply (.inl (c, d)) (.inl (a, b))

variable [Fintype I]

/-- Swap the two-form indices in the mixed tensor-square contraction. -/
private lemma sharpMixed_swap_test_slots
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (P a c d * R b c e d) * -W e) =
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (R a c d e * P b c e) * W d) := by
  let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
    { toFun := fun (a, c, b, d, e) ↦ (b, c, a, e, d)
      invFun := fun (b, c, a, e, d) ↦ (a, c, b, d, e)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  have he := Fintype.sum_equiv σ
    (fun (a, c, b, d, e) ↦ -2 * U a b * (P a c d * R b c e d) * -W e)
    (fun (a, c, b, d, e) ↦ -2 * U a b * (R a c d e * P b c e) * W d)
    (by
      rintro ⟨a, c, b, d, e⟩
      have hσ : σ (a, c, b, d, e) = (b, c, a, e, d) := rfl
      simp only [hσ, hU a b]
      ring)
  simpa only [Fintype.sum_prod_type] using he

/-- Interchange the curvature pairs to compare the mixed contractions. -/
private lemma sharpMixed_swap_curvature_pairs
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (hR : ∀ a b c d, R a b c d = R c d a b) :
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      W a * (R a c b d * P e d c) * (-2 * U b e)) =
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (R a c d e * P b c e) * W d) := by
  let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
    { toFun := fun (a, c, b, d, e) ↦ (b, d, e, a, c)
      invFun := fun (b, d, e, a, c) ↦ (a, c, b, d, e)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  have he := Fintype.sum_equiv σ
    (fun (a, c, b, d, e) ↦ W a * (R a c b d * P e d c) * (-2 * U b e))
    (fun (a, c, b, d, e) ↦ -2 * U a b * (R a c d e * P b c e) * W d)
    (by
      rintro ⟨a, c, b, d, e⟩
      have hσ : σ (a, c, b, d, e) = (b, d, e, a, c) := rfl
      simp only [hσ, hR a c b d]
      ring)
  simpa only [Fintype.sum_prod_type] using he

/-- Reindex the final mixed term using pair symmetry and skewness. -/
private lemma sharpMixed_swap_pairs_and_test_slots
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (hR : ∀ a b c d, R a b c d = R c d a b)
    (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      -W b * (P c d a * R b a e d) * (-2 * U c e)) =
    (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
      -2 * U a b * (R a c d e * P b c e) * W d) := by
  let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
    { toFun := fun (a, b, c, d, e) ↦ (e, d, c, b, a)
      invFun := fun (e, d, c, b, a) ↦ (a, b, c, d, e)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  have he := Fintype.sum_equiv σ
    (fun (a, b, c, d, e) ↦ -W b * (P c d a * R b a e d) * (-2 * U c e))
    (fun (a, c, b, d, e) ↦ -2 * U a b * (R a c d e * P b c e) * W d)
    (by
      rintro ⟨a, b, c, d, e⟩
      have hσ : σ (a, b, c, d, e) = (e, d, c, b, a) := rfl
      simp only [hσ, hR b a e d, hU c e]
      ring)
  simpa only [Fintype.sum_prod_type] using he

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

/-- The Kronecker-square contraction expands to the sharp reaction. -/
private lemma sharpTest_dotProduct_kronecker_mulVec [DecidableEq I]
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M U : I → I → ℝ) (W : I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a) :
    let A := hamiltonBlock R P M
    let K := sharpTest U W
    let z := fun ij ↦ K ij.1 ij.2
    z ⬝ᵥ ((A ⊗ₖ A) *ᵥ z) = hamiltonSharpReaction R P M U W := by
  dsimp only
  let A := hamiltonBlock R P M
  let K := sharpTest U W
  have hexpand : (fun ij ↦ K ij.1 ij.2) ⬝ᵥ
      ((A ⊗ₖ A) *ᵥ (fun ij ↦ K ij.1 ij.2)) =
      ∑ i, ∑ k, ∑ j, ∑ l, K i k * (A i j * A k l) * K j l := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Finset.mul_sum, mul_assoc]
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
  rw [← sharpTest_dotProduct_kronecker_mulVec R P M U W
    (hamiltonBlock_pair_symm_of_posSemidef R P M hQ) hP hU]
  simpa only [star_trivial] using
    (hQ.kronecker hQ).dotProduct_mulVec_nonneg (fun ij ↦ sharpTest U W ij.1 ij.2)

/-- Hamilton's quadratic on the ordered-pair and vector coefficients. -/
noncomputable def hamiltonBlockQuadratic
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) : ℝ :=
  (∑ a, ∑ b, M a b * W a * W b) +
    2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
    (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d)

/-- The expansion of the Hamilton quadratic into its three tensor contractions. -/
lemma hamiltonBlockQuadratic_def
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) :
    hamiltonBlockQuadratic R P M U W =
      (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) := (rfl)

/-- The quadratic form of the block matrix on the combined coordinate vector. -/
lemma hamiltonBlock_quadratic_eq
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) :
    let A := hamiltonBlock R P M
    let z : ((I × I) ⊕ I) → ℝ := Sum.elim (fun ac ↦ U ac.1 ac.2) W
    z ⬝ᵥ (A *ᵥ z) = hamiltonBlockQuadratic R P M U W := by
  dsimp only
  rw [hamiltonBlock_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    dotProduct_add, dotProduct_add, hamiltonBlockQuadratic_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Finset.mul_sum]
  have hcross : (∑ a, ∑ b, ∑ c, W a * (P b c a * U b c)) =
      ∑ a, ∑ b, ∑ c, U a b * (P a b c * W c) := by
    rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hcross]
  have hmul (u r v : ℝ) : u * (r * v) = r * u * v := by ring
  simp_rw [hmul]
  have htwo (p u w : ℝ) : p * u * 2 * w = 2 * (p * u * w) := by ring
  simp_rw [htwo, ← Finset.mul_sum]
  ring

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
      have hz : Sum.elim (fun ac : I × I ↦ z (.inl ac)) (fun a ↦ z (.inr a)) = z := by
        funext i
        cases i <;> rfl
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
    simpa only [Finset.sum_mul] using congrArg (fun z : ℝ ↦ z * W c)
      (Matrix.sum_mul_antisymmetrize_eq_of_skew (fun a b ↦ P a b c) U (fun a b ↦ hP a b c))
  have hmix :
      (∑ a, ∑ b, ∑ c, P a b c * ((U a b - U b a) / 2) * W c) =
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := by
    rw [Finset.sum_comm_cycle]
    simp_rw [hmixed]
    exact Finset.sum_comm_cycle.symm
  have hright (a b : I) :
      (∑ c, ∑ d, R a b c d * ((U a b - U b a) / 2) * ((U c d - U d c) / 2)) =
      ∑ c, ∑ d, R a b c d * ((U a b - U b a) / 2) * U c d := by
    apply Matrix.sum_mul_antisymmetrize_eq_of_skew
    intro c d
    rw [hlast a b c d]
    ring
  have hleft (c d : I) :
      (∑ a, ∑ b, R a b c d * ((U a b - U b a) / 2) * U c d) =
      ∑ a, ∑ b, R a b c d * U a b * U c d := by
    simpa only [Finset.sum_mul] using congrArg (fun z : ℝ ↦ z * U c d)
      (Matrix.sum_mul_antisymmetrize_eq_of_skew (fun a b ↦ R a b c d) U
        (fun a b ↦ hfirst a b c d))
  rw [hmix]
  congr 1
  simp_rw [hright]
  let f (ab cd : I × I) := R ab.1 ab.2 cd.1 cd.2 *
    ((U ab.1 ab.2 - U ab.2 ab.1) / 2) * U cd.1 cd.2
  let g (ab cd : I × I) := R ab.1 ab.2 cd.1 cd.2 * U ab.1 ab.2 * U cd.1 cd.2
  calc
    _ = ∑ ab, ∑ cd, f ab cd := by simp only [f, Fintype.sum_prod_type]
    _ = ∑ cd, ∑ ab, f ab cd := Finset.sum_comm
    _ = ∑ cd, ∑ ab, g ab cd := by simp only [f, g, Fintype.sum_prod_type, hleft]
    _ = ∑ ab, ∑ cd, g ab cd := Finset.sum_comm
    _ = _ := by simp only [g, Fintype.sum_prod_type]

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
  have hlast := FourTensor.antisymm_last_of_antisymm_first_of_pair_symm R hfirst hR
  have h := hQ (fun a b ↦ (U a b - U b a) / 2) W (by intros; ring)
  rwa [hamiltonBlock_quadratic_antisymmetrize_eq R P M U W hfirst hlast hP] at h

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
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  have hmul (a b) : M a b * W b * W a = M a b * W a * W b := by ring
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, zero_mul,
    Finset.sum_const_zero, hcross, hmul] at hs
  linarith only [hs]

end TauCeti.RicciFlow.Harnack
