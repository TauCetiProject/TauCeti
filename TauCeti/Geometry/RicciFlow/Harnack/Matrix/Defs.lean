/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Hamilton's block matrix and quadratic form

Hamilton's matrix is indexed by ordered pairs and vectors. Its diagonal blocks are
the curvature and two-tensor, and its off-diagonal blocks are the mixed three-tensor.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators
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

/-- The curvature block of a Hermitian Hamilton block is symmetric in its pairs. -/
lemma hamiltonBlock_swap_pairs_of_isHermitian
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hQ : (hamiltonBlock R P M).IsHermitian) (a b c d : I) :
    R a b c d = R c d a b := by
  simpa only [hamiltonBlock_inl_inl, star_trivial] using
    hQ.apply (.inl (c, d)) (.inl (a, b))

variable [Fintype I]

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
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have hcross := Matrix.dotProduct_transpose_mulVec
    (Matrix.of fun (ab : I × I) c ↦ P ab.1 ab.2 c) W (fun ab ↦ U ab.1 ab.2)
  rw [Matrix.transpose_of] at hcross
  rw [hcross]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, Finset.mul_sum]
  have hmul (u r v : ℝ) : u * (r * v) = r * u * v := by ring
  simp_rw [hmul]
  have htwo (p u w : ℝ) : p * u * 2 * w = 2 * (p * u * w) := by ring
  simp_rw [htwo, ← Finset.mul_sum]
  ring

end TauCeti.RicciFlow.Harnack
