/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import Mathlib.Algebra.Order.Star.Real

/-!
# Lovász theta on unions of classes

For a symmetric association scheme, the class sums of a positive semidefinite matrix
are nonnegative combinations of the rows of the first eigenmatrix. Conversely each row
is realized by a primitive idempotent divided by its trace. This describes the exact
image of the semidefinite cone, even with prescribed zero classes, in
`TauCeti.exists_posSemidef_classGraph_iff`.

Consequently `TauCeti.isGreatest_lovaszTheta_classGraph` identifies the Lovász theta
function with the maximum of Delsarte's program with the sign restrictions on the
class sums removed. The transformed coordinates must still be nonnegative.

## References

* W. J. Martin and H. Tanaka, *Commutative association schemes*, §7, Theorem 7.1,
  for Delsarte's program and its relation to the Lovász bound.
* C. Godsil, *Association Schemes*, Theorem 3.2.1, for projection onto the Bose–Mesner
  algebra.
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} [Fintype X] {d : ℕ} {rel : X → X → Fin (d + 1)}
  {E : Fin (d + 1) → Matrix X X ℝ}

variable [DecidableEq X]

private theorem exists_posSemidef_inner_adjMat_eq_vecMul (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {b : Fin (d + 1) → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∃ B ∈ bmAlgebra rel, B.PosSemidef ∧
      (fun i ↦ ⟪adjMat rel i, B⟫) = b ᵥ* eigenmatrix rel E := by
  refine ⟨∑ j, (b j / (E j).trace) • E j, ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hE.mem_bmAlgebra j)
  · exact posSemidef_sum _ fun j _ ↦
      (hE.posSemidef h j).smul (div_nonneg (hb j) (hE.posSemidef h j).trace_nonneg)
  · rw [inner_adjMat_eq_vecMul_eigenmatrix h hE]
    congr 1
    funext j
    simp [Finset.mul_sum, hE.complete.toOrthogonalIdempotents.mul_eq,
      trace_smul, hE.trace_ne_zero]

/-- A vector is realized as the class sums of a positive semidefinite matrix vanishing
on the edges of the class graph exactly when it vanishes on the selected nonzero
classes and its transform by the second eigenmatrix is nonnegative. No trace
normalization is required. -/
theorem exists_posSemidef_classGraph_iff (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (R : Set (Fin (d + 1))) (a : Fin (d + 1) → ℝ) :
    (∃ B : Matrix X X ℝ, B.PosSemidef ∧ (∀ x y, (classGraph rel R).Adj x y → B x y = 0) ∧
      (fun i ↦ ⟪adjMat rel i, B⟫) = a) ↔
    (∀ i ∈ R, i ≠ 0 → a i = 0) ∧ (∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j) := by
  constructor
  · rintro ⟨B, hB, hR, rfl⟩
    constructor
    · intro i hi hi0
      refine inner_adjMat_eq_zero_of_forall B i fun x y hxy ↦ hR x y ?_
      exact (h.classGraph_adj R x y).2
        ⟨fun he ↦ hi0 (hxy.symm.trans ((h.rel_eq_zero_iff x y).2 he)), hxy.symm ▸ hi⟩
    · intro j
      rw [← vecMul_apply_eq_sum, inner_adjMat_eq_vecMul_eigenmatrix h hE,
        vecMul_vecMul, eigenmatrix_mul_dualEigenmatrix_eq_card_smul_one h hE]
      simp only [vecMul_smul, vecMul_one, Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      simpa using (hE.posSemidef h j).trace_conjTranspose_mul_mul_mul_nonneg hB 1
  · rintro ⟨hR, hQ⟩
    let b := a ᵥ* ((Fintype.card X : ℝ)⁻¹ • dualEigenmatrix rel E)
    have hb (j) : 0 ≤ b j := by
      simp only [b, vecMul_smul, Pi.smul_apply, smul_eq_mul, vecMul_apply_eq_sum]
      exact mul_nonneg (by positivity) (hQ j)
    obtain ⟨B, hm, hB, ha⟩ := exists_posSemidef_inner_adjMat_eq_vecMul h hE hb
    rw [vecMul_vecMul, inv_card_smul_dualEigenmatrix_mul_eigenmatrix h hE, vecMul_one] at ha
    refine ⟨B, hB, ?_, ha⟩
    intro x y hxy
    obtain ⟨hne, hi⟩ := (h.classGraph_adj R x y).1 hxy
    have hz := hR _ hi (mt (h.rel_eq_zero_iff x y).1 hne)
    -- In the Bose–Mesner algebra every entry is the average over its class.
    have hproj := Submodule.starProjection_eq_self_iff.2 hm
    rw [starProjection_bmAlgebra_eq_sum, sum_smul_adjMat] at hproj
    rw [← hproj, Matrix.of_apply, congrFun ha (rel x y), hz, zero_div]

/-- Schrijver's identification for ordinary Lovász theta. The sign-free Delsarte
program attains its maximum for every selection of classes, including selections
containing the diagonal class. -/
theorem isGreatest_lovaszTheta_classGraph (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (R : Set (Fin (d + 1))) :
    IsGreatest {s : ℝ | ∃ a : Fin (d + 1) → ℝ, a 0 = 1 ∧ (∀ i ∈ R, i ≠ 0 → a i = 0) ∧
      (∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j) ∧ ∑ i, a i = s}
      (classGraph rel R).lovaszTheta := by
  have := h.nonempty
  have hzero (B : Matrix X X ℝ) : ⟪adjMat rel 0, B⟫ = B.trace := by
    rw [h.adjMat_zero, frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, one_mul]
  constructor
  · obtain ⟨B, hB, htr, hedges, hsum⟩ := (classGraph rel R).isGreatest_lovaszTheta.1
    obtain ⟨hR, hQ⟩ := (exists_posSemidef_classGraph_iff h hE R _).1 ⟨B, hB, hedges, rfl⟩
    exact ⟨_, (hzero B).trans htr, hR, hQ, (sum_inner_adjMat rel B).trans hsum⟩
  · rintro _ ⟨a, ha, hR, hQ, rfl⟩
    obtain ⟨B, hB, hedges, rfl⟩ := (exists_posSemidef_classGraph_iff h hE R a).2 ⟨hR, hQ⟩
    rw [sum_inner_adjMat]
    exact SimpleGraph.sum_le_lovaszTheta hB ((hzero B).symm.trans ha) hedges

end TauCeti
