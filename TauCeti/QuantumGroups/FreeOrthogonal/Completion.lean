/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.FreeOrthogonal.CompactType
public import TauCeti.Algebra.HopfAlgebra.Integral.Universal.Completion
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.LinearAlgebra.Matrix.ConjTranspose.Map
import TauCeti.Topology.Algebra.StarSubalgebra

/-!
# The universal C*-algebra of the free orthogonal quantum group

The universal completion of the free orthogonal Hopf star algebra contains the core
faithfully. Its fundamental matrix is unitary, has invertible entrywise conjugate, and
generates the C*-algebra. The matrix coproduct extends to the minimal tensor square with
coassociativity and both cancellation laws.

The matrix presentation is Banica's *The representation theory of free orthogonal quantum
groups*, p. 1. We use the same universal completion construction as for `TauCeti.SUq2`.
-/

public noncomputable section

open scoped TensorProduct
open TauCeti.CStarAlgebra

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ)
  [Invertible F] [Fact (F * F.map star ∈ Set.range (Matrix.scalar n))]

namespace FreeOrthogonalAlgebra

/-- The representation seminorms of the free orthogonal core are bounded pointwise. -/
theorem bddAbove_representationSeminorms :
    BddAbove (representationSeminorms (FreeOrthogonalAlgebra F)) :=
  (nonempty_algebraicHaar F).elim AlgebraicHaar.bddAbove_representationSeminorms

end FreeOrthogonalAlgebra

/-- The universal C*-algebra of the free orthogonal quantum group with parameter `F`. -/
abbrev FreeOrthogonal (F : Matrix n n ℂ)
    [Invertible F] [Fact (F * F.map star ∈ Set.range (Matrix.scalar n))] :=
  UniversalCompletion (FreeOrthogonalAlgebra.bddAbove_representationSeminorms F)

namespace FreeOrthogonal

/-- The canonical map from the Hopf star algebra to its universal C*-completion. -/
abbrev of : FreeOrthogonalAlgebra F →⋆ₐ[ℂ] FreeOrthogonal F :=
  UniversalCompletion.of (FreeOrthogonalAlgebra.bddAbove_representationSeminorms F)

/-- The canonical map embeds the Hopf star algebra faithfully into the completion. -/
theorem of_injective : Function.Injective (of F) := by
  obtain ⟨h⟩ := FreeOrthogonalAlgebra.nonempty_algebraicHaar F
  exact h.universalCompletionOf_injective

/-- The fundamental coefficient matrix in the completed algebra. -/
def fundamentalMatrix : Matrix n n (FreeOrthogonal F) :=
  (FreeOrthogonalAlgebra.fundamentalMatrix F).map (of F)

/-- Each completed fundamental coefficient is the image of its algebraic coefficient. -/
theorem fundamentalMatrix_apply (i j : n) :
    fundamentalMatrix F i j = of F (FreeOrthogonalAlgebra.fundamentalMatrix F i j) := (rfl)

section UniversalProperty

variable {B : Type*} [CStarAlgebra B]

/-- The universal property of the completed presentation. Star homomorphisms into a unital
C*-algebra correspond to unitary matrices satisfying `v F = F (v.map star)`. -/
def homEquiv :
    (FreeOrthogonal F →⋆ₐ[ℂ] B) ≃
      {v : Matrix n n B // v ∈ unitary (Matrix n n B) ∧
        v * F.map (algebraMap ℂ B) = F.map (algebraMap ℂ B) * v.map star} :=
  (UniversalCompletion.homEquiv _).trans
    (FreeOrthogonalAlgebra.starLiftEquiv.trans
      (Equiv.subtypeEquivRight (FreeOrthogonalAlgebra.isGeneratorPair_map_star_iff (F := F))))

/-- The universal property evaluates a star homomorphism on the fundamental coefficients. -/
@[simp]
theorem coe_homEquiv_apply (φ : FreeOrthogonal F →⋆ₐ[ℂ] B) :
    ((homEquiv F φ).val : Matrix n n B) = (fundamentalMatrix F).map φ := by
  ext i j
  simp [homEquiv, Equiv.subtypeEquivRight_apply, fundamentalMatrix_apply]

/-- The completed star homomorphism determined by a matrix agrees on the core with its
algebraic lift. -/
@[simp]
theorem homEquiv_symm_apply_of
    (v : {v : Matrix n n B // v ∈ unitary (Matrix n n B) ∧
      v * F.map (algebraMap ℂ B) = F.map (algebraMap ℂ B) * v.map star})
    (x : FreeOrthogonalAlgebra F) :
    (homEquiv F).symm v (of F x) =
      FreeOrthogonalAlgebra.starLift
        ((FreeOrthogonalAlgebra.isGeneratorPair_map_star_iff v.val).mpr v.property) x := by
  simp only [homEquiv, Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply,
    FreeOrthogonalAlgebra.starLiftEquiv_symm_apply, UniversalCompletion.homEquiv_symm_apply,
    UniversalCompletion.extend_of]

/-- The star homomorphism determined by a matrix sends each fundamental entry to the
corresponding entry of that matrix. -/
@[simp]
theorem homEquiv_symm_apply_fundamentalMatrix
    (v : {v : Matrix n n B // v ∈ unitary (Matrix n n B) ∧
      v * F.map (algebraMap ℂ B) = F.map (algebraMap ℂ B) * v.map star}) (i j : n) :
    (homEquiv F).symm v (fundamentalMatrix F i j) = v.val i j := by
  have h := congrArg Subtype.val ((homEquiv F).apply_symm_apply v)
  rw [coe_homEquiv_apply] at h
  exact congrFun (congrFun h i) j

/-- Star homomorphisms on the completion are determined by the fundamental coefficients. -/
@[ext high]
theorem hom_ext {φ ψ : FreeOrthogonal F →⋆ₐ[ℂ] B}
    (h : ∀ i j, φ (fundamentalMatrix F i j) = ψ (fundamentalMatrix F i j)) :
    φ = ψ := by
  apply (homEquiv F).injective
  apply Subtype.ext
  simp only [coe_homEquiv_apply]
  exact Matrix.ext h

end UniversalProperty

/-- The completed fundamental matrix is unitary. -/
theorem fundamentalMatrix_mem_unitary :
    fundamentalMatrix F ∈ unitary (Matrix n n (FreeOrthogonal F)) := by
  simpa using (homEquiv F (StarAlgHom.id ℂ (FreeOrthogonal F))).property.1

/-- The defining free orthogonal relation in the completion. -/
theorem fundamentalMatrix_mul_map_algebraMap :
    fundamentalMatrix F * F.map (algebraMap ℂ _) =
      F.map (algebraMap ℂ _) * (fundamentalMatrix F).map star := by
  simpa using (homEquiv F (StarAlgHom.id ℂ (FreeOrthogonal F))).property.2

/-- The entrywise conjugate of the fundamental matrix is invertible in the completion. -/
theorem isUnit_fundamentalMatrix_map_star : IsUnit ((fundamentalMatrix F).map star) := by
  apply (FreeOrthogonalAlgebra.fundamentalMatrix F).isUnit_map_star_map
    (of F).toRingHom (map_star (of F))
  rw [FreeOrthogonalAlgebra.map_star_fundamentalMatrix]
  exact ⟨⟨_, FreeOrthogonalAlgebra.conjAntipodeMatrix F,
    FreeOrthogonalAlgebra.conjFundamentalMatrix_mul_conjAntipodeMatrix F,
    FreeOrthogonalAlgebra.conjAntipodeMatrix_mul_conjFundamentalMatrix F⟩, rfl⟩

/-- The fundamental entries generate the entire C*-algebra. -/
theorem topologicalClosure_adjoin_fundamentalMatrix :
    (StarAlgebra.adjoin ℂ (Set.range fun ij : n × n ↦
      fundamentalMatrix F ij.1 ij.2)).topologicalClosure = ⊤ := by
  have hrange : Set.range (fun ij : n × n ↦ fundamentalMatrix F ij.1 ij.2) =
      of F '' Set.range (fun ij : n × n ↦ FreeOrthogonalAlgebra.fundamentalMatrix F ij.1 ij.2) := by
    simp only [fundamentalMatrix_apply, ← Set.range_comp]
    rfl
  rw [hrange]
  exact (of F).topologicalClosure_adjoin_eq_top (UniversalCompletion.denseRange_of _)
    (StarAlgebra.adjoin_eq_top_of_algebra_adjoin_eq_top
      (FreeOrthogonalAlgebra.adjoin_range_fundamentalMatrix F)) subset_rfl

open MinTensorProduct CStarTensorProduct

/-- The completed coproduct into the minimal tensor square. It is coassociative by
`UniversalCompletion.universalComul_coassoc` and satisfies both cancellation laws
`UniversalCompletion.dense_span_universalComul_mul_includeRight` and
`UniversalCompletion.dense_span_universalComul_mul_includeLeft`. -/
abbrev comul : FreeOrthogonal F →⋆ₐ[ℂ] MinTensorProduct (FreeOrthogonal F) (FreeOrthogonal F) :=
  UniversalCompletion.universalComul (FreeOrthogonalAlgebra.bddAbove_representationSeminorms F)

local notation "N" => minCStarTensorNorm (FreeOrthogonal F) (FreeOrthogonal F)

/-- The matrix coproduct formula on the completed fundamental coefficients. -/
@[simp]
theorem comul_fundamentalMatrix (i j : n) :
    comul F (fundamentalMatrix F i j) =
      ∑ k, CStarTensorProduct.of N (fundamentalMatrix F i k ⊗ₜ[ℂ] fundamentalMatrix F k j) := by
  simp only [fundamentalMatrix_apply, UniversalCompletion.universalComul_of,
    FreeOrthogonalAlgebra.comul_fundamentalMatrix, map_sum, tensorMap_tmul]

/-- The bounded counit, extending the core counit. -/
abbrev counit : FreeOrthogonal F →⋆ₐ[ℂ] ℂ :=
  UniversalCompletion.universalCounit (FreeOrthogonalAlgebra.bddAbove_representationSeminorms F)

/-- The counit evaluates the fundamental matrix at the identity matrix. -/
@[simp]
theorem counit_fundamentalMatrix (i j : n) :
    counit F (fundamentalMatrix F i j) = (1 : Matrix n n ℂ) i j := by
  simp only [fundamentalMatrix_apply, UniversalCompletion.universalCounit_of,
    FreeOrthogonalAlgebra.counit_fundamentalMatrix]

end FreeOrthogonal

end TauCeti
