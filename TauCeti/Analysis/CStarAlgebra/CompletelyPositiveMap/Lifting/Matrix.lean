/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Choi
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.CompletelyPositive
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Matrix
import TauCeti.Analysis.CStarAlgebra.GNS.FiniteDimensional
import TauCeti.Analysis.CStarAlgebra.Matrix.Lift

/-!
# Completely positive liftings from matrix algebras

Let `q : B → C` be a surjective `⋆`-homomorphism of (possibly nonunital) C⋆-algebras, for instance
the quotient map `B → B ⧸ J` by a closed ideal. A *completely positive contractive lifting* of a
completely positive contraction `φ : A → C` is a completely positive contraction `ψ : A → B` with
`q ∘ ψ = φ`. This file constructs one when `A` is a matrix algebra `M_n(ℂ)`, or any
finite-dimensional unital C⋆-algebra.

By Choi's criterion, `φ` corresponds to the positive matrix `x = [φ(e_ij)]` over `C`. If `x = w⋆w`
and `z` lifts `w` entrywise, then `z⋆z` is a positive lift of `x` and defines a completely positive
lift of `φ`. Its value `∑ (z⋆z)ᵢᵢ` at `1` lifts `φ 1` but may have norm larger than `1`;
`CStarMatrix.exists_nonneg_map_eq_norm_sum_diag_le` chooses the positive lift so that it has not.

## Main statements

* `CompletelyPositiveMap.exists_lift_of_cstarMatrix`: completely positive contractions out of
  `M_n(ℂ)` lift to completely positive contractions.
* `CompletelyPositiveMap.exists_lift_of_finiteDimensional`: the same for a finite-dimensional
  unital C⋆-algebra.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.2.16–IV.3.2.17.
-/

public section

open scoped CStarAlgebra ComplexOrder
open CStarMatrix (ofMatrix matrixUnit)

namespace CompletelyPositiveMap

section Lift

variable {n B C F : Type*} [Fintype n]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- **Matrix-domain lifting.** Let `q : B → C` be a surjective `⋆`-homomorphism of C⋆-algebras.
Every completely positive contraction `φ : M_n(ℂ) → C` lifts to a completely positive contraction
`ψ : M_n(ℂ) → B` with `q ∘ ψ = φ`. -/
theorem exists_lift_of_cstarMatrix (φ : CStarMatrix n n ℂ →CP C)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (q : F) (hq : Function.Surjective q) :
    ∃ ψ : CStarMatrix n n ℂ →CP B, (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧ ∀ x, q (ψ x) = φ x := by
  classical
  have h1 : ∑ i, φ (matrixUnit i i) = φ 1 := by
    simp [CStarMatrix.map_eq_sum_smul_matrixUnit φ 1, CStarMatrix.one_apply, ite_smul]
  obtain ⟨y, hy, hqy, hy1⟩ := CStarMatrix.exists_nonneg_map_eq_norm_sum_diag_le q hq one_pos
    (choiEquiv φ).property (by simpa [h1] using (CompletelyPositiveMapClass.norm_map_one_le_one_iff φ).2 hφ)
  refine ⟨ofChoiMatrix y hy, (CompletelyPositiveMapClass.norm_map_one_le_one_iff _).1 ?_,
    fun x => ?_⟩
  · rwa [ofChoiMatrix_one]
  · simp [ofChoiMatrix_apply, map_sum, map_smul, hqy, CStarMatrix.map_eq_sum_smul_matrixUnit φ x]

end Lift

section FiniteDimensional

variable {A B C F : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [PartialOrder A]
  [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- **Lifting from finite-dimensional C⋆-algebras.** Completely positive contractions out of a
finite-dimensional unital C⋆-algebra, such as a finite direct sum of matrix algebras, lift through
surjective `⋆`-homomorphisms to completely positive contractions. -/
theorem exists_lift_of_finiteDimensional (φ : A →CP C) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (q : F) (hq : Function.Surjective q) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a, q (ψ a) = φ a := by
  -- `A` is a retract of a matrix algebra through a conditional expectation `E`.
  obtain ⟨d, π, hπ⟩ := TauCeti.CStarAlgebra.exists_injective_starAlgHom_cstarMatrix (A := A)
  let E := π.cstarMatrixConditionalExpectation hπ
  obtain ⟨ψ, hψ, hqψ⟩ := (φ.comp (CompletelyPositiveMap.ofClass E)).exists_lift_of_cstarMatrix
    (fun x => by simpa using (hφ _).trans (E.norm_map_le x)) q hq
  refine ⟨ψ.comp (CompletelyPositiveMap.ofClass π), fun a => ?_, fun a => ?_⟩
  · simpa using (hψ _).trans (NonUnitalStarAlgHom.norm_apply_le π a)
  · simpa [E.map_inclusion a] using hqψ (π a)

end FiniteDimensional

end CompletelyPositiveMap
