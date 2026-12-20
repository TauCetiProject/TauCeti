/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Biproduct
public import TauCeti.Analysis.CStarAlgebra.Category.Karoubi
public import TauCeti.Analysis.CStarAlgebra.Category.Mat
public import TauCeti.CategoryTheory.Dagger.Completion
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Finite unitary Cauchy completion of C*-categories

In a C*-category finite biproducts can be made orthogonal, and every idempotent is
similar to a projection. Hence finite unitary Cauchy completeness is equivalent to
having finite biproducts and being idempotent complete.

Mathlib's biproducts in the Karoubi envelope transfer along
`TauCeti.CStarCategory.daggerKaroubiEquivalence`. In particular the category
`TauCeti.FiniteUnitaryCompletion C` of projection ranges in finite matrices is a
finitely unitarily Cauchy complete C*-category. Its embedding is an equivalence
exactly when `C` is already finitely unitarily Cauchy complete. In this case
`TauCeti.FiniteUnitaryCompletion.equivalence` gives an inverse preserving daggers
and linearity, with unitary unit and counit.
-/

public section

open CategoryTheory Limits Idempotents

namespace TauCeti.CStarCategory

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

/-- The finite unitary completeness criterion in terms of ordinary biproducts
and splittings of arbitrary idempotents. -/
theorem isFinitelyUnitarilyCauchyComplete_iff :
    IsFinitelyUnitarilyCauchyComplete C ↔ HasFiniteBiproducts C ∧ IsIdempotentComplete C := by
  rw [← hasFiniteOrthogonalBiproducts_iff, isIdempotentComplete_iff]
  exact ⟨fun h => ⟨h.toHasFiniteOrthogonalBiproducts, h.toHasUnitarySplittings⟩,
    fun ⟨_, _⟩ => {}⟩

/-- The dagger Karoubi envelope of a C*-category with finite biproducts still has
finite biproducts. -/
instance [HasFiniteBiproducts C] : HasFiniteBiproducts (DaggerKaroubi C) := by
  have : (daggerKaroubiEquivalence C).functor.Additive := by
    rw [daggerKaroubiEquivalence_functor]
    infer_instance
  have := (daggerKaroubiEquivalence C).inverse.hasFiniteProducts_of_additive_of_essSurj
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- After adjoining finite sums, splitting projections suffices for finite unitary
Cauchy completeness. In particular this applies to `DaggerKaroubi (Mat_ C)`. -/
instance [HasFiniteBiproducts C] : IsFinitelyUnitarilyCauchyComplete (DaggerKaroubi C) :=
  isFinitelyUnitarilyCauchyComplete_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A C*-category is equivalent via the canonical embedding to its finite unitary
completion exactly when it has finite orthogonal sums and unitary splittings. -/
theorem isEquivalence_finiteUnitaryCompletion_embedding_iff :
    (FiniteUnitaryCompletion.embedding C).IsEquivalence ↔
      IsFinitelyUnitarilyCauchyComplete C := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  let e := (FiniteUnitaryCompletion.embedding C).asEquivalence
  have : e.functor.Additive := by
    rw [Functor.asEquivalence_functor]
    infer_instance
  have := e.inverse.hasFiniteProducts_of_additive_of_essSurj
  exact isFinitelyUnitarilyCauchyComplete_iff.mpr ⟨HasFiniteBiproducts.of_hasFiniteProducts,
    (isIdempotentComplete_iff_of_equivalence e).mpr inferInstance⟩

end TauCeti.CStarCategory
