/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.Examples.AlgebraicGeometry.Modules.StrictlyPerfect
import TauCeti.AlgebraicGeometry.Modules.Unit

/-!
# Examples of perfect complexes on schemes

The zero complex and the structure sheaf `𝒪_X` in degree zero are perfect.

The identity cone of `nonposStructureComplex X`, the complex with `𝒪_X` in every nonpositive
degree and zero differentials, is contractible, hence zero in `D(𝒪_X)` and perfect. On a nonempty
scheme, for instance the spectrum of a field, it is unbounded, so it is not strictly perfect:
perfectness, unlike strict perfectness, is invariant under quasi-isomorphism.

On the empty scheme every complex and every object of the derived category is perfect.
-/

open CategoryTheory Limits ZeroObject MonoidalCategory DerivedCategory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe w u

noncomputable section

/-- The zero complex is perfect. -/
example (X : Scheme.{u}) : isPerfectComplex X 0 :=
  isStrictlyPerfect_le_isPerfectComplex X _ (isStrictlyPerfect_zero X)

/-- `𝒪_X` in degree zero is perfect in `D(𝒪_X)`. -/
example (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    isPerfect X ((singleFunctor X.Modules 0).obj (𝟙_ X.Modules)) :=
  isPerfect_singleFunctor_obj (isFiniteLocallyFree X).prop_unit 0

/-- The identity cone of `nonposStructureComplex X` is perfect: it is contractible, so its image
in `D(𝒪_X)` is zero. -/
public theorem isPerfectComplex_mappingCone_id_nonposStructureComplex (X : Scheme.{u}) :
    isPerfectComplex X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) := by
  let := HasDerivedCategory.standard X.Modules
  refine (isPerfect_Q_obj_iff _).1 ((isPerfect X).prop_of_isZero ?_)
  rw [IsZero.iff_id_eq_zero, ← Q.map_id, ← Q.map_zero]
  exact Q_map_eq_of_homotopy X.Modules (CochainComplex.mappingCone.homotopyToZeroOfId _)

/-- On a nonempty scheme, the identity cone of `nonposStructureComplex X` is perfect but not
strictly perfect. -/
example (X : Scheme.{u}) [Nonempty X] :
    isPerfectComplex X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) ∧
      ¬ isStrictlyPerfect X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) :=
  ⟨isPerfectComplex_mappingCone_id_nonposStructureComplex X,
    not_isStrictlyPerfect_mappingCone_id_nonposStructureComplex X⟩

/-- The same holds on the spectrum of a field. -/
example (k : Type u) [Field k] :
    isPerfectComplex (Spec (.of k))
        (CochainComplex.mappingCone (𝟙 (nonposStructureComplex (Spec (.of k))))) ∧
      ¬ isStrictlyPerfect (Spec (.of k))
        (CochainComplex.mappingCone (𝟙 (nonposStructureComplex (Spec (.of k))))) :=
  ⟨isPerfectComplex_mappingCone_id_nonposStructureComplex _,
    not_isStrictlyPerfect_mappingCone_id_nonposStructureComplex _⟩

/-- On the empty scheme every complex is perfect. -/
example (K : CochainComplex (∅ : Scheme.{u}).Modules ℤ) : isPerfectComplex ∅ K :=
  isStrictlyPerfect_le_isPerfectComplex _ K (isStrictlyPerfect_of_isEmpty K)

/-- On the empty scheme every object of the derived category is perfect. -/
example [HasDerivedCategory.{w} (∅ : Scheme.{u}).Modules]
    (E : DerivedCategory (∅ : Scheme.{u}).Modules) : isPerfect ∅ E :=
  (isPerfect_iff E).2 fun x ↦ isEmptyElim x

end

end AlgebraicGeometry.Scheme.Modules
