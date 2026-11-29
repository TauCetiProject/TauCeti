/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
import TauCeti.AlgebraicGeometry.Modules.Unit

/-!
# Counterexamples for strictly perfect complexes on schemes

On every nonempty scheme `X`, the zero-differential cochain complex `nonposStructureComplex X`
with `𝒪_X` in all nonpositive degrees `i ≤ 0` and `0` in all positive degrees `i > 0` has
finite locally free terms, yet fails to be strictly perfect because it is unbounded below.

Moreover, the mapping cone of the identity of `nonposStructureComplex X` is contractible (hence
acyclic and quasi-isomorphic to `0`), yet still fails to be strictly perfect, demonstrating that
strict perfectness is not invariant under homotopy equivalence or quasi-isomorphism.
-/

open CategoryTheory Limits ZeroObject MonoidalCategory HomologicalComplex AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- The cochain complex on `X` with zero differentials, `𝒪_X` in all nonpositive degrees `i ≤ 0`,
and `0` in all positive degrees `i > 0`. On every nonempty scheme, this has finite locally free
terms yet fails to be strictly perfect. -/
@[expose]
public def nonposStructureComplex (X : Scheme.{u}) : CochainComplex X.Modules ℤ where
  X i := if i ≤ 0 then 𝟙_ X.Modules else 0
  d _ _ := 0

@[simp]
public lemma nonposStructureComplex_d (X : Scheme.{u}) (i j : ℤ) :
    (nonposStructureComplex X).d i j = 0 :=
  rfl

@[simp]
public lemma nonposStructureComplex_X_of_le (X : Scheme.{u}) {i : ℤ} (hi : i ≤ 0) :
    (nonposStructureComplex X).X i = 𝟙_ X.Modules :=
  ite_eq_left hi

@[simp]
public lemma nonposStructureComplex_X_of_pos (X : Scheme.{u}) {i : ℤ} (hi : 0 < i) :
    (nonposStructureComplex X).X i = 0 :=
  ite_eq_right (not_le.mpr hi)

/-- Every term of `nonposStructureComplex X` is finite locally free. -/
public theorem isFiniteLocallyFree_nonposStructureComplex_X (X : Scheme.{u}) (i : ℤ) :
    isFiniteLocallyFree X ((nonposStructureComplex X).X i) := by
  by_cases hi : i ≤ 0
  · rw [nonposStructureComplex_X_of_le X hi]
    exact (isFiniteLocallyFree X).prop_unit
  · rw [nonposStructureComplex_X_of_pos X (not_le.mp hi)]
    exact (isFiniteLocallyFree X).prop_zero

/-- A cochain complex on a scheme cannot be bounded if its terms in all nonpositive degrees are
nonzero. -/
private lemma not_bounded_of_forall_le_not_isZero {X : Scheme.{u}}
    {E : CochainComplex X.Modules ℤ} (hE : ∀ i : ℤ, i ≤ 0 → ¬ IsZero (E.X i)) :
    ¬ CochainComplex.bounded X.Modules E := by
  intro h
  obtain ⟨a, _, _, _⟩ := (CochainComplex.bounded_iff _ _).mp h
  let i : ℤ := min (a - 1) 0
  exact hE i (min_le_right _ _)
    (E.isZero_of_isStrictlyGE a i (lt_of_le_of_lt (min_le_left _ _) (by omega)))

/-- On any nonempty scheme, `nonposStructureComplex X` has finite locally free terms but is not
strictly perfect because it is unbounded below. -/
@[simp]
public theorem not_isStrictlyPerfect_nonposStructureComplex (X : Scheme.{u}) [Nonempty X] :
    ¬ isStrictlyPerfect X (nonposStructureComplex X) :=
  fun h ↦ not_bounded_of_forall_le_not_isZero
    (fun i hi ↦ by rw [nonposStructureComplex_X_of_le X hi]; exact not_isZero_unit X)
    ((isStrictlyPerfect_iff _).mp h).1

/-- On any nonempty scheme, the mapping cone of the identity of `nonposStructureComplex X` is
contractible (hence acyclic and quasi-isomorphic to `0`), yet still not strictly perfect. This
shows that strict perfectness is not invariant under homotopy equivalence or quasi-isomorphism. -/
@[simp]
public theorem not_isStrictlyPerfect_mappingCone_id_nonposStructureComplex (X : Scheme.{u})
    [Nonempty X] :
    ¬ isStrictlyPerfect X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) :=
  fun h ↦ not_bounded_of_forall_le_not_isZero (fun i hi h0 ↦ by
    have hterm : IsZero ((nonposStructureComplex X).X i) :=
      ((CochainComplex.mappingCone.isZero_X_iff _ i).mp h0).2
    rw [nonposStructureComplex_X_of_le X hi] at hterm
    exact not_isZero_unit X hterm) ((isStrictlyPerfect_iff _).mp h).1

end

end AlgebraicGeometry.Scheme.Modules
