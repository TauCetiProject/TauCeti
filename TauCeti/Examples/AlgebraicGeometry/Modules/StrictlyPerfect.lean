/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Modules.Unit

/-!
# Examples of strict perfectness on schemes

The structure sheaf in degree zero is strictly perfect, as is the two-term complex on the
affine line whose differential is multiplication by the polynomial variable.

On every nonempty scheme `X`, the zero-differential cochain complex `nonposStructureComplex X`
with `𝒪_X` in all nonpositive degrees `i ≤ 0` and `0` in all positive degrees `i > 0` has
finite locally free terms, yet fails to be strictly perfect because it is unbounded below.

Moreover, the mapping cone of the identity of `nonposStructureComplex X` is contractible
(`homotopyMappingConeIdNonposStructureComplex`), yet still fails to be strictly perfect, so strict
perfectness is not invariant under homotopy equivalence. Every complex on the empty scheme is
strictly perfect.

Takes up the definition part of the closed [#43025](https://github.com/TauCetiProject/TauCeti/pull/43025).
Credit to its author chrisflav for the earlier work.
-/

open CategoryTheory Limits ZeroObject MonoidalCategory HomologicalComplex AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- The cochain complex on `X` with zero differentials, `𝒪_X` in all nonpositive degrees `i ≤ 0`,
and `0` in all positive degrees `i > 0`. On every nonempty scheme, this has finite locally free
terms yet fails to be strictly perfect. -/
public def nonposStructureComplex (X : Scheme.{u}) : CochainComplex X.Modules ℤ where
  X i := if i ≤ 0 then 𝟙_ X.Modules else 0
  d _ _ := 0

@[simp]
public lemma nonposStructureComplex_d (X : Scheme.{u}) (i j : ℤ) :
    (nonposStructureComplex X).d i j = 0 :=
  (rfl)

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

/-- On any nonempty scheme, `nonposStructureComplex X` has finite locally free terms but is not
strictly perfect because it is unbounded below. -/
@[simp]
public theorem not_isStrictlyPerfect_nonposStructureComplex (X : Scheme.{u}) [Nonempty X] :
    ¬ isStrictlyPerfect X (nonposStructureComplex X) :=
  fun h ↦ CochainComplex.not_bounded_of_forall_le_not_isZero (n := 0)
    (fun i hi ↦ by rw [nonposStructureComplex_X_of_le X hi]; exact not_isZero_unit X)
    ((isStrictlyPerfect_iff _).mp h).1

/-- On a nonempty scheme, the identity cone of `nonposStructureComplex X` is unbounded. -/
@[simp]
public theorem not_isStrictlyPerfect_mappingCone_id_nonposStructureComplex (X : Scheme.{u})
    [Nonempty X] :
    ¬ isStrictlyPerfect X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) :=
  fun h ↦ CochainComplex.not_bounded_of_forall_le_not_isZero (n := 0) (fun i hi h0 ↦ by
    have hterm : IsZero ((nonposStructureComplex X).X i) :=
      ((CochainComplex.mappingCone.isZero_X_iff _ i).mp h0).2
    rw [nonposStructureComplex_X_of_le X hi] at hterm
    exact not_isZero_unit X hterm) ((isStrictlyPerfect_iff _).mp h).1

/-- The identity cone of `nonposStructureComplex X` is contractible: its identity is homotopic to
zero. Together with `not_isStrictlyPerfect_mappingCone_id_nonposStructureComplex`, this shows that
strict perfectness is not invariant under homotopy equivalence. -/
public def homotopyMappingConeIdNonposStructureComplex (X : Scheme.{u}) :
    Homotopy (𝟙 (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X)))) 0 :=
  CochainComplex.mappingCone.homotopyToZeroOfId (nonposStructureComplex X)

/-- `𝒪_X` in degree zero is strictly perfect. -/
example (X : Scheme.{u}) :
    isStrictlyPerfect X ((single X.Modules (.up ℤ) 0).obj (𝟙_ X.Modules)) :=
  isStrictlyPerfect_single 0 (isFiniteLocallyFree X).prop_unit

/-- On the affine line `Spec k[X]`, the two-term complex `𝒪 → 𝒪` in degrees `-1` and `0` whose
differential is multiplication by the variable `X` is strictly perfect. -/
example (k : Type u) [CommRing k] :
    let A := CommRingCat.of (Polynomial k)
    let m : ModuleCat.of A A ⟶ ModuleCat.of A A :=
      ModuleCat.ofHom (LinearMap.mulLeft A (Polynomial.X : A))
    isStrictlyPerfect (Spec A)
      (double ((tilde.functor A).map m) (i₀ := (-1 : ℤ)) (i₁ := 0) (by simp)) :=
  isStrictlyPerfect_double _ _ (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde _)
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde _)

/-- On the empty scheme every complex is strictly perfect. -/
example (E : CochainComplex (∅ : Scheme.{u}).Modules ℤ) : isStrictlyPerfect ∅ E :=
  isStrictlyPerfect_of_isEmpty E

end

end AlgebraicGeometry.Scheme.Modules
