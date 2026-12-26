/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Standard.Biproduct
import TauCeti.Analysis.CStarAlgebra.Category.Biproduct
import TauCeti.Analysis.CStarAlgebra.Category.Standard

/-!
# Standard solutions of the conjugate equations for direct sums in C*-categories

Let `X` be the point of a finite limit bicone in a dagger monoidal C*-category and let `Y` be a
right dual of `X`. If every summand of `X` has a standard solution of the conjugate equations,
then so does `X`, with the same right dual `Y`. Indeed `Y` is the point of the bicone of right
duals of the summands (`CategoryTheory.Limits.Bicone.rightDual`), both bicones can be made
orthogonal without changing their points (`CategoryTheory.Limits.Bicone.orthogonalize`), and the
direct sum of the standard pairings along the orthogonal bicones is standard.

Over a tensor unit with scalar endomorphisms, every dualizable object with scalar endomorphisms
has a standard solution. So a dualizable object which is a finite direct sum of dualizable
objects with scalar endomorphisms has one too.

## Main declarations

* `CategoryTheory.ExactPairing.exists_isStandard_of_isBilimit`: a finite direct sum of objects with
  standard pairings has a standard pairing with any of its right duals;
* `CategoryTheory.ExactPairing.exists_isStandard_of_isBilimit_of_surjective`: over a scalar
  unit, this applies to finite direct sums of dualizable objects with scalar endomorphisms.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] [Preadditive C]
  [MonoidalPreadditive C] [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [DaggerMonoidalCategory C] [∀ A B : C, Norm (A ⟶ B)] [CStarCategory C]
  {ι : Type*} [Finite ι] {X : ι → C} {b : Bicone X} {Z : C}

/-- If the point of a finite limit bicone in a C*-category has the right dual `Z`, and every
summand has a standard pairing with some object, then the point has a standard pairing with `Z`.
The bicone need not be orthogonal. -/
theorem exists_isStandard_of_isBilimit (hb : b.IsBilimit) (P : ExactPairing b.pt Z)
    (h : ∀ i, ∃ (Y : C) (Q : ExactPairing (X i) Y), Q.IsStandard) :
    ∃ Q : ExactPairing b.pt Z, Q.IsStandard := by
  have := Fintype.ofFinite ι
  choose Y p hp using h
  -- With `Z` and `Y i` as the chosen right duals of `b.pt` and `X i`, the point of `b.rightDual`
  -- is `Z`, and `b.rightDual` is a limit bicone over `Y`.
  let _ : HasRightDual b.pt := ⟨Z⟩
  let _ (i : ι) : HasRightDual (X i) := ⟨Y i⟩
  let c : Bicone Y := b.rightDual
  have hc : c.IsBilimit := hb.rightDual
  exact ⟨(Bicone.isBilimitOrthogonalize hb).exactPairing (Bicone.isBilimitOrthogonalize hc),
    ((Bicone.isBilimitOrthogonalize hb).isStandard_exactPairing_iff _
      (Bicone.isOrthogonal_orthogonalize b) (Bicone.isOrthogonal_orthogonalize c)).2 hp⟩

/-- Over a tensor unit with scalar endomorphisms, let `b` be a finite limit bicone of dualizable
objects with scalar endomorphisms. Every right dual `Z` of the point of `b` has a standard pairing
with it. -/
theorem exists_isStandard_of_isBilimit_of_surjective [MonoidalLinear ℂ C]
    [∀ i, HasRightDual (X i)] (hb : b.IsBilimit) (P : ExactPairing b.pt Z)
    (hUnit : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hX : ∀ i, Function.Surjective (algebraMap ℂ (End (X i)))) :
    ∃ Q : ExactPairing b.pt Z, Q.IsStandard :=
  exists_isStandard_of_isBilimit hb P fun i ↦
    let ⟨_, _, hQ⟩ := (HasRightDual.exact : ExactPairing (X i) (X i)ᘁ).exists_pos_isStandard_rescale
      hUnit (hX i)
    ⟨_, _, hQ⟩

end CategoryTheory.ExactPairing
