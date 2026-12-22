/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.SepClosed

/-!
# Constructible étale sheaves over a geometric point

If a scheme is covered by one étale geometric point, for instance if it is the spectrum of a
separably closed field, an étale sheaf of `Λ`-modules on it is constructible exactly when its stalk
at that point is finitely generated. That stalks of constructible sheaves are finitely generated
holds over any scheme (`AlgebraicGeometry.Scheme.finite_etaleStalk_of_constructibleSheaf`); the
converse holds here because every étale sheaf on such a scheme is locally constant.

## Main results

* `AlgebraicGeometry.Scheme.constructibleSheaf_iff_finite_etaleStalk`: over a base covered by one
  étale geometric point, constructible sheaves are those with finitely generated stalk.

## References

* The Stacks Project, Section 59.71, Constructible sheaves.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- **Constructible sheaves over a base covered by one geometric point.** Let `s : Spec Ω ⟶ X` be a
surjective étale geometric point, for instance the identity of `Spec Ω`. An étale sheaf of
`Λ`-modules on `X` is constructible if and only if its stalk at `s` is finitely generated. -/
theorem constructibleSheaf_iff_finite_etaleStalk (s : Spec (.of Ω) ⟶ X) [Etale s] [Surjective s] :
    X.constructibleSheaf Λ F ↔ Module.Finite Λ ((etaleStalk Λ s).obj F) :=
  ⟨fun hF ↦ finite_etaleStalk_of_constructibleSheaf hF s, fun _ ↦
    constructibleSheaf_of_isFiniteLisse (.of_etale_of_surjective_of_isSepClosed F s)⟩

end AlgebraicGeometry.Scheme
