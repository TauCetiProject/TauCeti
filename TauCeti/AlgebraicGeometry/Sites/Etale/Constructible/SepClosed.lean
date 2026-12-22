/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.SepClosed

/-!
# Stalks of constructible étale sheaves

The stalks of a constructible étale sheaf of `Λ`-modules at geometric points are finitely generated
`Λ`-modules: a geometric point factors through the stratum containing its image, on which the sheaf
is finite lisse. If a scheme is covered by one étale geometric point, for instance if it is the
spectrum of a separably closed field, this characterises constructibility: an étale sheaf of
`Λ`-modules is constructible exactly when its stalk at that point is finitely generated.

## Main results

* `AlgebraicGeometry.Scheme.finite_etaleStalk_of_constructibleSheaf`: the stalks of a constructible
  sheaf are finitely generated.
* `AlgebraicGeometry.Scheme.constructibleSheaf_iff_finite_etaleStalk`: the converse, over a base
  covered by one étale geometric point.

## References

* The Stacks Project, Section 59.71, Constructible sheaves.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- **Stalks of constructible sheaves are finitely generated.** -/
theorem finite_etaleStalk_of_constructibleSheaf (hF : X.constructibleSheaf Λ F)
    (s : Spec (.of Ω) ⟶ X) : Module.Finite Λ ((etaleStalk Λ s).obj F) := by
  obtain ⟨U, hU, hsU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (s default))
  obtain ⟨S, hS⟩ := Sheaf.isConstructibleOn_iff.1 (constructibleSheaf_iff.1 hF U hU)
  obtain ⟨i, t, rfl⟩ := ConstructibleStratification.factors_iff.1 (S.factors_of_mem s hsU)
  have : Module.Finite Λ
      (((S.f i).smallEtalePullback (ModuleCat.{u} Λ) ⋙ etaleStalk Λ t).obj F) :=
    (hS i).finite_etaleStalk t
  exact .equiv (((S.f i).smallEtalePullbackCompEtaleStalkIso Λ t).app F).toLinearEquiv

/-- **Constructible sheaves over a base covered by one geometric point.** Let `s : Spec Ω ⟶ X` be a
surjective étale geometric point, for instance the identity of `Spec Ω`. An étale sheaf of
`Λ`-modules on `X` is constructible if and only if its stalk at `s` is finitely generated. -/
theorem constructibleSheaf_iff_finite_etaleStalk (s : Spec (.of Ω) ⟶ X) [Etale s] [Surjective s] :
    X.constructibleSheaf Λ F ↔ Module.Finite Λ ((etaleStalk Λ s).obj F) :=
  ⟨fun hF ↦ finite_etaleStalk_of_constructibleSheaf hF s, fun _ ↦
    constructibleSheaf_of_isFiniteLisse (.of_etale_of_surjective_of_isSepClosed F s)⟩

end AlgebraicGeometry.Scheme
