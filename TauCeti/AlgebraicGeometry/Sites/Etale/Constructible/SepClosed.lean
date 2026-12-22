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
is finite lisse. Over a separably closed field this characterises constructibility: an étale sheaf
of `Λ`-modules on `Spec Ω` is constructible exactly when its stalk is finitely generated.

## Main results

* `AlgebraicGeometry.Scheme.ConstructibleStratification.exists_comp_f_eq`: a geometric point of `X`
  over a point of `U` factors through a stratum of a constructible stratification of `U`.
* `AlgebraicGeometry.Scheme.finite_etaleStalk_of_constructibleSheaf`: the stalks of a constructible
  sheaf are finitely generated.
* `AlgebraicGeometry.Scheme.constructibleSheaf_Spec_iff_finite_etaleStalk`: over a separably closed
  field, the converse.

## References

* The Stacks Project, Section 59.71, Constructible sheaves.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ] {Ω : Type u} [Field Ω]

/-- A morphism `s : Spec Ω ⟶ X` from the spectrum of a field whose image lies in `U` factors through
a stratum of any constructible stratification of `U`. -/
theorem ConstructibleStratification.exists_comp_f_eq {U : X.Opens}
    (S : X.ConstructibleStratification U) (s : Spec (.of Ω) ⟶ X) (hs : s default ∈ U) :
    ∃ (i : S.ι) (t : Spec (.of Ω) ⟶ S.Z i), t ≫ S.f i = s := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (S.iUnion_range.symm ▸ hs : s default ∈ ⋃ i, Set.range (S.f i))
  -- The base change of the stratum to `Spec Ω` is a surjective immersion, so an isomorphism.
  have hsurj : Function.Surjective (pullback.snd (S.f i) s) := by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd]
    exact Set.eq_univ_of_forall fun x ↦ Subsingleton.elim default x ▸ hi
  have : Surjective (pullback.snd (S.f i) s) := ⟨hsurj⟩
  have : IsClosedImmersion (pullback.snd (S.f i) s) := .of_isPreimmersion _ (isClosed_discrete _)
  have : IsIso (pullback.snd (S.f i) s) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨i, inv (pullback.snd (S.f i) s) ≫ pullback.fst _ _, by simp [pullback.condition]⟩

variable [IsSepClosed Ω] {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- **Stalks of constructible sheaves are finitely generated.** -/
theorem finite_etaleStalk_of_constructibleSheaf (hF : X.constructibleSheaf Λ F)
    (s : Spec (.of Ω) ⟶ X) : Module.Finite Λ ((etaleStalk Λ s).obj F) := by
  obtain ⟨U, hU, hsU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (s default))
  obtain ⟨S, hS⟩ := Sheaf.isConstructibleOn_iff.1 (constructibleSheaf_iff.1 hF U hU)
  obtain ⟨i, t, rfl⟩ := S.exists_comp_f_eq s hsU
  have : Module.Finite Λ
      (((S.f i).smallEtalePullback (ModuleCat.{u} Λ) ⋙ etaleStalk Λ t).obj F) :=
    (hS i).finite_etaleStalk t
  exact .equiv (((S.f i).smallEtalePullbackCompEtaleStalkIso Λ t).app F).toLinearEquiv

/-- Over a separably closed field, an étale sheaf of `Λ`-modules is constructible if and only if its
stalk is finitely generated. -/
theorem constructibleSheaf_Spec_iff_finite_etaleStalk
    {F : Sheaf (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ)} :
    (Spec (.of Ω)).constructibleSheaf Λ F ↔ Module.Finite Λ ((etaleStalk Λ (𝟙 _)).obj F) :=
  ⟨fun hF ↦ finite_etaleStalk_of_constructibleSheaf hF _, fun _ ↦
    constructibleSheaf_of_isFiniteLisse (.of_etale_of_surjective_of_isSepClosed F (𝟙 _))⟩

end AlgebraicGeometry.Scheme
