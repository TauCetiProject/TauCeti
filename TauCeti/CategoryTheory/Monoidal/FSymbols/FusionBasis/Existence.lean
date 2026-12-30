/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import TauCeti.CategoryTheory.Linear.Conj
import TauCeti.CategoryTheory.Linear.EndScalars
import TauCeti.CategoryTheory.Monoidal.HomUnit
import TauCeti.LinearAlgebra.Basis.Fin

/-!
# Existence of a normalized fusion basis

Let `C` be a monoidal category that is linear over a commutative semiring `R`, and let `S : ι → C`
be a family of objects. A normalized fusion basis (`TauCeti.FusionBasis`) needs an
isomorphism of the tensor unit with a member of the family. If the endomorphisms of every `S a` are
the scalars, there are no nonzero morphisms between distinct members, and the fusion spaces
`S a ⊗ S b ⟶ S c` are free of finite rank, this is enough, and all these conditions are also
necessary. If `R` is nontrivial, there is a fusion basis for the fusion rules
`N_{ab}^c = finrank R (S a ⊗ S b ⟶ S c)`, and these are the only possible ones.

The proof chooses the unitors as the basis vectors of `S u ⊗ S a ⟶ S a` and `S a ⊗ S u ⟶ S a`,
which are free of rank one, and any basis of the other fusion spaces. On `S u ⊗ S u ⟶ S u` the two
choices agree. The index type may be infinite, and the tensor product need not be additive.

For a split simple family (`TauCeti.IsSplitSimpleFamily`) only the condition on the tensor unit
remains, and it says that the endomorphisms of the unit are the scalars.

## Main definitions

* `TauCeti.FusionRules.ofHomFinrank`: the fusion rules `N_{ab}^c = finrank R (S a ⊗ S b ⟶ S c)`.
* `TauCeti.FusionBasis.ofHomFinrank`: a normalized fusion basis for these fusion rules.
* `TauCeti.IsSplitSimpleFamily.fusionBasis`: the case of a split simple family.

## Main results

* `TauCeti.FusionBasis.homOrthogonal`: a family with a fusion basis is hom-orthogonal.
* `TauCeti.FusionBasis.eq_ofHomFinrank` and `TauCeti.FusionBasis.fusionRules_eq`: the fusion rules
  of a fusion basis are determined by the family.
* `TauCeti.FusionBasis.exists_iff`: the families that have a fusion basis.
* `TauCeti.IsSplitSimpleFamily.exists_fusionBasis_iff`: a split simple family has a fusion basis if
  and only if the endomorphisms of the tensor unit are the scalars.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1: fusion spaces of a fusion category over `ℂ` and their bases.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), §4.9.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Module

universe w v u u'

namespace TauCeti

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

variable [MonoidalCategory C] {ι : Type u'} {S : ι → C} {i₀ : ι}

namespace FusionRules

variable [Nontrivial R]

variable (R) in
/-- **The fusion rules of a family of objects.** Let `S i₀` be isomorphic to the tensor unit, let
the endomorphisms of every `S a` be the scalars, and let there be no nonzero morphisms between
distinct members. Then the ranks `N_{ab}^c = finrank R (S a ⊗ S b ⟶ S c)` are fusion rules with
unit `i₀`. The definition is exposed because the types of fusion bases for these rules contain the
unit label and the ranks. -/
@[expose]
def ofHomFinrank (e : 𝟙_ C ≅ S i₀) (hS : ∀ a, Function.Bijective (algebraMap R (End (S a))))
    (hS' : HomOrthogonal S) : FusionRules ι where
  unit := i₀
  N a b c := finrank R (S a ⊗ S b ⟶ S c)
  N_unit_left_self a := by
    rw [← ((End.scalarEquiv (hS a)).trans (unitTensorHomEquiv R e _ _)).finrank_eq, finrank_self]
  N_unit_left_of_ne a b h := by
    have := hS' h
    rw [← (unitTensorHomEquiv R e _ _).finrank_eq, finrank_zero_of_subsingleton]
  N_unit_right_self a := by
    rw [← ((End.scalarEquiv (hS a)).trans (tensorUnitHomEquiv R e _ _)).finrank_eq, finrank_self]
  N_unit_right_of_ne a b h := by
    have := hS' h
    rw [← (tensorUnitHomEquiv R e _ _).finrank_eq, finrank_zero_of_subsingleton]

variable (e : 𝟙_ C ≅ S i₀) (hS : ∀ a, Function.Bijective (algebraMap R (End (S a))))
  (hS' : HomOrthogonal S)

@[simp]
theorem ofHomFinrank_unit : (ofHomFinrank R e hS hS').unit = i₀ := (rfl)

@[simp]
theorem ofHomFinrank_N (a b c : ι) :
    (ofHomFinrank R e hS hS').N a b c = finrank R (S a ⊗ S b ⟶ S c) := (rfl)

end FusionRules

namespace FusionBasis

section Necessary

variable {N : FusionRules ι} (φ : FusionBasis R S N)

include φ in
/-- There are no nonzero morphisms between distinct members of a family that has a fusion basis. -/
theorem homOrthogonal : HomOrthogonal S := fun a b hab ↦
  -- `S u ⊗ S a ⟶ S b` has an empty basis.
  have : IsEmpty (Fin (N.N N.unit a b)) := ⟨fun i ↦ hab (N.eq_of_unit_left i)⟩
  have := (φ.basis N.unit a b).repr.subsingleton
  (unitTensorHomEquiv R φ.unitIso (S a) (S b)).subsingleton

variable [Nontrivial R]

include φ in
/-- Only the member of the unit label is isomorphic to the tensor unit. -/
theorem eq_unit_of_iso {a : ι} (e : 𝟙_ C ≅ S a) : a = N.unit := by
  by_contra ha
  -- Otherwise the identity of `S a` would be zero.
  have h : 𝟙 (S a) = 0 := by
    rw [← e.inv_hom_id, φ.tensorUnit_hom_eq_zero ha e.hom, comp_zero]
  refine one_ne_zero (α := R) ((End.scalarEquiv (φ.bijective_algebraMap a)).injective ?_)
  simp [h]

/-- **The fusion rules of a fusion basis are the ranks of the fusion spaces.** -/
theorem eq_ofHomFinrank (e : 𝟙_ C ≅ S i₀) :
    N = FusionRules.ofHomFinrank R e φ.bijective_algebraMap φ.homOrthogonal :=
  FusionRules.ext (φ.eq_unit_of_iso e).symm <|
    funext₃ fun a b c ↦ (φ.finrank_hom a b c).symm

include φ in
/-- Two fusion bases of the same family have the same fusion rules. -/
theorem fusionRules_eq {N' : FusionRules ι} (ψ : FusionBasis R S N') : N = N' :=
  (φ.eq_ofHomFinrank φ.unitIso).trans (ψ.eq_ofHomFinrank φ.unitIso).symm

end Necessary

section Existence

variable [Nontrivial R]

/-- A basis of a fusion space with the normalization for `a = i₀` and for `b = i₀`. -/
private theorem exists_basis (e : 𝟙_ C ≅ S i₀)
    (hS : ∀ a, Function.Bijective (algebraMap R (End (S a)))) (a b c : ι)
    [Module.Free R (S a ⊗ S b ⟶ S c)] [Module.Finite R (S a ⊗ S b ⟶ S c)] :
    ∃ B : Basis (Fin (finrank R (S a ⊗ S b ⟶ S c))) R (S a ⊗ S b ⟶ S c),
      (∀ (ha : a = i₀) (hb : b = c) (i), B i =
        ((eqToHom (congrArg S ha) ≫ e.inv) ▷ S b) ≫ (λ_ (S b)).hom ≫ eqToHom (congrArg S hb)) ∧
      ∀ (hb : b = i₀) (ha : a = c) (i), B i =
        (S a ◁ (eqToHom (congrArg S hb) ≫ e.inv)) ≫ (ρ_ (S a)).hom ≫ eqToHom (congrArg S ha) := by
  -- A fusion space that is free of rank one has a basis that consists of a given generator.
  have hB (l : R ≃ₗ[R] (S a ⊗ S b ⟶ S c)) :
      ∃ B : Basis (Fin (finrank R (S a ⊗ S b ⟶ S c))) R (S a ⊗ S b ⟶ S c), ∀ i, B i = l 1 :=
    ⟨((Basis.singleton (Fin 1) R).map l).reindexFinrank, fun i ↦ by simp⟩
  by_cases hl : a = i₀ ∧ b = c
  · obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨B, hB⟩ := hB ((End.scalarEquiv (hS b)).trans (unitTensorHomEquiv R e (S b) (S b)))
    have hB' (i) : B i = (e.inv ▷ S b) ≫ (λ_ (S b)).hom := by
      simp [hB]
    refine ⟨B, fun _ _ i ↦ by simp [hB'], fun hb _ i ↦ ?_⟩
    -- On `S i₀ ⊗ S i₀` the two unitors agree.
    subst hb
    have hu : (e.inv ▷ S b) ≫ (λ_ (S b)).hom = (S b ◁ e.inv) ≫ (ρ_ (S b)).hom := by
      rw [← cancel_epi (e.hom ▷ S b), ← whisker_exchange_assoc e.hom e.inv]
      simp [← unitors_equal]
    simp [hB', hu]
  by_cases hr : b = i₀ ∧ a = c
  · obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨B, hB⟩ := hB ((End.scalarEquiv (hS a)).trans (tensorUnitHomEquiv R e (S a) (S a)))
    refine ⟨B, fun ha hb ↦ (hl ⟨ha, hb⟩).elim, fun _ _ i ↦ ?_⟩
    simp [hB]
  exact ⟨finBasis R _, fun ha hb ↦ (hl ⟨ha, hb⟩).elim, fun hb ha ↦ (hr ⟨hb, ha⟩).elim⟩

variable (e : 𝟙_ C ≅ S i₀) (hS : ∀ a, Function.Bijective (algebraMap R (End (S a))))
  (hS' : HomOrthogonal S) [∀ a b c, Module.Free R (S a ⊗ S b ⟶ S c)]
  [∀ a b c, Module.Finite R (S a ⊗ S b ⟶ S c)]

omit [∀ a b c, Module.Free R (S a ⊗ S b ⟶ S c)] [∀ a b c, Module.Finite R (S a ⊗ S b ⟶ S c)] in
/-- The chosen basis vectors of `S i₀ ⊗ S a ⟶ S a` are the left unitor. -/
private theorem exists_basis_choose_left (a : ι) [Module.Free R (S i₀ ⊗ S a ⟶ S a)]
    [Module.Finite R (S i₀ ⊗ S a ⟶ S a)] (i) :
    (exists_basis e hS i₀ a a).choose i = (e.inv ▷ S a) ≫ (λ_ (S a)).hom := by
  simpa using (exists_basis e hS i₀ a a).choose_spec.1 rfl rfl i

omit [∀ a b c, Module.Free R (S a ⊗ S b ⟶ S c)] [∀ a b c, Module.Finite R (S a ⊗ S b ⟶ S c)] in
/-- The chosen basis vectors of `S a ⊗ S i₀ ⟶ S a` are the right unitor. -/
private theorem exists_basis_choose_right (a : ι) [Module.Free R (S a ⊗ S i₀ ⟶ S a)]
    [Module.Finite R (S a ⊗ S i₀ ⟶ S a)] (i) :
    (exists_basis e hS a i₀ a).choose i = (S a ◁ e.inv) ≫ (ρ_ (S a)).hom := by
  simpa using (exists_basis e hS a i₀ a).choose_spec.2 rfl rfl i

variable (R) in
/-- **Existence of a normalized fusion basis.** Let `e` be an isomorphism of the tensor unit with
`S i₀`, let the endomorphisms of every `S a` be the scalars, let there be no nonzero morphisms
between distinct members, and let the fusion spaces be free of finite rank. This is a fusion basis
of `S`, normalized through `e`, for the fusion rules `N_{ab}^c = finrank R (S a ⊗ S b ⟶ S c)`. The
basis vectors that the normalization does not fix are chosen arbitrarily. -/
def ofHomFinrank : FusionBasis R S (FusionRules.ofHomFinrank R e hS hS') where
  unitIso := e
  basis a b c := (exists_basis e hS a b c).choose
  -- The unit label of these fusion rules is `i₀` by definition (`FusionRules.ofHomFinrank_unit`).
  basis_unitLeft a := exists_basis_choose_left e hS a _
  basis_unitRight a := exists_basis_choose_right e hS a _

@[simp]
theorem ofHomFinrank_unitIso : (ofHomFinrank R e hS hS').unitIso = e := (rfl)

/-- The basis vectors of `S i₀ ⊗ S a ⟶ S a` are the left unitor. This is
`TauCeti.FusionBasis.basis_unitLeft` with the label `i₀` for the unit. -/
@[simp]
theorem ofHomFinrank_basis_unitLeft (a : ι) (i) :
    (ofHomFinrank R e hS hS').basis i₀ a a i = (e.inv ▷ S a) ≫ (λ_ (S a)).hom :=
  exists_basis_choose_left e hS a i

/-- The basis vectors of `S a ⊗ S i₀ ⟶ S a` are the right unitor. This is
`TauCeti.FusionBasis.basis_unitRight` with the label `i₀` for the unit. -/
@[simp]
theorem ofHomFinrank_basis_unitRight (a : ι) (i) :
    (ofHomFinrank R e hS hS').basis a i₀ a i = (S a ◁ e.inv) ≫ (ρ_ (S a)).hom :=
  exists_basis_choose_right e hS a i

end Existence

/-- Over the zero ring all morphism spaces are zero, so a fusion basis only needs a member
isomorphic to the tensor unit. -/
private theorem exists_of_subsingleton [Subsingleton R] (e : 𝟙_ C ≅ S i₀) :
    ∃ N : FusionRules ι, Nonempty (FusionBasis R S N) := by
  classical
  let N : FusionRules ι :=
    { unit := i₀
      N a b c := if (a = i₀ ∧ b = c) ∨ (b = i₀ ∧ a = c) then 1 else 0
      N_unit_left_self := by simp
      N_unit_left_of_ne := by grind
      N_unit_right_self := by simp
      N_unit_right_of_ne := by grind }
  have (X Y : C) : Subsingleton (X ⟶ Y) := Module.subsingleton R _
  exact ⟨N, ⟨{
    unitIso := e
    basis a b c := .ofRepr (Module.subsingletonEquiv R _ _)
    basis_unitLeft _ := Subsingleton.elim _ _
    basis_unitRight _ := Subsingleton.elim _ _ }⟩⟩

variable (R S) in
/-- **The families that have a fusion basis.** A family has a normalized fusion basis, for some
fusion rules, if and only if a member is isomorphic to the tensor unit, the endomorphisms of every
member are the scalars, there are no nonzero morphisms between distinct members, and the fusion
spaces are free of finite rank. -/
theorem exists_iff :
    (∃ N : FusionRules ι, Nonempty (FusionBasis R S N)) ↔
      (∃ a, Nonempty (𝟙_ C ≅ S a)) ∧ (∀ a, Function.Bijective (algebraMap R (End (S a)))) ∧
        HomOrthogonal S ∧ ∀ a b c, Module.Free R (S a ⊗ S b ⟶ S c) ∧
          Module.Finite R (S a ⊗ S b ⟶ S c) := by
  constructor
  · rintro ⟨N, ⟨φ⟩⟩
    exact ⟨⟨N.unit, ⟨φ.unitIso⟩⟩, φ.bijective_algebraMap, φ.homOrthogonal,
      fun a b c ↦ ⟨.of_basis (φ.basis a b c), .of_basis (φ.basis a b c)⟩⟩
  · rintro ⟨⟨a, ⟨e⟩⟩, hS, hS', h⟩
    obtain _ | _ := subsingleton_or_nontrivial R
    · exact exists_of_subsingleton e
    have (a b c : ι) := (h a b c).1
    have (a b c : ι) := (h a b c).2
    exact ⟨_, ⟨ofHomFinrank R e hS hS'⟩⟩

end FusionBasis

namespace IsSplitSimpleFamily

variable [Nontrivial R] [HasFiniteBiproducts C] (hS : IsSplitSimpleFamily R S)

/-- **A normalized fusion basis of a split simple family** with a member isomorphic to the tensor
unit, for the fusion rules `N_{ab}^c = finrank R (S a ⊗ S b ⟶ S c)`. -/
def fusionBasis (e : 𝟙_ C ≅ S i₀) :
    FusionBasis R S (.ofHomFinrank R e hS.bijective_algebraMap hS.homOrthogonal) :=
  have (a b c : ι) := (hS.free_finite_homTo c (S a ⊗ S b)).1
  have (a b c : ι) := (hS.free_finite_homTo c (S a ⊗ S b)).2
  .ofHomFinrank R e hS.bijective_algebraMap hS.homOrthogonal

@[simp]
theorem fusionBasis_unitIso (e : 𝟙_ C ≅ S i₀) : (hS.fusionBasis e).unitIso = e := (rfl)

/-- The basis vectors of `S i₀ ⊗ S a ⟶ S a` are the left unitor. -/
@[simp]
theorem fusionBasis_basis_unitLeft (e : 𝟙_ C ≅ S i₀) (a : ι) (i) :
    (hS.fusionBasis e).basis i₀ a a i = (e.inv ▷ S a) ≫ (λ_ (S a)).hom :=
  have (a b c : ι) := (hS.free_finite_homTo c (S a ⊗ S b)).1
  have (a b c : ι) := (hS.free_finite_homTo c (S a ⊗ S b)).2
  FusionBasis.ofHomFinrank_basis_unitLeft e hS.bijective_algebraMap hS.homOrthogonal a i

/-- The basis vectors of `S a ⊗ S i₀ ⟶ S a` are the right unitor. -/
@[simp]
theorem fusionBasis_basis_unitRight (e : 𝟙_ C ≅ S i₀) (a : ι) (i) :
    (hS.fusionBasis e).basis a i₀ a i = (S a ◁ e.inv) ≫ (ρ_ (S a)).hom :=
  have (a b c : ι) := (hS.free_finite_homTo c (S a ⊗ S b)).1
  have (a b c : ι) := (hS.free_finite_homTo c (S a ⊗ S b)).2
  FusionBasis.ofHomFinrank_basis_unitRight e hS.bijective_algebraMap hS.homOrthogonal a i

include hS in
/-- A split simple family has a normalized fusion basis, for some fusion rules, if and only if the
endomorphisms of the tensor unit are the scalars. This fails over the zero ring, where the empty
family of the zero category is split simple but has no unit label. -/
theorem exists_fusionBasis_iff :
    (∃ N : FusionRules ι, Nonempty (FusionBasis R S N)) ↔
      Function.Bijective (algebraMap R (End (𝟙_ C))) := by
  constructor
  · rintro ⟨N, ⟨φ⟩⟩
    let f := φ.unitIso.symm.conjAlgEquiv R
    rw [← f.toAlgHom.comp_algebraMap]
    exact f.bijective.comp (hS.bijective_algebraMap N.unit)
  · intro h
    obtain ⟨a, ⟨e⟩, -⟩ := hS.existsUnique_nonempty_iso h
    exact ⟨_, ⟨hS.fusionBasis e⟩⟩

end IsSplitSimpleFamily

end TauCeti
