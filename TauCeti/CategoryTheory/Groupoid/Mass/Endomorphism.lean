/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.CategoryTheory.Endofunctor.Identity
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic

import Mathlib.GroupTheory.GroupAction.SubMulAction
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Endomorphism
import TauCeti.CategoryTheory.Groupoid.Mass.Fubini

/-!
# Masses of objects with an endomorphism, and of nilpotent pairs

An object of `Endofunctor.Algebra (𝟭 C)` is a pair `(x, θ)` of an object `x` of `C` and an
endomorphism `θ : x ⟶ x`; a morphism `(x, θ) ⟶ (y, θ')` is an arrow `f : x ⟶ y` with
`θ ≫ f = f ≫ θ'`. Two pairs on the same object `x` are isomorphic exactly when the endomorphisms
are conjugate under `Aut x`, and the automorphisms of `(x, θ)` form the centralizer of `θ` in
`Aut x`. By orbit–stabilizer, for a property `P` of pairs closed under isomorphism, the full
subcategory of pairs satisfying `P` has mass

  `mass P = ∑_{[x]} #{θ : End x | P (x, θ)} / #Aut x`,

the sum running over the isomorphism classes of `C`
(`TauCeti.groupoidMass_fullSubcategory_endofunctorAlgebra`). It is an action-groupoid mass: each
endomorphism is counted with weight `1 / #Aut x`, not each conjugacy class with weight `1`.

In a preadditive category the **nilpotent pairs** `(x, θ)`, those with `θ` nilpotent, form such a
full subcategory `TauCeti.NilpotentPair C`, and its mass is

  `mass (NilpotentPair C) = ∑_{[x]} #End_nil(x) / #Aut x`

(`TauCeti.groupoidMass_nilpotentPair`). For sheaves on a curve over a finite field, with `C` the
category `Coh_α^{≥0}` of coherent sheaves of a fixed rank and degree whose Harder–Narasimhan slopes
are all `≥ 0`, this is the weighted count of sheaves with a nilpotent endomorphism with which
Schiffmann counts absolutely indecomposable vector bundles: the ratio `#End_nil(x) / #Aut x` is
then evaluated summand by summand through the Krull–Schmidt decomposition and the Fine–Herstein
count of nilpotent matrices over a finite field. The slope condition is needed, not optional: it
makes the isomorphism classes finitely many, as the theorem assumes, whereas for rank at least `2`
the coherent sheaves of a fixed rank and degree have infinitely many isomorphism classes, such as
those of `O(n) ⊕ O(-n)` for `n ≥ 0`.

A nilpotent pair is built from an object and a nilpotent endomorphism by
`TauCeti.NilpotentPair.mk`, an isomorphism of nilpotent pairs from an isomorphism conjugating the
endomorphisms by `TauCeti.NilpotentPair.isoMk`, and the functor forgetting the endomorphism is
`TauCeti.NilpotentPair.forget`. When every object of `C` is zero, as for the coherent sheaves of
rank and degree zero, the only nilpotent pair is a zero object with its zero endomorphism, and the
mass is `1` (`TauCeti.groupoidMass_nilpotentPair_of_isZero`); this is the constant term of the
generating series of nilpotent-pair masses.

For `C` the finite-dimensional vector spaces of a fixed dimension over a finite field, the mass is
the orbit mass of the general linear group on nilpotent endomorphisms computed in
`TauCeti.nilpotentMass_eq`.

## Main definitions

* `TauCeti.isNilpotentEndomorphism C`: the property of a pair `(x, θ)` that `θ` is nilpotent.
* `TauCeti.NilpotentPair C`: the category of nilpotent pairs.
* `TauCeti.NilpotentPair.mk`, `TauCeti.NilpotentPair.isoMk`, `TauCeti.NilpotentPair.forget`: the
  nilpotent pair of an object and a nilpotent endomorphism, the isomorphism of nilpotent pairs given
  by a conjugating isomorphism, and the functor forgetting the endomorphism.

## Main results

* `TauCeti.groupoidMass_fullSubcategory_endofunctorAlgebra`: the mass of an isomorphism-closed
  full subcategory of pairs is `∑_{[x]} #{θ | P (x, θ)} / #Aut x`.
* `TauCeti.groupoidMass_nilpotentPair`: the mass of the nilpotent pairs is
  `∑_{[x]} #End_nil(x) / #Aut x`.
* `TauCeti.groupoidMass_nilpotentPair_of_isZero`: if every object is zero, the nilpotent pairs
  have mass `1`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. (2) 183 (2016), §2.2, Proposition 2.2 and its proof, pp. 308–312.
-/

public section

open CategoryTheory Function MulAction

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C]

section Mass

open Endofunctor.Algebra

attribute [local instance] Aut.conjMulAction

variable (P : ObjectProperty (Endofunctor.Algebra (𝟭 C))) [P.IsClosedUnderIsomorphisms]

/-- The endomorphisms `θ` of `x` for which the pair `(x, θ)` satisfies `P`, a set stable under
conjugation by `Aut x`. -/
private def propSubMulAction (x : C) : SubMulAction (Aut x) (End x) where
  carrier := {θ | P (ofEnd x θ)}
  smul_mem' e θ hθ := P.prop_of_iso (ofEndIsoMk e.asIso (Aut.conj_smul_def e θ).symm) hθ

private theorem mem_propSubMulAction {x : C} {θ : End x} :
    θ ∈ propSubMulAction P x ↔ P (ofEnd x θ) :=
  Iff.rfl

/-- The pair on the chosen representative of an isomorphism class `c` of `C` whose endomorphism
is the chosen representative of an orbit of `Aut c.out`. -/
private noncomputable def pairOfOrbit (i : Σ c : _root_.Quotient (isIsomorphicSetoid C),
    orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out)) : P.FullSubcategory :=
  ⟨ofEnd i.fst.out i.snd.out.val, (mem_propSubMulAction P).mp i.snd.out.property⟩

private theorem pairOfOrbit_obj (i : Σ c : _root_.Quotient (isIsomorphicSetoid C),
    orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out)) :
    (pairOfOrbit P i).obj = ofEnd i.fst.out i.snd.out.val :=
  rfl

/-- Each isomorphism class of pairs lies over one class `c` of `C`, and the classes over `c` are
the orbits of `Aut c.out` on the endomorphisms of `c.out` satisfying `P`. -/
private theorem bijective_mk_pairOfOrbit : Bijective fun i =>
    (⟦pairOfOrbit P i⟧ : _root_.Quotient (isIsomorphicSetoid P.FullSubcategory)) := by
  refine ⟨fun ⟨c, ω⟩ ⟨c', ω'⟩ h => ?_, fun q => ?_⟩
  · obtain ⟨e⟩ := _root_.Quotient.exact h
    -- The carriers of the two pairs are `c.out` and `c'.out` (`pairOfOrbit_obj`).
    have hcc' : Nonempty (c.out ≅ c'.out) := by
      simpa only [ObjectProperty.ι_obj, pairOfOrbit_obj, ofEnd_a] using
        Nonempty.intro (carrierIso (P.ι.mapIso e))
    obtain rfl : c = c' := _root_.Quotient.out_equiv_out.mp hcc'
    have hω : ω = ω' := by
      refine _root_.Quotient.out_equiv_out.mp (orbitRel_apply.mpr (mem_orbit_iff.mpr
        ⟨.of (carrierIso (P.ι.mapIso e.symm)), Subtype.ext ?_⟩))
      rw [SubMulAction.val_smul, Aut.conj_smul_def]
      -- `P.ι.mapIso e.symm` is an isomorphism of pairs `ofEnd c.out ω'.out ≅ ofEnd c.out ω.out`
      -- (`pairOfOrbit_obj`).
      exact conj_carrierIso (P.ι.mapIso e.symm)
    rw [hω]
  · induction q using _root_.Quotient.inductionOn with
    | h A =>
      let c : _root_.Quotient (isIsomorphicSetoid C) := ⟦A.obj.a⟧
      let i : c.out ≅ A.obj.a := (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) A.obj.a).some
      have hA : P (ofEnd A.obj.a (End.of A.obj.str)) := by rw [ofEnd_eta]; exact A.property
      let θ : propSubMulAction P c.out := ⟨i.symm.conj (End.of A.obj.str),
        (mem_propSubMulAction P).mpr (P.prop_of_iso (ofEndIsoMk i.symm rfl) hA)⟩
      let ω : orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out) := ⟦θ⟧
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
        (_root_.Quotient.exact (_root_.Quotient.out_eq ω)))
      have ha' : a.asIso.conj θ.val = ω.out.val := by
        rw [← Aut.conj_smul_def, ← SubMulAction.val_smul, ha]
      have e : ofEnd c.out ω.out.val ≅ ofEnd A.obj.a (End.of A.obj.str) :=
        ofEndIsoMk (a.asIso.symm ≪≫ i) (by
          rw [Iso.trans_conj, ← ha', Iso.symm_self_conj]
          exact i.self_symm_conj _)
      -- `ofEnd A.obj.a (End.of A.obj.str)` is `A.obj` by structure eta (`ofEnd_eta`).
      exact ⟨⟨c, ω⟩, _root_.Quotient.sound ⟨ObjectProperty.isoMk _ e⟩⟩

/-- **The mass of pairs with a property.** For a property `P` of pairs `(x, θ)` of an object of
`C` and an endomorphism, closed under isomorphism, the full subcategory of pairs satisfying `P`
has mass `∑_{[x]} #{θ : End x | P (x, θ)} / #Aut x`, the sum running over the isomorphism classes
of `C`. Each isomorphism class `[x]` contributes the action-groupoid mass of `Aut x` acting by
conjugation on these endomorphisms. -/
theorem groupoidMass_fullSubcategory_endofunctorAlgebra
    [Finite (_root_.Quotient (isIsomorphicSetoid C))] [∀ x : C, Finite (x ⟶ x)] :
    groupoidMass P.FullSubcategory =
      ∑ᶠ c : _root_.Quotient (isIsomorphicSetoid C),
        (Nat.card {θ : End c.out // P (ofEnd c.out θ)} : ℚ) / Nat.card (Aut c.out) := by
  have (x : C) : Finite (End x) := .of_equiv _ End.homEquiv.symm
  rw [groupoidMass_eq_finsum_of_orbits _ (bijective_mk_pairOfOrbit P) fun c ω => ?_]
  · exact finsum_congr fun c => by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun θ => mem_propSubMulAction P (θ := θ))]
  · rw [← P.fullyFaithfulι.natCard_aut_obj, ObjectProperty.ι_obj, pairOfOrbit_obj,
      SubMulAction.stabilizer_of_subMul]
    exact Nat.card_congr (autOfEndMulEquivStabilizer c.out ω.out.val).toEquiv

end Mass

section Nilpotent

variable (C) [Preadditive C]

/-- The property of a pair `(x, θ)` of an object of a preadditive category and an endomorphism
that `θ` is nilpotent. -/
def isNilpotentEndomorphism : ObjectProperty (Endofunctor.Algebra (𝟭 C)) :=
  fun A => IsNilpotent (End.of A.str)

variable {C} in
@[simp]
theorem isNilpotentEndomorphism_iff (A : Endofunctor.Algebra (𝟭 C)) :
    isNilpotentEndomorphism C A ↔ IsNilpotent (End.of A.str) :=
  Iff.rfl

instance : (isNilpotentEndomorphism C).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨n, hn⟩ =>
    ⟨n, by rw [← Endofunctor.Algebra.conj_carrierIso_endOf_str e, ← Iso.conj_pow, hn]; ext; simp⟩

/-- The category of **nilpotent pairs** `(x, θ)` of an object `x` of a preadditive category `C` and
a nilpotent endomorphism `θ` of `x`; a morphism `(x, θ) ⟶ (y, θ')` is an arrow `f : x ⟶ y` with
`θ ≫ f = f ≫ θ'`. Its isomorphisms are the isomorphisms of `C` intertwining the endomorphisms. -/
abbrev NilpotentPair : Type _ :=
  (isNilpotentEndomorphism C).FullSubcategory

namespace NilpotentPair

variable {C}

/-- The nilpotent pair `(x, θ)` of an object `x` and a nilpotent endomorphism `θ` of `x`. -/
@[expose, simps]
def mk (x : C) (θ : End x) (hθ : IsNilpotent θ) : NilpotentPair C :=
  ⟨Endofunctor.Algebra.ofEnd x θ, (isNilpotentEndomorphism_iff _).mpr hθ⟩

/-- An isomorphism `e : x ≅ y` conjugating the nilpotent endomorphism `θ` into `θ'` is an
isomorphism of nilpotent pairs `(x, θ) ≅ (y, θ')`. -/
def isoMk {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : mk x θ hθ ≅ mk y θ' hθ' :=
  ObjectProperty.isoMk _ (Endofunctor.Algebra.ofEndIsoMk e h)

/-- The forward map of `TauCeti.NilpotentPair.isoMk` on carriers is `e.hom`. -/
@[simp]
theorem isoMk_hom_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : (isoMk e hθ hθ' h).hom.hom.f = e.hom :=
  Endofunctor.Algebra.ofEndIsoMk_hom_f e h

/-- The inverse map of `TauCeti.NilpotentPair.isoMk` on carriers is `e.inv`. -/
@[simp]
theorem isoMk_inv_hom_f {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (hθ : IsNilpotent θ)
    (hθ' : IsNilpotent θ') (h : e.conj θ = θ') : (isoMk e hθ hθ' h).inv.hom.f = e.inv :=
  Endofunctor.Algebra.ofEndIsoMk_inv_f e h

variable (C) in
/-- The functor from nilpotent pairs to `C` forgetting the endomorphism. -/
@[expose, simps!]
def forget : NilpotentPair C ⥤ C :=
  (isNilpotentEndomorphism C).ι ⋙ Endofunctor.Algebra.forget (𝟭 C)

end NilpotentPair

/-- **The mass of nilpotent pairs.** For a category `C` with finitely many isomorphism classes and
finite endomorphism sets, the nilpotent pairs have mass `∑_{[x]} #End_nil(x) / #Aut x`, the sum
running over the isomorphism classes of `C`. -/
theorem groupoidMass_nilpotentPair [Finite (_root_.Quotient (isIsomorphicSetoid C))]
    [∀ x : C, Finite (x ⟶ x)] :
    groupoidMass (NilpotentPair C) =
      ∑ᶠ c : _root_.Quotient (isIsomorphicSetoid C),
        (Nat.card {θ : End c.out // IsNilpotent θ} : ℚ) / Nat.card (Aut c.out) := by
  simp [groupoidMass_fullSubcategory_endofunctorAlgebra]

/-- **The unit pair.** If every object of the nonempty category `C` is zero, the only nilpotent
pair is a zero object with its zero endomorphism, up to isomorphism, and it has no nontrivial
automorphisms: the nilpotent pairs have mass `1`. -/
theorem groupoidMass_nilpotentPair_of_isZero [Nonempty C] (h : ∀ x : C, Limits.IsZero x) :
    groupoidMass (NilpotentPair C) = 1 := by
  have : Subsingleton (_root_.Quotient (isIsomorphicSetoid C)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound ⟨(h x).iso (h y)⟩⟩
  have : Unique (_root_.Quotient (isIsomorphicSetoid C)) :=
    ⟨⟨⟦Classical.arbitrary C⟧⟩, fun _ => Subsingleton.elim _ _⟩
  have (x : C) : Subsingleton (x ⟶ x) := ⟨(h x).eq_of_src⟩
  have (x : C) : Subsingleton (End x) := (h x).subsingleton_end
  have (x : C) : Unique {θ : End x // IsNilpotent θ} :=
    ⟨⟨⟨0, .zero⟩⟩, fun _ => Subsingleton.elim _ _⟩
  have (x : C) : Unique (Aut x) := ⟨⟨1⟩, fun _ => Aut.ext (Iso.ext (Subsingleton.elim _ _))⟩
  rw [groupoidMass_nilpotentPair, finsum_unique]
  simp

end Nilpotent

end TauCeti
