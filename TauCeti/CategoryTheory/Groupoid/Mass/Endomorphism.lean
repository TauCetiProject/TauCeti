/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.CategoryTheory.Conj
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Endomorphism
import TauCeti.GroupTheory.GroupAction.Orbit.Card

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
coherent sheaves of a fixed rank and degree (possibly cut down by a condition on slopes), this is
the weighted count of sheaves with a nilpotent endomorphism with which Schiffmann counts
absolutely indecomposable vector bundles: the ratio `#End_nil(x) / #Aut x` is then evaluated
summand by summand through the Krull–Schmidt decomposition and the Fine–Herstein count of nilpotent
matrices over a finite field. The functor forgetting the endomorphism is
`(isNilpotentEndomorphism C).ι ⋙ Endofunctor.Algebra.forget (𝟭 C)`. When every object of `C` is
zero, as for the coherent sheaves of rank and degree zero, the only nilpotent pair is a zero object
with its zero endomorphism, and the mass is `1`
(`TauCeti.groupoidMass_nilpotentPair_of_isZero`); this is the constant term of the generating
series of nilpotent-pair masses.

For `C` the finite-dimensional vector spaces of a fixed dimension over a finite field, the mass is
the orbit mass of the general linear group on nilpotent endomorphisms computed in
`TauCeti.nilpotentMass_eq`.

## Main definitions

* `TauCeti.isNilpotentEndomorphism C`: the property of a pair `(x, θ)` that `θ` is nilpotent.
* `TauCeti.NilpotentPair C`: the category of nilpotent pairs.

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

section Conjugation

/-- The automorphisms of `x` act on its endomorphisms by conjugation, `e • θ = e θ e⁻¹`. Two
pairs on `x` are isomorphic exactly when their endomorphisms lie in one orbit. -/
@[instance_reducible]
private def conjMulAction (x : C) : MulAction (Aut x) (End x) where
  smul e θ := e.asIso.conj θ
  one_smul θ := Iso.refl_conj θ
  mul_smul e f θ := Iso.trans_conj f.asIso e.asIso θ

attribute [local instance] conjMulAction

private theorem conj_smul_def {x : C} (e : Aut x) (θ : End x) : e • θ = e.asIso.conj θ :=
  (rfl)

/-- The pair `(x, θ)` as an object of `Endofunctor.Algebra (𝟭 C)`. -/
private abbrev pair (x : C) (θ : End x) : Endofunctor.Algebra (𝟭 C) := ⟨x, θ.asHom⟩

/-- An isomorphism `e : x ≅ y` conjugating `θ` into `θ'` is an isomorphism of pairs. -/
private def pairIsoOfConj {x y : C} (e : x ≅ y) {θ : End x} {θ' : End y} (h : e.conj θ = θ') :
    pair x θ ≅ pair y θ' :=
  Endofunctor.Algebra.isoMk e (by subst h; simp [Iso.conj_apply_asHom])

/-- The isomorphism of underlying objects of an isomorphism of pairs. -/
private abbrev carrierIso {A B : Endofunctor.Algebra (𝟭 C)} (e : A ≅ B) : A.a ≅ B.a :=
  (Endofunctor.Algebra.forget _).mapIso e

/-- An isomorphism of pairs conjugates one endomorphism into the other. -/
private theorem conj_str_of_iso {A B : Endofunctor.Algebra (𝟭 C)} (e : A ≅ B) :
    (carrierIso e).conj (End.of A.str) = End.of B.str := by
  ext
  rw [Iso.conj_apply_asHom, Iso.inv_comp_eq]
  exact e.hom.h.symm

/-- The automorphisms of a pair `(x, θ)` are the automorphisms of `x` commuting with `θ`. -/
private def autPairEquivStabilizer (x : C) (θ : End x) :
    Aut (pair x θ) ≃ stabilizer (Aut x) θ where
  toFun a := ⟨.of (carrierIso a.asIso), conj_str_of_iso a.asIso⟩
  invFun e := .of (pairIsoOfConj e.val.asIso e.property)
  left_inv a := by
    ext1; ext1
    -- The underlying arrow of `Endofunctor.Algebra.isoMk e _` is `e.hom` by definition.
    exact Endofunctor.Algebra.Hom.ext rfl
  right_inv e := by ext; simp [pairIsoOfConj]

end Conjugation

section Mass

attribute [local instance] conjMulAction

variable (P : ObjectProperty (Endofunctor.Algebra (𝟭 C))) [P.IsClosedUnderIsomorphisms]

/-- The endomorphisms `θ` of `x` for which the pair `(x, θ)` satisfies `P`, a set stable under
conjugation by `Aut x`. -/
private def propSubMulAction (x : C) : SubMulAction (Aut x) (End x) where
  carrier := {θ | P ⟨x, θ.asHom⟩}
  smul_mem' e _ hθ := P.prop_of_iso (pairIsoOfConj e.asIso rfl) hθ

/-- The pair on the chosen representative of an isomorphism class `c` of `C` whose endomorphism
is the chosen representative of an orbit of `Aut c.out`. -/
private noncomputable def pairOfOrbit (i : Σ c : _root_.Quotient (isIsomorphicSetoid C),
    orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out)) : P.FullSubcategory :=
  ⟨pair i.fst.out i.snd.out.val, i.snd.out.property⟩

/-- Each isomorphism class of pairs lies over one class `c` of `C`, and the classes over `c` are
the orbits of `Aut c.out` on the endomorphisms of `c.out` satisfying `P`. -/
private theorem bijective_mk_pairOfOrbit : Bijective fun i =>
    (⟦pairOfOrbit P i⟧ : _root_.Quotient (isIsomorphicSetoid P.FullSubcategory)) := by
  refine ⟨fun ⟨c, ω⟩ ⟨c', ω'⟩ h => ?_, fun q => ?_⟩
  · obtain ⟨e⟩ := _root_.Quotient.exact h
    let e' := P.ι.mapIso e
    obtain rfl : c = c' := _root_.Quotient.out_equiv_out.mp ⟨carrierIso e'⟩
    have hω : ω = ω' := by
      refine _root_.Quotient.out_equiv_out.mp (orbitRel_apply.mpr (mem_orbit_iff.mpr
        ⟨.of (carrierIso e'.symm), Subtype.ext ?_⟩))
      exact conj_str_of_iso e'.symm
    rw [hω]
  · induction q using _root_.Quotient.inductionOn with
    | h A =>
      let c : _root_.Quotient (isIsomorphicSetoid C) := ⟦A.obj.a⟧
      let i : c.out ≅ A.obj.a := (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) A.obj.a).some
      let θ : propSubMulAction P c.out := ⟨i.symm.conj (End.of A.obj.str),
        P.prop_of_iso (pairIsoOfConj i.symm rfl) A.property⟩
      let ω : orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out) := ⟦θ⟧
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
        (_root_.Quotient.exact (_root_.Quotient.out_eq ω)))
      have ha' : a.asIso.conj θ.val = ω.out.val := congrArg Subtype.val ha
      have e : pair c.out ω.out.val ≅ pair A.obj.a (End.of A.obj.str) :=
        pairIsoOfConj (a.asIso.symm ≪≫ i) (by
          rw [Iso.trans_conj, ← ha', Iso.symm_self_conj]
          exact i.self_symm_conj _)
      exact ⟨⟨c, ω⟩, _root_.Quotient.sound ⟨P.fullyFaithfulι.preimageIso e⟩⟩

/-- **The mass of pairs with a property.** For a property `P` of pairs `(x, θ)` of an object of
`C` and an endomorphism, closed under isomorphism, the full subcategory of pairs satisfying `P`
has mass `∑_{[x]} #{θ : End x | P (x, θ)} / #Aut x`, the sum running over the isomorphism classes
of `C`. Each isomorphism class `[x]` contributes the action-groupoid mass of `Aut x` acting by
conjugation on these endomorphisms. -/
theorem groupoidMass_fullSubcategory_endofunctorAlgebra
    [Finite (_root_.Quotient (isIsomorphicSetoid C))] [∀ x : C, Finite (x ⟶ x)] :
    groupoidMass P.FullSubcategory =
      ∑ᶠ c : _root_.Quotient (isIsomorphicSetoid C),
        (Nat.card {θ : End c.out // P ⟨c.out, θ.asHom⟩} : ℚ) / Nat.card (Aut c.out) := by
  rw [groupoidMass_eq_finsum _ (bijective_mk_pairOfOrbit P)]
  have := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid C))
  have (x : C) : Finite (End x) := .of_equiv _ End.homEquiv.symm
  have (x : C) : Fintype (propSubMulAction P x) := Fintype.ofFinite _
  have (x : C) : Fintype (orbitRel.Quotient (Aut x) (propSubMulAction P x)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  -- Orbit–stabilizer: `∑_{orbits} 1 / #Stab = #{θ | P (x, θ)} / #Aut x`.
  have h := inv_natCard_mul_sum_eq_sum_quotient (G := Aut c.out) (X := propSubMulAction P c.out)
    (K := ℚ) (fun _ => 1) fun _ _ => rfl
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hcard : Nat.card {θ : End c.out // P ⟨c.out, θ.asHom⟩} =
      Fintype.card (propSubMulAction P c.out) :=
    Nat.card_eq_fintype_card (α := propSubMulAction P c.out)
  rw [div_eq_inv_mul, hcard, h]
  refine Finset.sum_congr rfl fun ω _ => congrArg (fun n : ℕ => (n : ℚ)⁻¹) ?_
  rw [← P.fullyFaithfulι.natCard_aut_obj, SubMulAction.stabilizer_of_subMul]
  exact Nat.card_congr (autPairEquivStabilizer c.out ω.out.val)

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
    ⟨n, by rw [← conj_str_of_iso e, ← Iso.conj_pow, hn]; ext; simp⟩

/-- The category of **nilpotent pairs** `(x, θ)` of an object `x` of a preadditive category `C` and
a nilpotent endomorphism `θ` of `x`; a morphism `(x, θ) ⟶ (y, θ')` is an arrow `f : x ⟶ y` with
`θ ≫ f = f ≫ θ'`. Its isomorphisms are the isomorphisms of `C` intertwining the endomorphisms. -/
abbrev NilpotentPair : Type _ :=
  (isNilpotentEndomorphism C).FullSubcategory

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
