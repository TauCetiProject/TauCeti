/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Closed
public import TauCeti.Algebra.Category.HopfModuleCat.Frobenius
public import TauCeti.Algebra.Category.HopfModuleCat.Projective
import Mathlib.RingTheory.Finiteness.Small

/-!
# Injective and projective internal Homs

Let `H` be a Hopf algebra over a field `k` with bijective antipode. The internal Hom
`Hom_k(M, N)` of the category `HopfModuleCat k H` of all left `H`-modules carries Qi's action
`(h • f)(m) = ∑ h₂ • f(S⁻¹(h₁) • m)` and is right adjoint to `M ⊗ -`
(`TauCeti.HopfModuleCat.ihomAdjunction`). This file shows that internal Homs with a projective
argument on either side are projective when `H` is finite-dimensional, which is Qi's Lemma 2.3.

* Since `M ⊗ -` preserves monomorphisms, its right adjoint `Hom_k(M, -)` preserves injective
  objects, so `Hom_k(M, I)` is injective whenever `I` is
  (`TauCeti.HopfModuleCat.injective_ihom_obj_right`). This needs no finiteness.
* For finite-dimensional `H`, the module `P ⊗ X` is projective, hence injective, for every
  projective `P`, so `P ◁ f` is a split monomorphism for every monomorphism `f`. Through the
  adjunction this makes `Hom_k(P, M)` injective for every `M`
  (`TauCeti.HopfModuleCat.injective_ihom_obj_left`).
* For finite-dimensional `H` projective and injective modules coincide
  (`TauCeti.HopfModuleCat.projective_iff_injective`), so `Hom_k(M, P)` and `Hom_k(P, M)` are
  projective whenever `P` is (`TauCeti.HopfModuleCat.projective_ihom_obj_right`,
  `TauCeti.HopfModuleCat.projective_ihom_obj_left`).

Consequently the morphisms factoring through a projective module are preserved by the internal
Hom in each variable (`TauCeti.HopfModuleCat.factorsThrough_ihom_map`,
`TauCeti.HopfModuleCat.factorsThrough_pre_app`). This is what the internal Hom needs in order to
pass to the stable module category, as the tensor product does through
`TauCeti.HopfModuleCat.projectiveIdeal`.

## Main declarations

* `TauCeti.HopfModuleCat.injective_ihom_obj_right`: `Hom_k(M, I)` is injective for injective `I`.
* `TauCeti.HopfModuleCat.injective_ihom_obj_left`: for finite-dimensional `H`, `Hom_k(P, M)` is
  injective for projective `P`.
* `TauCeti.HopfModuleCat.projective_ihom_obj_right`,
  `TauCeti.HopfModuleCat.projective_ihom_obj_left`: for finite-dimensional `H`, `Hom_k(M, P)` and
  `Hom_k(P, M)` are projective for projective `P`.
* `TauCeti.HopfModuleCat.factorsThrough_ihom_map`, `TauCeti.HopfModuleCat.factorsThrough_pre_app`:
  postcomposition and precomposition with a morphism factoring through a projective module factor
  through a projective module.

## References

* Y. Qi, *Hopfological algebra*, Compos. Math. 150 (2014), Lemma 2.3.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.HopfModuleCat

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  {hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)}

/-- The internal Hom `Hom_k(M, I)` into an injective module `I` is injective. -/
instance injective_ihom_obj_right (M I : HopfModuleCat k H) [Injective I] :
    Injective ((ihom hS M).obj I) :=
  (ihomAdjunction hS M).map_injective I ‹_›

variable [FiniteDimensional k H]

/-- Over a finite-dimensional Hopf algebra, the internal Hom `Hom_k(P, M)` out of a projective
module `P` is injective. -/
instance injective_ihom_obj_left (P M : HopfModuleCat k H) [Projective P] :
    Injective ((ihom hS P).obj M) where
  factors {X Y} g f _ := by
    have : Small.{u} H := Module.Finite.small k H
    -- `P ⊗ X` is projective, hence injective, so the monomorphism `P ◁ f` has a retraction `r`;
    -- the uncurried form of `g` then extends along `P ◁ f` as `r` followed by it.
    have : Injective (P ⊗ X) := (projective_iff_injective _).1 (projective_tensorObj_left P X)
    have : Mono (P ◁ f) := (tensorLeft P).map_mono f
    let adj := ihomAdjunction hS P
    refine ⟨adj.homEquiv _ _ (Injective.factorThru (𝟙 _) (P ◁ f) ≫ (adj.homEquiv _ _).symm g), ?_⟩
    rw [← adj.homEquiv_naturality_left]
    simp [adj]

/-- Over a finite-dimensional Hopf algebra, the internal Hom `Hom_k(M, P)` into a projective
module `P` is projective. -/
instance projective_ihom_obj_right (M P : HopfModuleCat k H) [Projective P] :
    Projective ((ihom hS M).obj P) :=
  have := (projective_iff_injective P).1 ‹_›
  (projective_iff_injective _).2 (injective_ihom_obj_right M P)

/-- Over a finite-dimensional Hopf algebra, the internal Hom `Hom_k(P, M)` out of a projective
module `P` is projective. -/
instance projective_ihom_obj_left (P M : HopfModuleCat k H) [Projective P] :
    Projective ((ihom hS P).obj M) :=
  (projective_iff_injective _).2 (injective_ihom_obj_left P M)

/-- Over a finite-dimensional Hopf algebra, postcomposing with a morphism that factors through a
projective module gives a morphism of internal Homs that factors through a projective module. -/
theorem factorsThrough_ihom_map (M : HopfModuleCat k H) {N N' : HopfModuleCat k H} {g : N ⟶ N'}
    (hg : (isProjective _).FactorsThrough g) :
    (isProjective _).FactorsThrough ((ihom hS M).map g) := by
  obtain ⟨Q, hQ, i, p, rfl⟩ := (ObjectProperty.factorsThrough_iff _ _).1 hg
  rw [Functor.map_comp]
  exact ObjectProperty.factorsThrough_comp _ (projective_ihom_obj_right M Q) _ _

/-- Over a finite-dimensional Hopf algebra, precomposing with a morphism that factors through a
projective module gives a morphism of internal Homs that factors through a projective module. -/
theorem factorsThrough_pre_app {M M' : HopfModuleCat k H} {f : M' ⟶ M}
    (hf : (isProjective _).FactorsThrough f) (N : HopfModuleCat k H) :
    letI := monoidalClosed hS
    (isProjective _).FactorsThrough ((MonoidalClosed.pre f).app N) := by
  let := monoidalClosed hS
  obtain ⟨Q, hQ, i, p, rfl⟩ := (ObjectProperty.factorsThrough_iff _ _).1 hf
  rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  -- The internal Hom of `monoidalClosed hS` is `ihom hS` by definition (`monoidalClosed_ihom`).
  exact ObjectProperty.factorsThrough_comp _ (projective_ihom_obj_left (hS := hS) Q N) _ _

end TauCeti.HopfModuleCat
