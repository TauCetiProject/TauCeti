/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Subfunctor.Basic

import TauCeti.Algebra.Category.Grp.Preadditive

/-!
# Annihilators of sections of abelian-group-valued functors

For a section `s ∈ N(c)` of a functor `N : C ⥤ AddCommGrpCat`, the maps `f : c ⟶ d` with
`N(f)(s) = 0` form a subfunctor of the corepresentable functor of `c`
(`CategoryTheory.Functor.annihilatorSubfunctor`). The annihilator of `0` is `⊤`; annihilators are
unchanged by negation, contain the intersection of the annihilators of two summands, grow along
maps and are preserved by monomorphisms.

A property `P` of annihilators passes to the kernel of `α : M ⟶ N` once the quotient of `M(c)` by
the sections whose annihilator has `P` factors through `α.app c`
(`CategoryTheory.NatTrans.annihilatorSubfunctor_kernel_of_factor`).

## References

* https://github.com/TauCetiProject/TauCeti/pull/55517 (Zariski excision for relative functor
  cohomology and `IsFiniteLerayHirsch`): `CategoryTheory.Functor.annihilatorSubfunctor` and
  `CategoryTheory.Functor.mem_annihilatorSubfunctor_iff` are adapted from it.
-/

public section

open CategoryTheory

universe w w' v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Applying `(uliftCoyoneda.obj (Opposite.op c)).map f` postcomposes the underlying morphism with
`f`. -/
@[simp]
lemma uliftCoyoneda_obj_map_down {c d d' : C} (f : d ⟶ d')
    (g : (uliftCoyoneda.{w}.obj (Opposite.op c)).obj d) :
    ((uliftCoyoneda.{w}.obj (Opposite.op c)).map f g).down = g.down ≫ f :=
  rfl

namespace Functor

/-- For a section `s ∈ N(c)` of `N : C ⥤ AddCommGrpCat`, the subfunctor of the corepresentable
functor of `c` consisting of the maps `f : c ⟶ d` with `N(f)(s) = 0`. -/
def annihilatorSubfunctor (N : C ⥤ AddCommGrpCat.{w'}) {c : C} (s : N.obj c) :
    Subfunctor (uliftCoyoneda.{w}.obj (Opposite.op c)) where
  obj d := {f | N.map f.down s = 0}
  map {d d'} g f hf := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hf ⊢
    simp [hf]

/-- Membership in `N.annihilatorSubfunctor s`. -/
@[simp]
lemma mem_annihilatorSubfunctor_iff (N : C ⥤ AddCommGrpCat.{w'}) {c : C} (s : N.obj c) {d : C}
    (f : (uliftCoyoneda.{w}.obj (Opposite.op c)).obj d) :
    f ∈ (N.annihilatorSubfunctor s).obj d ↔ N.map f.down s = 0 :=
  Iff.rfl

/-- Every map annihilates the zero section. -/
@[simp]
lemma annihilatorSubfunctor_zero (N : C ⥤ AddCommGrpCat.{w'}) (c : C) :
    N.annihilatorSubfunctor.{w} (0 : N.obj c) = ⊤ := by
  ext d f
  simp only [mem_annihilatorSubfunctor_iff, _root_.map_zero, Subfunctor.top_obj, Set.mem_univ]

/-- The annihilator of a sum contains the intersection of the annihilators. -/
lemma inf_le_annihilatorSubfunctor_add (N : C ⥤ AddCommGrpCat.{w'}) {c : C} (s s' : N.obj c) :
    N.annihilatorSubfunctor.{w} s ⊓ N.annihilatorSubfunctor s' ≤
      N.annihilatorSubfunctor (s + s') :=
  fun _ f hf ↦ by
    rw [mem_annihilatorSubfunctor_iff, _root_.map_add, hf.1, hf.2, add_zero]

/-- A section and its negative have the same annihilator. -/
@[simp]
lemma annihilatorSubfunctor_neg (N : C ⥤ AddCommGrpCat.{w'}) {c : C} (s : N.obj c) :
    N.annihilatorSubfunctor.{w} (-s) = N.annihilatorSubfunctor s := by
  ext d f
  simp only [mem_annihilatorSubfunctor_iff, _root_.map_neg, neg_eq_zero]

/-- Given a predicate `P` on subfunctors of `uliftCoyoneda.{w}.obj (Opposite.op c)` holding for `⊤`
and closed under binary intersection and enlargement, the sections of `N(c)` whose annihilator
subfunctor satisfies `P` form an additive subgroup of `N(c)`. -/
def annihilatorSubgroup (N : C ⥤ AddCommGrpCat.{w'}) (c : C)
    (P : Subfunctor (uliftCoyoneda.{w}.obj (Opposite.op c)) → Prop)
    (htop : P ⊤) (hinf : ∀ ⦃U V⦄, P U → P V → P (U ⊓ V))
    (hmono : ∀ ⦃U V⦄, U ≤ V → P U → P V) : AddSubgroup (N.obj c) where
  carrier := {s | P (N.annihilatorSubfunctor.{w} s)}
  zero_mem' := hmono (annihilatorSubfunctor_zero N c).ge htop
  add_mem' ha hb := hmono (inf_le_annihilatorSubfunctor_add N _ _) (hinf ha hb)
  neg_mem' ha := hmono (annihilatorSubfunctor_neg N _).ge ha

/-- Membership in `N.annihilatorSubgroup c P htop hinf hmono`. -/
@[simp]
lemma mem_annihilatorSubgroup_iff (N : C ⥤ AddCommGrpCat.{w'}) (c : C)
    (P : Subfunctor (uliftCoyoneda.{w}.obj (Opposite.op c)) → Prop)
    (htop : P ⊤) (hinf : ∀ ⦃U V⦄, P U → P V → P (U ⊓ V))
    (hmono : ∀ ⦃U V⦄, U ≤ V → P U → P V) (s : N.obj c) :
    s ∈ N.annihilatorSubgroup c P htop hinf hmono ↔ P (N.annihilatorSubfunctor.{w} s) :=
  Iff.rfl

end Functor

namespace NatTrans

/-- A map `p : N ⟶ N'` can only enlarge annihilators. -/
lemma annihilatorSubfunctor_le_app {N N' : C ⥤ AddCommGrpCat.{w'}} (p : N ⟶ N') {c : C}
    (s : N.obj c) :
    N.annihilatorSubfunctor.{w} s ≤ N'.annihilatorSubfunctor (p.app c s) := fun d f hf ↦ by
  simp only [Functor.mem_annihilatorSubfunctor_iff] at hf ⊢
  rw [← NatTrans.naturality_apply p f.down s, hf, _root_.map_zero]

/-- A monomorphism `p : N ⟶ N'` preserves annihilators. -/
@[simp]
lemma annihilatorSubfunctor_app_of_mono {N N' : C ⥤ AddCommGrpCat.{w'}} (p : N ⟶ N') [Mono p]
    {c : C} (s : N.obj c) :
    N'.annihilatorSubfunctor.{w} (p.app c s) = N.annihilatorSubfunctor s := by
  refine le_antisymm (fun d f hf ↦ ?_) (p.annihilatorSubfunctor_le_app s)
  simp only [Functor.mem_annihilatorSubfunctor_iff] at hf ⊢
  refine (AddCommGrpCat.mono_iff_injective (p.app d)).mp inferInstance ?_
  rw [NatTrans.naturality_apply p f.down s, hf, _root_.map_zero]

open Limits in
/-- Let `H ≤ M(c)` be the sections whose annihilator has the property `P`. If the quotient map
`M(c) ⟶ M(c) ⧸ H` factors through `α.app c` for `α : M ⟶ N`, then the annihilator of every
section of `kernel α` at `c` has `P`. -/
lemma annihilatorSubfunctor_kernel_of_factor {M N : C ⥤ AddCommGrpCat.{w'}} (α : M ⟶ N) {c : C}
    (P : Subfunctor (uliftCoyoneda.{w}.obj (Opposite.op c)) → Prop) {H : AddSubgroup (M.obj c)}
    (hH : ∀ s, s ∈ H ↔ P (M.annihilatorSubfunctor.{w} s))
    {ψ : N.obj c ⟶ AddCommGrpCat.of (M.obj c ⧸ H)}
    (hψ : α.app c ≫ ψ = AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)) (k : (kernel α).obj c) :
    P ((kernel α).annihilatorSubfunctor.{w} k) := by
  have hzero : QuotientAddGroup.mk' H ((kernel.ι α).app c k) = 0 := by
    rw [← AddCommGrpCat.ofHom_apply, ← hψ, ConcreteCategory.comp_apply,
      NatTrans.app_apply_eq_zero_of_comp_eq_zero (kernel.condition α) c k, map_zero]
  rw [← (kernel.ι α).annihilatorSubfunctor_app_of_mono k]
  exact (hH _).1 ((QuotientAddGroup.eq_zero_iff _).1 hzero)

end NatTrans

end CategoryTheory
