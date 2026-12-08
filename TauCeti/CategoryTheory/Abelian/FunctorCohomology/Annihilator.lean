/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Annihilators of sections of abelian-group-valued functors

For a section `s ∈ N(c)` of a functor `N : C ⥤ AddCommGrpCat`, the maps `f : c ⟶ d` with
`N(f)(s) = 0` form a subfunctor of the corepresentable functor of `c`
(`CategoryTheory.Functor.annihilatorSubfunctor`). Annihilators contain `⊤` at `0`, are unchanged
by negation, contain the intersection of the annihilators of two summands, grow along maps and are
preserved by monomorphisms.

In the relative free abelian functor `ℤ[Y] / ℤ[U]` of a subfunctor `U` of `Y`, points of `U`
vanish (`CategoryTheory.Subfunctor.cokernel_π_free_app_freeMk_of_mem`), so the class of a point
`y ∈ Y(d)` is annihilated by every map moving `y` into `U`
(`CategoryTheory.Subfunctor.preimage_le_annihilatorSubfunctor_cokernel`).

## References

* https://github.com/TauCetiProject/TauCeti/pull/55517 (open; Zariski excision for relative
  functor cohomology and `IsFiniteLerayHirsch`) defines
  `CategoryTheory.Functor.annihilatorSubfunctor`,
  `CategoryTheory.Functor.mem_annihilatorSubfunctor_iff` and
  `CategoryTheory.Subfunctor.cokernel_π_free_app_freeMk_of_mem` with the same statements; they are
  taken from there.
-/

public section

open CategoryTheory Limits

universe w w' v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Functor

/-- For a section `s ∈ N(c)` of `N : C ⥤ AddCommGrpCat`, the subfunctor of the corepresentable
functor of `c` consisting of the maps `f : c ⟶ d` with `N(f)(s) = 0`. -/
def annihilatorSubfunctor (N : C ⥤ AddCommGrpCat.{w'}) {c : C} (s : N.obj c) :
    Subfunctor (uliftCoyoneda.{w}.obj (Opposite.op c)) where
  obj d := {f | N.map f.down s = 0}
  map {d d'} g f hf := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hf ⊢
    -- the corepresentable functor sends `f` to `f ≫ g`
    rw [show ((uliftCoyoneda.{w}.obj (Opposite.op c)).map g f).down = f.down ≫ g from rfl,
      Functor.map_comp, ConcreteCategory.comp_apply, hf, _root_.map_zero]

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

/-- A map `p : N ⟶ N'` can only enlarge annihilators. -/
lemma annihilatorSubfunctor_le_app {N N' : C ⥤ AddCommGrpCat.{w'}} (p : N ⟶ N') {c : C}
    (s : N.obj c) :
    N.annihilatorSubfunctor.{w} s ≤ N'.annihilatorSubfunctor (p.app c s) := fun d f hf ↦ by
  simp only [mem_annihilatorSubfunctor_iff] at hf ⊢
  rw [← NatTrans.naturality_apply p f.down s, hf, _root_.map_zero]

/-- A monomorphism `p : N ⟶ N'` preserves annihilators. -/
lemma annihilatorSubfunctor_app_of_mono {N N' : C ⥤ AddCommGrpCat.{w'}} (p : N ⟶ N') [Mono p]
    {c : C} (s : N.obj c) :
    N'.annihilatorSubfunctor.{w} (p.app c s) = N.annihilatorSubfunctor s := by
  refine le_antisymm (fun d f hf ↦ ?_) (annihilatorSubfunctor_le_app p s)
  simp only [mem_annihilatorSubfunctor_iff] at hf ⊢
  refine (AddCommGrpCat.mono_iff_injective (p.app d)).mp inferInstance ?_
  rw [NatTrans.naturality_apply p f.down s, hf, _root_.map_zero]

end Functor

namespace Subfunctor

/-- In the relative free abelian functor `ℤ[Y] / ℤ[U]`, the class of a point of `U` vanishes. -/
lemma cokernel_π_free_app_freeMk_of_mem {Y : C ⥤ Type w} (U : Subfunctor Y) {d : C}
    {y : Y.obj d} (hy : y ∈ U.obj d) :
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
      (AddCommGrpCat.freeMk y) = 0 := by
  have hcond := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk ⟨y, hy⟩))
    (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
    Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply] at hcond
  rw [AddCommGrpCat.free_map_apply] at hcond
  simpa only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using hcond

/-- In `ℤ[Y] / ℤ[U]`, the class of a point `y ∈ Y(d)` is killed by every map `g : d ⟶ e` that moves
`y` into `U`. -/
lemma preimage_le_annihilatorSubfunctor_cokernel {Y : C ⥤ Type (max v w)} (U : Subfunctor Y)
    {d : C} (y : Y.obj d) :
    U.preimage (uliftCoyonedaEquiv.{w}.symm y) ≤
      (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).annihilatorSubfunctor
        ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app d
          (AddCommGrpCat.freeMk y)) := fun e g hg ↦ by
  rw [Functor.mem_annihilatorSubfunctor_iff, ← NatTrans.naturality_apply, Functor.comp_map,
    AddCommGrpCat.free_map_apply]
  exact U.cokernel_π_free_app_freeMk_of_mem hg

end Subfunctor

end CategoryTheory
