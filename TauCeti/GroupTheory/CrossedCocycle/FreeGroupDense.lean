/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Crossed cocycles and homomorphisms are determined on free groups of rank two

Let a group `Γ` act on a group `H` through `α`. A crossed cocycle `c : Γ → H` gives a crossed
cocycle `c ∘ u` on the free group with two generators for each homomorphism `u` from this free
group to `Γ`. These cocycles are compatible: an endomorphism `e` of the free group takes the
cocycle of `u` to the cocycle of `u ∘ e`. This file proves the converse. Each compatible family
comes from exactly one crossed cocycle on `Γ`. Two generators are sufficient, because the cocycle
law compares the values at two elements of `Γ` and at their product.

For the trivial action, this says that the free group of rank two is dense in the category of
groups: each group is the colimit of the free groups of rank two over it. The same holds for each
full subcategory that contains this free group, for example for all free groups of finite rank.

Fargues and Scholze present the space of Langlands parameters by the free groups of finite rank over
a discrete group. The result here is the statement on points: a cocycle on the group is a compatible
family of cocycles on the free groups.

## Main declarations

* `TauCeti.CrossedCocycle.existsUnique_of_freeGroup`: a compatible family of crossed cocycles comes
  from exactly one crossed cocycle.
* `TauCeti.existsUnique_monoidHom_of_freeGroup`: the same statement for homomorphisms.
* `TauCeti.GrpCat.isDense_ι_of_freeGroup`: a full subcategory of the category of groups that
  contains the free group of rank two is dense.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.3.4 and Proposition VIII.3.5.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

variable {Γ H : Type*} [Group Γ] [Group H]

/-- **A compatible family of crossed cocycles on the free groups of rank two over `Γ` comes from
exactly one crossed cocycle on `Γ`.** The compatibility is with the endomorphisms of the free
group. -/
theorem CrossedCocycle.existsUnique_of_freeGroup {α : Γ →* MulAut H}
    (c : ∀ u : FreeGroup (Fin 2) →* Γ, CrossedCocycle (α.comp u))
    (hc : ∀ (u : FreeGroup (Fin 2) →* Γ) (e : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
      (x : FreeGroup (Fin 2)), c (u.comp e) x = c u (e x)) :
    ∃! d : CrossedCocycle α, ∀ (u : FreeGroup (Fin 2) →* Γ) (x : FreeGroup (Fin 2)),
      d (u x) = c u x := by
  let f (g : Γ) : H := c (FreeGroup.lift ![g, 1]) (.of 0)
  have hf (u : FreeGroup (Fin 2) →* Γ) (x : FreeGroup (Fin 2)) : f (u x) = c u x := by
    have h : FreeGroup.lift ![u x, 1] = u.comp (FreeGroup.lift ![x, 1]) := by
      ext i
      fin_cases i <;> simp
    have h' (v : FreeGroup (Fin 2) →* Γ) (e : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
        (hv : v = u.comp e) : c v (.of 0) = c u (e (.of 0)) := by
      subst hv
      exact hc u e _
    simpa using h' _ _ h
  refine ⟨⟨f, fun g h ↦ ?_⟩, hf, fun d hd ↦ CrossedCocycle.ext fun g ↦ ?_⟩
  · have key := (c (FreeGroup.lift ![g, h])).apply_mul (.of 0) (.of 1)
    simpa [← hf] using key
  · simpa using hd (FreeGroup.lift ![g, 1]) (.of 0)

/-- **A compatible family of homomorphisms on the free groups of rank two over `Γ` comes from
exactly one homomorphism on `Γ`.** -/
theorem existsUnique_monoidHom_of_freeGroup
    (c : (FreeGroup (Fin 2) →* Γ) → (FreeGroup (Fin 2) →* H))
    (hc : ∀ (u : FreeGroup (Fin 2) →* Γ) (e : FreeGroup (Fin 2) →* FreeGroup (Fin 2)),
      c (u.comp e) = (c u).comp e) :
    ∃! d : Γ →* H, ∀ u : FreeGroup (Fin 2) →* Γ, d.comp u = c u := by
  let c' (u : FreeGroup (Fin 2) →* Γ) : CrossedCocycle ((1 : Γ →* MulAut H).comp u) :=
    .ofMonoidHom (c u) (by simp)
  have hc' (u : FreeGroup (Fin 2) →* Γ) (x : FreeGroup (Fin 2)) : c' u x = c u x :=
    CrossedCocycle.ofMonoidHom_apply _ _ _
  obtain ⟨d, hd, huniq⟩ := CrossedCocycle.existsUnique_of_freeGroup c' fun u e x ↦ by
    rw [hc', hc', hc, MonoidHom.comp_apply]
  refine ⟨CrossedCocycle.equivMonoidHom d, fun u ↦ MonoidHom.ext fun x ↦ ?_, fun d' hd' ↦ ?_⟩
  · simpa [hc'] using hd u x
  · rw [← Equiv.symm_apply_eq]
    exact huniq _ fun u x ↦ by simpa [hc'] using DFunLike.congr_fun (hd' u) x

/-- **The free group of rank two is dense in the category of groups.** Let `P` be a full subcategory
that contains a free group of rank two. Then each group is the colimit of the groups in `P` over
it. -/
theorem GrpCat.isDense_ι_of_freeGroup (P : ObjectProperty GrpCat.{u}) {F : GrpCat.{u}} (hF : P F)
    (b : FreeGroup (Fin 2) ≃* F) : P.ι.IsDense where
  isDenseAt Y := by
    let F' : P.FullSubcategory := ⟨F, hF⟩
    let obj (u : FreeGroup (Fin 2) →* Y) : CostructuredArrow P.ι Y :=
      CostructuredArrow.mk (Y := F') (GrpCat.ofHom (u.comp b.symm.toMonoidHom) : P.ι.obj F' ⟶ Y)
    have key (s : Cocone (CostructuredArrow.proj P.ι Y ⋙ P.ι)) :
        ∃! d : Y →* s.pt, ∀ u : FreeGroup (Fin 2) →* Y,
          d.comp u = (s.ι.app (obj u)).hom.comp b.toMonoidHom := by
      refine existsUnique_monoidHom_of_freeGroup _ fun u e ↦ ?_
      let k : obj (u.comp e) ⟶ obj u := CostructuredArrow.homMk
        (ObjectProperty.homMk (GrpCat.ofHom ((b.toMonoidHom.comp e).comp b.symm.toMonoidHom)))
        (by ext x; simp [obj, F'])
      refine MonoidHom.ext fun x ↦ ?_
      have h := congr($(s.w k).hom (b x))
      simpa [k] using h.symm
    refine ⟨{ desc s := GrpCat.ofHom (key s).choose, fac s j := ?_, uniq s m hm := ?_ }⟩
    · ext g
      let w : FreeGroup (Fin 2) →* P.ι.obj j.left := FreeGroup.lift ![g, 1]
      let k : obj (j.hom.hom.comp w) ⟶ j := CostructuredArrow.homMk
        (ObjectProperty.homMk (GrpCat.ofHom (w.comp b.symm.toMonoidHom)))
        (by ext x; simp [obj, F'])
      have h₁ := DFunLike.congr_fun ((key s).choose_spec.1 (j.hom.hom.comp w)) (.of 0)
      have h₂ := congr($(s.w k).hom (b (.of 0)))
      simp [k, w] at h₁ h₂
      simpa [h₂] using h₁
    · refine GrpCat.hom_ext ((key s).choose_spec.2 m.hom fun u ↦ ?_)
      refine MonoidHom.ext fun x ↦ ?_
      have h := congr($(hm (obj u)).hom (b x))
      simpa [obj] using h

end TauCeti
