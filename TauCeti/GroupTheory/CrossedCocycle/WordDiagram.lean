/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.GroupTheory.FreeGroup.Dense

/-!
# Crossed cocycles and the diagram of finite free groups

Let a group `Γ` act on a group `H`, and let `P` be a class of groups that contains a free group with
at least two generators, for example the free groups of finite rank. A crossed cocycle on `Γ`
restricts to a compatible family of crossed cocycles on the groups in `P` over `Γ`. This file proves
that each compatible family comes from exactly one crossed cocycle on `Γ`.

The consequence is the universal property of the colimit in the free-cocycle presentation of Fargues
and Scholze. Let `T` be a diagram of algebras on the category of the pairs `(n, u : F_n → Γ)`, such
that `T (n, u)` represents the crossed cocycles on `F_n`. Then the colimit of `T` represents the
crossed cocycles on `Γ`. The statement is for a diagram in any category and for the morphisms to one
object, with `H` the group of points of this object.

## Main declarations

* `TauCeti.CrossedCocycle.existsUnique_of_freeGroup`: a compatible family of crossed cocycles comes
  from exactly one crossed cocycle.
* `TauCeti.CrossedCocycle.homEquivOfIsColimit`: a colimit of objects that represent the crossed
  cocycles on free groups represents the crossed cocycles on `Γ`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.3.4 and Proposition VIII.3.5.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CrossedCocycle

variable {P : ObjectProperty GrpCat.{u}} {I : Type*} {F Γ : GrpCat.{u}}
  {H : Type*} [Group H] {α : Γ →* MulAut H}

/-- **A compatible family of crossed cocycles on the groups in `P` over `Γ` comes from exactly one
crossed cocycle on `Γ`**, if `P` contains a free group with at least two generators. -/
theorem existsUnique_of_freeGroup [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
    (c : ∀ u : CostructuredArrow P.ι Γ, CrossedCocycle (α.comp u.hom.hom))
    (hc : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (x : u.left.obj),
      c v (k.left.hom.hom x) = c u x) :
    ∃! d : CrossedCocycle α, ∀ (u : CostructuredArrow P.ι Γ) (x : u.left.obj),
      d (u.hom.hom x) = c u x := by
  obtain ⟨f, hf, huniq⟩ := P.existsUnique_function_of_freeGroup hF b (fun u ↦ ⇑(c u)) hc
  have hmul (g h : Γ) : f (g * h) = f g * α g (f h) := by
    obtain ⟨u, x, y, rfl, rfl⟩ := P.exists_costructuredArrow_hom_eq_and_hom_eq hF b g h
    rw [← map_mul, hf, hf, hf]
    exact (c u).apply_mul x y
  exact ⟨⟨f, hmul⟩, hf, fun d hd ↦ DFunLike.coe_injective (huniq d hd)⟩

/-- **A colimit of cocycle algebras of free groups is the cocycle algebra.** Let `T` be a diagram on
the category of the groups in `P` over `Γ`. Suppose that the morphisms from `T u` to `A` are the
crossed cocycles with values in `H` on the source of `u`, and that the transition morphisms of `T`
restrict the cocycles. Then the morphisms from a colimit of `T` to `A` are the crossed cocycles on
`Γ`. -/
noncomputable def homEquivOfIsColimit [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
    {𝒜 : Type*} [Category* 𝒜] {A : 𝒜} {T : CostructuredArrow P.ι Γ ⥤ 𝒜}
    (e : ∀ u, (T.obj u ⟶ A) ≃ CrossedCocycle (α.comp u.hom.hom))
    (he : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (f : T.obj v ⟶ A) (x : u.left.obj),
      e v f (k.left.hom.hom x) = e u (T.map k ≫ f) x)
    {s : Cocone T} (hs : IsColimit s) : (s.pt ⟶ A) ≃ CrossedCocycle α :=
  .ofBijective (fun f ↦ (existsUnique_of_freeGroup hF b (fun u ↦ e u (s.ι.app u ≫ f))
    fun k x ↦ by rw [he, s.w_assoc]).choose) <| by
    have key (f : s.pt ⟶ A) := (existsUnique_of_freeGroup hF b (fun u ↦ e u (s.ι.app u ≫ f))
      fun k x ↦ by rw [he, s.w_assoc]).choose_spec
    refine ⟨fun f f' h ↦ hs.hom_ext fun u ↦ (e u).injective (CrossedCocycle.ext fun x ↦ ?_),
      fun d ↦ ?_⟩
    · rw [← (key f).1 u x, ← (key f').1 u x]
      exact DFunLike.congr_fun h _
    · let s' : Cocone T := ⟨A, { app u := (e u).symm (d.comap u.hom.hom)
                                 naturality u v k := ?_ }⟩
      · refine ⟨hs.desc s', ((key _).2 d fun u x ↦ ?_).symm⟩
        rw [hs.fac, Equiv.apply_symm_apply, comap_apply]
      · refine Eq.trans ((e u).injective (CrossedCocycle.ext fun x ↦ ?_)) (Category.comp_id _).symm
        rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, comap_apply, comap_apply]
        exact congrArg d (ConcreteCategory.congr_hom (CostructuredArrow.w k) x)

/-- The cocycle of a morphism `f` has on the source of `u` the values of the cocycle of `f` after
the coprojection at `u`. -/
theorem homEquivOfIsColimit_apply [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
    {𝒜 : Type*} [Category* 𝒜] {A : 𝒜} {T : CostructuredArrow P.ι Γ ⥤ 𝒜}
    (e : ∀ u, (T.obj u ⟶ A) ≃ CrossedCocycle (α.comp u.hom.hom))
    (he : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (f : T.obj v ⟶ A) (x : u.left.obj),
      e v f (k.left.hom.hom x) = e u (T.map k ≫ f) x)
    {s : Cocone T} (hs : IsColimit s) (f : s.pt ⟶ A) (u : CostructuredArrow P.ι Γ)
    (x : u.left.obj) :
    homEquivOfIsColimit hF b e he hs f (u.hom.hom x) = e u (s.ι.app u ≫ f) x :=
  (existsUnique_of_freeGroup hF b (fun u ↦ e u (s.ι.app u ≫ f))
    fun k x ↦ by rw [he, s.w_assoc]).choose_spec.1 u x

end TauCeti.CrossedCocycle
