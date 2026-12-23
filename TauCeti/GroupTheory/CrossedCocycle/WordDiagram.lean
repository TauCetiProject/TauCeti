/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.Algebra.Category.Grp.Dense

/-!
# Crossed cocycles and the diagram of finite free groups

Let a group `Γ` act on a group `H`, and let `P` be a class of groups that contains a free group with
at least two generators, for example the free groups of finite rank. A crossed cocycle on `Γ`
restricts to a compatible family of crossed cocycles on the groups in `P` over `Γ`. This file proves
that each compatible family comes from exactly one crossed cocycle on `Γ`.

The consequence is a statement on the morphisms from a colimit to one fixed object `A`. Let `T` be a
diagram in any category on the groups in `P` over `Γ`. Suppose that the morphisms from `T u` to `A`
are the crossed cocycles with values in `H` on the source of `u`, and that the transition morphisms
of `T` restrict the cocycles along the homomorphisms over `Γ`. Then the morphisms from the colimit
of `T` to `A` are the crossed cocycles on `Γ` with values in `H`.

The intended application is the free-cocycle presentation of Fargues and Scholze. There `T` is the
diagram of the algebras that represent the crossed cocycles on free groups of finite rank, and `H`
is the group of points in `A` of the dual group. This file does not construct that diagram.

Given a morphism `g : A ⟶ B` and a `Γ`-equivariant homomorphism `φ : H →* K`, suppose the
stagewise equivalences satisfy `e' u (f ≫ g) = φ ∘ e u f` on points. The comparison on the
colimit satisfies the same compatibility. This gives functoriality of the classified cocycle
in the coefficients, as needed for the free-cocycle presentation.

## Main declarations

* `TauCeti.CrossedCocycle.existsUnique_of_freeGroup`: a compatible family of crossed cocycles comes
  from exactly one crossed cocycle.
* `TauCeti.CrossedCocycle.homEquivOfIsColimit`: for a fixed object `A`, the morphisms from the
  colimit to `A` are the crossed cocycles on `Γ`, if the morphisms from each `T u` to `A` are the
  crossed cocycles on the source of `u`, compatibly with the transition morphisms.
* `TauCeti.CrossedCocycle.homEquivOfIsColimit_naturality` and
  `TauCeti.CrossedCocycle.homEquivOfIsColimit_naturality_symm`: if the stagewise equivalences
  respect `g : A ⟶ B` and the equivariant map `φ : H →* K`, the cocycle of `f ≫ g` is the image
  under `φ` of the cocycle of `f`. The inverse comparison satisfies the corresponding identity.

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

/-- **The morphisms from a colimit to a fixed object are the crossed cocycles on `Γ`.** Let `T` be a
diagram on the category of the groups in `P` over `Γ`. Suppose that the morphisms from `T u` to `A`
are the crossed cocycles with values in `H` on the source of `u`, and that the transition morphisms
of `T` restrict the cocycles. Then the morphisms from a colimit of `T` to `A` are the crossed
cocycles on `Γ`. -/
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
the coprojection at `u`. This is not a `simp` lemma: its left side is not in normal form, because
`simp` rewrites the type of `u.hom.hom` with `ObjectProperty.ι_obj`. -/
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

/-- The morphism of a cocycle `d`, after the coprojection at `u`, is the morphism of the restriction
of `d` to the source of `u`. -/
@[simp]
theorem ι_app_comp_homEquivOfIsColimit_symm [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
    {𝒜 : Type*} [Category* 𝒜] {A : 𝒜} {T : CostructuredArrow P.ι Γ ⥤ 𝒜}
    (e : ∀ u, (T.obj u ⟶ A) ≃ CrossedCocycle (α.comp u.hom.hom))
    (he : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (f : T.obj v ⟶ A) (x : u.left.obj),
      e v f (k.left.hom.hom x) = e u (T.map k ≫ f) x)
    {s : Cocone T} (hs : IsColimit s) (d : CrossedCocycle α) (u : CostructuredArrow P.ι Γ) :
    s.ι.app u ≫ (homEquivOfIsColimit hF b e he hs).symm d = (e u).symm (d.comap u.hom.hom) := by
  refine (e u).injective (CrossedCocycle.ext fun x ↦ ?_)
  rw [← homEquivOfIsColimit_apply hF b e he hs, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    comap_apply]

variable {K : Type*} [Group K] {β : Γ →* MulAut K}
  [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
  {𝒜 : Type*} [Category* 𝒜] {A B : 𝒜} {T : CostructuredArrow P.ι Γ ⥤ 𝒜}
  (e : ∀ u, (T.obj u ⟶ A) ≃ CrossedCocycle (α.comp u.hom.hom))
  (he : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (f : T.obj v ⟶ A) (x : u.left.obj),
    e v f (k.left.hom.hom x) = e u (T.map k ≫ f) x)
  (e' : ∀ u, (T.obj u ⟶ B) ≃ CrossedCocycle (β.comp u.hom.hom))
  (he' : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (f : T.obj v ⟶ B) (x : u.left.obj),
    e' v f (k.left.hom.hom x) = e' u (T.map k ≫ f) x)
  {s : Cocone T} (hs : IsColimit s) (g : A ⟶ B) (φ : H →* K)
  (hφ : ∀ γ x, φ (α γ x) = β γ (φ x))
  (hg : ∀ u (f : T.obj u ⟶ A) (x : u.left.obj), e' u (f ≫ g) x = φ (e u f x))

include hg in
/-- If the stagewise equivalences are compatible with `g` and `φ`, then the morphism classifying
`d.map φ hφ` is the morphism classifying `d` composed with `g`. -/
theorem homEquivOfIsColimit_naturality_symm (d : CrossedCocycle α) :
    (homEquivOfIsColimit hF b e' he' hs).symm (d.map φ hφ) =
      (homEquivOfIsColimit hF b e he hs).symm d ≫ g := by
  refine hs.hom_ext fun u ↦ (e' u).injective (CrossedCocycle.ext fun x ↦ ?_)
  rw [← Category.assoc, ι_app_comp_homEquivOfIsColimit_symm,
    ι_app_comp_homEquivOfIsColimit_symm, hg, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, comap_apply, comap_apply, map_apply]

include hg in
/-- If the stagewise equivalences send `f ≫ g` to the image under the equivariant map `φ` of the
cocycle of `f`, then the cocycle of `f ≫ g` on the colimit is `(cocycle of f).map φ`. -/
theorem homEquivOfIsColimit_naturality (f : s.pt ⟶ A) :
    homEquivOfIsColimit hF b e' he' hs (f ≫ g) =
      (homEquivOfIsColimit hF b e he hs f).map φ hφ := by
  apply (homEquivOfIsColimit hF b e' he' hs).symm.injective
  rw [Equiv.symm_apply_apply,
    homEquivOfIsColimit_naturality_symm hF b e he e' he' hs g φ hφ hg, Equiv.symm_apply_apply]

end TauCeti.CrossedCocycle
