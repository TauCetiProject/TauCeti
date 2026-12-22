/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GroupoidObject.Homotopy
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Restriction

/-!
# Morphisms of action groupoids

Let sheaves of groups `H` and `G` act on sheaves of sets `X` and `Y`. A morphism `τ : H ⟶ G` and a
morphism `f : X ⟶ Y` with `f (h • x) = τ h • f x` induce a morphism from the action groupoid of `H`
on `X` to the action groupoid of `G` on `Y`, given by `f` on objects and by `(h, x) ↦ (τ h, f x)` on
arrows (`CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid.hom`). This file constructs homotopies
between such morphisms and characterizes when they are local equivalences.

* A morphism `a : X ⟶ G` with `f' x = a x • f x` and `a (h • x) * τ h = τ' h * a x` gives a
  homotopy between the morphisms given by `(τ, f)` and `(τ', f')`.
* The morphism is a local equivalence if and only if, for all sections `x` and `x'` of `X`, every
  section `g` of `G` with `g • f x = f x'` is `τ h` for a unique `h` with `h • x = x'`, and every
  section of `Y` is locally of the form `g • f x`.

These are the analogues, for actions of sheaves of groups, of the homotopies and the equivalence
criterion of Behrend and Fantechi for presentations `[C/E]` of cone stacks by an action of a vector
bundle `E` on a cone `C` (Proposition 1.7). The criterion here asks that the whole square of
`H × X ⟶ G × Y` over `X × X ⟶ Y × Y` is cartesian, whereas Proposition 1.7 asks this only of the
square of `E ⟶ C` over `F ⟶ D`.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid.homotopy`: the homotopy given by `a`.
* `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid.isRestriction_hom_iff`,
  `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid.isLocalEquivalence_hom_iff`: the criteria.
* `CategoryTheory.Sheaf.MulActionSheaf.isLocalEquivalence_pointHom_iff`: on the point, a morphism of
  sheaves of groups induces a local equivalence if and only if it is an isomorphism.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public section

universe w v u

open CategoryTheory Opposite TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {H G : Sheaf J GrpCat.{w}}
  {X : MulActionSheaf H} {Y : MulActionSheaf G}

namespace actionGroupoid

section

variable (τ : H ⟶ G) (f : X.sheaf ⟶ Y.sheaf)
  (hf : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (x : X.sheaf.obj.obj U),
    f.hom.app U (h • x) = τ.hom.app U h • f.hom.app U x)

variable {τ f hf} in
/-- A morphism `a : X ⟶ G` with `f' x = a x • f x` and `a (h • x) * τ h = τ' h * a x` gives a
homotopy between the morphisms of action groupoids induced by `(τ, f)` and `(τ', f')`. It attaches
to `x` the arrow `(a x, f x)` from `f x` to `f' x`. -/
def homotopy {τ' : H ⟶ G} {f' : X.sheaf ⟶ Y.sheaf}
    {hf' : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (x : X.sheaf.obj.obj U),
      f'.hom.app U (h • x) = τ'.hom.app U h • f'.hom.app U x}
    (a : X.sheaf.obj ⟶ G.obj ⋙ forget GrpCat.{w})
    (ha : ∀ (U : Cᵒᵖ) (x : X.sheaf.obj.obj U),
      f'.hom.app U x = @id (G.obj.obj U) (a.app U x) • f.hom.app U x)
    (haτ : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (x : X.sheaf.obj.obj U),
      @id (G.obj.obj U) (a.app U (h • x)) * τ.hom.app U h =
        τ'.hom.app U h * @id (G.obj.obj U) (a.app U x)) :
    GroupoidObject.Homotopy (hom τ f hf) (hom τ' f' hf') where
  hom :=
    { app U := ↾fun x : X.sheaf.obj.obj U ↦ ((a.app U x : G.obj.obj U), f.hom.app U x)
      naturality _ _ φ := by
        ext x
        · exact NatTrans.naturality_apply a φ x
        · exact NatTrans.naturality_apply f.hom φ x }
  s_hom _ _ := by
    rw [hom_homX, s_app_apply]
    rfl
  t_hom U x := by
    rw [hom_homX, t_app_apply]
    exact (ha U x).symm
  homR_c_hom U r := by
    rw [c_apply, c_apply, hom_homR_app_apply, hom_homR_app_apply]
    exact Prod.ext (haτ U r.1 r.2) rfl

variable {τ f hf} in
/-- The homotopy given by `a` attaches to `x` the arrow `(a x, f x)`. -/
@[simp]
lemma homotopy_hom_app_apply {τ' : H ⟶ G} {f' : X.sheaf ⟶ Y.sheaf}
    {hf' : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (x : X.sheaf.obj.obj U),
      f'.hom.app U (h • x) = τ'.hom.app U h • f'.hom.app U x}
    (a : X.sheaf.obj ⟶ G.obj ⋙ forget GrpCat.{w})
    (ha : ∀ (U : Cᵒᵖ) (x : X.sheaf.obj.obj U),
      f'.hom.app U x = @id (G.obj.obj U) (a.app U x) • f.hom.app U x)
    (haτ : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (x : X.sheaf.obj.obj U),
      @id (G.obj.obj U) (a.app U (h • x)) * τ.hom.app U h =
        τ'.hom.app U h * @id (G.obj.obj U) (a.app U x))
    {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (homotopy (hf := hf) (hf' := hf') a ha haτ).hom.app U x =
      ((a.app U x : G.obj.obj U), f.hom.app U x) :=
  (rfl)

/-- The morphism of action groupoids induced by `(τ, f)` exhibits the action groupoid of `H` on `X`
as a restriction if and only if every section `g` of `G` which moves `f x` to `f x'` is the image of
a unique section `h` of `H` which moves `x` to `x'`. -/
theorem isRestriction_hom_iff :
    (hom τ f hf).IsRestriction ↔
      ∀ ⦃U : Cᵒᵖ⦄ (x x' : X.sheaf.obj.obj U) (g : G.obj.obj U),
        g • f.hom.app U x = f.hom.app U x' →
          ∃! h : H.obj.obj U, τ.hom.app U h = g ∧ h • x = x' := by
  rw [GroupoidObject.Hom.isRestriction_iff]
  refine ⟨fun h U x x' g hg ↦ ?_, fun h U x x' r hs ht ↦ ?_⟩
  · obtain ⟨r, ⟨h₀, h₁, h₂⟩, hu⟩ := h x x' (g, f.hom.app U x)
      (by rw [s_app_apply, hom_homX]) (by rw [t_app_apply, hom_homX]; exact hg)
    rw [hom_homR_app_apply] at h₀
    rw [s_app_apply] at h₁
    rw [t_app_apply, h₁] at h₂
    refine ⟨r.1, ⟨congrArg (fun z : G.obj.obj U × Y.sheaf.obj.obj U ↦ z.1) h₀, h₂⟩, fun a ⟨ha, hx⟩ ↦
      congrArg (fun z : H.obj.obj U × X.sheaf.obj.obj U ↦ z.1) (hu (a, x) ⟨?_, ?_, ?_⟩)⟩
    · rw [hom_homR_app_apply, ha]
    · rw [s_app_apply]
    · rw [t_app_apply]
      exact hx
  · rw [s_app_apply, hom_homX] at hs
    rw [t_app_apply, hom_homX, hs] at ht
    obtain ⟨a, ⟨ha, hx⟩, hu⟩ := h x x' r.1 ht
    refine ⟨(a, x), ⟨?_, ?_, ?_⟩, fun q ⟨h₀, h₁, h₂⟩ ↦ ?_⟩
    · rw [hom_homR_app_apply]
      exact Prod.ext ha hs.symm
    · rw [s_app_apply]
    · rw [t_app_apply]
      exact hx
    · rw [hom_homR_app_apply] at h₀
      rw [s_app_apply] at h₁
      rw [t_app_apply, h₁] at h₂
      exact Prod.ext (hu q.1 ⟨congrArg (fun z : G.obj.obj U × Y.sheaf.obj.obj U ↦ z.1) h₀, h₂⟩) h₁

/-- **The equivalence criterion for actions.** The morphism of action groupoids induced by `(τ, f)`
is a local equivalence if and only if every section `g` of `G` which moves `f x` to `f x'` is the
image of a unique section `h` of `H` which moves `x` to `x'`, and `(g, x) ↦ g • f x` is locally
surjective. -/
theorem isLocalEquivalence_hom_iff (J' : GrothendieckTopology C) :
    (hom τ f hf).IsLocalEquivalence J' ↔
      (∀ ⦃U : Cᵒᵖ⦄ (x x' : X.sheaf.obj.obj U) (g : G.obj.obj U),
        g • f.hom.app U x = f.hom.app U x' →
          ∃! h : H.obj.obj U, τ.hom.app U h = g ∧ h • x = x') ∧
      ∀ ⦃U : C⦄ (y : Y.sheaf.obj.obj (op U)), ∃ S ∈ J' U, ∀ ⦃V : C⦄ (φ : V ⟶ U), S φ →
        ∃ (g : G.obj.obj (op V)) (x : X.sheaf.obj.obj (op V)),
          g • f.hom.app _ x = Y.sheaf.obj.map φ.op y := by
  rw [← isRestriction_hom_iff τ f hf]
  refine ⟨fun h ↦ ⟨h.isRestriction, fun U y ↦ ?_⟩, fun ⟨h, hJ⟩ ↦ ⟨h, fun {U} y ↦ ?_⟩⟩
  · obtain ⟨S, hS, hy⟩ := h.exists_covering y
    refine ⟨S, hS, fun V φ hφ ↦ ?_⟩
    obtain ⟨x, r, hs, ht⟩ := hy φ hφ
    rw [hom_homX, s_app_apply] at hs
    rw [t_app_apply, hs] at ht
    exact ⟨r.1, x, ht⟩
  · obtain ⟨S, hS, hy⟩ := hJ y
    refine ⟨S, hS, fun V φ hφ ↦ ?_⟩
    obtain ⟨g, x, hx⟩ := hy φ hφ
    exact ⟨x, (g, f.hom.app _ x), by rw [hom_homX, s_app_apply], by rw [t_app_apply, hx]⟩

end

end actionGroupoid

/-- The morphism of action groupoids on the point induced by a morphism `φ : H ⟶ G` of sheaves of
groups is a local equivalence if and only if `φ` is an isomorphism. -/
theorem isLocalEquivalence_pointHom_iff (φ : H ⟶ G) (J' : GrothendieckTopology C) :
    (pointHom φ).IsLocalEquivalence J' ↔ IsIso φ := by
  have h₁ : IsIso φ ↔ ∀ (U : Cᵒᵖ) (g : G.obj.obj U), ∃! h : H.obj.obj U, φ.hom.app U h = g := by
    rw [← isIso_iff_of_reflects_iso φ (sheafToPresheaf J GrpCat.{w}), NatTrans.isIso_iff_isIso_app]
    exact forall_congr' fun U ↦ (ConcreteCategory.isIso_iff_bijective _).trans
      (Function.bijective_iff_existsUnique _)
  rw [pointHom_def, h₁]
  refine (actionGroupoid.isLocalEquivalence_hom_iff (X := point H) (Y := point G) φ _ _ J').trans
    -- The point has exactly one section over every object.
    ⟨fun h U g ↦ ?_, fun h ↦ ⟨fun U x x' g _ ↦ ?_, fun U y ↦
      ⟨⊤, J'.top_mem U, fun V f _ ↦ ⟨1, PUnit.unit, rfl⟩⟩⟩⟩
  · obtain ⟨k, ⟨hk, -⟩, hu⟩ := h.1 (U := U) PUnit.unit PUnit.unit g rfl
    exact ⟨k, hk, fun k' hk' ↦ hu k' ⟨hk', rfl⟩⟩
  · obtain ⟨k, hk, hu⟩ := h U g
    exact ⟨k, ⟨hk, rfl⟩, fun k' hk' ↦ hu k' hk'.1⟩

end CategoryTheory.Sheaf.MulActionSheaf
