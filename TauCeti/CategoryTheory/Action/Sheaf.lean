/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.CategoryTheory.Action.Basic
import TauCeti.CategoryTheory.Sites.JointlySurjective

/-!
# Presheaves of equivariant maps

A functor `F` from a category to `G`-sets gives a presheaf of maps to each `G`-set.
Restriction is precomposition with `F.map`. If covering sieves are jointly surjective on
underlying sets and pairs of points with equal images lift to pullbacks, compatible maps
glue uniquely. Equivariance of the glued map can be checked on the cover.

## Main declarations

* `Action.homPresheaf` is functorial in the target.
* `Action.isSheaf_homPresheaf` gives descent under the two conditions above.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace Action

variable {C : Type*} [Category* C] {G : Type u} [Group G] (F : C ⥤ Action (Type u) G)

/-- The presheaf of equivariant maps to a `G`-set, functorial in the target. -/
-- The finite-site stalk construction uses the section type by reduction.
@[expose]
def homPresheaf : Action (Type u) G ⥤ Cᵒᵖ ⥤ Type u where
  obj X :=
    { obj S := (F.obj S.unop).V →[G] X.V
      map f := TypeCat.ofHom fun φ ↦ φ.comp (F.map f.unop).toMulActionHom
      map_id S := by
        rw [unop_id, F.map_id]
        -- Precomposition by the identity computes to the original function.
        rfl
      map_comp f k := by
        rw [unop_comp, F.map_comp]
        -- Both composites evaluate at the same point by definition.
        rfl }
  map f := { app S := TypeCat.ofHom fun φ ↦ f.toMulActionHom.comp φ }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A section of `(homPresheaf F).obj X` over `S` is a `G`-map from `S` to `X`. -/
-- The finite-site germ map uses the inverse equivalence by reduction.
@[expose]
def homPresheafObjEquiv (X : Action (Type u) G) (S : C) :
    ((homPresheaf F).obj X).obj (op S) ≃ ((F.obj S).V →[G] X.V) :=
  Equiv.refl _

/-- Restriction of `G`-maps is precomposition. -/
@[simp]
theorem homPresheafObjEquiv_map (X : Action (Type u) G) {S T : C}
    (f : T ⟶ S) (φ : ((homPresheaf F).obj X).obj (op S)) (t : (F.obj T).V) :
    homPresheafObjEquiv F X T (((homPresheaf F).obj X).map f.op φ) t =
      homPresheafObjEquiv F X S φ ((F.map f).hom t) :=
  (rfl)

/-- A morphism of `G`-sets acts on `G`-maps into its source by postcomposition. -/
@[simp]
theorem homPresheafObjEquiv_map_app {X Y : Action (Type u) G} (f : X ⟶ Y)
    (S : C) (φ : ((homPresheaf F).obj X).obj (op S))
    (s : (F.obj S).V) :
    homPresheafObjEquiv F Y S (((homPresheaf F).map f).app (op S) φ) s =
      f.hom (homPresheafObjEquiv F X S φ s) :=
  (rfl)

/-- Sections of `(homPresheaf F).obj X` are determined by their values. -/
theorem homPresheafObj_ext {X : Action (Type u) G} {S : C}
    {φ ψ : ((homPresheaf F).obj X).obj (op S)}
    (h : ∀ s, homPresheafObjEquiv F X S φ s = homPresheafObjEquiv F X S ψ s) : φ = ψ :=
  (homPresheafObjEquiv F X S).injective (MulActionHom.ext h)

/-- Equivariant maps glue on sieves jointly surjective on points if pairs of points
with equal images lift to pullbacks. -/
theorem isSheaf_homPresheaf [HasPullbacks C] {J : GrothendieckTopology C}
    (cover : ∀ {S : C} {R : Sieve S}, R ∈ J S →
      ∀ s : (F.obj S).V, ∃ (T : C) (f : T ⟶ S), R f ∧ s ∈ Set.range (F.map f).hom)
    (lift : ∀ {S T U : C} (f : T ⟶ S) (k : U ⟶ S) (t : (F.obj T).V) (v : (F.obj U).V),
      (F.map f).hom t = (F.map k).hom v → ∃ p : (F.obj (pullback f k)).V,
        (F.map (pullback.fst f k)).hom p = t ∧ (F.map (pullback.snd f k)).hom p = v)
    (X : Action (Type u) G) :
    Presheaf.IsSheaf J ((homPresheaf F).obj X) := by
  -- This is one descent step: the same unique glued function supplies equivariance,
  -- the restriction equations and uniqueness of the equivariant map.
  rw [isSheaf_iff_isSheaf_of_type]
  intro S R hR x hx
  obtain ⟨y, hy, unique⟩ := Types.existsUnique_glue_of_jointlySurjective
    (F := F ⋙ Action.forget (Type u) G) (R := R) (M := X.V) (cover hR)
    (fun f k t v h ↦ lift f k t v h)
    (fun f hf t ↦ homPresheafObjEquiv F X _ (x f hf) t) (by
      intro T U f k hf hk p
      have := congr(homPresheafObjEquiv F X _
        $(hx (pullback.fst f k) (pullback.snd f k) hf hk pullback.condition) p)
      rw [homPresheafObjEquiv_map, homPresheafObjEquiv_map] at this
      exact this)
  refine ⟨(homPresheafObjEquiv F X S).symm ⟨y, fun g s ↦ ?_⟩, fun T f hf ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨T, f, hf, t, ht⟩ := cover hR s
    have value (a : (F.obj T).V) :
        y ((F.map f).hom a) = homPresheafObjEquiv F X T (x f hf) a :=
      hy T f hf a
    have eq := map_smul (F.map f).toMulActionHom g t
    rw [Hom.toMulActionHom_apply, Hom.toMulActionHom_apply] at eq
    rw [← ht, value t, ← eq, value (g • t)]
    exact (homPresheafObjEquiv F X T (x f hf)).map_smul g t
  · refine homPresheafObj_ext F fun t ↦ ?_
    rw [homPresheafObjEquiv_map, Equiv.apply_symm_apply]
    exact hy T f hf t
  · have eq : (fun s ↦ homPresheafObjEquiv F X S b s) = y := by
      apply unique
      intro T f hf t
      have := congr(homPresheafObjEquiv F X T $(hb f hf) t)
      rw [homPresheafObjEquiv_map] at this
      exact this
    apply (homPresheafObjEquiv F X S).injective
    rw [Equiv.apply_symm_apply]
    exact MulActionHom.ext fun s ↦ congrFun eq s

end Action
