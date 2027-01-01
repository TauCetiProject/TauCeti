/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Tactic.DSimpPercent

/-!
# The distributive lattice of subfunctors, and restriction along a functor

The subfunctors of a functor `F : C ⥤ Type w` form a distributive lattice, since their suprema
and infima are computed objectwise as unions and intersections of sets. The inclusions of nested
subfunctors compose (`CategoryTheory.Subfunctor.homOfLe_comp_homOfLe`). A map on which `F` is
bijective, and which reflects membership in a subfunctor, is bijective on that subfunctor
(`CategoryTheory.Subfunctor.toFunctor_map_bijective`).

A subfunctor `U` of `F` restricts along a functor `φ : C' ⥤ C` to the subfunctor
`CategoryTheory.Subfunctor.whiskerLeft φ U` of `φ ⋙ F`, with values `U(φ c')`. Restriction
preserves inclusions (`CategoryTheory.Subfunctor.whiskerLeft_mono`), and it commutes with infima and
suprema (`CategoryTheory.Subfunctor.whiskerLeft_inf`,
`CategoryTheory.Subfunctor.whiskerLeft_sup`, `CategoryTheory.Subfunctor.whiskerLeft_iSup`), with
ranges (`CategoryTheory.Subfunctor.whiskerLeft_range`) and with preimages
(`CategoryTheory.Subfunctor.whiskerLeft_preimage`).

Given a natural transformation `q : L ⟶ E` of `Type`-valued functors,
`CategoryTheory.Subfunctor.graph q` is the graph subfunctor of `E ⊗ L` consisting of pairs
`(e, l)` with `q.app A l = e`, used as a witness relation for `CategoryTheory.Witnessed`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/Basic.lean` (declaration `CategoryTheory.Subfunctor.whisker`); Apache
  2.0, Copyright 2026 Anthropic, PBC. `CategoryTheory.Subfunctor.whiskerLeft` is adapted from it.
-/

public section

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {F : C ⥤ Type*}

/-- The subfunctors of a functor form a distributive lattice: suprema and infima are computed
objectwise as unions and intersections. -/
instance instDistribLattice : DistribLattice (Subfunctor F) :=
  DistribLattice.ofInfSupLe fun _ _ _ _ ↦ (inf_sup_left (α := Set _) _ _ _).le

/-- The inclusions `A ⟶ B ⟶ D` of nested subfunctors compose to the inclusion `A ⟶ D`. -/
@[reassoc]
lemma homOfLe_comp_homOfLe {A B D : Subfunctor F} (h : A ≤ B) (h' : B ≤ D) :
    homOfLe h ≫ homOfLe h' = homOfLe (h.trans h') :=
  rfl

/-- If `F.map f` is bijective and `F.map f x` lies in the subfunctor `U` only if `x` does, then `f`
also acts bijectively on `U`. -/
lemma toFunctor_map_bijective (U : Subfunctor F) {X Y : C} (f : X ⟶ Y)
    (hf : Function.Bijective (F.map f)) (hU : ∀ x, F.map f x ∈ U.obj Y → x ∈ U.obj X) :
    Function.Bijective (U.toFunctor.map f) :=
  ⟨fun x y h ↦ Subtype.ext (hf.1 (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hf.2 y
    exact ⟨⟨x, hU x hy⟩, rfl⟩⟩

/-- The restriction of a subfunctor `U` of `F` along `φ : C' ⥤ C`, as a subfunctor of `φ ⋙ F`. -/
def whiskerLeft {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F) :
    Subfunctor (φ ⋙ F) where
  obj A := U.obj (φ.obj A)
  map f := U.map (φ.map f)

/-- The values of a restricted subfunctor are those of the original one. -/
@[simp]
lemma whiskerLeft_obj {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F) (A : C') :
    (U.whiskerLeft φ).obj A = U.obj (φ.obj A) :=
  (rfl)

/-- An element lies in the restricted subfunctor exactly when it lies in the original one. -/
lemma mem_whiskerLeft_obj_iff {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F)
    {A : C'} (x : F.obj (φ.obj A)) : x ∈ (U.whiskerLeft φ).obj A ↔ x ∈ U.obj (φ.obj A) :=
  Iff.rfl

/-- Restricting an intersection of subfunctors is the intersection of the restrictions. -/
lemma whiskerLeft_inf {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U V : Subfunctor F) :
    (U ⊓ V).whiskerLeft φ = U.whiskerLeft φ ⊓ V.whiskerLeft φ := by
  ext A : 2
  simp only [whiskerLeft_obj, min_obj]

/-- Restricting a supremum of subfunctors is the supremum of the restrictions. -/
lemma whiskerLeft_iSup {C' : Type*} [Category* C'] (φ : C' ⥤ C) {ι : Sort*}
    (U : ι → Subfunctor F) : (⨆ i, U i).whiskerLeft φ = ⨆ i, (U i).whiskerLeft φ := by
  ext A : 2
  simp only [whiskerLeft_obj, iSup_obj]

/-- An element lies in the restriction of `⨆ i, U i` iff it lies in some `U i`. -/
lemma mem_whiskerLeft_iSup_obj_iff {C' : Type*} [Category* C'] (φ : C' ⥤ C) {ι : Sort*}
    (U : ι → Subfunctor F) {A : C'} (x : F.obj (φ.obj A)) :
    x ∈ ((⨆ i, U i).whiskerLeft φ).obj A ↔ ∃ i, x ∈ (U i).obj (φ.obj A) := by
  rw [mem_whiskerLeft_obj_iff, iSup_obj, Set.mem_iUnion]

/-- Restricting a union of two subfunctors is the union of the restrictions. -/
lemma whiskerLeft_sup {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U V : Subfunctor F) :
    (U ⊔ V).whiskerLeft φ = U.whiskerLeft φ ⊔ V.whiskerLeft φ := by
  ext A : 2
  simp only [whiskerLeft_obj, max_obj]

/-- Restriction along a functor `φ` preserves inclusions of subfunctors. -/
lemma whiskerLeft_mono {C' : Type*} [Category* C'] (φ : C' ⥤ C) {U V : Subfunctor F}
    (h : U ≤ V) : U.whiskerLeft φ ≤ V.whiskerLeft φ :=
  fun X _ hx ↦ (mem_whiskerLeft_obj_iff _ _ _).2
    (h (φ.obj X) ((mem_whiskerLeft_obj_iff _ _ _).1 hx))

/-- Restricting the range of `u` is the range of the restriction of `u`. -/
lemma whiskerLeft_range {C' : Type*} [Category* C'] (φ : C' ⥤ C) {F' : C ⥤ Type _} (u : F' ⟶ F) :
    (range u).whiskerLeft φ = range (Functor.whiskerLeft φ u) := by
  ext A : 2
  simp only [whiskerLeft_obj, range_obj, Functor.whiskerLeft_app]

/-- Restricting the preimage of `U` under `u` is the preimage of the restriction of `U` under the
restriction of `u`. -/
lemma whiskerLeft_preimage {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F)
    {F' : C ⥤ Type _} (u : F' ⟶ F) :
    (U.preimage u).whiskerLeft φ = (U.whiskerLeft φ).preimage (Functor.whiskerLeft φ u) := by
  ext A : 2
  simp only [whiskerLeft_obj, preimage_obj, Functor.whiskerLeft_app]

/-- Restricting `U.toFunctor` along `φ` is naturally isomorphic to `(U.whiskerLeft φ).toFunctor`.
Use this to transport between the two functors in modules where they are not definitionally
equal. -/
def whiskerLeftToFunctorIso {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F) :
    φ ⋙ U.toFunctor ≅ (U.whiskerLeft φ).toFunctor :=
  Iso.refl _

/-- The forward component of `whiskerLeftToFunctorIso` preserves the underlying element. -/
@[simp]
lemma whiskerLeftToFunctorIso_hom_app_val {C' : Type*} [Category* C'] (φ : C' ⥤ C)
    (U : Subfunctor F) (A : C') (x : U.obj (φ.obj A)) :
    dsimp% only [Functor.comp_obj, toFunctor_obj]
      ((U.whiskerLeftToFunctorIso φ).hom.app A x).val = x.val :=
  (rfl)

/-- The inverse component of `whiskerLeftToFunctorIso` preserves the underlying element. -/
@[simp]
lemma whiskerLeftToFunctorIso_inv_app_val {C' : Type*} [Category* C'] (φ : C' ⥤ C)
    (U : Subfunctor F) (A : C') (x : (U.whiskerLeft φ).obj A) :
    dsimp% only [Functor.comp_obj, toFunctor_obj]
      ((U.whiskerLeftToFunctorIso φ).inv.app A x).val = x.val :=
  (rfl)


section Graph

universe w

open MonoidalCategory

/-- The graph subfunctor of `q : L ⟶ E` inside `E ⊗ L`, consisting of pairs `(e, l)` with
`q.app B l = e`. -/
def graph {E L : C ⥤ Type w} (q : L ⟶ E) : Subfunctor (E ⊗ L) where
  obj B := { p : E.obj B × L.obj B | q.app B p.snd = p.fst }
  map g p hp := by
    simp only [Set.mem_preimage] at hp ⊢
    exact (NatTrans.naturality_apply q g p.snd).trans (congrArg (E.map g) hp)

/-- Membership in `(Subfunctor.graph q).obj B` holds iff `q.app B p.snd = p.fst`. -/
@[simp]
lemma mem_graph_obj {E L : C ⥤ Type w} (q : L ⟶ E) {B : C} (p : E.obj B × L.obj B) :
    p ∈ (graph q).obj B ↔ q.app B p.snd = p.fst :=
  Iff.rfl

/-- A commuting square `v₁ ≫ φ.whiskerLeft q = q' ≫ v` sends sections of `Subfunctor.graph q'`
into `Subfunctor.graph q`. -/
lemma mem_graph_of_comm {C' : Type*} [Category* C'] (φ : C' ⥤ C)
    {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    {v : E' ⟶ φ ⋙ E} {q : L ⟶ E} {q' : L' ⟶ E'} {v₁ : L' ⟶ φ ⋙ L}
    (hw : v₁ ≫ φ.whiskerLeft q = q' ≫ v) (D : C') (e' : E'.obj D) (l' : L'.obj D)
    (hl' : (e', l') ∈ (graph q').obj D) :
    (v.app D e', v₁.app D l') ∈ (graph q).obj (φ.obj D) :=
  (mem_graph_obj q _).mpr <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app hw D) l').trans
      (congrArg (v.app D) ((mem_graph_obj q' _).mp hl'))

/-- A commuting square `v₁ ≫ q = q' ≫ v` sends `Subfunctor.graph q'` into the preimage of
`Subfunctor.graph q` along `v ⊗ₘ v₁`. -/
theorem graph_le_preimage_tensorHom {E L E' L' : C ⥤ Type w}
    {v : E' ⟶ E} {q : L ⟶ E} {q' : L' ⟶ E'} {v₁ : L' ⟶ L}
    (hw : v₁ ≫ q = q' ≫ v) :
    graph q' ≤ (graph q).preimage (v ⊗ₘ v₁) := fun B p hp ↦ by
  rw [preimage_obj, Set.mem_preimage, Monoidal.tensorHom_app, tensor_apply]
  -- `𝟭 C ⋙ E`, `𝟭 C ⋙ L` and `(𝟭 C).whiskerLeft q` are definitionally `E`, `L` and `q`, so this is
  -- `mem_graph_of_comm` for the identity functor.
  exact mem_graph_of_comm (𝟭 C) (E := E) (L := L) hw B p.1 p.2 hp

/-- For a commuting square `v₁ ≫ q = q' ≫ v` with `v` a monomorphism, the preimage of
`Subfunctor.graph q` along `v ⊗ₘ v₁` is `Subfunctor.graph q'`. -/
theorem preimage_tensorHom_graph {E L E' L' : C ⥤ Type w}
    {v : E' ⟶ E} {q : L ⟶ E} {q' : L' ⟶ E'} {v₁ : L' ⟶ L}
    (hw : v₁ ≫ q = q' ≫ v) [Mono v] :
    (graph q).preimage (v ⊗ₘ v₁) = graph q' := by
  refine le_antisymm (fun B p hp ↦ ?_) (graph_le_preimage_tensorHom hw)
  have hcomm := graph_le_preimage_tensorHom hw B
    ((mem_graph_obj q' (q'.app B p.2, p.2)).2 rfl)
  rw [preimage_obj, Set.mem_preimage, Monoidal.tensorHom_app, tensor_apply, mem_graph_obj]
    at hp hcomm
  exact (mem_graph_obj q' p).2
    (((mono_iff_injective (v.app B)).1 inferInstance) (hcomm.symm.trans hp))

/-- The preimage of the diagonal `Subfunctor.graph (𝟙 G)` along `f ⊗ₘ f` for a monomorphism `f`
is `Subfunctor.graph (𝟙 F)`. -/
@[simp]
theorem preimage_tensorHom_graph_id {F G : C ⥤ Type w} (f : F ⟶ G) [Mono f] :
    (graph (𝟙 G)).preimage (f ⊗ₘ f) = graph (𝟙 F) :=
  preimage_tensorHom_graph (by simp)

end Graph

end CategoryTheory.Subfunctor
