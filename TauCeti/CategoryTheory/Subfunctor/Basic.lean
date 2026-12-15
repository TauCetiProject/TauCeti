/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Tactic.DSimpPercent

/-!
# The distributive lattice of subfunctors, and restriction along a functor

The subfunctors of a functor `F : C ⥤ Type w` form a distributive lattice, since their suprema
and infima are computed objectwise as unions and intersections of sets. The inclusions of nested
subfunctors compose (`CategoryTheory.Subfunctor.homOfLe_comp_homOfLe`).

A subfunctor `U` of `F` restricts along a functor `φ : C' ⥤ C` to the subfunctor
`CategoryTheory.Subfunctor.whiskerLeft φ U` of `φ ⋙ F`, with values `U(φ c')`.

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

end Graph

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

variable {X Y : C ⥤ Type w}

/-- Factoring a map through a subfunctor and then a larger subfunctor agrees with the direct
factorization. -/
@[reassoc (attr := simp)]
lemma lift_homOfLe (f : Y ⟶ X) {U V : Subfunctor X} (hf : range f ≤ U) (hUV : U ≤ V) :
    lift f hf ≫ homOfLe hUV = lift f (hf.trans hUV) := by
  rw [← cancel_mono V.ι]
  simp

/-- **Gluing maps along a jointly surjective family.** Maps `g i : Z i ⟶ Y` glue to the union of
the ranges of maps `f i : Z i ⟶ X` as soon as `g i` and `g j` agree on all elements of `Z i` and
`Z j` with the same image in `X`. The maps `f i` need not be monomorphisms. -/
lemma exists_desc_iSup_range {ι : Type*} {Z : ι → C ⥤ Type w} (f : ∀ i, Z i ⟶ X) (g : ∀ i, Z i ⟶ Y)
    (h : ∀ i j n (z : (Z i).obj n) (w : (Z j).obj n), (f i).app n z = (f j).app n w →
      (g i).app n z = (g j).app n w) :
    ∃ φ : (⨆ i, range (f i) : Subfunctor X).toFunctor ⟶ Y,
      ∀ i, lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ φ = g i := by
  have hx {n : C} (x : (⨆ i, range (f i) : Subfunctor X).toFunctor.obj n) :
      ∃ (i : ι) (z : (Z i).obj n), (f i).app n z = x.val := by
    simpa using x.property
  choose i z hz using @hx
  refine ⟨{ app n := ↾fun x ↦ (g (i x)).app n (z x), naturality n m a := ?_ }, fun j ↦ ?_⟩
  · ext x
    have e : (⨆ i, range (f i) : Subfunctor X).toFunctor.map a x =
      ⟨X.map a x.val, Subfunctor.map _ a x.property⟩ := rfl
    simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, TypeCat.Fun.toFun_apply,
      ← NatTrans.naturality_apply]
    exact h _ _ _ _ _ (by rw [hz, NatTrans.naturality_apply, hz, e])
  · ext n x
    exact h _ _ _ _ _ (hz _)

/-- Maps out of the union of the ranges of maps `f i : Z i ⟶ X` are equal when their restrictions
to every `Z i` are. -/
lemma hom_ext_iSup_range {ι : Type*} {Z : ι → C ⥤ Type w} {f : ∀ i, Z i ⟶ X}
    {φ ψ : (⨆ i, range (f i) : Subfunctor X).toFunctor ⟶ Y}
    (h : ∀ i, lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ φ =
      lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ ψ) : φ = ψ := by
  ext n ⟨x, hx⟩
  obtain ⟨i, z, rfl⟩ : ∃ (i : ι) (z : (Z i).obj n), (f i).app n z = x := by simpa using hx
  exact congr($(h i).app n z)

/-- A map lands in the image of an idempotent iff it is fixed by it. -/
lemma range_le_range_iff_of_idempotent {Z : C ⥤ Type w} {s : X ⟶ X} (hs : s ≫ s = s) (z : Z ⟶ X) :
    range z ≤ range s ↔ z ≫ s = z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hι : (range s).ι ≫ s = (range s).ι := by
      rw [← cancel_epi (toRange s), toRange_ι_assoc, hs,
        toRange_ι]
    rw [← lift_ι z h, Category.assoc, hι]
  · rw [← h]
    exact Subfunctor.range_comp_le _ _

end CategoryTheory.Subfunctor
