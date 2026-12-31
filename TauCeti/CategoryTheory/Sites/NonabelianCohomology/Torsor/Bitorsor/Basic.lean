/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.IsomSheaf
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Twisting torsors by a bitorsor

Let `G` and `H` be sheaves of groups on a site `(C, J)`. A bitorsor under `G` and `H` is a sheaf
that is both a `G`-torsor and an `H`-torsor, for two actions that commute with each other. Such a
bitorsor `B` turns `G`-torsors into `H`-torsors: for a `G`-torsor `S`, the group `H` acts on the
sheaf `Isom(S, B)` of `G`-equivariant isomorphisms from `S` to `B` by post-composition, and this
is an `H`-torsor. This file proves that `S ↦ Isom(S, B)` is an equivalence from the groupoid of
`G`-torsors to the groupoid of `H`-torsors, that its inverse is the twist by the same bitorsor with
the two groups exchanged, and that it sends `B` itself to the trivial `H`-torsor.

The sheaf `Isom(S, B)` is by definition the contracted product `S ×^G B`
(`CategoryTheory.Sheaf.Torsor.isomSheaf`), so both the twist and its inverse are contracted products
with `B`.

## Conventions

Torsors in `CategoryTheory.Sheaf.Torsor` have left actions, so both actions of a bitorsor are left
actions here. The usual definition, with `G` acting on the left and `H` on the right, is recovered
by letting a section `h` of `H` act on the right through `h⁻¹`.

## Main declarations

* `CategoryTheory.Sheaf.Bitorsor G H`: bitorsors under `G` and `H`.
* `CategoryTheory.Sheaf.Bitorsor.swap`: the bitorsor with the two groups exchanged.
* `CategoryTheory.Sheaf.Bitorsor.twist B S`: the `H`-torsor `Isom(S, B)`, with the functor
  `CategoryTheory.Sheaf.Bitorsor.twistFunctor`. A morphism `φ` acts by `x ↦ x ∘ φ⁻¹`
  (`CategoryTheory.Sheaf.Bitorsor.isomApply_twistMap`).
* `CategoryTheory.Sheaf.Bitorsor.evalTwist`: the evaluation from `S` to its double twist.
* `CategoryTheory.Sheaf.Bitorsor.twistEquivalence`: the equivalence of groupoids of torsors.
* `CategoryTheory.Sheaf.Bitorsor.trivialIsoTwistLeft`: the twist of `B` is trivial.
* `CategoryTheory.Sheaf.Bitorsor.nonabelianH1Equiv`: the bijection `H¹(G) ≃ H¹(H)`, which sends the
  class of `B` to the class of the trivial torsor.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for bitorsors and the
  twisting of torsors.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A bitorsor under the sheaves of groups `G` and `H`: a `G`-torsor `left` and an `H`-torsor
`right` whose underlying sheaves are identified, such that the two actions on this sheaf commute.
Both actions are left actions. -/
structure Bitorsor (G H : Sheaf J GrpCat.{w}) where
  /-- The torsor under `G`. -/
  left : Torsor G
  /-- The torsor under `H`. -/
  right : Torsor H
  /-- The identification of the underlying sheaves of the two torsors. -/
  iso : left.sheaf ≅ right.sheaf
  /-- The actions of `G` and `H` commute. -/
  iso_hom_smul_iso_inv_smul (U : Cᵒᵖ) (g : G.obj.obj U) (h : H.obj.obj U)
    (q : right.sheaf.obj.obj U) :
    iso.hom.hom.app U (g • iso.inv.hom.app U (h • q)) =
      h • iso.hom.hom.app U (g • iso.inv.hom.app U q)

namespace Bitorsor

variable {G H : Sheaf J GrpCat.{w}} (B : Bitorsor G H)

/-- The identification of the two sheaves of `B`, followed by its inverse, is the identity. -/
@[simp]
lemma iso_inv_iso_hom_apply {U : Cᵒᵖ} (p : B.left.sheaf.obj.obj U) :
    B.iso.inv.hom.app U (B.iso.hom.hom.app U p) = p :=
  congrArg (fun k ↦ k.hom.app U p) B.iso.hom_inv_id

/-- The inverse of the identification of the two sheaves of `B`, followed by it, is the
identity. -/
@[simp]
lemma iso_hom_iso_inv_apply {U : Cᵒᵖ} (q : B.right.sheaf.obj.obj U) :
    B.iso.hom.hom.app U (B.iso.inv.hom.app U q) = q :=
  congrArg (fun k ↦ k.hom.app U q) B.iso.inv_hom_id

/-- The bitorsor under `H` and `G` obtained from a bitorsor under `G` and `H` by exchanging the
roles of the two groups. Its body is exposed so that `B.swap.swap` is `B` by definition, and it
is implicitly reducible so that `rw` and `simp` can use that the sheaves of `B.swap` are those of
`B`. -/
@[expose, implicit_reducible, simps]
def swap : Bitorsor H G where
  left := B.right
  right := B.left
  iso := B.iso.symm
  iso_hom_smul_iso_inv_smul U h g p := by
    have := B.iso_hom_smul_iso_inv_smul U g h (B.iso.hom.hom.app U p)
    apply_fun B.iso.inv.hom.app U at this
    simpa using this.symm

/-- Exchanging the two groups twice gives back `B`. -/
@[simp]
lemma swap_swap : B.swap.swap = B :=
  rfl

/-- The action of `H`, transported to the sheaf of `B.left`, is `G`-equivariant. -/
lemma iso_inv_smul_iso_hom_smul {U : Cᵒᵖ} (g : G.obj.obj U) (h : H.obj.obj U)
    (p : B.left.sheaf.obj.obj U) :
    B.iso.inv.hom.app U (h • B.iso.hom.hom.app U (g • p)) =
      g • B.iso.inv.hom.app U (h • B.iso.hom.hom.app U p) :=
  B.swap.iso_hom_smul_iso_inv_smul U h g p

variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

open Torsor

section Twist

variable (S : Torsor G)

/-- The action of `H` on `Isom(S, B)` as a morphism of sheaves. -/
private def twistAct :
    (sheafCompose J (forget GrpCat.{w})).obj H ⊗ isomSheaf S B.left ⟶ isomSheaf S B.left :=
  -- Sections of `H` and of its underlying sheaf of sets agree by definition: `show` and the type of
  -- `h` select the action of `H`, and `change` states the goals on sections.
  isomSheafLift (ObjectProperty.homMk
    { app U := ↾fun a : S.sheaf.obj.obj U × (H.obj.obj U × (isomSheaf S B.left).obj.obj U) ↦
        B.iso.inv.hom.app U ((show H.obj.obj U from a.2.1) •
          B.iso.hom.hom.app U (isomApply a.2.2 a.1))
      naturality U V f := by
        ext ⟨s, (h : H.obj.obj U), x⟩
        change B.iso.inv.hom.app V (H.obj.map f h • B.iso.hom.hom.app V
          (isomApply ((isomSheaf S B.left).obj.map f x) (S.sheaf.obj.map f s))) =
            B.left.sheaf.obj.map f (B.iso.inv.hom.app U (h • B.iso.hom.hom.app U (isomApply x s)))
        rw [← map_isomApply, NatTrans.naturality_apply, ← B.right.map_smul,
          NatTrans.naturality_apply] })
    fun U g s ↦ by
      rintro ⟨(h : H.obj.obj U), x⟩
      change B.iso.inv.hom.app U (h • B.iso.hom.hom.app U (isomApply x (g • s))) =
        g • B.iso.inv.hom.app U (h • B.iso.hom.hom.app U (isomApply x s))
      rw [isomApply_smul, iso_inv_smul_iso_hom_smul]

/-- The action of a section `h` of `H` on a section `x` of `Isom(S, B)`: the composite of `x` with
the action of `h` on `B`. The type of `x` does not determine this action, so it is an instance only
on the torsor `B.twist S`. -/
def twistSMul {U : Cᵒᵖ} (h : H.obj.obj U) (x : (isomSheaf S B.left).obj.obj U) :
    (isomSheaf S B.left).obj.obj U :=
  (B.twistAct S).hom.app U (h, x)

/-- The value of `h • x` at `s` is the image under `h` of the value of `x` at `s`. -/
@[simp]
lemma isomApply_twistSMul {U : Cᵒᵖ} (h : H.obj.obj U)
    (x : (isomSheaf S B.left).obj.obj U) (s : S.sheaf.obj.obj U) :
    isomApply (B.twistSMul S h x) s =
      B.iso.inv.hom.app U (h • B.iso.hom.hom.app U (isomApply x s)) :=
  isomApply_isomSheafLift
    (X := (sheafCompose J (forget GrpCat.{w})).obj H ⊗ isomSheaf S B.left) _ _ (h, x) s

/-- The action of `H` on `Isom(S, B)` commutes with restriction. -/
@[simp]
lemma map_twistSMul {U V : Cᵒᵖ} (f : U ⟶ V) (h : H.obj.obj U)
    (x : (isomSheaf S B.left).obj.obj U) :
    (isomSheaf S B.left).obj.map f (B.twistSMul S h x) =
      B.twistSMul S (H.obj.map f h) ((isomSheaf S B.left).obj.map f x) :=
  -- The pair `(h, x)` is a section of the tensor product by definition.
  (NatTrans.naturality_apply (B.twistAct S).hom f
    (id (α := ((sheafCompose J (forget GrpCat.{w})).obj H ⊗ isomSheaf S B.left).obj.obj U)
      (h, x))).symm

/-- `H` acts simply transitively on `Isom(S, B)`: this holds over the objects over which `S` has a
section, where the evaluation at this section identifies `Isom(S, B)` with `B`. -/
private lemma bijective_twistSMul (U : Cᵒᵖ) :
    Function.Bijective fun a : H.obj.obj U × (isomSheaf S B.left).obj.obj U ↦
      (B.twistSMul S a.1 a.2, a.2) := by
  let φ : (sheafCompose J (forget GrpCat.{w})).obj H ⊗ isomSheaf S B.left ⟶
      isomSheaf S B.left ⊗ isomSheaf S B.left := lift (B.twistAct S) (snd _ _)
  -- Sections of `⊗` are pairs, and `φ` is given by its two components, by definition.
  have hφ {V : C} (h : H.obj.obj (op V)) (x : (isomSheaf S B.left).obj.obj (op V)) :
      φ.hom.app (op V) (h, x) = (B.twistSMul S h x, x) := rfl
  have : IsIso φ := S.isIso_of_bijective_app φ fun V ⟨s⟩ ↦ by
    refine ⟨fun ⟨h, x⟩ ⟨k, y⟩ e ↦ ?_, fun ⟨y, x⟩ ↦ ?_⟩
    · rw [hφ, hφ] at e
      obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
      have e₃ := congrArg (fun z ↦ B.iso.hom.hom.app (op V) (isomApply z s)) e₁
      simp only [isomApply_twistSMul, iso_hom_iso_inv_apply] at e₃
      exact Prod.ext (B.right.smul_left_injective _ e₃) rfl
    · refine ⟨(B.right.sdiv (B.iso.hom.hom.app (op V) (isomApply y s))
        (B.iso.hom.hom.app (op V) (isomApply x s)), x), (hφ _ _).trans (Prod.ext ?_ rfl)⟩
      rw [← isomMk_isomApply y s, ← isomApply_eq_iff, isomApply_twistSMul]
      simp
  exact (isIso_iff_bijective (φ.hom.app U)).1 inferInstance

/-- **The twist of a `G`-torsor `S` by the bitorsor `B`**: the sheaf `Isom(S, B)` of isomorphisms
of `G`-torsors from `S` to `B`, on which `H` acts by post-composition with its action on `B`. It is
an `H`-torsor.

The body is exposed because its sheaf is `isomSheaf S B.left` by definition: sections of it are
evaluated by `isomApply`. It is implicitly reducible so that `rw` and `simp` can use this. Use
`twist_smul` and `isomApply_twist_smul` rather than unfolding the action. -/
@[expose, implicit_reducible] def twist : Torsor H where
  sheaf := isomSheaf S B.left
  mulAction U :=
    { smul := B.twistSMul S
      -- The action is only being defined, so the goals are restated in terms of `twistSMul`.
      one_smul x := isom_ext fun V f s ↦ by
        change isomApply ((isomSheaf S B.left).obj.map f (B.twistSMul S 1 x)) s = _
        simp
      mul_smul h k x := isom_ext fun V f s ↦ by
        change isomApply ((isomSheaf S B.left).obj.map f (B.twistSMul S (h * k) x)) s =
          isomApply ((isomSheaf S B.left).obj.map f (B.twistSMul S h (B.twistSMul S k x))) s
        simp [mul_smul] }
  map_smul _ _ f h x := B.map_twistSMul S f h x
  coversTop X := J.superset_covering (by
      rintro W a ⟨⟨⟨V, ⟨s⟩⟩, ⟨b⟩⟩, ⟨⟨V', ⟨p⟩⟩, ⟨b'⟩⟩⟩
      exact ⟨⟨W, ⟨isomMk (S.sheaf.obj.map b.op s) (B.left.sheaf.obj.map b'.op p)⟩⟩, ⟨𝟙 W⟩⟩)
    (J.intersection_covering (S.coversTop X) (B.left.coversTop X))
  -- `by exact` keeps the private lemma out of the exposed body.
  bijective := by exact B.bijective_twistSMul S

/-- The underlying sheaf of the twist of `S` is `Isom(S, B)`. It is not a `simp` lemma, because
it would rewrite the types of the sections in the lemmas about `B.twist S`. -/
lemma twist_sheaf : (B.twist S).sheaf = isomSheaf S B.left :=
  rfl

/-- The action of `H` on the twist of `S` is `twistSMul`. -/
lemma twist_smul {U : Cᵒᵖ} (h : H.obj.obj U) (x : (B.twist S).sheaf.obj.obj U) :
    h • x = B.twistSMul S h x :=
  rfl

/-- The value of `h • x` at `s` is the image under `h` of the value of `x` at `s`. -/
@[simp]
lemma isomApply_twist_smul {U : Cᵒᵖ} (h : H.obj.obj U) (x : (B.twist S).sheaf.obj.obj U)
    (s : S.sheaf.obj.obj U) :
    isomApply (P := S) (Q := B.left) (h • x) s =
      B.iso.inv.hom.app U (h • B.iso.hom.hom.app U (isomApply (P := S) (Q := B.left) x s)) :=
  B.isomApply_twistSMul S h x s

variable {S} {S' : Torsor G}

/-- The morphism `Isom(S, B) ⟶ Isom(S', B)` induced by `φ : S ⟶ S'` is `H`-equivariant. -/
private lemma isomSheafMap_twistSMul (φ : S ⟶ S') {U : Cᵒᵖ} (h : H.obj.obj U)
    (x : (isomSheaf S B.left).obj.obj U) :
    (isomSheafMap φ (𝟙 B.left)).hom.app U (B.twistSMul S h x) =
      B.twistSMul S' h ((isomSheafMap φ (𝟙 B.left)).hom.app U x) :=
  isom_ext_of_hom φ fun V f s ↦ by
    simp [← NatTrans.naturality_apply (isomSheafMap φ (𝟙 B.left)).hom,
      -NatTrans.naturality_apply]

/-- The morphism of twists induced by a morphism of `G`-torsors `φ : S ⟶ S'`: the inverse
precomposition `x ↦ x ∘ φ⁻¹`, see `isomApply_twistMap`. -/
def twistMap (φ : S ⟶ S') : B.twist S ⟶ B.twist S' where
  hom := isomSheafMap φ (𝟙 B.left)
  map_smul _ h x := B.isomSheafMap_twistSMul φ h x

/-- The morphism of sheaves underlying `twistMap φ` is `isomSheafMap φ (𝟙 B.left)`. -/
@[simp]
lemma twistMap_hom (φ : S ⟶ S') : (B.twistMap φ).hom = isomSheafMap φ (𝟙 B.left) :=
  (rfl)

/-- Under a morphism of torsors `φ : S ⟶ S'`, a section `x` of `Isom(S, B)` goes to `x ∘ φ⁻¹`: its
image has at `φ s` the value of `x` at `s`. -/
lemma isomApply_twistMap (φ : S ⟶ S') {U : Cᵒᵖ} (x : (B.twist S).sheaf.obj.obj U)
    (s : S.sheaf.obj.obj U) :
    isomApply (P := S') (Q := B.left) ((B.twistMap φ).hom.hom.app U x) (φ.hom.hom.app U s) =
      isomApply (P := S) (Q := B.left) x s :=
  isomApply_isomSheafMap φ (𝟙 B.left) x s

/-- A morphism of torsors `φ : S ⟶ S'` sends the isomorphism `s ↦ p` to `φ s ↦ p`. -/
lemma twistMap_hom_hom_app_isomMk (φ : S ⟶ S') {U : Cᵒᵖ} (s : S.sheaf.obj.obj U)
    (p : B.left.sheaf.obj.obj U) :
    (B.twistMap φ).hom.hom.app U (isomMk (P := S) (Q := B.left) s p) =
      isomMk (P := S') (Q := B.left) (φ.hom.hom.app U s) p :=
  isomSheafMap_hom_app_isomMk φ (𝟙 B.left) s p

/-- The twist `S ↦ Isom(S, B)` by the bitorsor `B`, as a functor from `G`-torsors to
`H`-torsors. -/
@[expose, implicit_reducible, simps]
def twistFunctor : Torsor G ⥤ Torsor H where
  obj S := B.twist S
  map φ := B.twistMap φ
  map_id S := Torsor.hom_ext <| by
    rw [twistMap_hom, isomSheafMap_id]
    -- The sheaf of `B.twist S` is `isomSheaf S B.left`, by definition.
    rfl
  map_comp φ φ' := Torsor.hom_ext <| by
    rw [comp_hom, twistMap_hom, twistMap_hom, twistMap_hom, ← isomSheafMap_comp, Category.comp_id]

end Twist

section Equivalence

variable (S : Torsor G)

/-- The evaluation `s ↦ (x ↦ x s)` from `S` to the sheaf of isomorphisms of `H`-torsors from
`Isom(S, B)` to `B`. -/
private def evalSheafHom : S.sheaf ⟶ (B.swap.twist (B.twist S)).sheaf :=
  isomSheafLift (P := B.twist S) (Q := B.right) (ObjectProperty.homMk
    { app U := ↾fun a : (isomSheaf S B.left).obj.obj U × S.sheaf.obj.obj U ↦
        B.iso.hom.hom.app U (isomApply a.1 a.2)
      naturality U V f := by
        ext ⟨x, s⟩
        simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply]
        rw [tensorObj_map_apply]
        -- The sheaf of `B.twist S` is `isomSheaf S B.left`, by definition.
        change B.iso.hom.hom.app V (isomApply ((isomSheaf S B.left).obj.map f x)
          (S.sheaf.obj.map f s)) = B.right.sheaf.obj.map f (B.iso.hom.hom.app U (isomApply x s))
        rw [← map_isomApply, NatTrans.naturality_apply] })
    fun U h x s ↦ by
      -- The morphism is given by this formula on sections, by definition.
      change B.iso.hom.hom.app U (isomApply (P := S) (Q := B.left) (h • x) s) =
        h • B.iso.hom.hom.app U (isomApply (P := S) (Q := B.left) x s)
      rw [isomApply_twist_smul, iso_hom_iso_inv_apply]

private lemma isomApply_evalSheafHom {U : Cᵒᵖ} (s : S.sheaf.obj.obj U)
    (x : (B.twist S).sheaf.obj.obj U) :
    isomApply (P := B.twist S) (Q := B.swap.left) ((B.evalSheafHom S).hom.app U s) x =
      B.iso.hom.hom.app U (isomApply (P := S) (Q := B.left) x s) :=
  isomApply_isomSheafLift (P := B.twist S) (Q := B.swap.left) _ _ s x

/-- Evaluation is `G`-equivariant, because sections of `Isom(S, B)` are. -/
private lemma evalSheafHom_smul {U : Cᵒᵖ} (g : G.obj.obj U) (s : S.sheaf.obj.obj U) :
    (B.evalSheafHom S).hom.app U (g • s) =
      B.swap.twistSMul (B.twist S) g ((B.evalSheafHom S).hom.app U s) :=
  isom_ext (P := B.twist S) (Q := B.swap.left) fun V f x ↦ by
    rw [map_twistSMul, isomApply_twistSMul, ← NatTrans.naturality_apply,
      ← NatTrans.naturality_apply, S.map_smul, isomApply_evalSheafHom, isomApply_evalSheafHom]
    simp

/-- The evaluation morphism from a `G`-torsor `S` to its double twist, the `G`-torsor of
isomorphisms of `H`-torsors from `Isom(S, B)` to `B`: a section `s` goes to `x ↦ x s`. Like every
morphism of torsors, it is an isomorphism. -/
def evalTwist : S ⟶ B.swap.twist (B.twist S) where
  hom := B.evalSheafHom S
  map_smul _ g s := B.evalSheafHom_smul S g s

/-- The image of `s` in the double twist has value `x s` at a section `x` of `Isom(S, B)`. -/
@[simp]
lemma isomApply_evalTwist {U : Cᵒᵖ} (s : S.sheaf.obj.obj U)
    (x : (B.twist S).sheaf.obj.obj U) :
    isomApply (P := B.twist S) (Q := B.right) ((B.evalTwist S).hom.hom.app U s) x =
      B.iso.hom.hom.app U (isomApply (P := S) (Q := B.left) x s) :=
  B.isomApply_evalSheafHom S s x

/-- The natural isomorphism from the identity to the double twist, given by evaluation. -/
def twistUnitIso : 𝟭 (Torsor G) ≅ B.twistFunctor ⋙ B.swap.twistFunctor :=
  NatIso.ofComponents (fun S ↦ (asIso (B.evalTwist S) : S ≅ B.swap.twist (B.twist S)))
    fun {S S'} φ ↦ Torsor.hom_ext <|
    hom_isomSheaf_ext (P := B.twist S') (Q := B.right) fun U s x ↦ by
      obtain ⟨x, rfl⟩ := ((isIso_iff_bijective ((B.twistMap φ).hom.hom.app U)).1 inferInstance).2 x
      calc
        _ = B.iso.hom.hom.app U (isomApply (P := S') (Q := B.left)
              ((B.twistMap φ).hom.hom.app U x) (φ.hom.hom.app U s)) := B.isomApply_evalTwist S' _ _
        _ = B.iso.hom.hom.app U (isomApply (P := S) (Q := B.left) x s) := by
          rw [B.isomApply_twistMap φ x s]
        _ = isomApply (P := B.twist S) (Q := B.right) ((B.evalTwist S).hom.hom.app U s) x :=
          (B.isomApply_evalTwist S s x).symm
        _ = _ := (B.swap.isomApply_twistMap (B.twistMap φ) _ x).symm

/-- The components of `twistUnitIso` are the evaluation morphisms. -/
@[simp]
lemma twistUnitIso_hom_app (S : Torsor G) : B.twistUnitIso.hom.app S = B.evalTwist S :=
  (rfl)

/-- The two evaluations are compatible: under the twist, the evaluation of `S` becomes the
evaluation of the `H`-torsor `B.twist S`. -/
lemma twistMap_evalTwist (S : Torsor G) :
    B.twistMap (B.evalTwist S) = B.swap.evalTwist (B.twist S) :=
  Torsor.hom_ext <| isomSheaf_hom_ext S B.left fun U s p ↦ by
    refine (B.twistMap_hom_hom_app_isomMk (B.evalTwist S) s p).trans (isomApply_eq_iff.1 ?_).symm
    exact (B.swap.isomApply_evalTwist (B.twist S) _ _).trans <| by
      rw [B.isomApply_evalTwist S s, isomApply_isomMk, swap_iso, Iso.symm_hom,
        iso_inv_iso_hom_apply]

/-- **Twisting by a bitorsor is an equivalence of groupoids.** A bitorsor `B` under `G` and `H`
induces the equivalence `S ↦ Isom(S, B)` from `G`-torsors to `H`-torsors. Its inverse is the twist
by `B` with the two groups exchanged. The body is exposed because the types of the components of its
unit and counit, in the lemmas below, rely on its functor and inverse. -/
@[expose] def twistEquivalence : Torsor G ≌ Torsor H :=
  { functor := B.twistFunctor
    inverse := B.swap.twistFunctor
    unitIso := B.twistUnitIso
    counitIso := B.swap.twistUnitIso.symm
    functor_unitIso_comp S := by
      rw [twistFunctor_map, twistUnitIso_hom_app, twistMap_evalTwist, ← twistUnitIso_hom_app]
      exact B.swap.twistUnitIso.hom_inv_id_app (B.twist S) }

/-- The functor of `twistEquivalence` is the twist by `B`. -/
@[simp]
lemma twistEquivalence_functor : B.twistEquivalence.functor = B.twistFunctor :=
  rfl

/-- The inverse of `twistEquivalence` is the twist by `B.swap`. -/
@[simp]
lemma twistEquivalence_inverse : B.twistEquivalence.inverse = B.swap.twistFunctor :=
  rfl

/-- The unit of `twistEquivalence` is the evaluation of `G`-torsors. -/
@[simp]
lemma twistEquivalence_unitIso_hom_app (S : Torsor G) :
    B.twistEquivalence.unitIso.hom.app S = B.evalTwist S :=
  (rfl)

/-- The inverse of the counit of `twistEquivalence` is the evaluation of `H`-torsors. -/
@[simp]
lemma twistEquivalence_counitIso_inv_app (T : Torsor H) :
    B.twistEquivalence.counitIso.inv.app T = B.swap.evalTwist T :=
  (rfl)

/-- The twist of the `G`-torsor underlying `B` is the trivial `H`-torsor: the identity of `B` is a
global section of `Isom(B, B)`. -/
def trivialIsoTwistLeft : trivial H ≅ B.twist B.left :=
  asIso ((trivialHomEquiv _).symm
    ⟨fun U ↦ isomOfHom (𝟙 B.left) U, fun f ↦ map_isomOfHom (𝟙 B.left) f⟩)

/-- The trivialization of the twist of `B` sends a section `h` of `H` to its action on `B`. -/
@[simp]
lemma isomApply_trivialIsoTwistLeft_hom {U : Cᵒᵖ} (h : H.obj.obj U) (p : B.left.sheaf.obj.obj U) :
    isomApply (P := B.left) (Q := B.left) (B.trivialIsoTwistLeft.hom.hom.hom.app U h) p =
      B.iso.inv.hom.app U (h • B.iso.hom.hom.app U p) := by
  rw [trivialIsoTwistLeft, asIso_hom, trivialHomEquiv_symm_apply_hom_app, isomApply_twist_smul,
    isomApply_isomOfHom, id_hom]
  simp

/-- A bitorsor `B` under `G` and `H` induces the bijection `[S] ↦ [Isom(S, B)]` from isomorphism
classes of `G`-torsors to isomorphism classes of `H`-torsors. It sends the class of `B` to the class
of the trivial torsor (`nonabelianH1Equiv_mk_left`), so in general it does not preserve the base
points. -/
def nonabelianH1Equiv : NonabelianH1 G ≃ NonabelianH1 H :=
  NonabelianH1.skeletonEquiv.trans
    (B.twistEquivalence.skeletonIsoCat.objEquiv.trans NonabelianH1.skeletonEquiv.symm)

/-- The class of `S` goes to the class of its twist. -/
@[simp]
lemma nonabelianH1Equiv_mk (S : Torsor G) :
    B.nonabelianH1Equiv (.mk S) = .mk (B.twist S) := by
  rw [nonabelianH1Equiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq,
    NonabelianH1.skeletonEquiv_mk, NonabelianH1.skeletonEquiv_mk]
  exact Functor.mapSkeleton_obj_toSkeleton _ S

/-- The inverse sends the class of `T` to the class of its twist by `B.swap`. -/
@[simp]
lemma nonabelianH1Equiv_symm_mk (T : Torsor H) :
    B.nonabelianH1Equiv.symm (.mk T) = .mk (B.swap.twist T) := by
  rw [Equiv.symm_apply_eq, nonabelianH1Equiv_mk]
  exact NonabelianH1.mk_eq_mk_of_hom (B.swap.evalTwist T)

/-- The class of the `G`-torsor underlying `B` goes to the class of the trivial `H`-torsor. -/
lemma nonabelianH1Equiv_mk_left : B.nonabelianH1Equiv (.mk B.left) = 1 := by
  rw [nonabelianH1Equiv_mk, NonabelianH1.one_def]
  exact (NonabelianH1.mk_eq_mk_of_hom B.trivialIsoTwistLeft.hom).symm

end Equivalence

end Bitorsor

end CategoryTheory.Sheaf
