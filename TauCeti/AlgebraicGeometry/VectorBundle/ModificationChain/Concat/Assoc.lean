/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Concat.Basic

/-!
# Associativity of the concatenation of chains of modifications

Let `E₀ ⤳ ⋯ ⤳ E_k`, `F₀ ⤳ ⋯ ⤳ F_l` and `G₀ ⤳ ⋯ ⤳ G_m` be chains of modifications of vector bundles
of rank `n` on a scheme `X`, with isomorphisms `E_k ≅ F₀` and `F_l ≅ G₀`. Concatenating the first
two chains first gives a chain with `(k + l) + m` modifications, and concatenating the last two
first gives one with `k + (l + m)` modifications. We show that they are naturally isomorphic after
reindexing along `k + l + m = k + (l + m)`, compatibly with the identifications of their parts with
the three chains.

The isomorphism is constructed from its parts with
`TauCeti.AlgebraicGeometry.ModificationChain.isoConcatMk`, first for the concatenation of the first
two chains and then for the whole chain.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.ComposableTriple`: composable triples of chains;
* `TauCeti.AlgebraicGeometry.ModificationChain.concatAssoc`: concatenation is associative.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} {n k l m : ℕ} {U : Fin k → X.Opens} {V : Fin l → X.Opens}
  {T : Fin m → X.Opens}

variable {U₁₂ : Fin (k + l) → X.Opens} {U₂₃ : Fin (l + m) → X.Opens}
  {U₁₂₃ : Fin (k + l + m) → X.Opens} {U₁₂₃' : Fin (k + (l + m)) → X.Opens}

variable (n U V T) in
/-- **Composable triples of chains**: chains `E₀ ⤳ ⋯ ⤳ E_k`, `F₀ ⤳ ⋯ ⤳ F_l` and `G₀ ⤳ ⋯ ⤳ G_m` with
isomorphisms `E_k ≅ F₀` and `F_l ≅ G₀`, encoded as a composable pair of the first two chains
together with the third chain and the isomorphism `F_l ≅ G₀`. -/
abbrev ComposableTriple : Type _ :=
  CategoricalPullback (CategoricalPullback.π₂ (bundleFunctor n U (Fin.last k))
    (bundleFunctor n V 0) ⋙ bundleFunctor n V (Fin.last l)) (bundleFunctor n T 0)

namespace ComposableTriple

-- The bodies are exposed because `concatFst_obj_iso_hom_hom` and `concatSnd_obj_iso_hom_hom`
-- compare morphisms whose sources and targets involve the objects of the images.
/-- The last two chains of a composable triple. -/
@[expose]
def tail : ComposableTriple n U V T ⥤ ComposablePair n V T :=
  -- The two bracketings of `π₁ ⋙ π₂ ⋙ bundleFunctor n V (Fin.last l)` are equal by definition.
  CategoricalPullback.patchingFunctor (P := CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₂ _ _)
    (Q := CategoricalPullback.π₂ _ _)
    (CatCommSq.iso (CategoricalPullback.π₁ _ _) (CategoricalPullback.π₂ _ _)
      (CategoricalPullback.π₂ _ _ ⋙ bundleFunctor n V (Fin.last l)) (bundleFunctor n T 0))

/-- Concatenating the first two chains of a composable triple. -/
@[expose]
def concatFst (h₁₂ : U₁₂ = Fin.append U V) :
    ComposableTriple n U V T ⥤ ComposablePair n U₁₂ T :=
  -- The index `Fin.last (k + l)` is by definition `Fin.natAdd k (Fin.last l)`, so the last bundle
  -- of the concatenation is the last bundle of its last part, where `concatCompDrop` applies. The
  -- bracketings of the composites of functors are equal by definition.
  CategoricalPullback.patchingFunctor (P := CategoricalPullback.π₁ _ _ ⋙ concat n h₁₂)
    (Q := CategoricalPullback.π₂ _ _)
    (Functor.isoWhiskerLeft (CategoricalPullback.π₁ _ _)
        (Functor.isoWhiskerRight (concatCompDrop n h₁₂) (bundleFunctor n V (Fin.last l))) ≪≫
      CatCommSq.iso (CategoricalPullback.π₁ _ _) (CategoricalPullback.π₂ _ _) _ _)

/-- Concatenating the last two chains of a composable triple. -/
@[expose]
def concatSnd (h₂₃ : U₂₃ = Fin.append V T) :
    ComposableTriple n U V T ⥤ ComposablePair n U U₂₃ :=
  -- By definition bundle `0` of the concatenation is bundle `0` of its first part, where
  -- `concatCompTake` applies, and `tail ⋙ π₁` is `π₁ ⋙ π₂`. The bracketings of the composites of
  -- functors are equal by definition.
  CategoricalPullback.patchingFunctor
    (P := CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₁ _ _) (Q := tail ⋙ concat n h₂₃)
    (Functor.isoWhiskerLeft (CategoricalPullback.π₁ _ _)
        (CatCommSq.iso (CategoricalPullback.π₁ _ _) (CategoricalPullback.π₂ _ _)
          (bundleFunctor n U (Fin.last k)) (bundleFunctor n V 0)) ≪≫
      Functor.isoWhiskerLeft tail
        (Functor.isoWhiskerRight (concatCompTake n h₂₃).symm (bundleFunctor n V 0)))

@[simp] theorem tail_obj_fst (P : ComposableTriple n U V T) : (tail.obj P).fst = P.fst.snd := (rfl)

@[simp] theorem tail_obj_snd (P : ComposableTriple n U V T) : (tail.obj P).snd = P.snd := (rfl)

@[simp] theorem tail_obj_iso (P : ComposableTriple n U V T) : (tail.obj P).iso = P.iso := (rfl)

@[simp] theorem tail_map_fst {P Q : ComposableTriple n U V T} (f : P ⟶ Q) :
    (tail.map f).fst = f.fst.snd := (rfl)

@[simp] theorem tail_map_snd {P Q : ComposableTriple n U V T} (f : P ⟶ Q) :
    (tail.map f).snd = f.snd := (rfl)

section

variable (h₁₂ : U₁₂ = Fin.append U V) (h₂₃ : U₂₃ = Fin.append V T)

@[simp] theorem concatFst_obj_fst (P : ComposableTriple n U V T) :
    ((concatFst h₁₂).obj P).fst = (concat n h₁₂).obj P.fst := (rfl)

@[simp] theorem concatFst_obj_snd (P : ComposableTriple n U V T) :
    ((concatFst h₁₂).obj P).snd = P.snd := (rfl)

@[simp] theorem concatFst_map_fst {P Q : ComposableTriple n U V T} (f : P ⟶ Q) :
    ((concatFst h₁₂).map f).fst = (concat n h₁₂).map f.fst := (rfl)

@[simp] theorem concatFst_map_snd {P Q : ComposableTriple n U V T} (f : P ⟶ Q) :
    ((concatFst h₁₂).map f).snd = f.snd := (rfl)

@[simp] theorem concatSnd_obj_fst (P : ComposableTriple n U V T) :
    ((concatSnd h₂₃).obj P).fst = P.fst.fst := (rfl)

@[simp] theorem concatSnd_obj_snd (P : ComposableTriple n U V T) :
    ((concatSnd h₂₃).obj P).snd = (concat n h₂₃).obj (tail.obj P) := (rfl)

@[simp] theorem concatSnd_map_fst {P Q : ComposableTriple n U V T} (f : P ⟶ Q) :
    ((concatSnd h₂₃).map f).fst = f.fst.fst := (rfl)

@[simp] theorem concatSnd_map_snd {P Q : ComposableTriple n U V T} (f : P ⟶ Q) :
    ((concatSnd h₂₃).map f).snd = (concat n h₂₃).map (tail.map f) := (rfl)

/-- The isomorphism gluing the concatenation of the first two chains to the third chain. -/
@[simp] theorem concatFst_obj_iso_hom_hom (P : ComposableTriple n U V T) :
    ((concatFst h₁₂).obj P).iso.hom.hom =
      ((concatCompDrop n h₁₂).hom.app P.fst).app (Fin.last l) ≫ P.iso.hom.hom := (rfl)

@[simp] theorem concatFst_obj_iso_inv_hom (P : ComposableTriple n U V T) :
    ((concatFst h₁₂).obj P).iso.inv.hom =
      P.iso.inv.hom ≫ ((concatCompDrop n h₁₂).inv.app P.fst).app (Fin.last l) := (rfl)

/-- The isomorphism gluing the first chain to the concatenation of the last two chains. -/
@[simp] theorem concatSnd_obj_iso_hom_hom (P : ComposableTriple n U V T) :
    ((concatSnd h₂₃).obj P).iso.hom.hom =
      P.fst.iso.hom.hom ≫ ((concatCompTake n h₂₃).inv.app (tail.obj P)).app 0 := (rfl)

@[simp] theorem concatSnd_obj_iso_inv_hom (P : ComposableTriple n U V T) :
    ((concatSnd h₂₃).obj P).iso.inv.hom =
      ((concatCompTake n h₂₃).hom.app (tail.obj P)).app 0 ≫ P.fst.iso.inv.hom := (rfl)

end

end ComposableTriple

variable (h₁₂ : U₁₂ = Fin.append U V) (h₂₃ : U₂₃ = Fin.append V T)
  (h : U₁₂₃ = Fin.append U₁₂ T) (h' : U₁₂₃' = Fin.append U U₂₃)

variable (n) in
/-- Regarding a chain with `k + (l + m)` modifications as one with `k + l + m` modifications. -/
abbrev castAssoc : ModificationChain n U₁₂₃' ⥤ ModificationChain n U₁₂₃ :=
  ModificationChain.cast n (Nat.add_assoc k l m) (by rw [h, h', h₁₂, h₂₃, Fin.append_assoc])

-- By definition `cast`, `take` and `drop` are coarsenings, so the lemmas on coarsening twice apply
-- to them. For `castTakeTake` and `castTakeDrop` the composites of the index maps also agree by
-- definition. For `castDrop` they agree only propositionally.

variable (n) in
/-- The first `k` modifications do not depend on the bracketing of `k + l + m`. -/
private def castTakeTake : (castAssoc n h₁₂ h₂₃ h h' ⋙ take n h) ⋙ take n h₁₂ ≅ take n h' :=
  Functor.isoWhiskerRight (coarsenComp _ _ _ _) _ ≪≫ coarsenCompOfEq _ _ _ _ rfl _

variable (n) in
/-- The middle `l` modifications do not depend on the bracketing of `k + l + m`. -/
private def castTakeDrop :
    (castAssoc n h₁₂ h₂₃ h h' ⋙ take n h) ⋙ drop n h₁₂ ≅ drop n h' ⋙ take n h₂₃ :=
  Functor.isoWhiskerRight (coarsenComp _ _ _ _) _ ≪≫ coarsenComp (k' := k + l) _ _ _ _ ≪≫
    (coarsenCompOfEq _ _ _ _ rfl _ : drop n h' ⋙ take n h₂₃ ≅ _).symm

variable (n) in
/-- The last `m` modifications do not depend on the bracketing of `k + l + m`. -/
private def castDrop : castAssoc n h₁₂ h₂₃ h h' ⋙ drop n h ≅ drop n h' ⋙ drop n h₂₃ :=
  coarsenComp (k' := k + l + m) _ _ _ _ ≪≫
    (coarsenCompOfEq _ _ _ _ (by ext; simp [Nat.add_assoc]) _ : drop n h' ⋙ drop n h₂₃ ≅ _).symm

-- In the first step of the proofs of the component lemmas below, the components of a composite of
-- whiskered isomorphisms are by definition the composites of the components. The bundles of the
-- parts of a chain are also by definition bundles of the chain, so the components of `castTakeTake`
-- and `castTakeDrop` are identities. In `castDrop` the indices `(k + l) + j` and `k + (l + j)`
-- agree only propositionally. `simp` cannot take the first step, because the functors between the
-- factors, such as `(F ⋙ G) ⋙ H` and `F ⋙ G ⋙ H`, are equal only by definition, so `Iso.trans_hom`
-- does not apply.

private theorem castTakeTake_hom_app_app (C : ModificationChain n U₁₂₃') (j : Fin (k + 1)) :
    ((castTakeTake n h₁₂ h₂₃ h h').hom.app C).app j =
      𝟙 (C.bundle (j.castLE (by omega))).obj := by
  have hc : ((castTakeTake n h₁₂ h₂₃ h h').hom.app C).app j =
      𝟙 (C.bundle (j.castLE (by omega))).obj ≫ 𝟙 (C.bundle (j.castLE (by omega))).obj :=
    congrArg₂ (· ≫ ·) (coarsenComp_hom_app_app _ _ _ _ C _)
      ((coarsenCompOfEq_hom_app_app _ _ _ _ rfl _ C j).trans (eqToHom_refl _ _))
  exact hc.trans (Category.id_comp _)

private theorem castTakeDrop_hom_app_app (C : ModificationChain n U₁₂₃') (j : Fin (l + 1)) :
    ((castTakeDrop n h₁₂ h₂₃ h h').hom.app C).app j =
      𝟙 (C.bundle (Fin.natAdd k (j.castLE (by omega) : Fin (l + m + 1)))).obj := by
  let E := (C.bundle (Fin.natAdd k (j.castLE (by omega) : Fin (l + m + 1)))).obj
  have hc : ((castTakeDrop n h₁₂ h₂₃ h h').hom.app C).app j = 𝟙 E ≫ 𝟙 E ≫ 𝟙 E :=
    congrArg₂ (· ≫ ·) (coarsenComp_hom_app_app _ _ _ _ C _)
      (congrArg₂ (· ≫ ·) (coarsenComp_hom_app_app (k' := k + l) _ _ _ _ C j)
        ((coarsenCompOfEq_inv_app_app _ _ _ _ rfl _ C j).trans (eqToHom_refl _ _)))
  rw [hc, Category.id_comp, Category.id_comp]

private theorem castDrop_hom_app_app (C : ModificationChain n U₁₂₃') (j : Fin (m + 1)) :
    ((castDrop n h₁₂ h₂₃ h h').hom.app C).app j =
      eqToHom congr((C.bundle $(Fin.ext (Nat.add_assoc k l j))).obj) := by
  have hc : ((castDrop n h₁₂ h₂₃ h h').hom.app C).app j =
      𝟙 _ ≫ eqToHom congr((C.bundle $(Fin.ext (Nat.add_assoc k l j))).obj) :=
    congrArg₂ (· ≫ ·) (coarsenComp_hom_app_app (k' := k + l + m) _ _ _ _ C j)
      (coarsenCompOfEq_inv_app_app _ _ _ _ _ _ C j)
  exact hc.trans (Category.id_comp _)

/-- The concatenation bracketed to the right, with `k + l + m` modifications. -/
private abbrev concatRight : ComposableTriple n U V T ⥤ ModificationChain n U₁₂₃ :=
  ComposableTriple.concatSnd h₂₃ ⋙ concat n h' ⋙ castAssoc n h₁₂ h₂₃ h h'

-- In the next three definitions, `concatSnd h₂₃ ⋙ π₁` is by definition `π₁ ⋙ π₁`, and
-- `concatSnd h₂₃ ⋙ π₂` is `tail ⋙ concat n h₂₃`. The functors `tail ⋙ π₁` and `tail ⋙ π₂` are by
-- definition `π₁ ⋙ π₂` and `π₂`.

/-- The first chain is the first part of `concatRight`. -/
private def concatRightFst : (concatRight (n := n) h₁₂ h₂₃ h h' ⋙ take n h) ⋙ take n h₁₂ ≅
    CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₁ _ _ :=
  Functor.isoWhiskerLeft (ComposableTriple.concatSnd h₂₃ ⋙ concat n h')
      (castTakeTake n h₁₂ h₂₃ h h') ≪≫
    Functor.isoWhiskerLeft (ComposableTriple.concatSnd h₂₃) (concatCompTake n h')

/-- The second chain is the middle part of `concatRight`. -/
private def concatRightSnd : (concatRight (n := n) h₁₂ h₂₃ h h' ⋙ take n h) ⋙ drop n h₁₂ ≅
    CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₂ _ _ :=
  Functor.isoWhiskerLeft (ComposableTriple.concatSnd h₂₃ ⋙ concat n h')
      (castTakeDrop n h₁₂ h₂₃ h h') ≪≫
    Functor.isoWhiskerLeft (ComposableTriple.concatSnd h₂₃)
      (Functor.isoWhiskerRight (concatCompDrop n h') (take n h₂₃)) ≪≫
    Functor.isoWhiskerLeft ComposableTriple.tail (concatCompTake n h₂₃)

/-- The third chain is the last part of `concatRight`. -/
private def concatRightThd : concatRight (n := n) h₁₂ h₂₃ h h' ⋙ drop n h ≅
    CategoricalPullback.π₂ _ _ :=
  Functor.isoWhiskerLeft (ComposableTriple.concatSnd h₂₃ ⋙ concat n h')
      (castDrop n h₁₂ h₂₃ h h') ≪≫
    Functor.isoWhiskerLeft (ComposableTriple.concatSnd h₂₃)
      (Functor.isoWhiskerRight (concatCompDrop n h') (drop n h₂₃)) ≪≫
    Functor.isoWhiskerLeft ComposableTriple.tail (concatCompDrop n h₂₃)

variable (P : ComposableTriple n U V T)

private theorem concatRightFst_hom_app_app (j : Fin (k + 1)) :
    ((concatRightFst h₁₂ h₂₃ h h').hom.app P).app j =
      ((concatCompTake n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app j := by
  have hc : ((concatRightFst h₁₂ h₂₃ h h').hom.app P).app j = 𝟙 _ ≫
      ((concatCompTake n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app j :=
    congrArg (· ≫ _) (castTakeTake_hom_app_app h₁₂ h₂₃ h h' _ j)
  exact hc.trans (Category.id_comp _)

private theorem concatRightSnd_hom_app_app (j : Fin (l + 1)) :
    ((concatRightSnd h₁₂ h₂₃ h h').hom.app P).app j =
      ((concatCompDrop n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app
          (j.castLE (by omega)) ≫
        ((concatCompTake n h₂₃).hom.app (ComposableTriple.tail.obj P)).app j := by
  have hc : ((concatRightSnd h₁₂ h₂₃ h h').hom.app P).app j = 𝟙 _ ≫
      ((concatCompDrop n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app
          (j.castLE (by omega)) ≫
        ((concatCompTake n h₂₃).hom.app (ComposableTriple.tail.obj P)).app j :=
    congrArg (· ≫ _) (castTakeDrop_hom_app_app h₁₂ h₂₃ h h' _ j)
  exact hc.trans (Category.id_comp _)

private theorem concatRightThd_hom_app_app (j : Fin (m + 1)) :
    ((concatRightThd h₁₂ h₂₃ h h').hom.app P).app j =
      eqToHom congr((((concat n h').obj ((ComposableTriple.concatSnd h₂₃).obj P)).bundle
          $(Fin.ext (Nat.add_assoc k l j))).obj) ≫
        ((concatCompDrop n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app
            (Fin.natAdd l j) ≫
          ((concatCompDrop n h₂₃).hom.app (ComposableTriple.tail.obj P)).app j :=
  congrArg (· ≫ _) (castDrop_hom_app_app h₁₂ h₂₃ h h' _ j)

private theorem concatRightFst_comp_iso :
    ((concatRightFst h₁₂ h₂₃ h h').hom.app P).app (Fin.last k) ≫ P.fst.iso.hom.hom =
      ((concatRightSnd h₁₂ h₂₃ h h').hom.app P).app 0 := by
  -- The identification of the first bundles of the second chain in `concat n h₂₃`.
  let e := (bundleFunctor n V 0 ⋙ FixedRank.toFiniteLocallyFree X n).mapIso
    ((concatCompTake n h₂₃).app (ComposableTriple.tail.obj P))
  have hs := concatCompTake_hom_app_app_last h' ((ComposableTriple.concatSnd h₂₃).obj P)
  rw [ComposableTriple.concatSnd_obj_iso_hom_hom] at hs
  rw [concatRightFst_hom_app_app, concatRightSnd_hom_app_app]
  -- By definition `e.hom` and `e.inv` are the components at `0` of the isomorphism of chains.
  exact (Iso.comp_inv_eq e).mp ((Category.assoc _ _ _).trans hs)

private theorem concatRightSnd_comp_iso :
    ((concatRightSnd h₁₂ h₂₃ h h').hom.app P).app (Fin.last l) ≫ P.iso.hom.hom =
      ((concatRightThd h₁₂ h₂₃ h h').hom.app P).app 0 := by
  rw [concatRightSnd_hom_app_app, concatRightThd_hom_app_app,
    ← concatCompTake_hom_app_app_last h₂₃ (ComposableTriple.tail.obj P)]
  -- For the index `0` the morphism `eqToHom` is by definition an identity.
  exact (Category.assoc _ _ _).trans (Category.id_comp _).symm

variable (n) in
/-- The first `k + l` modifications of the concatenation bracketed to the right are the
concatenation of the first two chains. -/
private def concatRightTake : concatRight (n := n) h₁₂ h₂₃ h h' ⋙ take n h ≅
    CategoricalPullback.π₁ _ _ ⋙ concat n h₁₂ :=
  isoConcatMk (concatRightFst h₁₂ h₂₃ h h') (concatRightSnd h₁₂ h₂₃ h h')
    (concatRightFst_comp_iso h₁₂ h₂₃ h h')

private theorem concatRightTake_hom_app_app_castLE (j : Fin (k + 1)) :
    ((concatRightTake n h₁₂ h₂₃ h h').hom.app P).app (j.castLE (by omega)) ≫
        ((concatCompTake n h₁₂).hom.app P.fst).app j =
      ((concatRightFst h₁₂ h₂₃ h h').hom.app P).app j := by
  rw [concatRightTake]
  exact isoConcatMk_hom_app_app_castLE (K := CategoricalPullback.π₁ _ _) _ _ _ P j

private theorem concatRightTake_hom_app_app_natAdd (j : Fin (l + 1)) :
    ((concatRightTake n h₁₂ h₂₃ h h').hom.app P).app (Fin.natAdd k j : Fin (k + l + 1)) ≫
        ((concatCompDrop n h₁₂).hom.app P.fst).app j =
      ((concatRightSnd h₁₂ h₂₃ h h').hom.app P).app j := by
  rw [concatRightTake]
  exact isoConcatMk_hom_app_app_natAdd (K := CategoricalPullback.π₁ _ _) _ _ _ P j

private theorem concatRightTake_comp_iso :
    ((concatRightTake n h₁₂ h₂₃ h h').hom.app P).app (Fin.last (k + l)) ≫
        ((ComposableTriple.concatFst h₁₂).obj P).iso.hom.hom =
      ((concatRightThd h₁₂ h₂₃ h h').hom.app P).app 0 := by
  rw [ComposableTriple.concatFst_obj_iso_hom_hom, ← concatRightSnd_comp_iso,
    ← concatRightTake_hom_app_app_natAdd]
  -- The first chain of `concatFst` is by definition the concatenation of the first two chains, and
  -- `Fin.last (k + l)` is by definition `Fin.natAdd k (Fin.last l)`.
  exact (Category.assoc _ _ _).symm

variable (n) in
/-- **Concatenation of chains is associative.** For composable chains `E₀ ⤳ ⋯ ⤳ E_k`,
`F₀ ⤳ ⋯ ⤳ F_l` and `G₀ ⤳ ⋯ ⤳ G_m`, concatenating the last two chains first and concatenating the
first two chains first give naturally isomorphic chains. The isomorphism is compatible with the
identifications of the parts of both concatenations with the three chains
(`concatAssoc_hom_app_app_castLE`, `concatAssoc_hom_app_app_castLE_natAdd`,
`concatAssoc_hom_app_app_natAdd`). -/
def concatAssoc :
    ComposableTriple.concatSnd h₂₃ ⋙ concat n h' ⋙ castAssoc n h₁₂ h₂₃ h h' ≅
      ComposableTriple.concatFst h₁₂ ⋙ concat n h :=
  -- By definition `concatFst h₁₂ ⋙ π₁` is `π₁ ⋙ concat n h₁₂`, and `concatFst h₁₂ ⋙ π₂` is `π₂`.
  isoConcatMk (concatRightTake n h₁₂ h₂₃ h h') (concatRightThd h₁₂ h₂₃ h h')
    (concatRightTake_comp_iso h₁₂ h₂₃ h h')

private theorem concatAssoc_inv_app_app_comp_concatRightTake (i : Fin (k + l + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').inv.app P).app (i.castLE (by omega)) ≫
        ((concatRightTake n h₁₂ h₂₃ h h').hom.app P).app i =
      ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app i := by
  rw [concatAssoc]
  exact isoConcatMk_inv_app_app_castLE (K := ComposableTriple.concatFst h₁₂) _ _ _ P i

private theorem concatAssoc_hom_app_app_comp_concatCompTake (i : Fin (k + l + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').hom.app P).app (i.castLE (by omega)) ≫
        ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app i =
      ((concatRightTake n h₁₂ h₂₃ h h').hom.app P).app i := by
  rw [concatAssoc]
  exact isoConcatMk_hom_app_app_castLE (K := ComposableTriple.concatFst h₁₂) _ _ _ P i

-- In the last step of the proofs for the first two chains below, the first chain of `concatFst` is
-- by definition the concatenation of the first two chains, so the composites can be regrouped.

/-- On the bundles of the first chain, `concatAssoc` is compatible with the identifications of these
bundles in both concatenations. -/
@[reassoc (attr := simp)]
theorem concatAssoc_hom_app_app_castLE (j : Fin (k + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').hom.app P).app (j.castLE (by omega)) ≫
        ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app
            (j.castLE (by omega)) ≫
          ((concatCompTake n h₁₂).hom.app P.fst).app j =
      ((concatCompTake n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app j := by
  rw [← concatRightFst_hom_app_app h₁₂ h₂₃ h h', ← concatRightTake_hom_app_app_castLE]
  exact (Category.assoc _ _ _).symm.trans
    congr($(concatAssoc_hom_app_app_comp_concatCompTake h₁₂ h₂₃ h h' P (j.castLE (by omega))) ≫ _)

/-- On the bundles of the second chain, `concatAssoc` is compatible with the identifications of
these bundles in both concatenations. -/
@[reassoc (attr := simp)]
theorem concatAssoc_hom_app_app_castLE_natAdd (j : Fin (l + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').hom.app P).app
          ((Fin.natAdd k j : Fin (k + l + 1)).castLE (by omega)) ≫
        ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app
            (Fin.natAdd k j : Fin (k + l + 1)) ≫
          ((concatCompDrop n h₁₂).hom.app P.fst).app j =
      ((concatCompDrop n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app
          (j.castLE (by omega)) ≫
        ((concatCompTake n h₂₃).hom.app (ComposableTriple.tail.obj P)).app j := by
  rw [← concatRightSnd_hom_app_app h₁₂ h₂₃ h h', ← concatRightTake_hom_app_app_natAdd]
  exact (Category.assoc _ _ _).symm.trans
    congr($(concatAssoc_hom_app_app_comp_concatCompTake h₁₂ h₂₃ h h' P
      (Fin.natAdd k j : Fin (k + l + 1))) ≫ _)

-- `simp` proves the `reassoc` form of this lemma.
/-- On the bundles of the third chain, `concatAssoc` is compatible with the identifications of these
bundles in both concatenations. The indices of such a bundle in the two concatenations are
`(k + l) + j` and `k + (l + j)`. -/
@[simp, reassoc]
theorem concatAssoc_hom_app_app_natAdd (j : Fin (m + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').hom.app P).app (Fin.natAdd (k + l) j) ≫
        ((concatCompDrop n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app j =
      eqToHom congr((((concat n h').obj ((ComposableTriple.concatSnd h₂₃).obj P)).bundle
          $(Fin.ext (Nat.add_assoc k l j))).obj) ≫
        ((concatCompDrop n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app
            (Fin.natAdd l j) ≫
          ((concatCompDrop n h₂₃).hom.app (ComposableTriple.tail.obj P)).app j := by
  rw [concatAssoc]
  exact (isoConcatMk_hom_app_app_natAdd (K := ComposableTriple.concatFst h₁₂) _ _ _ P j).trans
    (concatRightThd_hom_app_app h₁₂ h₂₃ h h' P j)

/-- On the bundles of the first chain, the inverse of `concatAssoc` is compatible with the
identifications of these bundles in both concatenations. -/
@[simp, reassoc]
theorem concatAssoc_inv_app_app_castLE (j : Fin (k + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').inv.app P).app (j.castLE (by omega)) ≫
        ((concatCompTake n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app j =
      ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app
          (j.castLE (by omega)) ≫
        ((concatCompTake n h₁₂).hom.app P.fst).app j := by
  rw [← concatRightFst_hom_app_app h₁₂ h₂₃ h h', ← concatRightTake_hom_app_app_castLE]
  exact (Category.assoc _ _ _).symm.trans
    congr($(concatAssoc_inv_app_app_comp_concatRightTake h₁₂ h₂₃ h h' P (j.castLE (by omega))) ≫ _)

/-- On the bundles of the second chain, the inverse of `concatAssoc` is compatible with the
identifications of these bundles in both concatenations. -/
@[reassoc (attr := simp)]
theorem concatAssoc_inv_app_app_castLE_natAdd (j : Fin (l + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').inv.app P).app
          ((Fin.natAdd k j : Fin (k + l + 1)).castLE (by omega)) ≫
        ((concatCompDrop n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app
            (j.castLE (by omega)) ≫
          ((concatCompTake n h₂₃).hom.app (ComposableTriple.tail.obj P)).app j =
      ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app
          (Fin.natAdd k j : Fin (k + l + 1)) ≫
        ((concatCompDrop n h₁₂).hom.app P.fst).app j := by
  have hs := (concatRightTake_hom_app_app_natAdd h₁₂ h₂₃ h h' P j).trans
    (concatRightSnd_hom_app_app h₁₂ h₂₃ h h' P j)
  exact congr(_ ≫ $hs).symm.trans ((Category.assoc _ _ _).symm.trans
    congr($(concatAssoc_inv_app_app_comp_concatRightTake h₁₂ h₂₃ h h' P (Fin.natAdd k j)) ≫ _))

/-- On the bundles of the third chain, the inverse of `concatAssoc` is compatible with the
identifications of these bundles in both concatenations. -/
@[simp, reassoc]
theorem concatAssoc_inv_app_app_natAdd (j : Fin (m + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').inv.app P).app (Fin.natAdd (k + l) j) ≫
        eqToHom congr((((concat n h').obj ((ComposableTriple.concatSnd h₂₃).obj P)).bundle
            $(Fin.ext (Nat.add_assoc k l j))).obj) ≫
          ((concatCompDrop n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app
              (Fin.natAdd l j) ≫
            ((concatCompDrop n h₂₃).hom.app (ComposableTriple.tail.obj P)).app j =
      ((concatCompDrop n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app j := by
  rw [concatAssoc]
  exact congr(_ ≫ $(concatRightThd_hom_app_app h₁₂ h₂₃ h h' P j)).symm.trans
    (isoConcatMk_inv_app_app_natAdd (K := ComposableTriple.concatFst h₁₂) _ _ _ P j)

end

end TauCeti.AlgebraicGeometry.ModificationChain
