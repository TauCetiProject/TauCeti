/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Coarsen
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Map

/-!
# Concatenation of chains of modifications

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` and `F₀ ⤳ F₁ ⤳ ⋯ ⤳ F_l` be chains of modifications of vector bundles of
rank `n` on a scheme `X`, along opens `U₀, …, U_{k-1}` and `V₀, …, V_{l-1}`. An isomorphism
`E_k ≅ F₀` glues them to a chain

`E₀ ⤳ ⋯ ⤳ E_k ≅ F₀ ⤳ ⋯ ⤳ F_l`

with `k + l` modifications, along the opens `U₀, …, U_{k-1}, V₀, …, V_{l-1}`. For Hecke
modifications this composes chains modified at two families of legs.

Conversely a chain along the concatenated tuple of opens splits at the bundle `E_k`. We show that
splitting is an equivalence onto the category of composable pairs, which is the categorical pullback
of the last bundle of the first chain and the first bundle of the second (`split`). Concatenation is
defined as its inverse. It is therefore functorial, and isomorphisms to a concatenation are given by
isomorphisms of the two parts which agree at the common bundle (`isoConcatMk`). This gives the
compatibility with pullback of chains and the comparison of the two ways to concatenate three
chains.

The tuple of opens `W` of a concatenation is a variable with a hypothesis `W = Fin.append U V`. The
opens coming from legs are of this form, see `TauCeti.AlgebraicGeometry.legsCompl_sumElim`, although
not by definition. The functorial construction which appends a single bundle along a modification is
`TauCeti.AlgebraicGeometry.ModificationChain.snoc`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.take`,
  `TauCeti.AlgebraicGeometry.ModificationChain.drop`: the first `k` and the last `l` modifications;
* `TauCeti.AlgebraicGeometry.ModificationChain.ComposablePair`: composable pairs of chains;
* `TauCeti.AlgebraicGeometry.ModificationChain.split`: splitting a chain, an equivalence;
* `TauCeti.AlgebraicGeometry.ModificationChain.concat`: concatenation, with its two parts
  `TauCeti.AlgebraicGeometry.ModificationChain.concatCompTake` and
  `TauCeti.AlgebraicGeometry.ModificationChain.concatCompDrop`, and the equivalence
  `TauCeti.AlgebraicGeometry.ModificationChain.concatEquivalence` inverse to splitting;
* `TauCeti.AlgebraicGeometry.ModificationChain.isoConcatMk`: isomorphisms to a concatenation;
* `TauCeti.AlgebraicGeometry.ModificationChain.concatPullback`: concatenation commutes with
  pullback;
* `TauCeti.AlgebraicGeometry.ModificationChain.concatAssoc`: concatenation is associative.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X Y : Scheme.{u}} {n k l m : ℕ} {U : Fin k → X.Opens} {V : Fin l → X.Opens}
  {T : Fin m → X.Opens} {W : Fin (k + l) → X.Opens}

/-! ### The two parts of a chain -/

section Parts

variable (h : W = Fin.append U V)

-- The body is exposed because the bundles of the parts of a chain are by definition those of the
-- chain, which the statements about `split` and `concat` use.
variable (n) in
/-- **The first part of a chain.** For a tuple of opens `W` which is the concatenation of `U` and
`V`, it sends a chain `E₀ ⤳ ⋯ ⤳ E_{k + l}` along `W` to the chain `E₀ ⤳ ⋯ ⤳ E_k` along `U`. -/
@[expose]
def take : ModificationChain n W ⥤ ModificationChain n U :=
  coarsen (Fin.castLEOrderEmb (by omega)).toOrderHom fun j i h₁ h₂ ↦ by
    obtain rfl : i = j.castAdd l :=
      le_antisymm (Fin.castSucc_lt_succ_iff.mp h₂) (Fin.castSucc_le_castSucc_iff.mp h₁)
    simp [h]

variable (n) in
/-- **The last part of a chain.** For a tuple of opens `W` which is the concatenation of `U` and
`V`, it sends a chain `E₀ ⤳ ⋯ ⤳ E_{k + l}` along `W` to the chain `E_k ⤳ ⋯ ⤳ E_{k + l}` along
`V`. -/
@[expose]
def drop : ModificationChain n W ⥤ ModificationChain n V :=
  coarsen (k := k + l) (Fin.natAddOrderEmb (m := l + 1) k).toOrderHom fun j i h₁ h₂ ↦ by
    obtain rfl : i = j.natAdd k :=
      le_antisymm (Fin.castSucc_lt_succ_iff.mp h₂) (Fin.castSucc_le_castSucc_iff.mp h₁)
    simp [h]

@[simp] theorem take_obj_bundle (C : ModificationChain n W) (j : Fin (k + 1)) :
    ((take n h).obj C).bundle j = C.bundle (j.castLE (by omega)) := (rfl)

@[simp] theorem take_map_app {C D : ModificationChain n W} (f : C ⟶ D) (j : Fin (k + 1)) :
    ((take n h).map f).app j = f.app (j.castLE (by omega)) := (rfl)

@[simp] theorem drop_obj_bundle (C : ModificationChain n W) (j : Fin (l + 1)) :
    ((drop n h).obj C).bundle j = C.bundle (Fin.natAdd k j) := (rfl)

@[simp] theorem drop_map_app {C D : ModificationChain n W} (f : C ⟶ D) (j : Fin (l + 1)) :
    ((drop n h).map f).app j = f.app (Fin.natAdd k j) := (rfl)

/-- The modifications of the first part are the first `k` modifications, restricted to the equal
opens `U_j`. -/
@[simp] theorem take_obj_modification_hom (C : ModificationChain n W) (j : Fin k) :
    (((take n h).obj C).modification j).hom =
      restrictOpenHom (by simp [h]) (C.modification (j.castAdd l)).hom :=
  -- The modifications of a coarsened chain are by definition composites, here of length one.
  congrArg Iso.hom (composite_castSucc_succ C (U j) (j.castAdd l) _)

@[simp] theorem take_obj_modification_inv (C : ModificationChain n W) (j : Fin k) :
    (((take n h).obj C).modification j).inv =
      restrictOpenHom (by simp [h]) (C.modification (j.castAdd l)).inv :=
  -- As for `take_obj_modification_hom`.
  composite_castSucc_succ_inv C (U j) (j.castAdd l) _

/-- The modifications of the last part are the last `l` modifications, restricted to the equal
opens `V_j`. -/
@[simp] theorem drop_obj_modification_hom (C : ModificationChain n W) (j : Fin l) :
    (((drop n h).obj C).modification j).hom =
      restrictOpenHom (by simp [h]) (C.modification (j.natAdd k)).hom :=
  -- As for `take_obj_modification_hom`.
  congrArg Iso.hom (composite_castSucc_succ C (V j) (j.natAdd k) _)

@[simp] theorem drop_obj_modification_inv (C : ModificationChain n W) (j : Fin l) :
    (((drop n h).obj C).modification j).inv =
      restrictOpenHom (by simp [h]) (C.modification (j.natAdd k)).inv :=
  -- As for `take_obj_modification_hom`.
  composite_castSucc_succ_inv C (V j) (j.natAdd k) _

/-- Morphisms of chains are equal when they agree on both parts. -/
theorem hom_ext_of_take_of_drop {C D : ModificationChain n W} {f g : C ⟶ D}
    (h₁ : (take n h).map f = (take n h).map g) (h₂ : (drop n h).map f = (drop n h).map g) :
    f = g := by
  refine hom_ext ((Fin.forall_fin_add (m := k) (n := l + 1) _).mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩)
  · have w := congr(($h₁).app j.castSucc)
    rw [take_map_app, take_map_app] at w
    -- The indices `j.castSucc.castLE _` and `j.castAdd (l + 1)` are equal by definition.
    exact w
  · have w := congr(($h₂).app j)
    rwa [drop_map_app, drop_map_app] at w

end Parts

/-! ### Splitting a chain at an intermediate bundle -/

variable (n U V) in
/-- **Composable pairs of chains**: a chain `E₀ ⤳ ⋯ ⤳ E_k` along the opens `U_j`, a chain
`F₀ ⤳ ⋯ ⤳ F_l` along the opens `V_j`, and an isomorphism `E_k ≅ F₀`. -/
abbrev ComposablePair : Type _ :=
  CategoricalPullback (bundleFunctor n U (Fin.last k)) (bundleFunctor n V 0)

section Split

variable (h : W = Fin.append U V)

variable (n) in
/-- **Splitting a chain at the bundle `E_k`**: the chain `E₀ ⤳ ⋯ ⤳ E_{k + l}` is sent to the pair of
`E₀ ⤳ ⋯ ⤳ E_k` and `E_k ⤳ ⋯ ⤳ E_{k + l}`, with the identity of `E_k`. -/
@[expose]
def split : ModificationChain n W ⥤ ComposablePair n U V :=
  -- The last bundle of the first part and the first bundle of the last part are both `E_k`, by
  -- definition.
  CategoricalPullback.patchingFunctor (P := take n h) (Q := drop n h) (Iso.refl _)

@[simp] theorem split_obj_fst (C : ModificationChain n W) :
    ((split n h).obj C).fst = (take n h).obj C := (rfl)

@[simp] theorem split_obj_snd (C : ModificationChain n W) :
    ((split n h).obj C).snd = (drop n h).obj C := (rfl)

/-- The two parts of a chain are glued along the identity of `E_k`. -/
@[simp] theorem split_obj_iso (C : ModificationChain n W) :
    ((split n h).obj C).iso = Iso.refl (C.bundle (Fin.natAdd k (0 : Fin (l + 1)))) := (rfl)

@[simp] theorem split_map_fst {C D : ModificationChain n W} (f : C ⟶ D) :
    ((split n h).map f).fst = (take n h).map f := (rfl)

@[simp] theorem split_map_snd {C D : ModificationChain n W} (f : C ⟶ D) :
    ((split n h).map f).snd = (drop n h).map f := (rfl)

-- The bundles of the two parts of a chain are by definition bundles of the chain. So the
-- modifications of the parts, restricted to the equal opens `W_i`, can be compared with those of
-- the chain.

private theorem restrictOpenHom_take_obj_modification (C : ModificationChain n W) (j : Fin k)
    (hj : W (j.castAdd l) ≤ U j) :
    restrictOpenHom hj (((take n h).obj C).modification j).hom =
      (C.modification (j.castAdd l)).hom :=
  (congrArg (restrictOpenHom hj) (take_obj_modification_hom h C j)).trans
    ((restrictOpenHom_trans _ hj _).trans (restrictOpenHom_rfl _))

private theorem restrictOpenHom_drop_obj_modification (C : ModificationChain n W) (j : Fin l)
    (hj : W (j.natAdd k) ≤ V j) :
    restrictOpenHom hj (((drop n h).obj C).modification j).hom =
      (C.modification (j.natAdd k)).hom :=
  (congrArg (restrictOpenHom hj) (drop_obj_modification_hom h C j)).trans
    ((restrictOpenHom_trans _ hj _).trans (restrictOpenHom_rfl _))

instance : (split n h).Faithful where
  map_injective w := hom_ext_of_take_of_drop h congr(($w).fst) congr(($w).snd)

instance : (split n h).Full where
  map_surjective {C D} g := by
    -- The bundles of the two parts of `C` and `D` are by definition those of `C` and `D`, so the
    -- components of the two parts of `g` agree at `E_k`.
    have hg : g.fst.app (Fin.last k) = g.snd.app 0 := by
      have w := congr(($(g.w)).hom)
      simp only [split_obj_iso, Iso.refl_hom, bundleFunctor_map] at w
      exact (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
    -- They glue to a family of morphisms of the bundles of `C` and `D`.
    obtain ⟨f, h₁, h₂⟩ : ∃ f : ∀ i, (C.bundle i).obj ⟶ (D.bundle i).obj,
        (∀ j : Fin (k + 1), f (j.castLE (by omega)) = g.fst.app j) ∧
          ∀ j : Fin (l + 1), f (Fin.natAdd k j) = g.snd.app j :=
      ⟨Fin.addCases (m := k) (n := l + 1) (motive := fun i ↦ (C.bundle i).obj ⟶ (D.bundle i).obj)
        (fun j ↦ g.fst.app j.castSucc) (fun j ↦ g.snd.app j),
        Fin.lastCases ((Fin.addCases_right 0).trans hg.symm) fun j ↦ Fin.addCases_left j,
        fun j ↦ Fin.addCases_right j⟩
    -- This family commutes with the modifications because the two parts of `g` do.
    refine ⟨⟨f, (Fin.forall_fin_add _).mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩,
      CategoricalPullback.hom_ext (hom_ext h₁) (hom_ext h₂)⟩
    · have hj : W (j.castAdd l) ≤ U j := by simp [h]
      have w := (CommSq.restrictOpenHom hj ⟨g.fst.comm j⟩).w
      rw [← h₁, ← h₁] at w
      exact congr($(restrictOpenHom_take_obj_modification h C j hj) ≫ _).symm.trans
        (w.trans congr(_ ≫ $(restrictOpenHom_take_obj_modification h D j hj)))
    · have hj : W (j.natAdd k) ≤ V j := by simp [h]
      have w := (CommSq.restrictOpenHom hj ⟨g.snd.comm j⟩).w
      rw [← h₂, ← h₂] at w
      exact congr($(restrictOpenHom_drop_obj_modification h C j hj) ≫ _).symm.trans
        (w.trans congr(_ ≫ $(restrictOpenHom_drop_obj_modification h D j hj)))

/-- A modification over `O`, transported along isomorphisms of bundles and restricted to `O'`. -/
private def mapModification {O O' : X.Opens} (h : O' ≤ O) {E E' F F' : FiniteLocallyFreeSheaf X}
    (m : (FiniteLocallyFreeSheaf.pullback (ι O)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (ι O)).obj F) (a : E' ≅ E) (b : F' ≅ F) :
    (FiniteLocallyFreeSheaf.pullback (ι O')).obj E' ≅
      (FiniteLocallyFreeSheaf.pullback (ι O')).obj F' :=
  (FiniteLocallyFreeSheaf.pullback (ι O')).mapIso a ≪≫ asIso (restrictOpenHom h m.hom) ≪≫
    (FiniteLocallyFreeSheaf.pullback (ι O')).mapIso b.symm

private theorem restrictOpenHom_mapModification {O O' : X.Opens} (h : O' = O)
    {E E' F F' : FiniteLocallyFreeSheaf X}
    (m : (FiniteLocallyFreeSheaf.pullback (ι O)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (ι O)).obj F) (a : E' ≅ E) (b : F' ≅ F) :
    restrictOpenHom h.ge (mapModification h.le m a b).hom ≫
        (FiniteLocallyFreeSheaf.pullback (ι O)).map b.hom =
      (FiniteLocallyFreeSheaf.pullback (ι O)).map a.hom ≫ m.hom := by
  subst h
  simp [mapModification, ← Functor.map_comp]

instance : (split n h).EssSurj where
  mem_essImage P := by
    have hU (j : Fin k) : U j = W (j.castAdd l) := by simp [h]
    have hV (j : Fin l) : V j = W (j.natAdd k) := by simp [h]
    -- The bundles are `E₀, …, E_{k - 1}, F₀, …, F_l`.
    let z : Fin (k + (l + 1)) → FixedRank X n := Fin.append (Fin.init P.fst.bundle) P.snd.bundle
    let v (j : Fin (l + 1)) : z (j.natAdd k) ≅ P.snd.bundle j := eqToIso (Fin.append_right _ _ j)
    obtain ⟨u, hu⟩ : ∃ u : ∀ j : Fin (k + 1), z (j.castLE (by omega)) ≅ P.fst.bundle j,
        u (Fin.last k) = v 0 ≪≫ P.iso.symm :=
      ⟨Fin.lastCases _ fun j ↦ eqToIso (Fin.append_left (Fin.init P.fst.bundle) P.snd.bundle j),
        Fin.lastCases_last⟩
    let u' j := (FixedRank.toFiniteLocallyFree X n).mapIso (u j)
    let v' j := (FixedRank.toFiniteLocallyFree X n).mapIso (v j)
    let M (j : Fin (k + l)) := (FiniteLocallyFreeSheaf.pullback (ι (W j))).obj (z j.castSucc).obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι (W j))).obj (z j.succ).obj
    obtain ⟨μ, h₁, h₂⟩ : ∃ μ : ∀ j, M j,
        (∀ j, μ (j.castAdd l) = mapModification (hU j).ge
          (P.fst.modification j) (u' j.castSucc) (u' j.succ)) ∧
        ∀ j, μ (j.natAdd k) = mapModification (hV j).ge
          (P.snd.modification j) (v' j.castSucc) (v' j.succ) :=
      ⟨Fin.addCases (motive := M) _ _, Fin.addCases_left, Fin.addCases_right⟩
    let C : ModificationChain n W := ⟨z, μ⟩
    -- The bundles of the two parts of `C` are by definition bundles of `C`, that is some `z i`, so
    -- `u'` and `v'` are families of isomorphisms from the bundles of the two parts of `C`.
    refine ⟨C, ⟨CategoricalPullback.mkIso (isoMk u' fun j ↦ ?_) (isoMk v' fun j ↦ ?_) ?_⟩⟩
    · have hm : (((take n h).obj C).modification j).hom = restrictOpenHom (hU j).le
          (mapModification (hU j).ge (P.fst.modification j) (u' j.castSucc) (u' j.succ)).hom := by
        rw [take_obj_modification_hom, ← h₁ j]
      exact congr($hm ≫ _).trans (restrictOpenHom_mapModification (hU j).symm _ _ _)
    · have hm : (((drop n h).obj C).modification j).hom = restrictOpenHom (hV j).le
          (mapModification (hV j).ge (P.snd.modification j) (v' j.castSucc) (v' j.succ)).hom := by
        rw [drop_obj_modification_hom, ← h₂ j]
      exact congr($hm ≫ _).trans (restrictOpenHom_mapModification (hV j).symm _ _ _)
    · have w : (u (Fin.last k)).hom ≫ P.iso.hom = (v 0).hom :=
        (Iso.eq_comp_inv _).mp congr(($hu).hom)
      rw [split_obj_iso, Iso.refl_hom]
      -- By definition `bundleFunctor` sends `isoMk u'` to `u (Fin.last k)` and `isoMk v'` to `v 0`.
      exact w.trans (Category.id_comp _).symm

/-- **Splitting a chain at an intermediate bundle is an equivalence** between chains along the
concatenated tuple of opens and composable pairs of chains. -/
instance : (split n h).IsEquivalence where

end Split

/-! ### Concatenation -/

section Concat

variable (h : W = Fin.append U V)

variable (n) in
/-- **Concatenation of chains of modifications.** From chains `E₀ ⤳ ⋯ ⤳ E_k` and `F₀ ⤳ ⋯ ⤳ F_l`
and an isomorphism `E_k ≅ F₀` it makes a chain `E₀ ⤳ ⋯ ⤳ E_k ≅ F₀ ⤳ ⋯ ⤳ F_l` with `k + l`
modifications. Its two parts are the given chains (`concatCompTake`, `concatCompDrop`), glued along
the given isomorphism `E_k ≅ F₀` (`concatCompTake_hom_app_last`), and these data determine it up to
isomorphism (`isoConcatMk`). -/
def concat : ComposablePair n U V ⥤ ModificationChain n W := (split n h).asEquivalence.inverse

variable (n) in
/-- Splitting a concatenation gives back the two chains. -/
def concatCompSplit : concat n h ⋙ split n h ≅ 𝟭 _ := (split n h).asEquivalence.counitIso

variable (n) in
/-- Concatenating the two parts of a chain gives back the chain. -/
def splitCompConcat : split n h ⋙ concat n h ≅ 𝟭 _ := (split n h).asEquivalence.unitIso.symm

-- The body is exposed because the statements about the unit and the counit compare isomorphisms
-- between composites of the two functors.
variable (n) in
/-- Composable pairs of chains are equivalent to chains along the concatenated tuple of opens. -/
@[expose, simps functor inverse unitIso counitIso]
def concatEquivalence : ComposablePair n U V ≌ ModificationChain n W where
  functor := concat n h
  inverse := split n h
  unitIso := (concatCompSplit n h).symm
  counitIso := splitCompConcat n h
  functor_unitIso_comp P := by
    -- The functors and isomorphisms are by definition those of `(split n h).asEquivalence.symm`.
    exact (split n h).asEquivalence.symm.functor_unitIso_comp P

instance : (concat n h).IsEquivalence := (concatEquivalence n h).isEquivalence_functor

private theorem split_map_splitCompConcat_hom_app (C : ModificationChain n W) :
    (split n h).map ((splitCompConcat n h).hom.app C) =
      (concatCompSplit n h).hom.app ((split n h).obj C) :=
  ((concatEquivalence n h).unitInv_app_inverse C).symm

private theorem split_map_splitCompConcat_inv_app (C : ModificationChain n W) :
    (split n h).map ((splitCompConcat n h).inv.app C) =
      (concatCompSplit n h).inv.app ((split n h).obj C) :=
  ((concatEquivalence n h).unit_app_inverse C).symm

variable (n) in
/-- The first part of a concatenation is the first chain. -/
def concatCompTake : concat n h ⋙ take n h ≅ CategoricalPullback.π₁ _ _ :=
  Functor.isoWhiskerRight (concatCompSplit n h) (CategoricalPullback.π₁ _ _)

variable (n) in
/-- The last part of a concatenation is the second chain. -/
def concatCompDrop : concat n h ⋙ drop n h ≅ CategoricalPullback.π₂ _ _ :=
  Functor.isoWhiskerRight (concatCompSplit n h) (CategoricalPullback.π₂ _ _)

@[simp] theorem concatCompSplit_hom_app_fst (P : ComposablePair n U V) :
    ((concatCompSplit n h).hom.app P).fst = (concatCompTake n h).hom.app P := (rfl)

@[simp] theorem concatCompSplit_hom_app_snd (P : ComposablePair n U V) :
    ((concatCompSplit n h).hom.app P).snd = (concatCompDrop n h).hom.app P := (rfl)

@[simp] theorem concatCompSplit_inv_app_fst (P : ComposablePair n U V) :
    ((concatCompSplit n h).inv.app P).fst = (concatCompTake n h).inv.app P := (rfl)

@[simp] theorem concatCompSplit_inv_app_snd (P : ComposablePair n U V) :
    ((concatCompSplit n h).inv.app P).snd = (concatCompDrop n h).inv.app P := (rfl)

/-- On the first part of a chain, `splitCompConcat` is `concatCompTake`. -/
@[simp] theorem take_map_splitCompConcat_hom_app (C : ModificationChain n W) :
    (take n h).map ((splitCompConcat n h).hom.app C) =
      (concatCompTake n h).hom.app ((split n h).obj C) :=
  congr(($(split_map_splitCompConcat_hom_app h C)).fst)

/-- On the last part of a chain, `splitCompConcat` is `concatCompDrop`. -/
@[simp] theorem drop_map_splitCompConcat_hom_app (C : ModificationChain n W) :
    (drop n h).map ((splitCompConcat n h).hom.app C) =
      (concatCompDrop n h).hom.app ((split n h).obj C) :=
  congr(($(split_map_splitCompConcat_hom_app h C)).snd)

@[simp] theorem take_map_splitCompConcat_inv_app (C : ModificationChain n W) :
    (take n h).map ((splitCompConcat n h).inv.app C) =
      (concatCompTake n h).inv.app ((split n h).obj C) :=
  congr(($(split_map_splitCompConcat_inv_app h C)).fst)

@[simp] theorem drop_map_splitCompConcat_inv_app (C : ModificationChain n W) :
    (drop n h).map ((splitCompConcat n h).inv.app C) =
      (concatCompDrop n h).inv.app ((split n h).obj C) :=
  congr(($(split_map_splitCompConcat_inv_app h C)).snd)

/-- On the first part, the concatenation of a morphism of pairs is its first component. -/
@[reassoc (attr := simp)]
theorem take_map_concat_map {P Q : ComposablePair n U V} (f : P ⟶ Q) :
    (take n h).map ((concat n h).map f) ≫ (concatCompTake n h).hom.app Q =
      (concatCompTake n h).hom.app P ≫ f.fst :=
  (concatCompTake n h).hom.naturality f

/-- On the last part, the concatenation of a morphism of pairs is its second component. -/
@[reassoc (attr := simp)]
theorem drop_map_concat_map {P Q : ComposablePair n U V} (f : P ⟶ Q) :
    (drop n h).map ((concat n h).map f) ≫ (concatCompDrop n h).hom.app Q =
      (concatCompDrop n h).hom.app P ≫ f.snd :=
  (concatCompDrop n h).hom.naturality f

/-- `take_map_concat_map` on the bundles of the first chain. -/
@[simp, reassoc]
theorem concat_map_app_castLE {P Q : ComposablePair n U V} (f : P ⟶ Q) (j : Fin (k + 1)) :
    ((concat n h).map f).app (j.castLE (by omega)) ≫ ((concatCompTake n h).hom.app Q).app j =
      ((concatCompTake n h).hom.app P).app j ≫ f.fst.app j :=
  -- Both sides are by definition the components of the composites of chains.
  congr(($(take_map_concat_map h f)).app j)

/-- `drop_map_concat_map` on the bundles of the second chain. -/
@[simp, reassoc]
theorem concat_map_app_natAdd {P Q : ComposablePair n U V} (f : P ⟶ Q) (j : Fin (l + 1)) :
    ((concat n h).map f).app (Fin.natAdd k j) ≫ ((concatCompDrop n h).hom.app Q).app j =
      ((concatCompDrop n h).hom.app P).app j ≫ f.snd.app j :=
  -- As for `concat_map_app_castLE`.
  congr(($(drop_map_concat_map h f)).app j)

/-- The first `k` modifications of a concatenation are those of the first chain, restricted to the
equal opens `W_j`. -/
@[reassoc (attr := simp)]
theorem concat_obj_modification_castAdd_hom (P : ComposablePair n U V) (j : Fin k) :
    (((concat n h).obj P).modification (j.castAdd l)).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (((concatCompTake n h).hom.app P).app j.succ) =
      (FiniteLocallyFreeSheaf.pullback _).map
          (((concatCompTake n h).hom.app P).app j.castSucc) ≫
        restrictOpenHom (by simp [h]) (P.fst.modification j).hom := by
  have hj : W (j.castAdd l) ≤ U j := by simp [h]
  exact congr($(restrictOpenHom_take_obj_modification h _ j hj) ≫ _).symm.trans
    (CommSq.restrictOpenHom hj ⟨((concatCompTake n h).hom.app P).comm j⟩).w

/-- The inverses of the first `k` modifications of a concatenation are those of the first chain. -/
@[reassoc (attr := simp)]
theorem concat_obj_modification_castAdd_inv (P : ComposablePair n U V) (j : Fin k) :
    (((concat n h).obj P).modification (j.castAdd l)).inv ≫
        (FiniteLocallyFreeSheaf.pullback _).map
          (((concatCompTake n h).hom.app P).app j.castSucc) =
      (FiniteLocallyFreeSheaf.pullback _).map (((concatCompTake n h).hom.app P).app j.succ) ≫
        restrictOpenHom (by simp [h]) (P.fst.modification j).inv := by
  have hW (j) : W (j.castAdd l) ≤ U j := by simp [h]
  exact (CommSq.horiz_inv (i := ((restrict hW).obj P.fst).modification j)
    ⟨concat_obj_modification_castAdd_hom h P j⟩).w.trans
      congr(_ ≫ $(restrict_obj_modification_inv hW P.fst j))

/-- The last `l` modifications of a concatenation are those of the second chain, restricted to the
equal opens `W_{k + j}`. -/
@[reassoc (attr := simp)]
theorem concat_obj_modification_natAdd_hom (P : ComposablePair n U V) (j : Fin l) :
    (((concat n h).obj P).modification (j.natAdd k)).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (((concatCompDrop n h).hom.app P).app j.succ) =
      (FiniteLocallyFreeSheaf.pullback _).map
          (((concatCompDrop n h).hom.app P).app j.castSucc) ≫
        restrictOpenHom (by simp [h]) (P.snd.modification j).hom := by
  have hj : W (j.natAdd k) ≤ V j := by simp [h]
  exact congr($(restrictOpenHom_drop_obj_modification h _ j hj) ≫ _).symm.trans
    (CommSq.restrictOpenHom hj ⟨((concatCompDrop n h).hom.app P).comm j⟩).w

/-- The inverses of the last `l` modifications of a concatenation are those of the second chain. -/
@[reassoc (attr := simp)]
theorem concat_obj_modification_natAdd_inv (P : ComposablePair n U V) (j : Fin l) :
    (((concat n h).obj P).modification (j.natAdd k)).inv ≫
        (FiniteLocallyFreeSheaf.pullback _).map
          (((concatCompDrop n h).hom.app P).app j.castSucc) =
      (FiniteLocallyFreeSheaf.pullback _).map (((concatCompDrop n h).hom.app P).app j.succ) ≫
        restrictOpenHom (by simp [h]) (P.snd.modification j).inv := by
  have hW (j) : W (j.natAdd k) ≤ V j := by simp [h]
  exact (CommSq.horiz_inv (i := ((restrict hW).obj P.snd).modification j)
    ⟨concat_obj_modification_natAdd_hom h P j⟩).w.trans
      congr(_ ≫ $(restrict_obj_modification_inv hW P.snd j))

/-- The two parts of a concatenation are glued along the given isomorphism `E_k ≅ F₀`. -/
@[reassoc]
theorem concatCompTake_hom_app_last (P : ComposablePair n U V) :
    ((concatCompTake n h).hom.app P).app (Fin.last k) ≫ P.iso.hom.hom =
      ((concatCompDrop n h).hom.app P).app 0 :=
  -- The comparison of the split chain is the identity by definition.
  congr(($(((concatCompSplit n h).hom.app P).w)).hom).trans (Category.id_comp _)

variable {𝒟 : Type*} [Category* 𝒟] {H : 𝒟 ⥤ ModificationChain n W} {K : 𝒟 ⥤ ComposablePair n U V}

variable {h}

variable (a : H ⋙ take n h ≅ K ⋙ CategoricalPullback.π₁ _ _)
  (b : H ⋙ drop n h ≅ K ⋙ CategoricalPullback.π₂ _ _)
  (w : ∀ A, (a.hom.app A).app (Fin.last k) ≫ (K.obj A).iso.hom.hom = (b.hom.app A).app 0)

/-- The isomorphism of split chains underlying `isoConcatMk`. -/
private def splitIso : H ⋙ split n h ≅ K :=
  CategoricalPullback.mkNatIso (J := H ⋙ split n h) a b
    (CategoricalPullback.mkNatIso_coherence (H ⋙ split n h) K a b fun A ↦
      -- The comparison of the split chain is the identity by definition.
      ObjectProperty.hom_ext _ ((w A).trans (Category.id_comp _).symm))

/-- **Isomorphisms to a concatenation.** A functor `H` to chains is identified with a concatenation
by isomorphisms of its two parts with the two chains which agree at the common bundle. -/
def isoConcatMk : H ≅ K ⋙ concat n h :=
  Iso.isoCompInverse (H := (concatEquivalence n h).symm) (splitIso a b w)

private theorem split_map_isoConcatMk_hom_app (A : 𝒟) :
    (split n h).map ((isoConcatMk a b w).hom.app A) ≫ (concatCompSplit n h).hom.app (K.obj A) =
      (splitIso a b w).hom.app A := by
  have hA : (isoConcatMk a b w).hom.app A =
      (splitCompConcat n h).inv.app (H.obj A) ≫ (concat n h).map ((splitIso a b w).hom.app A) :=
    Iso.isoCompInverse_hom_app (H := (concatEquivalence n h).symm) (splitIso a b w) A
  rw [hA, Functor.map_comp, Category.assoc, split_map_splitCompConcat_inv_app]
  exact congr(_ ≫ $((concatCompSplit n h).hom.naturality ((splitIso a b w).hom.app A))).trans
    (Iso.inv_hom_id_app_assoc _ _ _)

/-- On the first parts, `isoConcatMk a b w` is `a`. -/
@[reassoc (attr := simp)]
theorem take_map_isoConcatMk_hom_app (A : 𝒟) :
    (take n h).map ((isoConcatMk a b w).hom.app A) ≫ (concatCompTake n h).hom.app (K.obj A) =
      a.hom.app A :=
  congr(($(split_map_isoConcatMk_hom_app a b w A)).fst)

/-- On the last parts, `isoConcatMk a b w` is `b`. -/
@[reassoc (attr := simp)]
theorem drop_map_isoConcatMk_hom_app (A : 𝒟) :
    (drop n h).map ((isoConcatMk a b w).hom.app A) ≫ (concatCompDrop n h).hom.app (K.obj A) =
      b.hom.app A :=
  congr(($(split_map_isoConcatMk_hom_app a b w A)).snd)

-- The `reassoc` forms of this lemma and of the next one are not simp lemmas: `simp` proves them.
/-- On the bundles of the first chain, `isoConcatMk a b w` is `a`. -/
@[simp, reassoc]
theorem isoConcatMk_hom_app_app_castLE (A : 𝒟) (j : Fin (k + 1)) :
    ((isoConcatMk a b w).hom.app A).app (j.castLE (by omega)) ≫
        ((concatCompTake n h).hom.app (K.obj A)).app j = (a.hom.app A).app j :=
  -- The left-hand side is by definition the component of the composite of chains.
  congr(($(take_map_isoConcatMk_hom_app a b w A)).app j)

/-- On the bundles of the second chain, `isoConcatMk a b w` is `b`. -/
@[simp, reassoc]
theorem isoConcatMk_hom_app_app_natAdd (A : 𝒟) (j : Fin (l + 1)) :
    ((isoConcatMk a b w).hom.app A).app (Fin.natAdd k j) ≫
        ((concatCompDrop n h).hom.app (K.obj A)).app j = (b.hom.app A).app j :=
  -- As for `isoConcatMk_hom_app_app_castLE`.
  congr(($(drop_map_isoConcatMk_hom_app a b w A)).app j)

/-- On the first parts, the inverse of `isoConcatMk a b w` is the inverse of `a`. -/
@[reassoc (attr := simp)]
theorem take_map_isoConcatMk_inv_app (A : 𝒟) :
    (take n h).map ((isoConcatMk a b w).inv.app A) ≫ a.hom.app A =
      (concatCompTake n h).hom.app (K.obj A) := by
  rw [← take_map_isoConcatMk_hom_app a b w, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- On the last parts, the inverse of `isoConcatMk a b w` is the inverse of `b`. -/
@[reassoc (attr := simp)]
theorem drop_map_isoConcatMk_inv_app (A : 𝒟) :
    (drop n h).map ((isoConcatMk a b w).inv.app A) ≫ b.hom.app A =
      (concatCompDrop n h).hom.app (K.obj A) := by
  rw [← drop_map_isoConcatMk_hom_app a b w, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- `take_map_isoConcatMk_inv_app` on the bundles of the first chain. -/
@[simp, reassoc]
theorem isoConcatMk_inv_app_app_castLE (A : 𝒟) (j : Fin (k + 1)) :
    ((isoConcatMk a b w).inv.app A).app (j.castLE (by omega)) ≫ (a.hom.app A).app j =
      ((concatCompTake n h).hom.app (K.obj A)).app j :=
  -- As for `isoConcatMk_hom_app_app_castLE`.
  congr(($(take_map_isoConcatMk_inv_app a b w A)).app j)

/-- `drop_map_isoConcatMk_inv_app` on the bundles of the second chain. -/
@[simp, reassoc]
theorem isoConcatMk_inv_app_app_natAdd (A : 𝒟) (j : Fin (l + 1)) :
    ((isoConcatMk a b w).inv.app A).app (Fin.natAdd k j) ≫ (b.hom.app A).app j =
      ((concatCompDrop n h).hom.app (K.obj A)).app j :=
  -- As for `isoConcatMk_hom_app_app_castLE`.
  congr(($(drop_map_isoConcatMk_inv_app a b w A)).app j)

end Concat

/-! ### Compatibility with pullback -/

section Pullback

variable (g : Y ⟶ X) {U' : Fin k → Y.Opens} {V' : Fin l → Y.Opens} {W' : Fin (k + l) → Y.Opens}

section ComposablePair

variable (hU : ∀ j, U' j ≤ g ⁻¹ᵁ U j) (hV : ∀ j, V' j ≤ g ⁻¹ᵁ V j)

/-- The transformation of cospans inducing `ComposablePair.pullback`. The squares commute strictly:
the bundles of a pulled-back chain are by definition the pullbacks of the bundles. -/
@[expose, simps]
def pullbackCospanTransform : CatCospanTransform (bundleFunctor n U (Fin.last k))
    (bundleFunctor n V 0) (bundleFunctor n U' (Fin.last k)) (bundleFunctor n V' 0) where
  left := ModificationChain.pullback g hU
  base := FixedRank.pullback g
  right := ModificationChain.pullback g hV
  squareLeft := ⟨Iso.refl _⟩
  squareRight := ⟨Iso.refl _⟩

/-- **Pullback of composable pairs of chains** along `g : Y ⟶ X`. -/
@[expose]
def ComposablePair.pullback : ComposablePair n U V ⥤ ComposablePair n U' V' :=
  CategoricalPullback.map (pullbackCospanTransform g hU hV)

@[simp] theorem ComposablePair.pullback_obj_fst (P : ComposablePair n U V) :
    ((ComposablePair.pullback g hU hV).obj P).fst =
      (ModificationChain.pullback g hU).obj P.fst := (rfl)

@[simp] theorem ComposablePair.pullback_obj_snd (P : ComposablePair n U V) :
    ((ComposablePair.pullback g hU hV).obj P).snd =
      (ModificationChain.pullback g hV).obj P.snd := (rfl)

/-- The isomorphism `E_k ≅ F₀` of the pulled-back pair is the pullback of the given one. -/
@[simp] theorem ComposablePair.pullback_obj_iso_hom (P : ComposablePair n U V) :
    ((ComposablePair.pullback g hU hV).obj P).iso.hom = (FixedRank.pullback g).map P.iso.hom :=
  (CategoricalPullback.map_obj_iso_hom (pullbackCospanTransform g hU hV) P).trans
    -- The two squares of the transformation commute strictly.
    ((Category.id_comp _).trans (Category.comp_id _))

@[simp] theorem ComposablePair.pullback_obj_iso_inv (P : ComposablePair n U V) :
    ((ComposablePair.pullback g hU hV).obj P).iso.inv = (FixedRank.pullback g).map P.iso.inv :=
  congrArg Iso.inv (Iso.ext (β := (FixedRank.pullback g).mapIso P.iso)
    (ComposablePair.pullback_obj_iso_hom g hU hV P))

@[simp] theorem ComposablePair.pullback_map_fst {P Q : ComposablePair n U V} (f : P ⟶ Q) :
    ((ComposablePair.pullback g hU hV).map f).fst =
      (ModificationChain.pullback g hU).map f.fst := (rfl)

@[simp] theorem ComposablePair.pullback_map_snd {P Q : ComposablePair n U V} (f : P ⟶ Q) :
    ((ComposablePair.pullback g hU hV).map f).snd =
      (ModificationChain.pullback g hV).map f.snd := (rfl)

end ComposablePair

variable (h : W = Fin.append U V) (h' : W' = Fin.append U' V') (hW : ∀ j, W' j ≤ g ⁻¹ᵁ W j)

include h h' hW

/-- If the concatenation of `U'` and `V'` maps into that of `U` and `V`, then so does `U'` into
`U`. -/
theorem le_preimage_of_append_left (j : Fin k) : U' j ≤ g ⁻¹ᵁ U j := by
  simpa [h, h'] using hW (j.castAdd l)

/-- If the concatenation of `U'` and `V'` maps into that of `U` and `V`, then so does `V'` into
`V`. -/
theorem le_preimage_of_append_right (j : Fin l) : V' j ≤ g ⁻¹ᵁ V j := by
  simpa [h, h'] using hW (j.natAdd k)

variable (n) in
/-- Taking the first part of a chain commutes with pullback. -/
def takePullback :
    take n h ⋙ ModificationChain.pullback g (le_preimage_of_append_left g h h' hW) ≅
      ModificationChain.pullback g hW ⋙ take n h' :=
  coarsenPullback _ _ g hW _ _

variable (n) in
/-- Taking the last part of a chain commutes with pullback. -/
def dropPullback :
    drop n h ⋙ ModificationChain.pullback g (le_preimage_of_append_right g h h' hW) ≅
      ModificationChain.pullback g hW ⋙ drop n h' :=
  coarsenPullback (k := k + l) _ _ g hW _ _

@[simp] theorem takePullback_hom_app_app (C : ModificationChain n W) (j : Fin (k + 1)) :
    ((takePullback n g h h' hW).hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (j.castLE (by omega))).obj) :=
  coarsenPullback_hom_app_app _ _ g hW _ _ C j

@[simp] theorem takePullback_inv_app_app (C : ModificationChain n W) (j : Fin (k + 1)) :
    ((takePullback n g h h' hW).inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (j.castLE (by omega))).obj) :=
  coarsenPullback_inv_app_app _ _ g hW _ _ C j

@[simp] theorem dropPullback_hom_app_app (C : ModificationChain n W) (j : Fin (l + 1)) :
    ((dropPullback n g h h' hW).hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (Fin.natAdd k j)).obj) :=
  coarsenPullback_hom_app_app (k := k + l) _ _ g hW _ _ C j

@[simp] theorem dropPullback_inv_app_app (C : ModificationChain n W) (j : Fin (l + 1)) :
    ((dropPullback n g h h' hW).inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (Fin.natAdd k j)).obj) :=
  coarsenPullback_inv_app_app (k := k + l) _ _ g hW _ _ C j

/-- The first part of the pullback of a concatenation is the pullback of the first chain. -/
private def concatPullbackTake : (concat n h ⋙ ModificationChain.pullback g hW) ⋙ take n h' ≅
    ComposablePair.pullback g (le_preimage_of_append_left g h h' hW)
        (le_preimage_of_append_right g h h' hW) ⋙
      CategoricalPullback.π₁ _ _ :=
  Functor.isoWhiskerLeft (concat n h) (takePullback n g h h' hW).symm ≪≫
    Functor.isoWhiskerRight (concatCompTake n h) (ModificationChain.pullback g _)

/-- The last part of the pullback of a concatenation is the pullback of the second chain. -/
private def concatPullbackDrop : (concat n h ⋙ ModificationChain.pullback g hW) ⋙ drop n h' ≅
    ComposablePair.pullback g (le_preimage_of_append_left g h h' hW)
        (le_preimage_of_append_right g h h' hW) ⋙
      CategoricalPullback.π₂ _ _ :=
  Functor.isoWhiskerLeft (concat n h) (dropPullback n g h h' hW).symm ≪≫
    Functor.isoWhiskerRight (concatCompDrop n h) (ModificationChain.pullback g _)

-- In the first step of the next two proofs, the components of a composite of whiskered isomorphisms
-- are by definition the composites of the components. The bundles of the parts and of the pullback
-- of a chain are also identified by definition. `simp` cannot take this step: the functors between
-- the factors, such as `(F ⋙ G) ⋙ H` and `F ⋙ G ⋙ H`, are equal only by definition, so
-- `Iso.trans_hom` does not apply.

private theorem concatPullbackTake_hom_app_app (P : ComposablePair n U V) (j : Fin (k + 1)) :
    ((concatPullbackTake g h h' hW).hom.app P).app j =
      (FiniteLocallyFreeSheaf.pullback g).map (((concatCompTake n h).hom.app P).app j) := by
  have hc : ((concatPullbackTake g h h' hW).hom.app P).app j =
      ((takePullback n g h h' hW).inv.app ((concat n h).obj P)).app j ≫
        (FiniteLocallyFreeSheaf.pullback g).map (((concatCompTake n h).hom.app P).app j) := rfl
  rw [hc, takePullback_inv_app_app]
  exact Category.id_comp _

private theorem concatPullbackDrop_hom_app_app (P : ComposablePair n U V) (j : Fin (l + 1)) :
    ((concatPullbackDrop g h h' hW).hom.app P).app j =
      (FiniteLocallyFreeSheaf.pullback g).map (((concatCompDrop n h).hom.app P).app j) := by
  have hc : ((concatPullbackDrop g h h' hW).hom.app P).app j =
      ((dropPullback n g h h' hW).inv.app ((concat n h).obj P)).app j ≫
        (FiniteLocallyFreeSheaf.pullback g).map (((concatCompDrop n h).hom.app P).app j) := rfl
  rw [hc, dropPullback_inv_app_app]
  exact Category.id_comp _

/-- **Concatenation commutes with pullback** along `g : Y ⟶ X`. -/
def concatPullback : concat n h ⋙ ModificationChain.pullback g hW ≅
    ComposablePair.pullback g (le_preimage_of_append_left g h h' hW)
        (le_preimage_of_append_right g h h' hW) ⋙
      concat n h' :=
  isoConcatMk (concatPullbackTake g h h' hW) (concatPullbackDrop g h h' hW) fun P ↦ by
    have hP := congr((FiniteLocallyFreeSheaf.pullback g).map $(concatCompTake_hom_app_last h P))
    replace hP := (CategoryTheory.Functor.map_comp _ _ _).symm.trans hP
    rw [concatPullbackTake_hom_app_app, concatPullbackDrop_hom_app_app,
      ComposablePair.pullback_obj_iso_hom]
    -- The morphism underlying the pullback of a morphism of bundles of rank `n` is by definition
    -- the pullback of the underlying morphism.
    exact hP

-- As for `isoConcatMk`, `simp` proves the `reassoc` forms of this lemma and of the next one.
/-- On the first parts, `concatPullback` is the pullback of `concatCompTake`. -/
@[simp, reassoc]
theorem concatPullback_hom_app_app_castLE (P : ComposablePair n U V) (j : Fin (k + 1)) :
    ((concatPullback g h h' hW).hom.app P).app (j.castLE (by omega)) ≫
        ((concatCompTake n h').hom.app ((ComposablePair.pullback g _ _).obj P)).app j =
      (FiniteLocallyFreeSheaf.pullback g).map (((concatCompTake n h).hom.app P).app j) := by
  rw [concatPullback, isoConcatMk_hom_app_app_castLE, concatPullbackTake_hom_app_app]

/-- On the last parts, `concatPullback` is the pullback of `concatCompDrop`. -/
@[simp, reassoc]
theorem concatPullback_hom_app_app_natAdd (P : ComposablePair n U V) (j : Fin (l + 1)) :
    ((concatPullback g h h' hW).hom.app P).app (Fin.natAdd k j) ≫
        ((concatCompDrop n h').hom.app ((ComposablePair.pullback g _ _).obj P)).app j =
      (FiniteLocallyFreeSheaf.pullback g).map (((concatCompDrop n h).hom.app P).app j) := by
  rw [concatPullback, isoConcatMk_hom_app_app_natAdd, concatPullbackDrop_hom_app_app]

@[simp, reassoc]
theorem concatPullback_inv_app_app_castLE (P : ComposablePair n U V) (j : Fin (k + 1)) :
    ((concatPullback g h h' hW).inv.app P).app (j.castLE (by omega)) ≫
        (FiniteLocallyFreeSheaf.pullback g).map (((concatCompTake n h).hom.app P).app j) =
      ((concatCompTake n h').hom.app ((ComposablePair.pullback g _ _).obj P)).app j := by
  rw [concatPullback]
  exact congr(_ ≫ $(concatPullbackTake_hom_app_app g h h' hW P j)).symm.trans
    (isoConcatMk_inv_app_app_castLE _ _ _ P j)

@[simp, reassoc]
theorem concatPullback_inv_app_app_natAdd (P : ComposablePair n U V) (j : Fin (l + 1)) :
    ((concatPullback g h h' hW).inv.app P).app (Fin.natAdd k j) ≫
        (FiniteLocallyFreeSheaf.pullback g).map (((concatCompDrop n h).hom.app P).app j) =
      ((concatCompDrop n h').hom.app ((ComposablePair.pullback g _ _).obj P)).app j := by
  rw [concatPullback]
  exact congr(_ ≫ $(concatPullbackDrop_hom_app_app g h h' hW P j)).symm.trans
    (isoConcatMk_inv_app_app_natAdd _ _ _ P j)

end Pullback

/-! ### Associativity -/

section Assoc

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
  CategoricalPullback.patchingFunctor (P := CategoricalPullback.π₁ _ _ ⋙ CategoricalPullback.π₂ _ _)
    (Q := CategoricalPullback.π₂ _ _)
    (CatCommSq.iso (CategoricalPullback.π₁ _ _) (CategoricalPullback.π₂ _ _)
      (CategoricalPullback.π₂ _ _ ⋙ bundleFunctor n V (Fin.last l)) (bundleFunctor n T 0))

/-- Concatenating the first two chains of a composable triple. -/
@[expose]
def concatFst (h₁₂ : U₁₂ = Fin.append U V) :
    ComposableTriple n U V T ⥤ ComposablePair n U₁₂ T :=
  CategoricalPullback.patchingFunctor (P := CategoricalPullback.π₁ _ _ ⋙ concat n h₁₂)
    (Q := CategoricalPullback.π₂ _ _)
    (Functor.isoWhiskerLeft (CategoricalPullback.π₁ _ _)
        (Functor.isoWhiskerRight (concatCompDrop n h₁₂) (bundleFunctor n V (Fin.last l))) ≪≫
      CatCommSq.iso (CategoricalPullback.π₁ _ _) (CategoricalPullback.π₂ _ _) _ _)

/-- Concatenating the last two chains of a composable triple. -/
@[expose]
def concatSnd (h₂₃ : U₂₃ = Fin.append V T) :
    ComposableTriple n U V T ⥤ ComposablePair n U U₂₃ :=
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
  cast n (Nat.add_assoc k l m) (by rw [h, h', h₁₂, h₂₃, Fin.append_assoc])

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
-- agree only propositionally. As above, `simp` cannot take the first step, because the functors
-- between the factors are equal only by definition.

private theorem castTakeTake_hom_app_app (C : ModificationChain n U₁₂₃') (j : Fin (k + 1)) :
    ((castTakeTake n h₁₂ h₂₃ h h').hom.app C).app j =
      𝟙 (C.bundle (j.castLE (by omega))).obj := by
  have hc : ((castTakeTake n h₁₂ h₂₃ h h').hom.app C).app j =
      𝟙 (C.bundle (j.castLE (by omega))).obj ≫ 𝟙 (C.bundle (j.castLE (by omega))).obj :=
    congrArg₂ (· ≫ ·) (coarsenComp_hom_app_app _ _ _ _ C _)
      (coarsenCompOfEq_hom_app_app _ _ _ _ rfl _ C j)
  exact hc.trans (Category.id_comp _)

private theorem castTakeDrop_hom_app_app (C : ModificationChain n U₁₂₃') (j : Fin (l + 1)) :
    ((castTakeDrop n h₁₂ h₂₃ h h').hom.app C).app j =
      𝟙 (C.bundle (Fin.natAdd k (j.castLE (by omega) : Fin (l + m + 1)))).obj := by
  let E := (C.bundle (Fin.natAdd k (j.castLE (by omega) : Fin (l + m + 1)))).obj
  have hc : ((castTakeDrop n h₁₂ h₂₃ h h').hom.app C).app j = 𝟙 E ≫ 𝟙 E ≫ 𝟙 E :=
    congrArg₂ (· ≫ ·) (coarsenComp_hom_app_app _ _ _ _ C _)
      (congrArg₂ (· ≫ ·) (coarsenComp_hom_app_app (k' := k + l) _ _ _ _ C j)
        (coarsenCompOfEq_inv_app_app _ _ _ _ rfl _ C j))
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
  have hs := concatCompTake_hom_app_last h' ((ComposableTriple.concatSnd h₂₃).obj P)
  rw [ComposableTriple.concatSnd_obj_iso_hom_hom] at hs
  rw [concatRightFst_hom_app_app, concatRightSnd_hom_app_app]
  -- By definition `e.hom` and `e.inv` are the components at `0` of the isomorphism of chains.
  exact (Iso.comp_inv_eq e).mp ((Category.assoc _ _ _).trans hs)

private theorem concatRightSnd_comp_iso :
    ((concatRightSnd h₁₂ h₂₃ h h').hom.app P).app (Fin.last l) ≫ P.iso.hom.hom =
      ((concatRightThd h₁₂ h₂₃ h h').hom.app P).app 0 := by
  rw [concatRightSnd_hom_app_app, concatRightThd_hom_app_app,
    ← concatCompTake_hom_app_last h₂₃ (ComposableTriple.tail.obj P)]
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
(`concatAssoc_hom_app_app_fst`, `concatAssoc_hom_app_app_snd`, `concatAssoc_hom_app_app_thd`). -/
def concatAssoc :
    ComposableTriple.concatSnd h₂₃ ⋙ concat n h' ⋙ castAssoc n h₁₂ h₂₃ h h' ≅
      ComposableTriple.concatFst h₁₂ ⋙ concat n h :=
  isoConcatMk (concatRightTake n h₁₂ h₂₃ h h') (concatRightThd h₁₂ h₂₃ h h')
    (concatRightTake_comp_iso h₁₂ h₂₃ h h')

private theorem concatAssoc_inv_app_app_castLE (i : Fin (k + l + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').inv.app P).app (i.castLE (by omega)) ≫
        ((concatRightTake n h₁₂ h₂₃ h h').hom.app P).app i =
      ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app i := by
  rw [concatAssoc]
  exact isoConcatMk_inv_app_app_castLE (K := ComposableTriple.concatFst h₁₂) _ _ _ P i

private theorem concatAssoc_hom_app_app_castLE (i : Fin (k + l + 1)) :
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
theorem concatAssoc_hom_app_app_fst (j : Fin (k + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').hom.app P).app (j.castLE (by omega)) ≫
        ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app
            (j.castLE (by omega)) ≫
          ((concatCompTake n h₁₂).hom.app P.fst).app j =
      ((concatCompTake n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app j := by
  rw [← concatRightFst_hom_app_app h₁₂ h₂₃ h h', ← concatRightTake_hom_app_app_castLE]
  exact (Category.assoc _ _ _).symm.trans
    congr($(concatAssoc_hom_app_app_castLE h₁₂ h₂₃ h h' P (j.castLE (by omega))) ≫ _)

/-- On the bundles of the second chain, `concatAssoc` is compatible with the identifications of
these bundles in both concatenations. -/
@[reassoc (attr := simp)]
theorem concatAssoc_hom_app_app_snd (j : Fin (l + 1)) :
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
    congr($(concatAssoc_hom_app_app_castLE h₁₂ h₂₃ h h' P (Fin.natAdd k j : Fin (k + l + 1))) ≫ _)

-- `simp` proves the `reassoc` form of this lemma.
/-- On the bundles of the third chain, `concatAssoc` is compatible with the identifications of these
bundles in both concatenations. The indices of such a bundle in the two concatenations are
`(k + l) + j` and `k + (l + j)`. -/
@[simp, reassoc]
theorem concatAssoc_hom_app_app_thd (j : Fin (m + 1)) :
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
theorem concatAssoc_inv_app_app_fst (j : Fin (k + 1)) :
    ((concatAssoc n h₁₂ h₂₃ h h').inv.app P).app (j.castLE (by omega)) ≫
        ((concatCompTake n h').hom.app ((ComposableTriple.concatSnd h₂₃).obj P)).app j =
      ((concatCompTake n h).hom.app ((ComposableTriple.concatFst h₁₂).obj P)).app
          (j.castLE (by omega)) ≫
        ((concatCompTake n h₁₂).hom.app P.fst).app j := by
  rw [← concatRightFst_hom_app_app h₁₂ h₂₃ h h', ← concatRightTake_hom_app_app_castLE]
  exact (Category.assoc _ _ _).symm.trans
    congr($(concatAssoc_inv_app_app_castLE h₁₂ h₂₃ h h' P (j.castLE (by omega))) ≫ _)

/-- On the bundles of the second chain, the inverse of `concatAssoc` is compatible with the
identifications of these bundles in both concatenations. -/
@[reassoc (attr := simp)]
theorem concatAssoc_inv_app_app_snd (j : Fin (l + 1)) :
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
    congr($(concatAssoc_inv_app_app_castLE h₁₂ h₂₃ h h' P (Fin.natAdd k j)) ≫ _))

/-- On the bundles of the third chain, the inverse of `concatAssoc` is compatible with the
identifications of these bundles in both concatenations. -/
@[simp, reassoc]
theorem concatAssoc_inv_app_app_thd (j : Fin (m + 1)) :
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

end Assoc

end

end TauCeti.AlgebraicGeometry.ModificationChain
