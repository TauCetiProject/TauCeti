/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Snoc
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.CategoryTheory.CommSq

/-!
# The partial Frobenius of global shtukas

Let `S` be a scheme over the finite field `k` with Frobenius `Frob_S`, and write
`E^τ = (Frob_S × id_X)^* E` for the Frobenius twist of a vector bundle on `S × X`. A global shtuka
with `m + 1` blocks of legs is a chain of modifications

```text
E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ.
```

The Frobenius twist of the first modification continues the chain by `E₀^τ ⤳ E₁^τ`. Cutting off the
first modification instead gives the chain

```text
E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ,
```

which is again a global shtuka. Its first block of legs is the second one of the given shtuka, and
its last block consists of the images `Frob_S ≫ x_i` of the legs in the first block. This is the
_partial Frobenius_ `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobenius`. On the legs it is
the Frobenius in the coordinates of the first block, and the identity in the others.

As for base change, any legs away from which the new modifications are defined are allowed for the
result (`TauCeti.AlgebraicGeometry.GlobalShtuka.IsPartialFrobeniusAdmissible`). The legs just
described have this property
(`TauCeti.AlgebraicGeometry.GlobalShtuka.isPartialFrobeniusAdmissible_rotateLegs`).

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.IsPartialFrobeniusAdmissible`: the condition on the legs;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.rotateLegs`: the rotated partition, and the legs with
  Frobenius applied to the first block;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobenius`: the partial Frobenius functor;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusCastSuccIso`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusLastIso`: the bundles of the result;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isoPartialFrobeniusObjMk`: isomorphisms to the partial
  Frobenius of a shtuka;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isoPartialFrobeniusOfEqTop`: on shtukas without legs the
  partial Frobenius is isomorphic to the identity.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Hom (pullbackOpenHom)
open FiniteLocallyFreeSheaf (FixedRank frobeniusTwist restrictOpenHom)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I I' : Type*} [Fintype I] [Fintype I'] {m n : ℕ} {ha : Nat.card k = p ^ a}

/-- The condition on legs under which the partial Frobenius sends shtukas with legs `x`, divided
into blocks by `c`, to shtukas with legs `x'`, divided into blocks by `c'`. Away from the legs of
the `j`-th new block, the `(j + 1)`-st modification is defined, and away from those of the last new
block, the Frobenius twist of the first modification is defined. The legs `rotateLegs` satisfy it,
see `isPartialFrobeniusAdmissible_rotateLegs`. -/
structure IsPartialFrobeniusAdmissible (ha : Nat.card k = p ^ a) (c : I → Fin (m + 1))
    (x : I → (S ⟶ Over.mk f)) (c' : I' → Fin (m + 1)) (x' : I' → (S ⟶ Over.mk f)) : Prop where
  castSucc_le (j : Fin m) : legsCompl c' x' j.castSucc ≤ legsCompl c x j.succ
  last_le : legsCompl c' x' (Fin.last m) ≤
    Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ legsCompl c x 0

/-- If all the modifications of shtukas with legs `x` are defined everywhere, in particular if there
are no legs, the partial Frobenius is defined for any legs of the result. -/
theorem IsPartialFrobeniusAdmissible.of_eq_top {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)}
    (hU : ∀ j, legsCompl c x j = ⊤) (c' : I' → Fin (m + 1)) (x' : I' → (S ⟶ Over.mk f)) :
    IsPartialFrobeniusAdmissible ha c x c' x' where
  castSucc_le j := le_top.trans_eq (hU _).symm
  last_le := le_top.trans_eq (by rw [hU, Scheme.Hom.preimage_top])

/-- The effect of the partial Frobenius on the legs. The input is a pair of a partition `c` of the
legs into `m + 1` blocks and the legs `x`. The blocks are rotated, so that the first one becomes the
last one, and each leg `x_i` in the first block is replaced by `Frob_S ≫ x_i`. -/
@[expose, simps]
def rotateLegs (ha : Nat.card k = p ^ a)
    (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f))) :
    (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f)) :=
  (fun i ↦ l.1 i - 1, fun i ↦ if l.1 i = 0 then qPowerFrobeniusOver k a ha S ≫ l.2 i else l.2 i)

/-- The complement of the legs commutes with base change along the `q`-power Frobenius of `S`. For
this morphism `legsCompl_comp` holds without separatedness of `X`, since `Frob_S × id_X` and
`id_S × Frob_X` are inverse to each other on points. -/
theorem legsCompl_qPowerFrobeniusOver_comp (c : I → Fin m) (x : I → (S ⟶ Over.mk f)) (j : Fin m) :
    legsCompl c (fun i ↦ qPowerFrobeniusOver k a ha S ≫ x i) j =
      Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
        legsCompl c x j := by
  have h (x : S ⟶ Over.mk f) (z : ↥(pullback S.hom f)) :
      z ∈ (graphSection (qPowerFrobeniusOver k a ha S ≫ x)).ker.support ↔
        Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha z ∈
          (graphSection x).ker.support := by
    refine ⟨Hom.apply_mem_support_ker (p := (qPowerFrobeniusOver k a ha S).left) ?_, fun hz ↦ ?_⟩
    · rw [partialFrobenius_eq_baseChangeMap, graphSection_comp_baseChangeMap]
    · have h₁ := Hom.apply_mem_support_ker (p := 𝟙 _) ((Category.id_comp _).trans
        (graphSection_qPowerFrobeniusOver_comp ha x)).symm hz
      rwa [partialFrobenius_flip_apply_partialFrobenius_apply
        (IsPullback.of_hasPullback S.hom f).flip ha z] at h₁
  ext z
  rw [SetLike.mem_coe, SetLike.mem_coe, Hom.mem_preimage]
  simp only [mem_legsCompl_iff_notMem_support, h]

section RotateLegs

variable (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f)))

/-- For `j < m`, the complement of the `j`-th block of the legs `rotateLegs` is the complement of
the `(j + 1)`-st block of the given legs. -/
@[simp]
theorem legsCompl_rotateLegs_castSucc (j : Fin m) :
    legsCompl (rotateLegs ha l).1 (rotateLegs ha l).2 j.castSucc = legsCompl l.1 l.2 j.succ := by
  ext z
  simp only [SetLike.mem_coe, mem_legsCompl_iff_notMem_support, rotateLegs_fst, rotateLegs_snd,
    sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
  refine forall₂_congr fun i hi ↦ ?_
  simp [hi]

/-- The complement of the last block of the legs `rotateLegs` is the preimage under the partial
Frobenius `Frob_S × id_X` of the complement of the first block of the given legs. -/
@[simp]
theorem legsCompl_rotateLegs_last :
    legsCompl (rotateLegs ha l).1 (rotateLegs ha l).2 (Fin.last m) =
      Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
        legsCompl l.1 l.2 0 := by
  rw [← legsCompl_qPowerFrobeniusOver_comp]
  ext z
  simp only [SetLike.mem_coe, mem_legsCompl_iff_notMem_support, rotateLegs_fst, rotateLegs_snd,
    sub_eq_iff_eq_add, Fin.last_add_one]
  refine forall₂_congr fun i hi ↦ ?_
  simp [hi]

/-- The partial Frobenius sends shtukas with given legs to shtukas with the legs `rotateLegs`. -/
theorem isPartialFrobeniusAdmissible_rotateLegs :
    IsPartialFrobeniusAdmissible ha l.1 l.2 (rotateLegs ha l).1 (rotateLegs ha l).2 where
  castSucc_le j := (legsCompl_rotateLegs_castSucc l j).le
  last_le := (legsCompl_rotateLegs_last l).le

end RotateLegs

variable {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin (m + 1)} {x' : I' → (S ⟶ Over.mk f)}

/-- The isomorphism `E_{m + 1} ≅ E₀^τ ⤳ E₁^τ` that closes the rotated chain of a shtuka, on an open
on which the Frobenius twist of its first modification is defined. -/
def closingIso (E : GlobalShtuka ha c n x) {W : (pullback S.hom f).Opens}
    (hW : W ≤ Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
      legsCompl c x 0) :
    (FiniteLocallyFreeSheaf.pullback W.ι).obj (E.chain.bundle (Fin.last (m + 1))).obj ≅
      (FiniteLocallyFreeSheaf.pullback W.ι).obj
        ((frobeniusTwist f S ha).obj (E.chain.bundle 1).obj) :=
  (FiniteLocallyFreeSheaf.pullback W.ι).mapIso E.frobeniusIso.symm ≪≫
    (asIso (pullbackOpenHom _ hW (E.chain.modification 0).hom) :)

theorem closingIso_hom (E : GlobalShtuka ha c n x) {W : (pullback S.hom f).Opens} (hW) :
    (E.closingIso (W := W) hW).hom =
      (FiniteLocallyFreeSheaf.pullback W.ι).map E.frobeniusIso.inv ≫
        pullbackOpenHom _ hW (E.chain.modification 0).hom := (rfl)

/-- Restricting `closingIso` to a smaller open gives `closingIso` there. -/
theorem restrictOpenHom_closingIso_hom (E : GlobalShtuka ha c n x)
    {V W : (pullback S.hom f).Opens} (hW) (hV : V ≤ W) :
    restrictOpenHom hV (E.closingIso (W := W) hW).hom = (E.closingIso (hV.trans hW)).hom :=
  -- The bundles of `E.chain.modification 0` have the indices `Fin.castSucc 0` and `Fin.succ 0`.
  -- These agree with `0` and `1` only by unfolding, so `rw` does not find the composite.
  (FiniteLocallyFreeSheaf.restrictOpenHom_comp hV _ _).trans
    (congrArg₂ (· ≫ ·) (FiniteLocallyFreeSheaf.restrictOpenHom_map hV _)
      (Scheme.Hom.restrictOpenHom_pullbackOpenHom _ hV hW _))

/-- `closingIso` is natural in the shtuka. -/
theorem closingIso_hom_naturality {E F : GlobalShtuka ha c n x} (φ : E ⟶ F)
    {W : (pullback S.hom f).Opens} (hW) :
    (FiniteLocallyFreeSheaf.pullback W.ι).map (φ.hom.hom.app (Fin.last (m + 1))) ≫
        (F.closingIso hW).hom =
      (E.closingIso hW).hom ≫ (FiniteLocallyFreeSheaf.pullback W.ι).map
        ((frobeniusTwist f S ha).map (φ.hom.hom.app 1)) := by
  have h₁ : E.frobeniusIso.inv ≫ (frobeniusTwist f S ha).map (φ.hom.hom.app 0) =
      φ.hom.hom.app (Fin.last (m + 1)) ≫ F.frobeniusIso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, frobeniusIso_hom_app_last]
  -- The indices `Fin.castSucc 0` and `Fin.succ 0` in `comm 0` agree with `0` and `1` by unfolding.
  exact (((CommSq.mk h₁).map (FiniteLocallyFreeSheaf.pullback W.ι)).horiz_comp
    (CommSq.pullbackOpenHom _ hW ⟨φ.hom.hom.comm 0⟩)).w.symm

variable (h : IsPartialFrobeniusAdmissible ha c x c' x')

/-- `closingIso` as a natural isomorphism, in the form needed for `ModificationChain.snoc`. -/
private def closingNatIso :
    (forget ha c n x ⋙ ModificationChain.tail n (legsCompl c x) ⋙
        ModificationChain.restrict h.castSucc_le) ⋙
          ModificationChain.bundleFunctor n _ (Fin.last m) ⋙ FixedRank.toFiniteLocallyFree _ n ⋙
            FiniteLocallyFreeSheaf.pullback (legsCompl c' x' (Fin.last m)).ι ≅
      (forget ha c n x ⋙ ModificationChain.bundleFunctor n _ 1 ⋙ FixedRank.pullback
        (Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)) ⋙
          FixedRank.toFiniteLocallyFree _ n ⋙
            FiniteLocallyFreeSheaf.pullback (legsCompl c' x' (Fin.last m)).ι :=
  NatIso.ofComponents (fun E ↦ E.closingIso h.last_le)
    fun φ ↦ closingIso_hom_naturality φ h.last_le

/-- The chain `E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ` underlying the partial Frobenius of a shtuka. -/
private def rotateChain : GlobalShtuka ha c n x ⥤ ModificationChain n (legsCompl c' x') :=
  ModificationChain.snoc _ _ (closingNatIso h)

/-- The first bundles of `rotateChain`. -/
private def rotateChainCastSuccIso (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (((rotateChain h).obj E).bundle j.castSucc).obj ≅ (E.chain.bundle j.succ).obj :=
  ModificationChain.snocCastSuccIso _ _ (closingNatIso h) E j

/-- The last bundle of `rotateChain`. -/
private def rotateChainLastIso (E : GlobalShtuka ha c n x) :
    (((rotateChain h).obj E).bundle (Fin.last (m + 1))).obj ≅
      (frobeniusTwist f S ha).obj (E.chain.bundle 1).obj :=
  ModificationChain.snocLastIso _ _ (closingNatIso h) E

private theorem rotateChain_map_app_castSucc {E F : GlobalShtuka ha c n x} (φ : E ⟶ F)
    (j : Fin (m + 1)) :
    ((rotateChain h).map φ).app j.castSucc ≫ (rotateChainCastSuccIso h F j).hom =
      (rotateChainCastSuccIso h E j).hom ≫ φ.hom.hom.app j.succ :=
  ModificationChain.snoc_map_app_castSucc _ _ (closingNatIso h) φ j

private theorem rotateChain_map_app_last {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    ((rotateChain h).map φ).app (Fin.last (m + 1)) ≫ (rotateChainLastIso h F).hom =
      (rotateChainLastIso h E).hom ≫ (frobeniusTwist f S ha).map (φ.hom.hom.app 1) :=
  ModificationChain.snoc_map_app_last _ _ (closingNatIso h) φ

/-- **The partial Frobenius of global shtukas.** It sends a shtuka
`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ` to `E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ`, whose last modification is the
Frobenius twist of `E₀ ⤳ E₁`. Its bundles are described by `partialFrobeniusCastSuccIso` and
`partialFrobeniusLastIso`. -/
def partialFrobenius : GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x' :=
  lift (rotateChain h) (NatIso.ofComponents (fun E ↦
    (frobeniusTwist f S ha).mapIso (rotateChainCastSuccIso h E 0) ≪≫ (rotateChainLastIso h E).symm)
    fun φ ↦ (((CommSq.mk
      (rotateChain_map_app_castSucc h φ 0)).map (frobeniusTwist f S ha)).vert_comp
        (CommSq.mk (rotateChain_map_app_last h φ)).vert_inv).w)

/-- The `j`-th bundle of the partial Frobenius of a shtuka is `E_{j + 1}`, for `j ≤ m`. -/
def partialFrobeniusCastSuccIso (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    (((partialFrobenius h).obj E).chain.bundle j.castSucc).obj ≅ (E.chain.bundle j.succ).obj :=
  rotateChainCastSuccIso h E j

/-- The last bundle of the partial Frobenius of a shtuka is `E₁^τ`. -/
def partialFrobeniusLastIso (E : GlobalShtuka ha c n x) :
    (((partialFrobenius h).obj E).chain.bundle (Fin.last (m + 1))).obj ≅
      (frobeniusTwist f S ha).obj (E.chain.bundle 1).obj :=
  rotateChainLastIso h E

/-! The results below transfer those on `ModificationChain.snoc` to shtukas. They are matched by
unfolding `partialFrobenius`: by definition, the chain underlying the partial Frobenius of `E` is
`rotateChain`, which is `ModificationChain.snoc` for `closingNatIso`. The chain being extended comes
from `ModificationChain.tail` and `ModificationChain.restrict`, so by definition its `j`-th
modification is `restrictOpenHom _ (E.chain.modification j.succ).hom`. -/

@[reassoc (attr := simp)]
theorem partialFrobenius_map_hom_hom_app_castSucc {E F : GlobalShtuka ha c n x} (φ : E ⟶ F)
    (j : Fin (m + 1)) :
    ((partialFrobenius h).map φ).hom.hom.app j.castSucc ≫
        (partialFrobeniusCastSuccIso h F j).hom =
      (partialFrobeniusCastSuccIso h E j).hom ≫ φ.hom.hom.app j.succ :=
  rotateChain_map_app_castSucc h φ j

@[reassoc (attr := simp)]
theorem partialFrobenius_map_hom_hom_app_last {E F : GlobalShtuka ha c n x} (φ : E ⟶ F) :
    ((partialFrobenius h).map φ).hom.hom.app (Fin.last (m + 1)) ≫
        (partialFrobeniusLastIso h F).hom =
      (partialFrobeniusLastIso h E).hom ≫ (frobeniusTwist f S ha).map (φ.hom.hom.app 1) :=
  rotateChain_map_app_last h φ

/-- All modifications of the partial Frobenius of a shtuka but the last one are modifications of the
given shtuka. -/
@[reassoc (attr := simp)]
theorem partialFrobenius_obj_modification_castSucc (E : GlobalShtuka ha c n x) (j : Fin m) :
    (((partialFrobenius h).obj E).chain.modification j.castSucc).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h E j.succ).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h E j.castSucc).hom ≫
        restrictOpenHom (h.castSucc_le j) (E.chain.modification j.succ).hom :=
  ModificationChain.snoc_obj_modification_castSucc _ _ (closingNatIso h) E j

/-- The last modification of the partial Frobenius of a shtuka is the Frobenius twist of the first
modification of the given shtuka, see `closingIso_hom`. -/
@[reassoc (attr := simp)]
theorem partialFrobenius_obj_modification_last (E : GlobalShtuka ha c n x) :
    (((partialFrobenius h).obj E).chain.modification (Fin.last m)).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusLastIso h E).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h E (Fin.last m)).hom ≫
        (E.closingIso h.last_le).hom :=
  ModificationChain.snoc_obj_modification_last _ _ (closingNatIso h) E

/-- The Frobenius isomorphism of the partial Frobenius of a shtuka is the identity of `E₁^τ`. -/
@[reassoc (attr := simp)]
theorem partialFrobenius_obj_frobeniusIso_hom (E : GlobalShtuka ha c n x) :
    ((partialFrobenius h).obj E).frobeniusIso.hom ≫ (partialFrobeniusLastIso h E).hom =
      (frobeniusTwist f S ha).map (partialFrobeniusCastSuccIso h E 0).hom :=
  (Iso.eq_comp_inv _).1 (congrArg Iso.hom (lift_obj_frobeniusIso _ _ E))

@[reassoc (attr := simp)]
theorem partialFrobenius_obj_frobeniusIso_inv_comp_map (E : GlobalShtuka ha c n x) :
    ((partialFrobenius h).obj E).frobeniusIso.inv ≫
        (frobeniusTwist f S ha).map (partialFrobeniusCastSuccIso h E 0).hom =
      (partialFrobeniusLastIso h E).hom :=
  (Iso.inv_comp_eq _).2 (partialFrobenius_obj_frobeniusIso_hom h E).symm

variable {h} {E : GlobalShtuka ha c n x} {F : GlobalShtuka ha c' n x'}
    (u : ∀ j : Fin (m + 1), (F.chain.bundle j.castSucc).obj ≅ (E.chain.bundle j.succ).obj)
    (v : (F.chain.bundle (Fin.last (m + 1))).obj ≅
      (frobeniusTwist f S ha).obj (E.chain.bundle 1).obj)
    (hu : ∀ j : Fin m, (F.chain.modification j.castSucc).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (u j.succ).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (u j.castSucc).hom ≫
        restrictOpenHom (h.castSucc_le j) (E.chain.modification j.succ).hom)
    (hv : (F.chain.modification (Fin.last m)).hom ≫ (FiniteLocallyFreeSheaf.pullback _).map v.hom =
      (FiniteLocallyFreeSheaf.pullback _).map (u (Fin.last m)).hom ≫
        (E.closingIso h.last_le).hom)
    (hF : F.frobeniusIso.hom ≫ v.hom = (frobeniusTwist f S ha).map (u 0).hom)

/-- An isomorphism from a shtuka `F` to the partial Frobenius of a shtuka `E` is given by
isomorphisms `u` from the first `m + 1` bundles of `F` to `E₁, …, E_{m + 1}` and an isomorphism `v`
from its last bundle to `E₁^τ`, compatible with the modifications and the Frobenius isomorphisms. -/
def isoPartialFrobeniusObjMk : F ≅ (partialFrobenius h).obj E :=
  isoMk (ModificationChain.isoSnocObjMk (e := closingNatIso h) (A := E) u v hu hv) (by
    have h₁ : (ModificationChain.isoSnocObjMk (e := closingNatIso h) (A := E) u v hu hv).hom.app
        (Fin.last (m + 1)) = v.hom ≫ (partialFrobeniusLastIso h E).inv :=
      ModificationChain.isoSnocObjMk_hom_app_last hu hv
    have h₀ : (ModificationChain.isoSnocObjMk (e := closingNatIso h) (A := E) u v hu hv).hom.app
        0 = (u 0).hom ≫ (partialFrobeniusCastSuccIso h E 0).inv :=
      ModificationChain.isoSnocObjMk_hom_app_castSucc hu hv 0
    rw [h₁, h₀]
    exact CommSq.vert_comp_w_of_eq (hF.trans (Category.comp_id _).symm)
      (CommSq.vert_inv (g := (frobeniusTwist f S ha).mapIso (partialFrobeniusCastSuccIso h E 0))
        ⟨(partialFrobenius_obj_frobeniusIso_hom h E).trans (Category.comp_id _).symm⟩).w
      rfl (Functor.map_comp _ _ _).symm)

@[simp]
theorem isoPartialFrobeniusObjMk_hom_app_castSucc (j : Fin (m + 1)) :
    (isoPartialFrobeniusObjMk u v hu hv hF).hom.hom.hom.app j.castSucc =
      (u j).hom ≫ (partialFrobeniusCastSuccIso h E j).inv :=
  (congrArg (ModificationChain.Hom.app · _) (isoMk_hom_hom_hom _ _)).trans
    (ModificationChain.isoSnocObjMk_hom_app_castSucc (e := closingNatIso h) (A := E) hu hv j)

@[simp]
theorem isoPartialFrobeniusObjMk_hom_app_last :
    (isoPartialFrobeniusObjMk u v hu hv hF).hom.hom.hom.app (Fin.last (m + 1)) =
      v.hom ≫ (partialFrobeniusLastIso h E).inv :=
  (congrArg (ModificationChain.Hom.app · _) (isoMk_hom_hom_hom _ _)).trans
    (ModificationChain.isoSnocObjMk_hom_app_last (e := closingNatIso h) (A := E) hu hv)

@[simp]
theorem isoPartialFrobeniusObjMk_inv_app_castSucc (j : Fin (m + 1)) :
    (isoPartialFrobeniusObjMk u v hu hv hF).inv.hom.hom.app j.castSucc =
      (partialFrobeniusCastSuccIso h E j).hom ≫ (u j).inv :=
  (congrArg (ModificationChain.Hom.app · _) (isoMk_inv_hom_hom _ _)).trans
    (ModificationChain.isoSnocObjMk_inv_app_castSucc (e := closingNatIso h) (A := E) hu hv j)

@[simp]
theorem isoPartialFrobeniusObjMk_inv_app_last :
    (isoPartialFrobeniusObjMk u v hu hv hF).inv.hom.hom.app (Fin.last (m + 1)) =
      (partialFrobeniusLastIso h E).hom ≫ v.inv :=
  (congrArg (ModificationChain.Hom.app · _) (isoMk_inv_hom_hom _ _)).trans
    (ModificationChain.isoSnocObjMk_inv_app_last (e := closingNatIso h) (A := E) hu hv)

/-- Naturality of `isoPartialFrobeniusObjMk`: it is checked on the isomorphisms `u` and `u'` of the
first `m + 1` bundles. On the last bundle it follows, since `v` and `v'` are determined by `u 0` and
`u' 0` through the Frobenius isomorphisms. -/
theorem comp_isoPartialFrobeniusObjMk_hom {E' : GlobalShtuka ha c n x}
    {F' : GlobalShtuka ha c' n x'}
    {u' : ∀ j : Fin (m + 1), (F'.chain.bundle j.castSucc).obj ≅ (E'.chain.bundle j.succ).obj}
    {v' : (F'.chain.bundle (Fin.last (m + 1))).obj ≅
      (frobeniusTwist f S ha).obj (E'.chain.bundle 1).obj} (hu') (hv') (hF')
    (φ : E ⟶ E') (ψ : F ⟶ F')
    (h₁ : ∀ j : Fin (m + 1), ψ.hom.hom.app j.castSucc ≫ (u' j).hom =
      (u j).hom ≫ φ.hom.hom.app j.succ) :
    ψ ≫ (isoPartialFrobeniusObjMk (h := h) u' v' hu' hv' hF').hom =
      (isoPartialFrobeniusObjMk u v hu hv hF).hom ≫ (partialFrobenius h).map φ := by
  have h₂ : ψ.hom.hom.app (Fin.last (m + 1)) ≫ v'.hom =
      v.hom ≫ (frobeniusTwist f S ha).map (φ.hom.hom.app 1) := by
    -- After composition with the Frobenius isomorphism of `F`, both sides are the Frobenius twist
    -- of the square `h₁ 0`. The indices `Fin.castSucc 0` and `Fin.succ 0` in `h₁ 0` and `hF` agree
    -- with `0` and `1` only by unfolding, so the equations are composed as terms.
    refine (cancel_epi F.frobeniusIso.hom).1 ?_
    refine (frobeniusIso_hom_app_last_assoc ψ _).trans ((congrArg (_ ≫ ·) hF').trans ?_)
    exact ((CommSq.mk (h₁ 0)).map (frobeniusTwist f S ha)).w.trans ((reassoc_of% hF) _).symm
  refine hom_ext fun j ↦ ?_
  -- By definition, the components of a composite of morphisms of shtukas are the composites of the
  -- components.
  induction j using Fin.lastCases with
  | last =>
    refine (congrArg (_ ≫ ·) (isoPartialFrobeniusObjMk_hom_app_last ..)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (isoPartialFrobeniusObjMk_hom_app_last ..)).symm)
    exact ((CommSq.mk h₂).vert_comp
      (CommSq.mk (partialFrobenius_map_hom_hom_app_last h φ)).vert_inv).w
  | cast j =>
    refine (congrArg (_ ≫ ·) (isoPartialFrobeniusObjMk_hom_app_castSucc ..)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (isoPartialFrobeniusObjMk_hom_app_castSucc ..)).symm)
    exact ((CommSq.mk (h₁ j)).vert_comp
      (CommSq.mk (partialFrobenius_map_hom_hom_app_castSucc h φ j)).vert_inv).w

section OfEqTop

variable (hU : ∀ j, legsCompl c x j = ⊤)

/-- The object part of `isoPartialFrobeniusOfEqTop`. -/
private def isoPartialFrobeniusObjOfEqTop (E : GlobalShtuka ha c n x) :
    E ≅ (partialFrobenius (.of_eq_top hU c x)).obj E :=
  isoPartialFrobeniusObjMk (fun j ↦ E.chain.globalModification j (hU j))
    (E.frobeniusIso.symm ≪≫
      (frobeniusTwist f S ha).mapIso (E.chain.globalModification 0 (hU 0)))
    (fun j ↦ by
      rw [ModificationChain.pullback_map_globalModification_hom,
        ← ModificationChain.pullback_map_globalModification_hom E.chain j.succ (hU j.succ),
        FiniteLocallyFreeSheaf.restrictOpenHom_map])
    (by
      rw [ModificationChain.pullback_map_globalModification_hom, closingIso_hom,
        ← ModificationChain.pullback_map_globalModification_hom E.chain 0 (hU 0)]
      -- The indices `Fin.castSucc 0` and `Fin.succ 0` of the bundles of the first modification
      -- agree with `0` and `1` only by unfolding, so `rw` does not find the pullback.
      exact congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).trans
        (congrArg (_ ≫ ·) (Scheme.Hom.pullbackOpenHom_map _ _ _).symm)))
    (Iso.hom_inv_id_assoc E.frobeniusIso _)

/-- **The partial Frobenius of shtukas without legs is isomorphic to the identity.** If all the
modifications of the shtukas `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ` with the given legs are defined
everywhere, in particular if there are no legs, then the modifications `E_j ≅ E_{j + 1}` are an
isomorphism from the shtuka to its partial Frobenius `E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ`. -/
def isoPartialFrobeniusOfEqTop : 𝟭 (GlobalShtuka ha c n x) ≅ partialFrobenius (.of_eq_top hU c x) :=
  NatIso.ofComponents (isoPartialFrobeniusObjOfEqTop hU) fun φ ↦
    comp_isoPartialFrobeniusObjMk_hom _ _ _ _ _ _ _ _ _ _ fun j ↦
      (ModificationChain.globalModification_hom_naturality j (hU j) φ.hom.hom).symm

@[simp]
theorem isoPartialFrobeniusOfEqTop_hom_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) : ((isoPartialFrobeniusOfEqTop hU).hom.app E).hom.hom.app j.castSucc =
      (E.chain.globalModification j (hU j)).hom ≫
        (partialFrobeniusCastSuccIso (.of_eq_top hU c x) E j).inv :=
  isoPartialFrobeniusObjMk_hom_app_castSucc ..

@[simp]
theorem isoPartialFrobeniusOfEqTop_hom_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((isoPartialFrobeniusOfEqTop hU).hom.app E).hom.hom.app (Fin.last (m + 1)) =
      (E.frobeniusIso.inv ≫
        (frobeniusTwist f S ha).map (E.chain.globalModification 0 (hU 0)).hom) ≫
          (partialFrobeniusLastIso (.of_eq_top hU c x) E).inv :=
  isoPartialFrobeniusObjMk_hom_app_last ..

@[simp]
theorem isoPartialFrobeniusOfEqTop_inv_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) : ((isoPartialFrobeniusOfEqTop hU).inv.app E).hom.hom.app j.castSucc =
      (partialFrobeniusCastSuccIso (.of_eq_top hU c x) E j).hom ≫
        (E.chain.globalModification j (hU j)).inv :=
  isoPartialFrobeniusObjMk_inv_app_castSucc ..

@[simp]
theorem isoPartialFrobeniusOfEqTop_inv_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((isoPartialFrobeniusOfEqTop hU).inv.app E).hom.hom.app (Fin.last (m + 1)) =
      (partialFrobeniusLastIso (.of_eq_top hU c x) E).hom ≫
        (frobeniusTwist f S ha).map (E.chain.globalModification 0 (hU 0)).inv ≫
          E.frobeniusIso.hom :=
  isoPartialFrobeniusObjMk_inv_app_last ..

end OfEqTop

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
