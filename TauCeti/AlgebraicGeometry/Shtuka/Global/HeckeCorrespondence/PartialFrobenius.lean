/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.HeckeCorrespondence.Map
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.IsoOver

/-!
# Partial Frobenius and base change of Hecke correspondences on global shtukas

Let `X` be a scheme over a finite field `k` with `q` elements, in the applications a smooth
projective curve, and let `U` be an open of `X`, in the applications the complement of a finite set
`T` of closed points. The partial Frobenius of global shtukas and their base change along a morphism
`S' ⟶ S` act on modifications along `T`, and so on the Hecke correspondence for `U`. This holds also
if the legs meet `T`, since `S × U` is stable under `Frob_S × id_X`.

We show that base change along the identity is the identity, that base change along a composite is
the composite of the base changes, and that base change commutes with the partial Frobenius. The
composite of the partial Frobenii of all blocks of legs acts as the base change along the `q`-power
Frobenius of `S`. The actions commute with the composition of modifications, with restriction to a
smaller open, and with the identity modifications, by the general results of
`TauCeti/AlgebraicGeometry/Shtuka/Global/HeckeCorrespondence/Map.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.baseChange`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.partialFrobenius`: the actions on
  Hecke correspondences;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.baseChangeId`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.baseChangeComp`: base change along the
  identity and along a composite;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.partialFrobeniusCompBaseChange`: they
  commute;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.iteratePartialFrobenius`: the iterated
  partial Frobenius, with
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.iteratePartialFrobeniusZeroIso` and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.iteratePartialFrobeniusSuccIso` for
  its recursion;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence.iteratePartialFrobeniusIsoBaseChange`:
  the composite over all blocks is the base change along the Frobenius of `S`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Construction 2.20 and Section 3.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} {m : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}

section BaseChange

variable {S' : Over (Spec (.of k))} {I J : Type*} [Fintype I] [Fintype J]
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {d : J → Fin m} {y : J → (S' ⟶ Over.mk f)}

/-- The base change of the Hecke correspondence for `U` along `φ : S' ⟶ S`. It sends a modification
`E ⤳ F` over `U` to the pulled back modification between the pullbacks of `E` and `F`. -/
abbrev baseChange (φ : S' ⟶ S)
    (h : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j) (U : X.Opens) :
    HeckeCorrespondence ha c n x U ⥤ HeckeCorrespondence ha d n y U :=
  map (.baseChange φ h) U

section Id

variable (ha c n x) (U : X.Opens)

/-- The base change of the Hecke correspondence along the identity of `S` is the identity
functor. -/
def baseChangeId : baseChange (𝟙 S) (fun _ ↦ by simp) U ≅ 𝟭 (HeckeCorrespondence ha c n x U) :=
  mapIso (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫ GlobalShtuka.restrictRefl)
    baseChangeId_naturality_isoOver ≪≫ mapId ha n c x U

variable {ha c n x U} (E : HeckeCorrespondence ha c n x U)

/-! The components of `mapId` and `mapComp` are identities of objects which agree with those of the
neighbouring morphisms only by unfolding the functors, so they are cancelled by terms. -/

@[simp] theorem baseChangeId_hom_app_left :
    ((baseChangeId ha n c x U).hom.app E).left =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.hom.app E.left := by
  simp only [baseChangeId, Iso.trans_hom, NatTrans.comp_app, Comma.comp_left,
    mapIso_hom_app_left, mapId_hom_app_left]
  exact Category.comp_id _

@[simp] theorem baseChangeId_hom_app_right :
    ((baseChangeId ha n c x U).hom.app E).right =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.hom.app E.right := by
  simp only [baseChangeId, Iso.trans_hom, NatTrans.comp_app, Comma.comp_right,
    mapIso_hom_app_right, mapId_hom_app_right]
  exact Category.comp_id _

@[simp] theorem baseChangeId_inv_app_left :
    ((baseChangeId ha n c x U).inv.app E).left =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.inv.app E.left := by
  simp only [baseChangeId, Iso.trans_inv, NatTrans.comp_app, Comma.comp_left,
    mapIso_inv_app_left, mapId_inv_app_left]
  exact Category.id_comp _

@[simp] theorem baseChangeId_inv_app_right :
    ((baseChangeId ha n c x U).inv.app E).right =
      (GlobalShtuka.baseChangeId (fun _ ↦ le_rfl) ≪≫
        GlobalShtuka.restrictRefl).core.inv.app E.right := by
  simp only [baseChangeId, Iso.trans_inv, NatTrans.comp_app, Comma.comp_right,
    mapIso_inv_app_right, mapId_inv_app_right]
  exact Category.id_comp _

end Id

section Comp

variable {S'' : Over (Spec (.of k))} {K : Type*} [Fintype K] {d' : K → Fin m}
  {z : K → (S'' ⟶ Over.mk f)} (ψ : S'' ⟶ S') (φ : S' ⟶ S)
  (h : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (h' : ∀ j, legsCompl d' z j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl d y j) (U : X.Opens)

/-- The base change of the Hecke correspondence along `φ` and then along `ψ` is its base change
along `ψ ≫ φ`. -/
def baseChangeComp :
    baseChange (ha := ha) (n := n) φ h U ⋙ baseChange ψ h' U ≅ baseChange (ψ ≫ φ) (fun j ↦
      ((h' j).trans ((baseChangeMap f ψ).preimage_mono (h j))).trans_eq
        (by rw [baseChangeMap_comp, Scheme.Hom.comp_preimage])) U :=
  (mapComp _ _ U).symm ≪≫ mapIso (GlobalShtuka.baseChangeComp ψ φ h h')
    (baseChangeComp_naturality_isoOver ψ φ h h')

variable {U} (E : HeckeCorrespondence ha c n x U)

@[simp] theorem baseChangeComp_hom_app_left :
    ((baseChangeComp ψ φ h h' U).hom.app E).left =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.hom.app E.left := by
  simp only [baseChangeComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Comma.comp_left,
    mapComp_inv_app_left, mapIso_hom_app_left]
  exact Category.id_comp _

@[simp] theorem baseChangeComp_hom_app_right :
    ((baseChangeComp ψ φ h h' U).hom.app E).right =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.hom.app E.right := by
  simp only [baseChangeComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Comma.comp_right,
    mapComp_inv_app_right, mapIso_hom_app_right]
  exact Category.id_comp _

@[simp] theorem baseChangeComp_inv_app_left :
    ((baseChangeComp ψ φ h h' U).inv.app E).left =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.inv.app E.left := by
  simp only [baseChangeComp, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Comma.comp_left,
    mapComp_hom_app_left, mapIso_inv_app_left]
  exact Category.comp_id _

@[simp] theorem baseChangeComp_inv_app_right :
    ((baseChangeComp ψ φ h h' U).inv.app E).right =
      (GlobalShtuka.baseChangeComp ψ φ h h').core.inv.app E.right := by
  simp only [baseChangeComp, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Comma.comp_right,
    mapComp_hom_app_right, mapIso_inv_app_right]
  exact Category.comp_id _

end Comp

end BaseChange

section PartialFrobenius

variable {I I' : Type*} [Fintype I] [Fintype I'] {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin (m + 1)} {x' : I' → (S ⟶ Over.mk f)}

/-- The **partial Frobenius of the Hecke correspondence** for `U`. It sends a modification `E ⤳ F`
over `U` to the modification between the partial Frobenii of `E` and `F` given by the same
isomorphisms of the bundles `E_{j + 1}`, and by a Frobenius twist on the last bundle. -/
abbrev partialFrobenius (h : IsPartialFrobeniusAdmissible ha c x c' x') (U : X.Opens) :
    HeckeCorrespondence ha c n x U ⥤ HeckeCorrespondence ha c' n x' U :=
  map (.partialFrobenius h) U

variable {S' : Over (Spec (.of k))} {J J' : Type*} [Fintype J] [Fintype J']
  {d : J → Fin (m + 1)} {y : J → (S' ⟶ Over.mk f)}
  {d' : J' → Fin (m + 1)} {y' : J' → (S' ⟶ Over.mk f)} (φ : S' ⟶ S)
  (hφ : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (hφ' : ∀ j, legsCompl d' y' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c' x' j)
  (h : IsPartialFrobeniusAdmissible ha c x c' x') (h' : IsPartialFrobeniusAdmissible ha d y d' y')
  (U : X.Opens)

/-- The partial Frobenius of Hecke correspondences commutes with base change in `S`. -/
def partialFrobeniusCompBaseChange :
    partialFrobenius (n := n) h U ⋙ baseChange φ hφ' U ≅
      baseChange φ hφ U ⋙ partialFrobenius h' U :=
  (mapComp _ _ U).symm ≪≫ mapIso (partialFrobeniusBaseChange φ hφ hφ' h h')
    (partialFrobeniusBaseChange_naturality_isoOver φ hφ hφ' h h') ≪≫ mapComp _ _ U

variable (E : HeckeCorrespondence ha c n x U)

/-! The components of `mapComp` are identities of objects which agree with those of the neighbouring
morphisms only by unfolding the composite functors, so they are cancelled by terms. -/

@[simp] theorem partialFrobeniusCompBaseChange_hom_app_left :
    ((partialFrobeniusCompBaseChange φ hφ hφ' h h' U).hom.app E).left =
      (partialFrobeniusBaseChange φ hφ hφ' h h').core.hom.app E.left := by
  simp only [partialFrobeniusCompBaseChange, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Comma.comp_left, mapComp_hom_app_left, mapComp_inv_app_left, mapIso_hom_app_left]
  exact (Category.id_comp _).trans (Category.comp_id _)

@[simp] theorem partialFrobeniusCompBaseChange_hom_app_right :
    ((partialFrobeniusCompBaseChange φ hφ hφ' h h' U).hom.app E).right =
      (partialFrobeniusBaseChange φ hφ hφ' h h').core.hom.app E.right := by
  simp only [partialFrobeniusCompBaseChange, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Comma.comp_right, mapComp_hom_app_right, mapComp_inv_app_right, mapIso_hom_app_right]
  exact (Category.id_comp _).trans (Category.comp_id _)

@[simp] theorem partialFrobeniusCompBaseChange_inv_app_left :
    ((partialFrobeniusCompBaseChange φ hφ hφ' h h' U).inv.app E).left =
      (partialFrobeniusBaseChange φ hφ hφ' h h').core.inv.app E.left := by
  simp only [partialFrobeniusCompBaseChange, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Comma.comp_left, mapComp_hom_app_left, mapComp_inv_app_left, mapIso_inv_app_left]
  exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.comp_id _)

@[simp] theorem partialFrobeniusCompBaseChange_inv_app_right :
    ((partialFrobeniusCompBaseChange φ hφ hφ' h h' U).inv.app E).right =
      (partialFrobeniusBaseChange φ hφ hφ' h h').core.inv.app E.right := by
  simp only [partialFrobeniusCompBaseChange, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Comma.comp_right, mapComp_hom_app_right, mapComp_inv_app_right, mapIso_inv_app_right]
  exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.comp_id _)

end PartialFrobenius

section Iterate

variable {I : ℕ → Type*} [∀ i, Fintype (I i)] {c : ∀ i, I i → Fin (m + 1)}
  {x : ∀ i, I i → (S ⟶ Over.mk f)}

/-- The `r`-fold partial Frobenius of the Hecke correspondence for `U`, by definition the action of
the `r`-fold partial Frobenius of shtukas on isomorphisms over `U`. -/
abbrev iteratePartialFrobenius {r : ℕ}
    (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (U : X.Opens) :
    HeckeCorrespondence ha (c 0) n (x 0) U ⥤ HeckeCorrespondence ha (c r) n (x r) U :=
  map (.iteratePartialFrobenius h) U

/-! In this section the functor `GlobalShtuka.iteratePartialFrobenius` is compared with the identity
for `r = 0` and with a composite for `r + 1`. These agree by definition, so the comparisons are
given by identities of shtukas, and the components are composed as terms. -/

private theorem trans_ofIso_refl {I : Type*} [Fintype I] {c : I → Fin (m + 1)}
    {x : I → (S ⟶ Over.mk f)} {U : X.Opens} {E F : GlobalShtuka ha c n x} (e : IsoOver U E F) :
    e.trans (.ofIso (Iso.refl F) U) = (IsoOver.ofIso (Iso.refl E) U).trans e :=
  IsoOver.ext_of_app fun j ↦ by simp

section Zero

variable (h : ∀ i < 0, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))

private theorem iteratePartialFrobenius_zero_naturality {U : X.Opens}
    {E F : GlobalShtuka ha (c 0) n (x 0)} (e : IsoOver U E F) :
    ((LocalExtension.iteratePartialFrobenius h).map e).trans (.ofIso ((Iso.refl _).app F) U) =
      (IsoOver.ofIso ((Iso.refl _).app E) U).trans
        ((LocalExtension.id ha n (c 0) (x 0)).map e) := by
  rw [LocalExtension.iteratePartialFrobenius_zero_map, LocalExtension.id_map]
  exact trans_ofIso_refl e

variable (n) (U : X.Opens)

/-- The `0`-fold partial Frobenius is the identity functor. -/
def iteratePartialFrobeniusZeroIso :
    iteratePartialFrobenius (n := n) h U ≅ 𝟭 (HeckeCorrespondence ha (c 0) n (x 0) U) :=
  mapIso (Ψ := 𝟭 _) (Iso.refl _) (iteratePartialFrobenius_zero_naturality h) ≪≫
    mapId ha n (c 0) (x 0) U

variable {n U} (E : HeckeCorrespondence ha (c 0) n (x 0) U)

@[simp] theorem iteratePartialFrobeniusZeroIso_hom_app_left :
    ((iteratePartialFrobeniusZeroIso n h U).hom.app E).left = 𝟙 _ := by
  simp only [iteratePartialFrobeniusZeroIso, Iso.trans_hom, NatTrans.comp_app, Comma.comp_left,
    mapId_hom_app_left]
  exact (Category.comp_id (obj := Core _) _).trans
    (mapIso_hom_app_left (Iso.refl _) (iteratePartialFrobenius_zero_naturality h) E)

@[simp] theorem iteratePartialFrobeniusZeroIso_hom_app_right :
    ((iteratePartialFrobeniusZeroIso n h U).hom.app E).right = 𝟙 _ := by
  simp only [iteratePartialFrobeniusZeroIso, Iso.trans_hom, NatTrans.comp_app, Comma.comp_right,
    mapId_hom_app_right]
  exact (Category.comp_id (obj := Core _) _).trans
    (mapIso_hom_app_right (Iso.refl _) (iteratePartialFrobenius_zero_naturality h) E)

@[simp] theorem iteratePartialFrobeniusZeroIso_inv_app_left :
    ((iteratePartialFrobeniusZeroIso n h U).inv.app E).left = 𝟙 _ := by
  simp only [iteratePartialFrobeniusZeroIso, Iso.trans_inv, NatTrans.comp_app, Comma.comp_left,
    mapId_inv_app_left]
  exact (Category.id_comp (obj := Core _) _).trans
    (mapIso_inv_app_left (Iso.refl _) (iteratePartialFrobenius_zero_naturality h) E)

@[simp] theorem iteratePartialFrobeniusZeroIso_inv_app_right :
    ((iteratePartialFrobeniusZeroIso n h U).inv.app E).right = 𝟙 _ := by
  simp only [iteratePartialFrobeniusZeroIso, Iso.trans_inv, NatTrans.comp_app, Comma.comp_right,
    mapId_inv_app_right]
  exact (Category.id_comp (obj := Core _) _).trans
    (mapIso_inv_app_right (Iso.refl _) (iteratePartialFrobenius_zero_naturality h) E)

end Zero

section Succ

variable {r : ℕ}
  (h : ∀ i < r + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))

private theorem iteratePartialFrobenius_succ_naturality {U : X.Opens}
    {E F : GlobalShtuka ha (c 0) n (x 0)} (e : IsoOver U E F) :
    ((LocalExtension.iteratePartialFrobenius h).map e).trans (.ofIso ((Iso.refl _).app F) U) =
      (IsoOver.ofIso ((Iso.refl _).app E) U).trans
        (((LocalExtension.partialFrobenius (h 0 r.succ_pos)).comp
          (.iteratePartialFrobenius (I := fun i ↦ I (i + 1)) fun i hi ↦
            h (i + 1) (Nat.succ_lt_succ hi))).map e) := by
  rw [LocalExtension.iteratePartialFrobenius_succ_map, LocalExtension.comp_map,
    LocalExtension.partialFrobenius_map]
  exact trans_ofIso_refl _

variable (n) (U : X.Opens)

/-- The `(r + 1)`-fold partial Frobenius is the partial Frobenius followed by the `r`-fold one. -/
def iteratePartialFrobeniusSuccIso :
    iteratePartialFrobenius (n := n) h U ≅ partialFrobenius (h 0 r.succ_pos) U ⋙
      iteratePartialFrobenius (I := fun i ↦ I (i + 1))
        (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)) U :=
  mapIso (θ := (LocalExtension.partialFrobenius (h 0 r.succ_pos)).comp
    (.iteratePartialFrobenius (I := fun i ↦ I (i + 1)) fun i hi ↦
      h (i + 1) (Nat.succ_lt_succ hi)))
    (Iso.refl _) (iteratePartialFrobenius_succ_naturality h) ≪≫ mapComp _ _ U

variable {n U} (E : HeckeCorrespondence ha (c 0) n (x 0) U)

@[simp] theorem iteratePartialFrobeniusSuccIso_hom_app_left :
    ((iteratePartialFrobeniusSuccIso n h U).hom.app E).left = 𝟙 _ := by
  simp only [iteratePartialFrobeniusSuccIso, Iso.trans_hom, NatTrans.comp_app, Comma.comp_left,
    mapComp_hom_app_left]
  exact (Category.comp_id (obj := Core _) _).trans
    (mapIso_hom_app_left (Iso.refl _) (iteratePartialFrobenius_succ_naturality h) E)

@[simp] theorem iteratePartialFrobeniusSuccIso_hom_app_right :
    ((iteratePartialFrobeniusSuccIso n h U).hom.app E).right = 𝟙 _ := by
  simp only [iteratePartialFrobeniusSuccIso, Iso.trans_hom, NatTrans.comp_app, Comma.comp_right,
    mapComp_hom_app_right]
  exact (Category.comp_id (obj := Core _) _).trans
    (mapIso_hom_app_right (Iso.refl _) (iteratePartialFrobenius_succ_naturality h) E)

@[simp] theorem iteratePartialFrobeniusSuccIso_inv_app_left :
    ((iteratePartialFrobeniusSuccIso n h U).inv.app E).left = 𝟙 _ := by
  simp only [iteratePartialFrobeniusSuccIso, Iso.trans_inv, NatTrans.comp_app, Comma.comp_left,
    mapComp_inv_app_left]
  exact (Category.id_comp (obj := Core _) _).trans
    (mapIso_inv_app_left (Iso.refl _) (iteratePartialFrobenius_succ_naturality h) E)

@[simp] theorem iteratePartialFrobeniusSuccIso_inv_app_right :
    ((iteratePartialFrobeniusSuccIso n h U).inv.app E).right = 𝟙 _ := by
  simp only [iteratePartialFrobeniusSuccIso, Iso.trans_inv, NatTrans.comp_app, Comma.comp_right,
    mapComp_inv_app_right]
  exact (Category.id_comp (obj := Core _) _).trans
    (mapIso_inv_app_right (Iso.refl _) (iteratePartialFrobenius_succ_naturality h) E)

end Succ

variable (h : ∀ i < m + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
  (U : X.Opens)

/-- **The composite of the partial Frobenii of all blocks** of legs acts on the Hecke
correspondence for `U` as the base change along the `q`-power Frobenius of `S`. -/
def iteratePartialFrobeniusIsoBaseChange :
    iteratePartialFrobenius (n := n) h U ≅ baseChange (qPowerFrobeniusOver k a ha S)
      (legsCompl_iterate_le_baseChangeMap_preimage h) U :=
  mapIso (iteratePartialFrobeniusIso h) (iteratePartialFrobeniusIso_naturality_isoOver h)

variable (E : HeckeCorrespondence ha (c 0) n (x 0) U)

@[simp] theorem iteratePartialFrobeniusIsoBaseChange_hom_app_left :
    ((iteratePartialFrobeniusIsoBaseChange h U).hom.app E).left =
      (iteratePartialFrobeniusIso h).core.hom.app E.left :=
  mapIso_hom_app_left ..

@[simp] theorem iteratePartialFrobeniusIsoBaseChange_hom_app_right :
    ((iteratePartialFrobeniusIsoBaseChange h U).hom.app E).right =
      (iteratePartialFrobeniusIso h).core.hom.app E.right :=
  mapIso_hom_app_right ..

@[simp] theorem iteratePartialFrobeniusIsoBaseChange_inv_app_left :
    ((iteratePartialFrobeniusIsoBaseChange h U).inv.app E).left =
      (iteratePartialFrobeniusIso h).core.inv.app E.left :=
  mapIso_inv_app_left ..

@[simp] theorem iteratePartialFrobeniusIsoBaseChange_inv_app_right :
    ((iteratePartialFrobeniusIsoBaseChange h U).inv.app E).right =
      (iteratePartialFrobeniusIso h).core.inv.app E.right :=
  mapIso_inv_app_right ..

end Iterate

end
end TauCeti.AlgebraicGeometry.GlobalShtuka.HeckeCorrespondence
