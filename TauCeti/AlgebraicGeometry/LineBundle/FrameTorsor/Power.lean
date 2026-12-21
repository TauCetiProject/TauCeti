/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Equivalence
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor
public import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# Tensor powers of frame torsors

The tensor power of a frame gives a morphism of sheaves of sets, equivariant along the
corresponding power homomorphism of `𝔾_m`. Its extension of structure group is an isomorphism
of torsors, natural in isomorphisms of invertible sheaves. The frame action uses inverse scalars,
so the equivariance is along the ordinary power map on units. For the big étale site, the
small-coefficient sheafification instances are provided by
`TauCeti.AlgebraicGeometry.Sites.Big.Sheafify`.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)

namespace Modules

variable {hJ} (L : InvertibleSheaf S)

/-- The tensor power of a frame, with the right-associated tensor power convention.
The zeroth power is the identity frame of the unit. -/
def framePow (T : (Over S)ᵒᵖ) (p : (frameSheaf L.obj hJ).obj.obj T) :
    (n : ℕ) → (frameSheaf (tensorPow L n).obj hJ).obj.obj T
  | 0 => (frameSheafObjEquiv (𝟙_ S.Modules) T.unop).symm (Iso.refl _)
  | n + 1 => (frameSheafTensor L.obj (tensorPow L n).obj hJ).hom.app T
      (p, framePow T p n)

@[simp]
lemma framePow_zero (T : (Over S)ᵒᵖ) (p : (frameSheaf L.obj hJ).obj.obj T) :
    framePow L T p 0 = (frameSheafObjEquiv (𝟙_ S.Modules) T.unop).symm (Iso.refl _) := (rfl)

lemma framePow_succ (T : (Over S)ᵒᵖ) (p : (frameSheaf L.obj hJ).obj.obj T) (n : ℕ) :
    framePow L T p (n + 1) = (frameSheafTensor L.obj (tensorPow L n).obj hJ).hom.app T
      (p, framePow L T p n) := (rfl)

/-- Tensor powers of frames commute with restriction. -/
lemma framePow_map {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    (p : (frameSheaf L.obj hJ).obj.obj T) (n : ℕ) :
    (frameSheaf (tensorPow L n).obj hJ).obj.map f (framePow L T p n) =
      framePow L T' ((frameSheaf L.obj hJ).obj.map f p) n := by
  induction n with
  | zero =>
    apply (frameSheafObjEquiv (𝟙_ S.Modules) T'.unop).injective
    apply Iso.ext
    rw [framePow_zero, framePow_zero]
    exact (frameSheafObjEquiv_map_hom (𝟙_ S.Modules) f.unop _).trans (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Pseudofunctor.pullHom_id_self _ _ _ _)
  | succ n ih =>
    rw [framePow_succ, framePow_succ, ← ih]
    exact (NatTrans.naturality_apply (frameSheafTensor L.obj (tensorPow L n).obj hJ).hom f
      ((p, framePow L T p n) :
        (frameSheaf L.obj hJ ⊗ frameSheaf (tensorPow L n).obj hJ).obj.obj T)).symm

/-- Tensor powers of frames are equivariant along the nth-power map on units. -/
lemma framePow_smul (T : (Over S)ᵒᵖ) (g : (GmGrp S J hJ).obj.obj T)
    (p : (frameSheaf L.obj hJ).obj.obj T) (n : ℕ) :
    framePow L T (g • p) n = g ^ n • framePow L T p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [framePow_succ, framePow_succ, ih, frameSheafTensor_hom_app_smul_left,
      frameSheafTensor_hom_app_smul_right, smul_smul, pow_succ']

section Naturality

variable {L} {K : InvertibleSheaf S}

/-- Taking tensor powers of frames commutes with isomorphisms of line bundles. -/
lemma framePow_frameMapOfIso (e : L ≅ K) (T : Over S)
    (p : (frameSheaf L.obj hJ).obj.obj (op T)) (n : ℕ) :
    framePow K (op T) (frameMapOfIso (M := L.obj) (N := K.obj)
      ((SheafOfModules.isInvertible S).ι.mapIso e) T p) n =
      frameMapOfIso (M := (tensorPow L n).obj) (N := (tensorPow K n).obj)
        ((SheafOfModules.isInvertible S).ι.mapIso (tensorPowMapIso e n)) T
        (framePow L (op T) p n) := by
  induction n with
  | zero =>
    rw [framePow_zero, framePow_zero]
    apply (frameSheafObjEquiv (𝟙_ S.Modules) T).injective
    apply Iso.ext
    rw [frameSheafObjEquiv_frameMapOfIso, Iso.trans_hom]
    -- Both zeroth powers have the frame of the underlying monoidal unit.
    change (frameSheafObjEquiv (𝟙_ S.Modules) T
      ((frameSheafObjEquiv (𝟙_ S.Modules) T).symm (Iso.refl _))).hom =
      (frameSheafObjEquiv (𝟙_ S.Modules) T
        ((frameSheafObjEquiv (𝟙_ S.Modules) T).symm (Iso.refl _))).hom ≫
          (pullback T.hom).map ((tensorPowMapIso e 0).hom.hom)
    simp only [Equiv.apply_symm_apply, Iso.refl_hom, tensorPowMapIso_hom, tensorPowMap_zero]
    rw [Category.id_comp]
    exact ((pullback T.hom).map_id (𝟙_ S.Modules)).symm
  | succ n ih =>
    rw [framePow_succ, framePow_succ, ih]
    apply (frameSheafObjEquiv (K.obj ⊗ (tensorPow K n).obj) T).injective
    apply Iso.ext
    simp only [frameSheafObjEquiv_frameMapOfIso, Iso.trans_hom, Functor.mapIso_hom,
      ObjectProperty.ι_map, tensorPowMapIso_hom, tensorPowMap_succ]
    have hK := congrArg Iso.hom (frameSheafObjEquiv_frameSheafTensor_hom_app (hJ := hJ)
      (M := K.obj) (N := (tensorPow K n).obj) T
      (frameMapOfIso (M := L.obj) (N := K.obj) ((SheafOfModules.isInvertible S).ι.mapIso e) T p,
        frameMapOfIso (M := (tensorPow L n).obj) (N := (tensorPow K n).obj)
          ((SheafOfModules.isInvertible S).ι.mapIso (tensorPowMapIso e n)) T
          (framePow L (op T) p n)))
    have hL := congrArg Iso.hom (frameSheafObjEquiv_frameSheafTensor_hom_app (hJ := hJ)
      (M := L.obj) (N := (tensorPow L n).obj) T (p, framePow L (op T) p n))
    refine hK.trans (Eq.trans ?_ (congrArg (· ≫ _) hL).symm)
    simp only [asIso_hom, frameSheafObjEquiv_frameMapOfIso, Iso.trans_hom, Functor.mapIso_hom,
      ObjectProperty.ι_map, tensorPowMapIso_hom]
    exact frameTensor_comp_pullback_map T.hom _ _ _ _

end Naturality

/-- Taking tensor powers of frames as a morphism of sheaves. -/
def frameSheafPow (n : ℕ) : frameSheaf L.obj hJ ⟶ frameSheaf (tensorPow L n).obj hJ :=
  ObjectProperty.homMk
    { app T := ↾fun p ↦ framePow L T p n
      naturality T T' f := by
        ext p
        exact (framePow_map L f p n).symm }

@[simp]
lemma frameSheafPow_hom_app (n : ℕ) (T : (Over S)ᵒᵖ) (p : (frameSheaf L.obj hJ).obj.obj T) :
    (frameSheafPow L n).hom.app T p = framePow L T p n := (rfl)

variable (hJ) (hZ : zariskiTopology ≤ J) [HasWeakSheafify (J.over S) (Type u)]
  [(J.over S).WEqualsLocallyBijective (Type u)]

variable {L}

/-- Extending the frame torsor along the nth-power homomorphism yields the frame torsor of the
nth tensor power of the line bundle. -/
def frameTorsorPowIso (L : InvertibleSheaf S) (n : ℕ) :
    (frameTorsor L.obj hJ hZ).map (gmGrpPowHom hJ n) ≅ frameTorsor (tensorPow L n).obj hJ hZ :=
  asIso (Sheaf.Torsor.mapLift (frameSheafPow L n) fun T g p ↦ by
    simp [framePow_smul])

/-- Composing extension of the frame torsor with the canonical map gives the tensor power
of frames. -/
@[reassoc (attr := simp)]
lemma toMap_frameTorsorPowIso_hom (L : InvertibleSheaf S) (n : ℕ) :
    (frameTorsor L.obj hJ hZ).toMap (gmGrpPowHom hJ n) ≫
      (frameTorsorPowIso hJ hZ L n).hom.hom = frameSheafPow L n :=
  Sheaf.Torsor.toMap_mapLift (P := frameTorsor L.obj hJ hZ) (φ := gmGrpPowHom hJ n)
    (R := frameTorsor (tensorPow L n).obj hJ hZ) (frameSheafPow L n) _

/-- On a canonical generator the comparison takes the tensor power of the frame. -/
@[simp]
lemma frameTorsorPowIso_hom_hom_hom_app_toMap (L : InvertibleSheaf S) (n : ℕ) (T : (Over S)ᵒᵖ)
    (p : (frameSheaf L.obj hJ).obj.obj T) :
    (frameTorsorPowIso hJ hZ L n).hom.hom.hom.app T
      (((frameTorsor L.obj hJ hZ).toMap (gmGrpPowHom hJ n)).hom.app T p) = framePow L T p n :=
  congrArg (fun k : frameSheaf L.obj hJ ⟶ frameSheaf (tensorPow L n).obj hJ ↦ k.hom.app T p)
    (toMap_frameTorsorPowIso_hom hJ hZ L n)

/-- The inverse of the comparison sends a tensor power of a frame to its canonical image in
extension of structure group. -/
@[simp]
lemma frameTorsorPowIso_inv_hom_hom_app_framePow (L : InvertibleSheaf S) (n : ℕ)
    (T : (Over S)ᵒᵖ) (p : (frameSheaf L.obj hJ).obj.obj T) :
    (frameTorsorPowIso hJ hZ L n).inv.hom.hom.app T (framePow L T p n) =
      ((frameTorsor L.obj hJ hZ).toMap (gmGrpPowHom hJ n)).hom.app T p := by
  rw [← frameTorsorPowIso_hom_hom_hom_app_toMap hJ hZ L n T p]
  exact Iso.torsor_hom_inv_id_apply _ _

/-- The power comparison is natural in isomorphisms of invertible sheaves. -/
def frameTorsorCompPowIso (n : ℕ) :
    frameTorsorFunctor (S := S) hJ hZ ⋙ Sheaf.Torsor.mapFunctor (gmGrpPowHom hJ n) ≅
      LineBundle.powerFunctor S n ⋙ frameTorsorFunctor hJ hZ :=
  NatIso.ofComponents (fun M ↦ frameTorsorPowIso hJ hZ M.of n) (by
    intro M N e
    apply Sheaf.Torsor.map_hom_ext (P := frameTorsor M.of.obj hJ hZ)
    simp only [Functor.comp_map, Sheaf.Torsor.comp_hom]
    let f := (frameTorsorFunctor hJ hZ).map e
    let g := (frameTorsorFunctor hJ hZ).map ((LineBundle.powerFunctor S n).map e)
    refine (Sheaf.Torsor.toMap_mapFunctor_map_assoc (gmGrpPowHom hJ n) f
      (frameTorsorPowIso hJ hZ N.of n).hom.hom).trans ?_
    refine (congrArg (f.hom ≫ ·) (toMap_frameTorsorPowIso_hom hJ hZ N.of n)).trans
      (Eq.trans ?_ (toMap_frameTorsorPowIso_hom_assoc hJ hZ M.of n g.hom).symm)
    ext T p
    cases T with | op T =>
    have h₁ := frameTorsorFunctor_map_hom_app hJ hZ e (op T) p
    have h₂ := frameTorsorFunctor_map_hom_app hJ hZ ((LineBundle.powerFunctor S n).map e)
      (op T) (framePow M.of (op T) p n)
    exact (congrArg (fun q ↦ framePow N.of (op T) q n) h₁).trans
      ((framePow_frameMapOfIso e.iso T p n).trans (by
        rw [← LineBundle.powerFunctor_map_iso]
        exact h₂.symm)))

@[simp]
lemma frameTorsorCompPowIso_hom_app (n : ℕ) (M : Core (InvertibleSheaf S)) :
    (frameTorsorCompPowIso (S := S) hJ hZ n).hom.app M =
      (frameTorsorPowIso hJ hZ M.of n).hom := (rfl)

@[simp]
lemma frameTorsorCompPowIso_inv_app (n : ℕ) (M : Core (InvertibleSheaf S)) :
    (frameTorsorCompPowIso (S := S) hJ hZ n).inv.app M =
      (frameTorsorPowIso hJ hZ M.of n).inv := (rfl)

end Modules
end AlgebraicGeometry.Scheme
