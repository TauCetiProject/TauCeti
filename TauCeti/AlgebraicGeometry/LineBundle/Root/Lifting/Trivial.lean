/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Lifting.Fiber

/-!
# The trivial root gives the trivial lift

The structure sheaf `𝒪_X` of a scheme `X` has the trivial `n`-th root, `𝒪_X` with the isomorphism
`𝒪_X^{⊗n} ≅ 𝒪_X` (`TauCeti.AlgebraicGeometry.LineBundle.Root.trivial`). The frame torsor of `𝒪_X` is
the trivial `𝔾_m`-torsor, by the global frame `𝟙` (`frameTorsorTrivialIso`). This file shows that,
under this identification, the lift of the frame torsor of `𝒪_X` along the `n`-th power of `𝔾_m`
given by the trivial root is the trivial lift `CategoryTheory.Sheaf.Torsor.LiftingFiber.trivial`
(`toLiftingFiberTrivialIso`): the `n`-th tensor power of the frame `𝟙` is the frame `𝟙`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.frameTorsorTrivialIso`: the frame torsor of `𝒪_X` is trivial.
* `TauCeti.AlgebraicGeometry.LineBundle.Root.toLiftingFiberTrivialIso`: the trivial root gives the
  trivial lift.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules CategoryTheory.Sheaf

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.SheafOfModules

variable {X : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology}

/-- If `v : N ⟶ 𝒪_X` carries the frame `ψ` of `N` to the identity frame, then `𝒪_X ⊗ N ≅ N ⟶ 𝒪_X`
carries the tensor product of the identity frame with `ψ` to the identity frame. -/
private lemma frameTensor_id_comp_pullback_map {T : Scheme.{u}} (h : T ⟶ X) {N : X.Modules}
    (ψ : (pullback h).obj (𝟙_ X.Modules) ⟶ (pullback h).obj N) (v : N ⟶ 𝟙_ X.Modules)
    (hψ : ψ ≫ (pullback h).map v = 𝟙 _) :
    frameTensor h (𝟙 ((pullback h).obj (𝟙_ X.Modules))) ψ ≫
      (pullback h).map ((λ_ N).hom ≫ v) = 𝟙 _ := by
  have H := frameTensor_comp_pullback_map h (𝟙 ((pullback h).obj (𝟙_ X.Modules))) ψ (𝟙 _) v
  rw [CategoryTheory.Functor.map_id, Category.comp_id, hψ] at H
  rw [← leftUnitor_naturality, ← id_tensorHom, Functor.map_comp, ← reassoc_of% H, frameTensor_def]
  simp [← Functor.map_comp]

variable (X hJ) in
/-- The identity frame of the structure sheaf. -/
private abbrev unitFrame (T : Over X) : (frameSheaf (𝟙_ X.Modules) hJ).obj.obj (op T) :=
  (frameSheafObjEquiv (𝟙_ X.Modules) T).symm (Iso.refl _)

/-- The isomorphism `𝟙^{⊗n} ≅ 𝟙` carries the `n`-th tensor power of the identity frame to the
identity frame. -/
private lemma frameMapOfIso_tensorPowUnitIso_framePow (T : Over X) (n : ℕ) :
    frameMapOfIso (M := (tensorPow (𝟙_ (InvertibleSheaf X)) n).obj) (N := 𝟙_ X.Modules)
        ((SheafOfModules.isInvertible X).ι.mapIso (tensorPowUnitIso n)) T
          (framePow (𝟙_ (InvertibleSheaf X)) (op T) (unitFrame X hJ T) n) =
      unitFrame X hJ T := by
  induction n with
  | zero =>
    rw [tensorPowUnitIso_zero, framePow_zero]
    -- The zeroth power of the unit is the unit, and `tensorPowUnitIso 0` is its identity.
    exact (congrArg (fun ι : 𝟙_ X.Modules ≅ 𝟙_ X.Modules ↦ frameMapOfIso ι T (unitFrame X hJ T))
      (Functor.mapIso_refl (SheafOfModules.isInvertible X).ι (𝟙_ (InvertibleSheaf X)))).trans
        (frameMapOfIso_refl T _)
  | succ n ih =>
    have ih' := congrArg (fun q ↦ (frameSheafObjEquiv (𝟙_ X.Modules) T q).hom) ih
    simp only [frameSheafObjEquiv_frameMapOfIso, Equiv.apply_symm_apply] at ih'
    apply (frameSheafObjEquiv (𝟙_ X.Modules) T).injective
    ext1
    rw [frameSheafObjEquiv_frameMapOfIso, frameSheafObjEquiv_framePow_succ,
      Equiv.apply_symm_apply, tensorPowUnitIso_succ]
    have h1 : frameSheafObjEquiv (𝟙_ (InvertibleSheaf X)).obj T (unitFrame X hJ T) =
      Iso.refl _ := Equiv.apply_symm_apply _ _
    rw [h1]
    exact frameTensor_id_comp_pullback_map T.hom _ _ ih'

variable (hJ) (hZ : zariskiTopology ≤ J)

/-- **The frame torsor of `𝒪_X` is trivial**: a section `g` of `𝔾_m` goes to the translate by `g` of
the identity frame (`frameTorsorTrivialIso_hom_app`). -/
def frameTorsorTrivialIso : Torsor.trivial (GmGrp X J hJ) ≅
    frameTorsor (InvertibleSheaf.trivial X).obj hJ hZ :=
  asIso ((Torsor.trivialHomEquiv (frameTorsor (InvertibleSheaf.trivial X).obj hJ hZ)).symm
    ⟨fun T ↦ frameMapOfIso (M := 𝟙_ X.Modules) (N := (InvertibleSheaf.trivial X).obj)
      ((SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.trivialIsoTensorUnit X).symm)
        T.unop (unitFrame X hJ T.unop), fun f ↦
      (frameSheaf_map_frameMapOfIso _ f.unop _).trans
        (congrArg (frameMapOfIso _ _) (frameSheaf_map_frameSheafObjEquiv_symm_refl f))⟩)

/-- `frameTorsorTrivialIso` sends `g` to the translate by `g` of the identity frame, through the
identification of `𝒪_X` with the monoidal unit. -/
lemma frameTorsorTrivialIso_hom_app (T : Over X) (g : (GmGrp X J hJ).obj.obj (op T)) :
    (frameTorsorTrivialIso hJ hZ).hom.hom.hom.app (op T) g =
      HSMul.hSMul (β := (frameSheaf (InvertibleSheaf.trivial X).obj hJ).obj.obj (op T)) g
        (frameMapOfIso (M := 𝟙_ X.Modules) (N := (InvertibleSheaf.trivial X).obj)
          ((SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.trivialIsoTensorUnit X).symm)
            T ((frameSheafObjEquiv (𝟙_ X.Modules) T).symm (Iso.refl _))) :=
  Torsor.trivialHomEquiv_symm_apply_hom_app _ _ _ _

/-- The isomorphism `𝒪_X^{⊗n} ≅ 𝒪_X` carries the `n`-th tensor power of the identity frame to the
identity frame. -/
private lemma frameMapOfIso_tensorPowTrivialIso_framePow (T : Over X) (n : ℕ) :
    frameMapOfIso (M := (tensorPow (InvertibleSheaf.trivial X) n).obj)
        (N := (InvertibleSheaf.trivial X).obj)
        ((SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.tensorPowTrivialIso X n)) T
          (framePow (InvertibleSheaf.trivial X) (op T)
            (frameMapOfIso (M := 𝟙_ X.Modules) (N := (InvertibleSheaf.trivial X).obj)
              ((SheafOfModules.isInvertible X).ι.mapIso
                (InvertibleSheaf.trivialIsoTensorUnit X).symm) T (unitFrame X hJ T)) n) =
      frameMapOfIso (M := 𝟙_ X.Modules) (N := (InvertibleSheaf.trivial X).obj)
        ((SheafOfModules.isInvertible X).ι.mapIso
          (InvertibleSheaf.trivialIsoTensorUnit X).symm) T (unitFrame X hJ T) := by
  let e := (InvertibleSheaf.trivialIsoTensorUnit X).symm
  have h : (SheafOfModules.isInvertible X).ι.mapIso (tensorPowMapIso e n) ≪≫
      (SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.tensorPowTrivialIso X n) =
        (SheafOfModules.isInvertible X).ι.mapIso (tensorPowUnitIso n) ≪≫
          (SheafOfModules.isInvertible X).ι.mapIso e := by
    rw [InvertibleSheaf.tensorPowTrivialIso_def, ← Functor.mapIso_trans, ← Functor.mapIso_trans]
    congr 1
    ext1
    simp [e, ← tensorPowMap_comp_assoc]
  refine (congrArg (frameMapOfIso _ T) (framePow_frameMapOfIso (hJ := hJ) e T _ n)).trans ?_
  refine (frameMapOfIso_trans (M := (tensorPow (𝟙_ (InvertibleSheaf X)) n).obj)
    (N := (tensorPow (InvertibleSheaf.trivial X) n).obj) (K := (InvertibleSheaf.trivial X).obj)
      _ _ T _).symm.trans ?_
  refine (congrArg (fun ι ↦ frameMapOfIso (M := (tensorPow (𝟙_ (InvertibleSheaf X)) n).obj)
    (N := (InvertibleSheaf.trivial X).obj) ι T _) h).trans ?_
  refine (frameMapOfIso_trans (M := (tensorPow (𝟙_ (InvertibleSheaf X)) n).obj)
    (N := 𝟙_ X.Modules) (K := (InvertibleSheaf.trivial X).obj) _ _ T _).trans ?_
  exact congrArg (frameMapOfIso _ T) (frameMapOfIso_tensorPowUnitIso_framePow T n)

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

variable {X : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)
  (hZ : zariskiTopology ≤ J) [HasWeakSheafify (J.over X) (Type u)]
  [(J.over X).WEqualsLocallyBijective (Type u)]

/-- The structure isomorphism of the lift given by the trivial root is that of the trivial lift,
under `frameTorsorTrivialIso`. -/
private lemma mapFunctor_map_frameTorsorTrivialIso_hom_comp (n : ℕ) :
    (Torsor.mapFunctor (gmGrpPowHom hJ n)).map (frameTorsorTrivialIso (X := X) hJ hZ).hom ≫
        ((toLiftingFiber hJ hZ _ n).obj (trivial X n)).hom ≫ (frameTorsorTrivialIso hJ hZ).inv =
      (Torsor.LiftingFiber.trivial (gmGrpPowHom hJ n)).hom := by
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
  apply Torsor.map_hom_ext
  -- The torsors of the two lifts are the trivial torsor and the frame torsor only by definition, so
  -- the formulas for the composites are applied by unification.
  refine (congrArg (_ ≫ ·) (Torsor.comp_hom _ _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (Torsor.comp_hom _ _)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Torsor.toMap_mapFunctor_map
    (gmGrpPowHom hJ n) (frameTorsorTrivialIso (X := X) hJ hZ).hom)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (frameTorsorTrivialIso (X := X) hJ hZ).hom.hom)
    (Torsor.LiftingFiber.toMap_trivial_hom (gmGrpPowHom hJ n)))).symm
  ext ⟨T⟩ (g : (GmGrp X J hJ).obj.obj (op T))
  refine (toLiftingFiber_obj_hom_hom_hom_app_toMap hJ hZ (trivial X n) T
    ((frameTorsorTrivialIso hJ hZ).hom.hom.hom.app (op T) g)).trans ?_
  refine (congrArg (fun q ↦ frameMapOfIso _ T (framePow (InvertibleSheaf.trivial X) (op T) q n))
    (frameTorsorTrivialIso_hom_app hJ hZ T g)).trans ?_
  refine (congrArg (frameMapOfIso _ T) (framePow_smul _ _ _ _ n)).trans ?_
  refine (frameMapOfIso_smul _ T _ _).trans ?_
  refine Eq.trans ?_ (frameTorsorTrivialIso_hom_app hJ hZ T
    ((gmGrpPowHom hJ n).hom.app (op T) g)).symm
  exact congrArg₂ (HSMul.hSMul (α := (GmGrp X J hJ).obj.obj (op T))
    (β := (frameSheaf (InvertibleSheaf.trivial X).obj hJ).obj.obj (op T)))
      (gmGrpPowHom_hom_app hJ n (op T) g).symm
        (frameMapOfIso_tensorPowTrivialIso_framePow hJ T n)

/-- **The trivial root gives the trivial lift.** Under the identification `frameTorsorTrivialIso` of
the frame torsor of `𝒪_X` with the trivial torsor, the lift given by the trivial root of `𝒪_X` is
the trivial lift. On torsors the isomorphism is `frameTorsorTrivialIso`. -/
def toLiftingFiberTrivialIso (n : ℕ) :
    Torsor.LiftingFiber.trivial (gmGrpPowHom hJ n) ≅
      (CostructuredArrow.map (frameTorsorTrivialIso hJ hZ).inv).obj
        ((toLiftingFiber hJ hZ _ n).obj (trivial X n)) :=
  CostructuredArrow.isoMk (frameTorsorTrivialIso hJ hZ)
    (mapFunctor_map_frameTorsorTrivialIso_hom_comp hJ hZ n)

/-- On torsors, `toLiftingFiberTrivialIso` is `frameTorsorTrivialIso`. -/
@[simp]
lemma toLiftingFiberTrivialIso_hom_left (n : ℕ) :
    (toLiftingFiberTrivialIso (X := X) hJ hZ n).hom.left = (frameTorsorTrivialIso hJ hZ).hom :=
  (rfl)

end TauCeti.AlgebraicGeometry.LineBundle.Root
