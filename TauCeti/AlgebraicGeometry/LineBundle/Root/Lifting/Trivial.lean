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
the trivial `𝔾_m`-torsor, by the global frame `𝟙`
(`AlgebraicGeometry.Scheme.Modules.frameTorsorTrivialIso`). This file shows that, under this
identification, the lift of the frame torsor of `𝒪_X` along the `n`-th power of `𝔾_m` given by the
trivial root is the trivial lift `CategoryTheory.Sheaf.Torsor.LiftingFiber.trivial`
(`toLiftingFiberTrivialIso`): the `n`-th tensor power of the frame `𝟙` is the frame `𝟙`.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundle.Root.toLiftingFiberTrivialIso`: the trivial root gives the
  trivial lift.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules CategoryTheory.Sheaf

universe u

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

variable {X : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)
  (hZ : zariskiTopology ≤ J) [HasWeakSheafify (J.over X) (Type u)]
  [(J.over X).WEqualsLocallyBijective (Type u)]

/-- The structure isomorphism of the lift given by the trivial root is that of the trivial lift,
under `frameTorsorTrivialIso`. -/
private lemma mapFunctor_map_frameTorsorTrivialIso_hom_comp (n : ℕ) :
    (Torsor.mapFunctor (gmGrpPowHom hJ n)).map (frameTorsorTrivialIso (S := X) hJ hZ).hom ≫
        ((toLiftingFiber hJ hZ _ n).obj (trivial X n)).hom ≫ (frameTorsorTrivialIso hJ hZ).inv =
      (Torsor.LiftingFiber.trivial (gmGrpPowHom hJ n)).hom := by
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
  apply Torsor.map_hom_ext
  -- The torsors of the two lifts are the trivial torsor and the frame torsor only by definition, so
  -- the formulas for the composites are applied by unification.
  refine (congrArg (_ ≫ ·) (Torsor.comp_hom _ _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (Torsor.comp_hom _ _)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Torsor.toMap_mapFunctor_map
    (gmGrpPowHom hJ n) (frameTorsorTrivialIso (S := X) hJ hZ).hom)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (frameTorsorTrivialIso (S := X) hJ hZ).hom.hom)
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
        (frameMapOfIso_tensorPowTrivialIso_framePow T n)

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
