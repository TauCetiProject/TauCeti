/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.FieldTower
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Fiber

/-!
# Line bundles on the fibres of a tower of field extensions

Let `f : X ⟶ S` be a morphism of schemes and `g : Spec k ⟶ S` a point of `S` with values in a
field `k`. For a field extension `K / k`, write `X_K = Spec K ×_S X` for the fibre of `f` over
`Spec K ⟶ Spec k ⟶ S`. A tower `k → L → K` gives a morphism of fibres `X_K ⟶ X_L`
(`TauCeti.AlgebraicGeometry.fiberTowerMap`, from `TauCeti.AlgebraicGeometry.Fibers.FieldTower`),
along which `X_K` is the base change of `X_L` to `Spec K`.

For an algebraic extension `K / k`, `Spec K` is the limit of the spectra of the finite
subextensions `F` of `K / k`, so `X_K` is the limit of the fibres `X_F`. When the fibre of `f` over
`g` is quasi-compact and quasi-separated, every line-bundle class on `X_K` is therefore pulled back
from some `X_F`.

## Main declarations

* `TauCeti.AlgebraicGeometry.exists_pullback_fiberTowerMap_eq`: for an algebraic extension `K / k`,
  every line-bundle class on `X_K` is pulled back from a finite subextension.
* `TauCeti.AlgebraicGeometry.exists_finiteSubextension_pullback_eq_pullback`: two classes on
  `X` agreeing on `X_K` already agree on some `X_F`.

## References

* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR), for line bundles on
  limits of schemes.
-/

public section

open CategoryTheory Limits Opposite TauCeti.IntermediateField

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)

section Limit

variable {K : Type u} [Field K] [Algebra k K]

/-- Two line-bundle classes on `X` whose pullbacks agree over an algebraic extension of a
field-valued point already agree over a finite subextension, provided the fibre over the point
is quasi-compact and quasi-separated. -/
theorem exists_finiteSubextension_pullback_eq_pullback [Algebra.IsAlgebraic k K]
    [QuasiCompact (pullback.fst g f)] [QuasiSeparated (pullback.fst g f)]
    {a b : LineBundleClass X}
    (hab : LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ g) f) a =
      LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ g) f) b) :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F),
      LineBundleClass.pullback (pullback.snd (Spec.algebraMap k F ≫ g) f) a =
        LineBundleClass.pullback (pullback.snd (Spec.algebraMap k F ≫ g) f) b := by
  let i := op (⟨⊥, inferInstance⟩ : FiniteSubextension k K)
  let π := ((Over.pullback f).obj ((finiteSubextensionSpecOverDiagram k K g).obj i)).hom
  -- Descend the equality to a stage and transport it to the fibre `X_F` over `F`.
  obtain ⟨⟨F⟩, _, ht⟩ := (isLimitFiberCone f g K).exists_lineBundleClass_pullback_eq_pullback
    (i := i) (a := LineBundleClass.pullback π a) (b := LineBundleClass.pullback π b)
    (by
      -- The cone point is definitionally the base change to `K`.
      simpa only [π, Functor.mapCone_π_app, Functor.comp_map, Over.forget_map,
        LineBundleClass.pullback_comp, Over.w] using! hab)
  refine ⟨F.val, F.property, ?_⟩
  have h := congrArg (LineBundleClass.pullback (fiberDiagramObjIso f g K F).inv) ht
  simp only [π, Functor.comp_map, Over.forget_map, LineBundleClass.pullback_comp, Over.w] at h
  simpa only [Over.pullback_obj_hom, fiberDiagramObjIso_inv_snd] using h

/-- **Line-bundle classes on `X_K` descend to a finite subextension.** Let `f : X ⟶ S` have
quasi-compact and quasi-separated fibre over `g : Spec k ⟶ S`, and let `K / k` be algebraic. Then
every line-bundle class on `X_K = Spec K ×_S X` is pulled back from `X_F` for some finite
subextension `F` of `K / k`. Indeed `Spec K` is the limit of the spectra of the finite
subextensions, and so is `X_K` of the fibres `X_F`, whose Picard groups have colimit `Pic(X_K)`. -/
theorem exists_pullback_fiberTowerMap_eq [Algebra.IsAlgebraic k K]
    [QuasiCompact (pullback.fst g f)] [QuasiSeparated (pullback.fst g f)]
    (b : LineBundleClass (pullback (Spec.algebraMap k K ≫ g) f)) :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F)
      (c : LineBundleClass (pullback (Spec.algebraMap k F ≫ g) f)),
      LineBundleClass.pullback (fiberTowerMap f g F K) c = b := by
  -- Descend the class to a stage and transport it to the fibre `X_F` over `F`.
  obtain ⟨⟨F⟩, c, hc⟩ :=
    (isLimitFiberCone f g K).exists_lineBundleClass_pullback_eq (op ⟨⊥, inferInstance⟩) b
  refine ⟨F.val, F.property, LineBundleClass.pullback (fiberDiagramObjIso f g K F).inv c, ?_⟩
  rw [LineBundleClass.pullback_comp, fiberTowerMap_comp_fiberDiagramObjIso_inv]
  exact hc

end Limit

end

end TauCeti.AlgebraicGeometry
