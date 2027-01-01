/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# Smoothness tested on geometric fibres

A flat morphism of schemes `f : X ⟶ Y` locally of finite presentation is smooth as soon as its
geometric fibres `X ×_Y Spec κ(y)ᵃˡᵍ` are smooth. The statement for the fibres over the residue
fields is Mathlib's `AlgebraicGeometry.Smooth.of_smooth_fiberToSpecResidueField`, and smoothness of
a fibre descends along the field extension `κ(y)ᵃˡᵍ / κ(y)`.

## Main results

* `AlgebraicGeometry.Smooth.of_forall_smooth_geometricFiber`: the criterion.
* `AlgebraicGeometry.smooth_iff_forall_smooth_geometricFiber`: a morphism is smooth exactly when it
  is flat and locally of finite presentation with smooth geometric fibres.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Smoothness is tested on geometric fibres**: a flat morphism locally of finite presentation
whose geometric fibres `X ×_Y Spec κ(y)ᵃˡᵍ` are smooth is smooth. -/
theorem Smooth.of_forall_smooth_geometricFiber [LocallyOfFinitePresentation f] [Flat f]
    (h : ∀ y : Y, Smooth (pullback.snd f (Y.fromSpecAlgebraicClosure y))) : Smooth f := by
  refine Smooth.of_smooth_fiberToSpecResidueField f fun y ↦ ?_
  let i : Spec (.of (AlgebraicClosure (Y.residueField y))) ⟶ Spec (Y.residueField y) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) _))
  have Hi : IsPullback (pullback.fst (f.fiberToSpecResidueField y) i)
      (pullback.snd (f.fiberToSpecResidueField y) i) (f.fiberToSpecResidueField y) i :=
    .of_hasPullback _ i
  -- The geometric fibre is the base change of the fibre along the field extension `i`.
  have H := (Hi.flip.paste_vert (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip).flip
  rw [show i ≫ Y.fromSpecResidueField y = Y.fromSpecAlgebraicClosure y from
    (Y.fromSpecAlgebraicClosure_def y).symm] at H
  have hy := h y
  have : Smooth (pullback.snd (f.fiberToSpecResidueField y) i) := by
    rw [← H.isoPullback_hom_snd]
    infer_instance
  exact MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact Hi.flip this

/-- A morphism of schemes is smooth exactly when it is flat and locally of finite presentation and
its geometric fibres are smooth. -/
theorem smooth_iff_forall_smooth_geometricFiber :
    Smooth f ↔ Flat f ∧ LocallyOfFinitePresentation f ∧
      ∀ y : Y, Smooth (pullback.snd f (Y.fromSpecAlgebraicClosure y)) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, fun _ ↦ inferInstance⟩,
    fun ⟨_, _, h⟩ ↦ .of_forall_smooth_geometricFiber f h⟩

end AlgebraicGeometry
