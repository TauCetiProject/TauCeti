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
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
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
  -- The geometric fibre is the base change of the fibre along a field extension.
  obtain ⟨_, _, H⟩ := (IsPullback.of_hasPullback f
    (Y.fromSpecAlgebraicClosure y)).exists_isPullback_fiberToSpecResidueField
  have hy := MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip (h y)
  rwa [Y.fromSpecAlgebraicClosure_apply y (IsLocalRing.closedPoint _)] at hy

/-- A morphism of schemes is smooth exactly when it is flat and locally of finite presentation and
its geometric fibres are smooth. -/
theorem smooth_iff_forall_smooth_geometricFiber :
    Smooth f ↔ Flat f ∧ LocallyOfFinitePresentation f ∧
      ∀ y : Y, Smooth (pullback.snd f (Y.fromSpecAlgebraicClosure y)) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, fun _ ↦ inferInstance⟩,
    fun ⟨_, _, h⟩ ↦ .of_forall_smooth_geometricFiber f h⟩

end AlgebraicGeometry
