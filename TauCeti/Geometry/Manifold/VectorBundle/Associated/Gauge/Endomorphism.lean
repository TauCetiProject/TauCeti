/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Gauge transformations as smooth endomorphism fields of an associated bundle

Let `P → B` be a smooth principal `G`-bundle and `P ×_G F` the vector bundle associated with a
smooth linear action of `G` on a finite-dimensional space `F`. A gauge transformation `u` acts on
the fibres of `P ×_G F` by the automorphisms `ρ(u)` (`TauCeti.AssociatedBundle.gaugeAction`), which
depend smoothly on the base point. This file bundles them as a smooth section of `End (P ×_G F)`
(`TauCeti.AssociatedBundle.gaugeEndomorphism`), which is multiplicative in `u`.

## Main definitions

* `TauCeti.AssociatedBundle.gaugeEndomorphism`: the action of `u` as a smooth endomorphism field.

## Main results

* `TauCeti.AssociatedBundle.gaugeEndomorphism_one`,
  `TauCeti.AssociatedBundle.gaugeEndomorphism_mul`: `ρ(1) = id` and `ρ(u v) = ρ(u) ∘ ρ(v)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 (the gauge group and its action on associated bundles).
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

open PrincipalBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]

variable (F) in
/-- The action `ρ(u)` of a smooth gauge transformation `u` of `P` on the associated bundle
`P ×_G F`, as a smooth endomorphism field. -/
def gaugeEndomorphism (u : gaugeGroup G P IB IG) :
    Cₛ^∞⟮IB; F →L[ℝ] F,
      fun x : B ↦ AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x⟯ :=
  ⟨fun x ↦ (gaugeAction ℝ F x u : AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x),
    contMDiff_gaugeAction (n := ⊤) u⟩

@[simp]
theorem gaugeEndomorphism_apply (u : gaugeGroup G P IB IG) (x : B) :
    gaugeEndomorphism F u x = (gaugeAction ℝ F x u : _ →L[ℝ] _) :=
  (rfl)

/-- The unit of the gauge group acts as the identity field. -/
@[simp]
theorem gaugeEndomorphism_one : gaugeEndomorphism F (1 : gaugeGroup G P IB IG) =
    ContMDiffSection.clmId IB F ∞ (AssociatedBundle G P F) := by
  ext x v
  simp

/-- Products of gauge transformations act by composition. -/
@[simp]
theorem gaugeEndomorphism_mul (u v : gaugeGroup G P IB IG) :
    gaugeEndomorphism F (u * v) = (gaugeEndomorphism F u).clmComp (gaugeEndomorphism F v) := by
  ext x w
  simp

end TauCeti.AssociatedBundle
