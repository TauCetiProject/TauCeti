/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.FiberVanishing
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-!
# Sections of line bundles in proper flat families

For a line bundle, flatness over the base follows from flatness of the structure
morphism. The affine closed-fibre criterion gives finite locally free sections
and canonical base change in degree zero.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] (L : InvertibleSheaf X)

/-- A line bundle on a flat family has base-flat stalks on each affine chart. -/
theorem flatStalksOnAffineOpens : TauCeti.AlgebraicGeometry.flatStalksOnAffineOpens f L.obj := by
  intro U hU
  dsimp only
  intro x
  let W := f ⁻¹ᵁ U
  let : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨f.resLE U W le_rfl ≫ hU.isoSpec.hom⟩
  have : Flat (f.resLE U W le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have : Flat (W.toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (Flat (f.resLE U W le_rfl ≫ hU.isoSpec.hom))
  exact ((InvertibleSheaf.pullback W.ι).obj L).obj.flat_stalk_over_base Γ(S, U) x

variable [IsProper f] [IsLocallyNoetherian S]

/-- A line bundle with vanishing first cohomology on the closed fibres of each affine chart
has finite locally free zeroth direct image. -/
theorem isFiniteLocallyFree_higherDirectImage_zero_of_fiberVanishing
    (h₁ : subsingletonCohomologyOneOnAffineClosedFibers f L.obj) :
    isFiniteLocallyFree S ((f.higherDirectImage 0).obj L.obj) :=
  TauCeti.AlgebraicGeometry.isFiniteLocallyFree_higherDirectImage_zero_of_fiberVanishing
    f L.obj (L.flatStalksOnAffineOpens f) h₁

/-- The canonical zeroth direct image comparison is an isomorphism for a line bundle
with vanishing first cohomology on the closed fibres of each affine chart. -/
theorem isIso_higherDirectImageBaseChange_zero_of_fiberVanishing
    (h₁ : subsingletonCohomologyOneOnAffineClosedFibers f L.obj)
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) : IsIso ((higherDirectImageBaseChange H.w 0).app L.obj) :=
  TauCeti.AlgebraicGeometry.isIso_higherDirectImageBaseChange_zero_of_fiberVanishing
    f L.obj (L.flatStalksOnAffineOpens f) h₁ H

end TauCeti.AlgebraicGeometry.InvertibleSheaf
