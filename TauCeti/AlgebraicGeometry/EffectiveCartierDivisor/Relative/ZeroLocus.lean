/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Fiber
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Fiber
public import TauCeti.AlgebraicGeometry.LineBundle.Image
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

/-!
# Relative zero divisors of line-bundle functionals

A functional on an invertible sheaf on a flat family locally of finite presentation defines a
relative effective Cartier divisor when its pullback to each residue-field fibre is injective.
It suffices that every nonempty fibre is integral and that the functional is nonzero there.
The ideal is the image of the functional.
The flatness of the zero subscheme over the base follows from the fibrewise regular equations.

## Main results

* `InvertibleSheaf.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono`: the image ideal
  of a fibrewise injective line-bundle functional gives a relative effective Cartier divisor.
* `InvertibleSheaf.mono_of_fiber_mono`: injectivity on every residue-field fibre implies
  injectivity of the functional on the total space.
* `InvertibleSheaf.isRelativeEffectiveCartier_zeroIdealSheaf`: the zero scheme of a section that
  is nonzero on every integral residue-field fibre is a relative effective Cartier divisor.

## References

* The Stacks Project, *Divisors*, Sections 31.14 and 31.18.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

noncomputable section

variable {S X : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S) (φ : L.obj ⟶ 𝟙_ X.Modules)

/-- A functional on a line bundle on a flat family locally of finite presentation defines a
relative effective Cartier divisor if its pullback to each residue-field fibre is injective. -/
theorem isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono [Flat f]
    [LocallyOfFinitePresentation f]
    (hφ : ∀ s : S, Mono ((Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom)) :
    φ.imageIdealSheaf.IsRelativeEffectiveCartier f := by
  apply isRelativeEffectiveCartier_of_locallyPrincipal_of_forall_isEffectiveCartier_comap_fiberι
      φ.exists_imageIdealSheaf_ideal_eq_span
  intro s
  rw [← Scheme.Modules.Hom.imageIdealSheaf_pullback]
  exact @isEffectiveCartier_imageIdealSheaf _ ((pullback (f.fiberι s)).obj L) _ (hφ s)

/-- A functional on a line bundle on a flat family locally of finite presentation is injective
if its pullback to each residue-field fibre is injective. -/
theorem mono_of_fiber_mono [Flat f] [LocallyOfFinitePresentation f]
    (hφ : ∀ s : S, Mono ((Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom)) : Mono φ := by
  have hI := (L.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono f φ hφ).isEffectiveCartier
  let := hI.isInvertible_sheaf
  let : IsIso φ.toImageIdealSheaf := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible _
  rw [← φ.toImageIdealSheaf_ι]
  infer_instance

/-- A functional on a line bundle on a flat family locally of finite presentation defines a
relative effective Cartier divisor when every nonempty residue-field fibre is integral and
the pulled-back functional on it is nonzero. -/
theorem isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_ne_zero [Flat f]
    [LocallyOfFinitePresentation f]
    (hφ : ∀ s : S, Nonempty (f.fiber s) → IsIntegral (f.fiber s) ∧
      (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
        (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom ≠ 0) :
    φ.imageIdealSheaf.IsRelativeEffectiveCartier f :=
  L.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono f φ
    (L.fiber_mono_of_ne_zero f φ hφ)

/-- **The zero scheme of a section nonzero on every fibre is a relative effective Cartier
divisor.** On a flat family `f` locally of finite presentation with integral fibres, the zero
scheme of a global section of a line bundle that is nonzero on every residue fibre is a relative
effective Cartier divisor over the base. -/
theorem isRelativeEffectiveCartier_zeroIdealSheaf [Flat f] [LocallyOfFinitePresentation f]
    [∀ y : S, IsIntegral (f.fiber y)] {s : Γ(L.obj, ⊤)}
    (hs : ∀ y : S, (f.fiberι y).pullbackSections L.obj ⊤ s ≠ 0) :
    (L.zeroIdealSheaf s).IsRelativeEffectiveCartier f := by
  rw [← L.imageIdealSheaf_sectionFunctional]
  exact L.dual.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono _ _
    fun y ↦ L.mono_pullback_sectionFunctional _ (hs y)

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
