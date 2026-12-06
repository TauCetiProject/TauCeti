/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Fiber
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Image
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Image
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Relative zero divisors of line-bundle functionals

A functional on an invertible sheaf on a flat family locally of finite presentation defines a
relative effective Cartier divisor when its pullback to each residue-field fibre is injective.
For integral fibres, it suffices that the pulled-back functional is nonzero.
The ideal is the image of the functional.
The flatness of the zero subscheme over the base follows from the fibrewise regular equations.

Fibrewise injectivity persists under base change because the induced maps of fibres are flat.

## Main results

* `CategoryTheory.IsPullback.mono_fiber_pullback`: base change preserves injectivity of a
  functional on every residue-field fibre.
* `InvertibleSheaf.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono`: the image ideal
  of a fibrewise injective line-bundle functional gives a relative effective Cartier divisor.

## References

* The Stacks Project, *Divisors*, Sections 31.14 and 31.18.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory
open Scheme.IdealSheafData

universe u

namespace CategoryTheory.IsPullback

open Scheme.Modules

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

/-- A functional that is injective on every residue-field fibre stays fibrewise injective
after base change of the family. -/
theorem mono_fiber_pullback (H : IsPullback g' f' f g)
    {M : X.Modules} (φ : M ⟶ 𝟙_ X.Modules)
    (hφ : ∀ s : S, Mono ((Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (pullbackObjUnitIso (f.fiberι s)).hom)) (s' : S') :
    Mono ((Scheme.Modules.pullback (f'.fiberι s')).map ((Scheme.Modules.pullback g').map φ ≫
      (pullbackObjUnitIso g').hom) ≫ (pullbackObjUnitIso (f'.fiberι s')).hom) := by
  let a := H.toCommSq.fiberBaseChangeMap s'
  have hflat : Flat (Spec.map (g.residueFieldMap s')) := by
    rw [Flat.SpecMap_iff, RingHom.Flat]
    infer_instance
  have : Flat a := MorphismProperty.of_isPullback (H.fiberBaseChangeMap_isPullback s').flip hflat
  have := hφ (g s')
  have : Mono ((Scheme.Modules.pullback (f.fiberι (g s'))).map φ) :=
    mono_of_mono _ (pullbackObjUnitIso (f.fiberι (g s'))).hom
  have : Mono ((Scheme.Modules.pullback (f.fiberι (g s')) ⋙ Scheme.Modules.pullback a).map φ) :=
    inferInstanceAs (Mono ((Scheme.Modules.pullback a).map
      ((Scheme.Modules.pullback (f.fiberι (g s'))).map φ)))
  let e := pullbackCompIsoOfCommSq
    (CommSq.mk (H.toCommSq.fiberBaseChangeMap_comp_fiberι s'))
  have : Mono ((Scheme.Modules.pullback g' ⋙ Scheme.Modules.pullback (f'.fiberι s')).map φ) :=
    mono_of_mono_fac (e.inv.naturality φ)
  rw [Functor.map_comp, ← Functor.comp_map]
  infer_instance

end CategoryTheory.IsPullback

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

noncomputable section

variable {S X : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)
  [Flat f] [LocallyOfFinitePresentation f] (φ : L.obj ⟶ 𝟙_ X.Modules)

/-- A functional on a line bundle on a flat family locally of finite presentation defines a
relative effective Cartier divisor if its pullback to each residue-field fibre is injective. -/
theorem isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono
    (hφ : ∀ s : S, Mono ((Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom)) :
    φ.imageIdealSheaf.IsRelativeEffectiveCartier f := by
  apply isRelativeEffectiveCartier_of_locallyPrincipal_of_forall_isEffectiveCartier_comap_fiberι
      φ.exists_imageIdealSheaf_ideal_eq_span
  intro s
  rw [← Scheme.Modules.Hom.imageIdealSheaf_pullback]
  exact @isEffectiveCartier_imageIdealSheaf _ ((pullback (f.fiberι s)).obj L) _ (hφ s)

/-- A functional on a line bundle on a flat family locally of finite presentation defines a
relative effective Cartier divisor when it is nonzero on every integral residue-field fibre. -/
theorem isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_ne_zero
    (hintegral : ∀ s : S, IsIntegral (f.fiber s))
    (hφ : ∀ s : S, (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom ≠ 0) :
    φ.imageIdealSheaf.IsRelativeEffectiveCartier f := by
  apply L.isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono f φ
  intro s
  have := hintegral s
  let Ls : InvertibleSheaf (f.fiber s) :=
    ⟨(Scheme.Modules.pullback (f.fiberι s)).obj L.obj, inferInstance⟩
  let ψ : Ls.obj ⟶ 𝟙_ (f.fiber s).Modules :=
    (Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso (f.fiberι s)).hom
  exact Ls.mono_of_ne_zero_to_unit ψ (hφ s)

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
