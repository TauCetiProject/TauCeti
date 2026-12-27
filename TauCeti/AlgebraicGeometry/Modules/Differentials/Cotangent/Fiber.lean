/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence
import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.CokernelPullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# Relative differentials restricted to fibers

For a morphism `f : X ⟶ Y` of schemes over `Spec R`, the sheaf `Ω_{X/Y}` of relative
differentials is the cokernel of the cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}`. Its formation commutes
with arbitrary base change of schemes over `Spec R` (`cotangentCokernelPullbackIso`, in
`TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.CokernelPullback`). This file identifies
its restriction to a fiber of `f` over an `R`-point of `Y` with the differentials of the fiber.

A scheme formally unramified over `Spec R` has no relative differentials
(`isZero_relativeDifferentials_of_formallyUnramified`); in particular `Ω_{Spec R/R} = 0`. So for a
cartesian square `F = X ×_Y Spec R` along an `R`-point `y : Spec R ⟶ Y`, with projection
`i : F ⟶ X`, the cotangent map of `F ⟶ Spec R` vanishes, and the base change isomorphism becomes
`i^* Ω_{X/Y} ≅ Ω_{F/R}` (`fiberCotangentCokernelIso`), which on the generators is the cotangent map
of `i`. When `f` is smooth this is an isomorphism of finite locally free sheaves, and taking
determinants gives `i^* det Ω_{X/Y} ≅ det Ω_{F/R}` (`fiberDetCotangentCokernelIso`). Together with
the determinant of the cotangent sequence (`detCotangentIso`), this is the relative factor of the
*adjunction formula* `i^* det Ω_{X/R} ≅ (y^* det Ω_{Y/R})|_F ⊗ det Ω_{F/R}` comparing the canonical
line of `X` restricted to a smooth fiber with the canonical line of the fiber
(`fiberDetRelativeDifferentialsIso`), when `X` and `Y` are smooth over `Spec R`.

## Main declarations

* `TauCeti.AlgebraicGeometry.fiberCotangentCokernelIso`: restriction `i^* Ω_{X/Y} ≅ Ω_{F/R}` to
  the fiber over an `R`-point;
* `TauCeti.AlgebraicGeometry.fiberDetCotangentCokernelIso`: its determinant
  `i^* det Ω_{X/Y} ≅ det Ω_{F/R}` for smooth `f`;
* `TauCeti.AlgebraicGeometry.fiberDetRelativeDifferentialsIso`: the adjunction formula
  `i^* det Ω_{X/R} ≅ (y^* det Ω_{Y/R})|_F ⊗ det Ω_{F/R}` for the canonical line.

## References

* The Stacks Project, *Morphisms of Schemes*, Section 29.32 (Tag 01UM): the sheaf of differentials
  of a morphism and its base change.
* The Stacks Project, Tag 0FJB: determinants of short exact sequences, through which the relative
  factor enters the canonical line comparison of a smooth morphism.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

section Fiber

variable {R} {X Y F : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [F.Over (Spec (.of R))] {f : X ⟶ Y} [f.IsOver (Spec (.of R))] {i : F ⟶ X}
  {y : Spec (.of R) ⟶ Y} [y.IsOver (Spec (.of R))]

variable (R) in
/-- **Relative differentials restricted to a fiber.** Let `y : Spec R ⟶ Y` be an `R`-point and
`F = X ×_Y Spec R` its fiber under `f`, with projection `i : F ⟶ X`. Then `i^* Ω_{X/Y} ≅ Ω_{F/R}`,
induced by the cotangent map of `i` (`pullback_map_π_comp_fiberCotangentCokernelIso_hom`). -/
def fiberCotangentCokernelIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (Scheme.Modules.pullback i).obj (cokernel (cotangentMap R f)) ≅
      F.relativeDifferentials R :=
  haveI := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
  cotangentCokernelPullbackIso R H ≪≫
    cokernelIsoOfEq (((Scheme.Modules.pullback (F ↘ Spec (.of R))).map_isZero
      (isZero_relativeDifferentials_Spec_self R)).eq_of_src _ 0) ≪≫
    cokernelZeroIsoTarget

/-- The restriction of relative differentials to a fiber is induced by the cotangent map of the
projection `i : F ⟶ X`. -/
@[reassoc (attr := simp)]
theorem pullback_map_π_comp_fiberCotangentCokernelIso_hom [i.IsOver (Spec (.of R))]
    (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (Scheme.Modules.pullback i).map (cokernel.π (cotangentMap R f)) ≫
        (fiberCotangentCokernelIso R H).hom =
      cotangentMap R i := by
  simp [fiberCotangentCokernelIso]

section Smooth

variable [Smooth f] [Smooth (F ↘ Spec (.of R))]

variable (R) in
/-- For smooth `f`, the restriction `i^* Ω_{X/Y} ≅ Ω_{F/R}` of relative differentials to a fiber
over an `R`-point, as an isomorphism of finite locally free sheaves. -/
def fiberCotangentCokernelFiniteLocallyFreeIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (FiniteLocallyFreeSheaf.pullback i).obj (FiniteLocallyFreeSheaf.cotangentCokernel R f) ≅
      FiniteLocallyFreeSheaf.relativeDifferentials R F :=
  ObjectProperty.isoMk _
    (eqToIso (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
        FiniteLocallyFreeSheaf.cotangentCokernel_obj]) ≪≫
      fiberCotangentCokernelIso R H ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R F).symm)

/-- On underlying sheaves, `fiberCotangentCokernelFiniteLocallyFreeIso` is
`fiberCotangentCokernelIso`. The `eqToHom`s identify the underlying sheaves of the bundled sheaves
with `i^* Ω_{X/Y}` and `Ω_{F/R}`. -/
lemma fiberCotangentCokernelFiniteLocallyFreeIso_hom_hom
    (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (fiberCotangentCokernelFiniteLocallyFreeIso R H).hom.hom =
      eqToHom (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
          FiniteLocallyFreeSheaf.cotangentCokernel_obj]) ≫
        (fiberCotangentCokernelIso R H).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.relativeDifferentials_obj R F).symm :=
  (rfl)

variable (R) in
/-- **The relative canonical line restricted to a fiber.** For smooth `f` and the fiber
`F = X ×_Y Spec R` over an `R`-point, with projection `i : F ⟶ X`, the determinant of the
restriction of relative differentials: `i^* det Ω_{X/Y} ≅ det Ω_{F/R}`, the determinant
(`FiniteLocallyFreeSheaf.pullbackDetIsoOfIso`) of `fiberCotangentCokernelFiniteLocallyFreeIso`. -/
def fiberDetCotangentCokernelIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (InvertibleSheaf.pullback i).obj (FiniteLocallyFreeSheaf.cotangentCokernel R f).det ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials R F).det :=
  FiniteLocallyFreeSheaf.pullbackDetIsoOfIso i (fiberCotangentCokernelFiniteLocallyFreeIso R H)

/-- `fiberDetCotangentCokernelIso` is the determinant
(`FiniteLocallyFreeSheaf.pullbackDetIsoOfIso`) of the restriction of relative differentials to the
fiber. -/
lemma fiberDetCotangentCokernelIso_def (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    fiberDetCotangentCokernelIso R H =
      FiniteLocallyFreeSheaf.pullbackDetIsoOfIso i
        (fiberCotangentCokernelFiniteLocallyFreeIso R H) :=
  (rfl)

/-- In the Picard group of the fiber `F = X ×_Y Spec R` over an `R`-point, the pullback of the
class of `det Ω_{X/Y}` is the class of `det Ω_{F/R}`. -/
theorem LineBundleClass.pullback_mk_det_cotangentCokernel
    (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    LineBundleClass.pullback i
        (LineBundleClass.mk (FiniteLocallyFreeSheaf.cotangentCokernel R f).det) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.relativeDifferentials R F).det := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (fiberDetCotangentCokernelIso R H)⟩

section Canonical

variable [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))]

variable (R) in
/-- **The adjunction formula for a smooth fiber.** Let `f : X ⟶ Y` be a smooth morphism over
`Spec R`, with `Y` and `X` smooth over `Spec R`, and let `F = X ×_Y Spec R` be its fiber over an
`R`-point `y`, with projection `i : F ⟶ X`. Then
`i^* det Ω_{X/R} ≅ (y^* det Ω_{Y/R})|_F ⊗ det Ω_{F/R}`, the base factor first: the pullback along
`i` of the determinant of the cotangent sequence (`detCotangentIso`), followed by
`i ≫ f = (F ↘ Spec R) ≫ y` on the base factor and by the restriction of relative differentials to
the fiber (`fiberDetCotangentCokernelIso`) on the relative factor. -/
def fiberDetRelativeDifferentialsIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (InvertibleSheaf.pullback i).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X).det ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (FiniteLocallyFreeSheaf.relativeDifferentials R F).det :=
  (InvertibleSheaf.pullback i).mapIso (detCotangentIso R f).symm ≪≫
    InvertibleSheaf.pullbackTensorProductIso i _ _ ≪≫
    InvertibleSheaf.tensorProductCongrLeft ((InvertibleSheaf.pullbackCompIsoOfEq H.w).app _ ≪≫
      ((InvertibleSheaf.pullbackComp (F ↘ Spec (.of R)) y).app _).symm) ≪≫
    InvertibleSheaf.tensorProductCongrRight (fiberDetCotangentCokernelIso R H)

variable (R) in
/-- `fiberDetRelativeDifferentialsIso` is the pullback of `detCotangentIso` along `i`, followed by
the composition comparison along `i ≫ f = (F ↘ Spec R) ≫ y` on the base factor and by
`fiberDetCotangentCokernelIso` on the relative factor. -/
lemma fiberDetRelativeDifferentialsIso_def (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    fiberDetRelativeDifferentialsIso R H =
      (InvertibleSheaf.pullback i).mapIso (detCotangentIso R f).symm ≪≫
        InvertibleSheaf.pullbackTensorProductIso i _ _ ≪≫
        InvertibleSheaf.tensorProductCongrLeft ((InvertibleSheaf.pullbackCompIsoOfEq H.w).app _ ≪≫
          ((InvertibleSheaf.pullbackComp (F ↘ Spec (.of R)) y).app _).symm) ≪≫
        InvertibleSheaf.tensorProductCongrRight (fiberDetCotangentCokernelIso R H) :=
  (rfl)

end Canonical

end Smooth

end Fiber

end

end TauCeti.AlgebraicGeometry
