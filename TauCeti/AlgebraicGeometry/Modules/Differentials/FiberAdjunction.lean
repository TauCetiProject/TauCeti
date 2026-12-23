/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Fiber
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pluriforms
import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# Restriction of the twisted canonical line to a smooth fiber

Let `f : X ⟶ Y` be a smooth morphism of schemes over `Spec R`, with `Y` and `X` smooth over
`Spec R` of relative dimensions `n` and `n + r`. Let `y : Spec R ⟶ Y` be an `R`-point and
`F = X ×_Y Spec R` its fiber, with projection `i : F ⟶ X`, given as a cartesian square
`IsPullback i (F ↘ Spec R) f y`. This file proves the *adjunction formula* for the canonical line
restricted to the fiber, and its version with poles along an effective Cartier divisor `E` of `X`
whose inverse image `E_F = i⁻¹ E` is again effective Cartier:

`i^* ω_{X/R}(E) ≅ (y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F)`.

The first factor is the fiber of the base canonical line `det Ω_{Y/R}` at `y`, a line bundle on
`Spec R`, pulled back to `F` along its structure morphism; it comes first, as in the determinant
of the cotangent sequence. The isomorphism is assembled from

* the determinant of the cotangent sequence `f^* det Ω_{Y/R} ⊗ det Ω_{X/Y} ≅ det Ω_{X/R}`
  (`detCotangentIso`), pulled back along `i`;
* the commutativity `i ≫ f = (F ↘ Spec R) ≫ y` of the square, which identifies
  `i^* f^* det Ω_{Y/R}` with the pullback of `y^* det Ω_{Y/R}`;
* the restriction `i^* det Ω_{X/Y} ≅ det Ω_{F/R}` of relative differentials to the fiber
  (`fiberDetCotangentCokernelIso`);
* the pullback of the pole twist, the dual of the invertible ideal of `E`
  (`InvertibleSheaf.pullbackDualIso`,
  `Scheme.IdealSheafData.IsEffectiveCartier.pullbackToInvertibleSheafIso`).

Taking tensor powers, an `m`-pluriform `s` of `(X, E)` restricts to a global section of
`((y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F))^{⊗m}` (`fiberPluriformRestriction`). Its nonvanishing locus
is the inverse image of that of `s` (`nonvanishingLocus_fiberPluriformRestriction`), so on a
reduced fiber the restriction vanishes exactly when the fiber misses the nonvanishing locus of `s`
(`fiberPluriformRestriction_eq_zero_iff`). When `R` is a field, `y^* det Ω_{Y/R}` is a
one-dimensional vector space, and a choice of basis would turn the restriction into an
`m`-pluriform of the fiber pair `(F, E_F)`; that trivialization is not made in this file.

## Main declarations

* `TauCeti.AlgebraicGeometry.fiberDetRelativeDifferentialsIso`: the adjunction formula
  `i^* det Ω_{X/R} ≅ (y^* det Ω_{Y/R})|_F ⊗ det Ω_{F/R}` for the canonical line;
* `TauCeti.AlgebraicGeometry.fiberLogCanonicalIso`: its twisted form
  `i^* ω_{X/R}(E) ≅ (y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F)`, and
  `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk_logCanonical`, its
  consequence in the Picard group of the fiber;
* `TauCeti.AlgebraicGeometry.fiberPluriformRestriction`: restriction of `m`-pluriforms of `(X, E)`
  to the fiber, with its nonvanishing locus.

## References

* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992,
  §2, Definition 2.1 and Properties 2.2.
* The Stacks Project, Tag 0FJB: determinants of short exact sequences, and Section 29.32
  (Tag 01UM): the sheaf of differentials of a morphism and its base change.
-/

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X Y F : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] [F.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
  [Smooth (Y ↘ Spec (.of R))] [Smooth (F ↘ Spec (.of R))] {f : X ⟶ Y} [f.IsOver (Spec (.of R))]
  [Smooth f] {i : F ⟶ X} {y : Spec (.of R) ⟶ Y} [y.IsOver (Spec (.of R))]
  (n r : ℕ) [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))]
  [SmoothOfRelativeDimension (n + r) (X ↘ Spec (.of R))]

section Canonical

variable (R) in
/-- **The adjunction formula for a smooth fiber.** Let `f : X ⟶ Y` be a smooth morphism over
`Spec R`, with `Y` and `X` smooth over `Spec R` of relative dimensions `n` and `n + r`, and let
`F = X ×_Y Spec R` be its fiber over an `R`-point `y`, with projection `i : F ⟶ X`. Then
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
  (InvertibleSheaf.pullback i).mapIso (detCotangentIso R f n r).symm ≪≫
    InvertibleSheaf.pullbackTensorProductIso i _ _ ≪≫
    InvertibleSheaf.tensorProductCongrLeft ((InvertibleSheaf.pullbackCompIsoOfEq H.w).app _ ≪≫
      ((InvertibleSheaf.pullbackComp (F ↘ Spec (.of R)) y).app _).symm) ≪≫
    InvertibleSheaf.tensorProductCongrRight (fiberDetCotangentCokernelIso R H)

variable (R) in
/-- `fiberDetRelativeDifferentialsIso` is the pullback of `detCotangentIso` along `i`, followed by
the composition comparison along `i ≫ f = (F ↘ Spec R) ≫ y` on the base factor and by
`fiberDetCotangentCokernelIso` on the relative factor. -/
lemma fiberDetRelativeDifferentialsIso_def (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    fiberDetRelativeDifferentialsIso R n r H =
      (InvertibleSheaf.pullback i).mapIso (detCotangentIso R f n r).symm ≪≫
        InvertibleSheaf.pullbackTensorProductIso i _ _ ≪≫
        InvertibleSheaf.tensorProductCongrLeft ((InvertibleSheaf.pullbackCompIsoOfEq H.w).app _ ≪≫
          ((InvertibleSheaf.pullbackComp (F ↘ Spec (.of R)) y).app _).symm) ≪≫
        InvertibleSheaf.tensorProductCongrRight (fiberDetCotangentCokernelIso R H) :=
  (rfl)

end Canonical

section LogCanonical

variable {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)
  (hEF : (E.comap i).IsEffectiveCartier)

variable (R) in
/-- **The adjunction formula for the twisted canonical line.** For a smooth morphism `f : X ⟶ Y`
as in `fiberDetRelativeDifferentialsIso`, the fiber `F = X ×_Y Spec R` over an `R`-point `y` with
projection `i : F ⟶ X`, and an effective Cartier divisor `E` on `X` whose inverse image
`E_F = i⁻¹ E` is effective Cartier, `i^* ω_{X/R}(E) ≅ (y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F)`. The
canonical line restricts by `fiberDetRelativeDifferentialsIso`, and the pole twist `𝒪_X(E)`, the
dual of the ideal sheaf of `E`, pulls back to the dual of the ideal sheaf of `E_F`
(`Scheme.IdealSheafData.IsEffectiveCartier.pullbackToInvertibleSheafIso`). -/
def fiberLogCanonicalIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (InvertibleSheaf.pullback i).obj (logCanonical R X hE) ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF) :=
  eqToIso (congrArg (InvertibleSheaf.pullback i).obj (logCanonical_def R X hE)) ≪≫
    InvertibleSheaf.pullbackTensorProductIso i _ _ ≪≫
    InvertibleSheaf.tensorProductCongrLeft (fiberDetRelativeDifferentialsIso R n r H) ≪≫
    InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso i _ ≪≫
      InvertibleSheaf.dualCongr (hE.pullbackToInvertibleSheafIso hEF)) ≪≫
    InvertibleSheaf.tensorProductAssoc _ _ _ ≪≫
    eqToIso (congrArg (InvertibleSheaf.tensorProduct _) (logCanonical_def R F hEF).symm)

variable (R) in
/-- `fiberLogCanonicalIso` is the tensor product of `fiberDetRelativeDifferentialsIso` with the
dual of the pullback of the ideal sheaf of `E`, after commuting pullback with the tensor product,
regrouped so that the base factor comes first. -/
lemma fiberLogCanonicalIso_def (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    fiberLogCanonicalIso R n r hE hEF H =
      eqToIso (congrArg (InvertibleSheaf.pullback i).obj (logCanonical_def R X hE)) ≪≫
        InvertibleSheaf.pullbackTensorProductIso i _ _ ≪≫
        InvertibleSheaf.tensorProductCongrLeft (fiberDetRelativeDifferentialsIso R n r H) ≪≫
        InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso i _ ≪≫
          InvertibleSheaf.dualCongr (hE.pullbackToInvertibleSheafIso hEF)) ≪≫
        InvertibleSheaf.tensorProductAssoc _ _ _ ≪≫
        eqToIso (congrArg (InvertibleSheaf.tensorProduct _) (logCanonical_def R F hEF).symm) :=
  (rfl)

include n r in
/-- In the Picard group of the fiber `F = X ×_Y Spec R` over an `R`-point `y` of the base of a
smooth morphism, the restriction of the class of `ω_{X/R}(E)` is the class of `ω_{F/R}(E_F)` times
the pullback of the class of the fiber `y^* det Ω_{Y/R}` of the base canonical line. -/
theorem LineBundleClass.pullback_mk_logCanonical
    (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    LineBundleClass.pullback i (LineBundleClass.mk (logCanonical R X hE)) =
      LineBundleClass.pullback (F ↘ Spec (.of R))
          (LineBundleClass.pullback y
            (LineBundleClass.mk (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det)) *
        LineBundleClass.mk (logCanonical R F hEF) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    ← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (fiberLogCanonicalIso R n r hE hEF H)⟩

end LogCanonical

section Pluriforms

variable {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)
  (hEF : (E.comap i).IsEffectiveCartier) (H : IsPullback i (F ↘ Spec (.of R)) f y)

variable (R) in
/-- The `m`-th tensor power of the adjunction formula:
`i^* (ω_{X/R}(E)^{⊗m}) ≅ ((y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F))^{⊗m}`. Pullback of line bundles
commutes with tensor powers (`CategoryTheory.Functor.mapTensorPowIso`), and carries
`ω_{X/R}(E)` to the twisted line of the fiber by `fiberLogCanonicalIso`. -/
def fiberTensorPowLogCanonicalIso (m : ℕ) :
    (Scheme.Modules.pullback i).obj (TauCeti.tensorPow (logCanonical R X hE).obj m) ≅
      TauCeti.tensorPow (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF)).obj m :=
  (SheafOfModules.isInvertible F).ι.mapIso
    ((InvertibleSheaf.pullback i).mapIso (InvertibleSheaf.objTensorPowIso _ m) ≪≫
      (InvertibleSheaf.pullback i).mapTensorPowIso _ m ≪≫
      TauCeti.tensorPowMapIso (fiberLogCanonicalIso R n r hE hEF H) m ≪≫
      (InvertibleSheaf.objTensorPowIso _ m).symm)

variable (R) in
/-- **Restriction of pluriforms to a smooth fiber.** An `m`-pluriform of `(X, E)`, a global section
of `ω_{X/R}(E)^{⊗m}`, pulls back along the projection `i : F ⟶ X` of the fiber over an `R`-point
`y` to a global section of `((y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F))^{⊗m}`, through
`fiberTensorPowLogCanonicalIso`. -/
def fiberPluriformRestriction (m : ℕ) :
    pluriformSections R X hE m →ₗ[R]
      Γ(TauCeti.tensorPow (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF)).obj m, ⊤) where
  toFun s := (fiberTensorPowLogCanonicalIso R n r hE hEF H m).hom.app ⊤
    (i.pullbackSectionsLE (TauCeti.tensorPow (logCanonical R X hE).obj m) ⊤ ⊤ i.preimage_top.ge s)
  map_add' s t := by
    rw [map_add, map_add]
  map_smul' c s := by
    have := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
    rw [base_smul_globalSections, map_smulₛₗ, Hom.app_smul, RingHom.id_apply,
      base_smul_globalSections, i.appLE_top_baseRingToGlobalSections]

variable (R) in
/-- The restriction of a pluriform to the fiber is its pullback as a section, transported by
`fiberTensorPowLogCanonicalIso`. -/
lemma fiberPluriformRestriction_apply {m : ℕ} (s : pluriformSections R X hE m) :
    fiberPluriformRestriction R n r hE hEF H m s =
      (fiberTensorPowLogCanonicalIso R n r hE hEF H m).hom.app ⊤
        (i.pullbackSectionsLE (TauCeti.tensorPow (logCanonical R X hE).obj m) ⊤ ⊤
          i.preimage_top.ge s) :=
  (rfl)

/-- **The nonvanishing locus of the restriction to a fiber** is the inverse image of the
nonvanishing locus of the pluriform. -/
@[simp]
theorem nonvanishingLocus_fiberPluriformRestriction {m : ℕ} (s : pluriformSections R X hE m) :
    (TauCeti.tensorPow (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF)).obj m).nonvanishingLocus
        (fiberPluriformRestriction R n r hE hEF H m s) =
      i ⁻¹ᵁ (TauCeti.tensorPow (logCanonical R X hE).obj m).nonvanishingLocus s := by
  rw [fiberPluriformRestriction_apply, nonvanishingLocus_hom_app,
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

/-- **A pluriform restricts to zero on a reduced fiber exactly when the fiber misses its
nonvanishing locus.** In particular, the restriction of `s` to the fiber over `y` is nonzero as
soon as some point of the fiber maps into the nonvanishing locus of `s`. -/
theorem fiberPluriformRestriction_eq_zero_iff [IsReduced F] {m : ℕ}
    (s : pluriformSections R X hE m) :
    fiberPluriformRestriction R n r hE hEF H m s = 0 ↔
      i ⁻¹ᵁ (TauCeti.tensorPow (logCanonical R X hE).obj m).nonvanishingLocus s = ⊥ := by
  rw [← nonvanishingLocus_fiberPluriformRestriction n r hE hEF H s, nonvanishingLocus_eq_bot_iff]

end Pluriforms

end

end TauCeti.AlgebraicGeometry
