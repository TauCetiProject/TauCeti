/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Fiber
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pluriforms
public import TauCeti.AlgebraicGeometry.LineBundle.Power.Sections
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# Restriction of the twisted canonical line to a smooth fiber

Let `f : X ⟶ Y` be a smooth morphism of schemes over `Spec R`, with `Y` and `X` smooth over
`Spec R`. Let `y : Spec R ⟶ Y` be an `R`-point and `F = X ×_Y Spec R` its fiber, with projection
`i : F ⟶ X`, given as a cartesian square `IsPullback i (F ↘ Spec R) f y`. The *adjunction
formula* `i^* det Ω_{X/R} ≅ (y^* det Ω_{Y/R})|_F ⊗ det Ω_{F/R}` for the canonical line restricted
to the fiber is `fiberDetRelativeDifferentialsIso`, in
`TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Fiber`. This file proves its version with
poles along an effective Cartier divisor `E` of `X` whose inverse image `E_F = i⁻¹ E` is again
effective Cartier:

`i^* ω_{X/R}(E) ≅ (y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F)`.

The first factor is the fiber of the base canonical line `det Ω_{Y/R}` at `y`, a line bundle on
`Spec R`, pulled back to `F` along its structure morphism; it comes first, as in the determinant
of the cotangent sequence. The isomorphism is assembled from the untwisted adjunction formula,
itself built from

* the determinant of the cotangent sequence `f^* det Ω_{Y/R} ⊗ det Ω_{X/Y} ≅ det Ω_{X/R}`
  (`detCotangentIso`), pulled back along `i`;
* the commutativity `i ≫ f = (F ↘ Spec R) ≫ y` of the square, which identifies
  `i^* f^* det Ω_{Y/R}` with the pullback of `y^* det Ω_{Y/R}`;
* the restriction `i^* det Ω_{X/Y} ≅ det Ω_{F/R}` of relative differentials to the fiber
  (`fiberDetCotangentCokernelIso`),

and the pullback of the pole twist, the dual of the invertible ideal of `E`
(`pullbackLogCanonicalIsoOfIso`).

Taking tensor powers, an `m`-pluriform `s` of `(X, E)` restricts to a global section of
`((y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F))^{⊗m}` (`fiberPluriformRestriction`), the pullback of
sections of tensor powers along `fiberLogCanonicalIso` (`pullbackTensorPowSectionsOfIso`). Its
nonvanishing locus is the inverse image of that of `s`
(`nonvanishingLocus_fiberPluriformRestriction`), so on a reduced fiber the restriction vanishes
exactly when the fiber misses the nonvanishing locus of `s`
(`fiberPluriformRestriction_eq_zero_iff`). This is the fiber restriction/adjunction argument of
OpenAI, *The reverse logarithmic Kodaira inequality and additivity*, §2.2, first paragraph.
When `R` is a field, `y^* det Ω_{Y/R}` is a one-dimensional vector space, and a choice of basis
would turn the restriction into an `m`-pluriform of the fiber pair `(F, E_F)`; that
trivialization is not made in this file.

## Main declarations

* `TauCeti.AlgebraicGeometry.fiberLogCanonicalIso`: the twisted form
  `i^* ω_{X/R}(E) ≅ (y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F)`, and
  `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk_logCanonical`, its
  consequence in the Picard group of the fiber;
* `TauCeti.AlgebraicGeometry.fiberLogCanonicalIsoOfRestrict` extends adjunction to morphisms
  smooth over an open containing the image of `y`.
* `TauCeti.AlgebraicGeometry.fiberPluriformRestriction`: restriction of `m`-pluriforms of `(X, E)`
  to the fiber, with its nonvanishing locus.

## References

* OpenAI, *The reverse logarithmic Kodaira inequality and additivity*, 26 September 2026, §2.2,
  first paragraph, p. 5 (the fiber restriction/adjunction argument).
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

section SmoothMorphism

variable [Smooth f] {i : F ⟶ X} {y : Spec (.of R) ⟶ Y} [y.IsOver (Spec (.of R))]

section LogCanonical

variable {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)
  (hEF : (E.comap i).IsEffectiveCartier)

variable (R) in
/-- **The adjunction formula for the twisted canonical line.** For a smooth morphism `f : X ⟶ Y`
as in `fiberDetRelativeDifferentialsIso`, the fiber `F = X ×_Y Spec R` over an `R`-point `y` with
projection `i : F ⟶ X`, and an effective Cartier divisor `E` on `X` whose inverse image
`E_F = i⁻¹ E` is effective Cartier, `i^* ω_{X/R}(E) ≅ (y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F)`. The
canonical line restricts by `fiberDetRelativeDifferentialsIso`, and the pole twist `𝒪_X(E)`, the
dual of the ideal sheaf of `E`, pulls back to the dual of the ideal sheaf of `E_F`; together this is
`pullbackLogCanonicalIsoOfIso`, regrouped so that the base factor comes first. -/
def fiberLogCanonicalIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (InvertibleSheaf.pullback i).obj (logCanonical R X hE) ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF) :=
  pullbackLogCanonicalIsoOfIso R i hE hEF (fiberDetRelativeDifferentialsIso R H) ≪≫
    InvertibleSheaf.tensorProductAssoc _ _ _ ≪≫
    eqToIso (congrArg (InvertibleSheaf.tensorProduct _) (logCanonical_def R F hEF).symm)

variable (R) in
/-- `fiberLogCanonicalIso` is `pullbackLogCanonicalIsoOfIso` for
`fiberDetRelativeDifferentialsIso`, regrouped so that the base factor comes first. -/
lemma fiberLogCanonicalIso_def (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    fiberLogCanonicalIso R hE hEF H =
      pullbackLogCanonicalIsoOfIso R i hE hEF (fiberDetRelativeDifferentialsIso R H) ≪≫
        InvertibleSheaf.tensorProductAssoc _ _ _ ≪≫
        eqToIso (congrArg (InvertibleSheaf.tensorProduct _) (logCanonical_def R F hEF).symm) :=
  (rfl)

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
  exact ⟨(ObjectProperty.ι _).mapIso (fiberLogCanonicalIso R hE hEF H)⟩

end LogCanonical

section Pluriforms

variable {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)
  (hEF : (E.comap i).IsEffectiveCartier) (H : IsPullback i (F ↘ Spec (.of R)) f y)

variable (R) in
/-- **Restriction of pluriforms to a smooth fiber.** An `m`-pluriform of `(X, E)`, a global section
of `ω_{X/R}(E)^{⊗m}`, pulls back along the projection `i : F ⟶ X` of the fiber over an `R`-point
`y` to a global section of `((y^* det Ω_{Y/R})|_F ⊗ ω_{F/R}(E_F))^{⊗m}`: the pullback of sections
of tensor powers along the adjunction formula `fiberLogCanonicalIso`
(`pullbackTensorPowSectionsOfIso`). -/
def fiberPluriformRestriction (m : ℕ) :
    pluriformSections R X hE m →ₗ[R]
      Γ(TauCeti.tensorPow (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF)).obj m, ⊤) :=
  -- The projection `i` is a morphism over `Spec R`, since `i ≫ f = (F ↘ Spec R) ≫ y`.
  haveI := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
  pullbackTensorPowSectionsOfIso R i (fiberLogCanonicalIso R hE hEF H) m

variable (R) in
/-- The restriction of a pluriform to the fiber is its pullback as a section, transported by
`pullbackTensorPowIsoOfIso` for `fiberLogCanonicalIso`. -/
lemma fiberPluriformRestriction_apply {m : ℕ} (s : pluriformSections R X hE m) :
    fiberPluriformRestriction R hE hEF H m s =
      (pullbackTensorPowIsoOfIso i (fiberLogCanonicalIso R hE hEF H) m).hom.app ⊤
        (i.pullbackSectionsLE (TauCeti.tensorPow (logCanonical R X hE).obj m) ⊤ ⊤
          i.preimage_top.ge s) := by
  have := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
  exact pullbackTensorPowSectionsOfIso_apply R i _ s

/-- **The nonvanishing locus of the restriction to a fiber** is the inverse image of the
nonvanishing locus of the pluriform. -/
@[simp]
theorem nonvanishingLocus_fiberPluriformRestriction {m : ℕ} (s : pluriformSections R X hE m) :
    (TauCeti.tensorPow (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
          ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF)).obj m).nonvanishingLocus
        (fiberPluriformRestriction R hE hEF H m s) =
      i ⁻¹ᵁ (TauCeti.tensorPow (logCanonical R X hE).obj m).nonvanishingLocus s := by
  have := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
  exact nonvanishingLocus_pullbackTensorPowSectionsOfIso R i _ s

/-- **A pluriform restricts to zero on a reduced fiber exactly when the fiber misses its
nonvanishing locus.** In particular, the restriction of `s` to the fiber over `y` is nonzero as
soon as some point of the fiber maps into the nonvanishing locus of `s`. -/
theorem fiberPluriformRestriction_eq_zero_iff [IsReduced F] {m : ℕ}
    (s : pluriformSections R X hE m) :
    fiberPluriformRestriction R hE hEF H m s = 0 ↔
      i ⁻¹ᵁ (TauCeti.tensorPow (logCanonical R X hE).obj m).nonvanishingLocus s = ⊥ := by
  rw [← nonvanishingLocus_fiberPluriformRestriction hE hEF H s, nonvanishingLocus_eq_bot_iff]

end Pluriforms

end SmoothMorphism

section SmoothOpen

open InvertibleSheaf

variable {V : Y.Opens} [Smooth (f ∣_ V)]
  {i : F ⟶ X} {y : Spec (.of R) ⟶ Y} [y.IsOver (Spec (.of R))]
  {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) (hEF : (E.comap i).IsEffectiveCartier)
  (H : IsPullback i (F ↘ Spec (.of R)) f y) (hy : Set.range y ⊆ (V : Set Y))

include H in
omit [Y.Over (Spec (.of R))] [Smooth (Y ↘ Spec (.of R))] [f.IsOver (Spec (.of R))]
    [y.IsOver (Spec (.of R))] in
/-- Factoring the fiber projection through the smooth open gives a smooth fiber square
with the same twisted canonical line on the fiber. These are the hypotheses for applying
`fiberLogCanonicalIso` on the open. -/
lemma smooth_and_isPullback_and_logCanonical_eq_of_fac {j : F ⟶ (f ⁻¹ᵁ V).toScheme}
    (hj : j ≫ (f ⁻¹ᵁ V).ι = i) :
    let W := f ⁻¹ᵁ V
    Smooth (W.toScheme ↘ Spec (.of R)) ∧ Smooth (W.ι ≫ f) ∧
      IsPullback j (F ↘ Spec (.of R)) (W.ι ≫ f) y ∧
      ∃ hD : ((E.comap W.ι).comap j).IsEffectiveCartier,
        logCanonical R F hD = logCanonical R F hEF := by
  let W := f ⁻¹ᵁ V
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.Opens.ι_comp_over]
    infer_instance
  · rw [← morphismRestrict_ι]
    infer_instance
  · have sq : IsPullback j (𝟙 F) W.ι i := hj ▸ .of_id_snd_comp_mono j W.ι
    simpa only [Category.id_comp] using sq.paste_vert H
  · have hD : (E.comap W.ι).comap j = E.comap i := by
      rw [← Scheme.IdealSheafData.comap_comp, hj]
    exact ⟨hD.symm ▸ hEF, by congr 1⟩

variable (R) in
/-- **Adjunction over a smooth open.** The base determinant is taken on the original base
`Y`, even when `f` is smooth only over `V`. -/
def fiberLogCanonicalIsoOfRestrict :
    (InvertibleSheaf.pullback i).obj (logCanonical R X hE) ≅
      tensorProduct ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).obj
        ((InvertibleSheaf.pullback y).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det))
        (logCanonical R F hEF) := by
  let W := f ⁻¹ᵁ V
  have hi : Set.range i ⊆ Set.range W.ι := by
    rw [W.range_ι, Scheme.Pullback.range_fst_of_isPullback H]
    exact Set.preimage_mono hy
  let j := IsOpenImmersion.lift W.ι i hi
  have hj : j ≫ W.ι = i := IsOpenImmersion.lift_fac _ _ _
  have ⟨hW, hf, H', hD⟩ := smooth_and_isPullback_and_logCanonical_eq_of_fac hEF H hj
  exact ((InvertibleSheaf.pullbackCompIsoOfEq hj).app _).symm ≪≫
    (InvertibleSheaf.pullback j).mapIso (pullbackLogCanonicalIso R W.ι hE (hE.comap W.ι)) ≪≫
    fiberLogCanonicalIso R (hE.comap W.ι) hD.choose H' ≪≫
    tensorProductCongrRight (eqToIso hD.choose_spec)

/-- Compute adjunction using any factorization of the fiber projection through the inverse
image of `V`. First restrict the twisted canonical line to this open, then apply smooth fiber
adjunction there, identifying the boundary ideals by functoriality of inverse image. -/
lemma fiberLogCanonicalIsoOfRestrict_eq
    (j : F ⟶ (f ⁻¹ᵁ V).toScheme) (hj : j ≫ (f ⁻¹ᵁ V).ι = i) :
    let W := f ⁻¹ᵁ V
    have ⟨hW, hf, H', hD⟩ := smooth_and_isPullback_and_logCanonical_eq_of_fac hEF H hj
    fiberLogCanonicalIsoOfRestrict R hE hEF H hy =
      ((InvertibleSheaf.pullbackCompIsoOfEq hj).app _).symm ≪≫
        (InvertibleSheaf.pullback j).mapIso (pullbackLogCanonicalIso R W.ι hE (hE.comap W.ι)) ≪≫
        fiberLogCanonicalIso R (hE.comap W.ι) hD.choose H' ≪≫
        tensorProductCongrRight (eqToIso hD.choose_spec) := by
  have hi : Set.range i ⊆ Set.range (f ⁻¹ᵁ V).ι := by
    rw [← hj, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  have he := IsOpenImmersion.lift_uniq _ _ hi j hj
  subst j
  rfl

end SmoothOpen

end

end TauCeti.AlgebraicGeometry
