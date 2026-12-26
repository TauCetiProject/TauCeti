/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Universal
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.ZeroLocus
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual

/-!
# The universal relative divisor of a complete linear system

For a flat family locally of finite presentation, suppose its pullback to the projective bundle
has integral fibres over the residue fields of the bundle's points. The zero ideal of tautological
evaluation then defines a relative effective Cartier divisor when each selected line has nonzero
section map. For smooth proper curves, the divisor rank at each point of the projective bundle
equals the degree of the original line bundle on the corresponding curve fibre.
If this degree is constant over the projective bundle, the divisor is a point of the
fixed degree divisor functor there.

## References

* S. L. Kleiman, *The Picard scheme*, Theorem 3.13 and Exercise 3.14.
* The Stacks Project, [Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
  and [Degrees on curves, Lemma 33.44.10](https://stacks.math.columbia.edu/tag/0AYY).
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Modules FiniteLocallyFreeSheaf ProjectiveBundles

universe u

variable {S X : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)

local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (dual E)
local notation "π" => projectiveBundle.projection S Eᵛ
local notation "𝒯" => projectiveBundle.twistingSheaf S Eᵛ 1

variable (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj)

local notation "q" => pullback.snd f π
local notation "p" => pullback.fst f π
local notation "wₛ" s => CommSq.mk (Scheme.Hom.fiber_fac q s)
local notation "A" => Functor.obj (InvertibleSheaf.pullback q) (InvertibleSheaf.dual 𝒯)
local notation "B" => Functor.obj (InvertibleSheaf.pullback p) L
local notation "F" => InvertibleSheaf.tensorProduct A (InvertibleSheaf.dual B)
local notation "φ" => InvertibleSheaf.twistedToUnit A B (completeLinearSystemEvaluation E f L e)

private theorem mono_fiber_completeLinearSystemFunctional
    (s : projectiveBundle S Eᵛ) [IsIntegral ((q).fiber s)]
    (hne : completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0) :
    Mono ((Scheme.Modules.pullback ((q).fiberι s)).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso ((q).fiberι s)).hom) := by
  let a : (A).obj ⟶ (B).obj := completeLinearSystemEvaluation E f L e
  have ha : Mono ((Scheme.Modules.pullback ((q).fiberι s)).map a) :=
    mono_pullback_map_completeLinearSystemEvaluation_of_sectionMap_ne_zero E f L e (wₛ s) hne
  exact mono_comp' ((A).mono_pullback_map_twistedToUnit ((q).fiberι s) B a (ha := ha))
    (IsIso.mono_of_iso _)

/-- For a flat family locally of finite presentation, assume its pullback to the projective bundle
has integral fibres over the residue fields of the bundle's points. The tautological zero ideal
is relative effective Cartier if the section map of every selected line is nonzero. -/
theorem isRelativeEffectiveCartier_completeLinearSystemZeroIdealSheaf
    [Flat f] [LocallyOfFinitePresentation f]
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ, completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0) :
    (completeLinearSystemZeroIdealSheaf E f L e).IsRelativeEffectiveCartier q := by
  rw [completeLinearSystemZeroIdealSheaf_def]
  refine (F).isRelativeEffectiveCartier_imageIdealSheaf_of_fiber_mono q φ ?_
  intro s
  have := hInt s
  exact mono_fiber_completeLinearSystemFunctional E f L e s (hne s)

local notation "σ" => Iso.hom (pullbackSymmetry π f)

private theorem isPullback_completeLinearSystem_symmetry :
    IsPullback σ (pullback.fst π f) q (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem fiber_class_completeLinearSystemFunctional (s : projectiveBundle S Eᵛ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback ((q).fiberι s)).obj
      F) =
    (LineBundleClass.mk ((InvertibleSheaf.pullback ((q).fiberι s)).obj B))⁻¹ := by
  have hA : LineBundleClass.pullback ((q).fiberι s) (LineBundleClass.mk A) = 1 := by
    rw [← LineBundleClass.pullback_mk]
    exact LineBundleClass.pullback_fst_pullback_eq_one q
      ((projectiveBundle S Eᵛ).fromSpecResidueField s) (LineBundleClass.mk (𝒯).dual)
  rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
    LineBundleClass.pullback_mul, hA, one_mul, ← LineBundleClass.inv_mk,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_mk]

section Curve

variable [IsProper f] [SmoothOfRelativeDimension 1 f]

private theorem eulerDegree_fiber_completeLinearSystemFunctional
    (s : projectiveBundle S Eᵛ) [IsIntegral ((q).fiber s)] :
    letI := f.fiberOverSpecResidueField (π s)
    letI := (q).fiberOverSpecResidueField s
    InvertibleSheaf.eulerDegree ((projectiveBundle S Eᵛ).residueField s)
      ((InvertibleSheaf.pullback ((q).fiberι s)).obj F) =
      -InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  let := f.fiberOverSpecResidueField (π s)
  let := (q).fiberOverSpecResidueField s
  have : IsProper ((q).fiber s ↘ Spec ((projectiveBundle S Eᵛ).residueField s)) :=
    Scheme.Hom.isProper_fiberToSpecResidueField q s
  have : SmoothOfRelativeDimension 1
      ((q).fiber s ↘ Spec ((projectiveBundle S Eᵛ).residueField s)) :=
    Scheme.Hom.smoothOfRelativeDimension_fiberToSpecResidueField 1 q s
  have (i : ℕ) : FiniteDimensional ((projectiveBundle S Eᵛ).residueField s)
      (Cohomology (InvertibleSheaf.trivial ((q).fiber s)).obj i) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth _ i
  rw [← LineBundleClass.eulerDegree_mk, fiber_class_completeLinearSystemFunctional E f L s,
    LineBundleClass.eulerDegree_inv_of_isIntegral, LineBundleClass.eulerDegree_mk,
    (IsPullback.of_hasPullback f π).eulerDegree_fiber_pullback L s]

/-- Over smooth proper curves, if the curve fibre over each selected line is integral and its
section map is nonzero, the rank of the tautological zero divisor is the degree of the original
line bundle on the corresponding curve fibre. -/
theorem finrank_completeLinearSystemZeroIdealSheaf
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ, completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0)
    (s : projectiveBundle S Eᵛ) :
    letI := f.fiberOverSpecResidueField (π s)
    (((completeLinearSystemZeroIdealSheaf E f L e).subschemeι ≫ q).finrank s : ℤ) =
      InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have hdegree := (F).eulerDegree_fiber_eq_neg_finrank_imageIdealSheaf q φ (fun t ↦ by
    have := hInt t
    exact mono_fiber_completeLinearSystemFunctional E f L e t (hne t)) s
  have := hInt s
  rw [eulerDegree_fiber_completeLinearSystemFunctional E f L s] at hdegree
  rw [completeLinearSystemZeroIdealSheaf_def, ← neg_injective hdegree]

variable (d : ℕ)

/-- The universal zero divisor of the complete linear system, as a point of the degree-`d`
divisor functor over the projective bundle. -/
def relativeEffectiveCartierDegreeOfCompleteLinearSystem
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ, completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0)
    (hdeg : ∀ s : projectiveBundle S Eᵛ, letI := f.fiberOverSpecResidueField (π s)
      InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) = (d : ℤ)) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk π)) := by
  let h := isPullback_completeLinearSystem_symmetry E f
  letI (t : projectiveBundle S Eᵛ) := hInt t
  refine relativeEffectiveCartierDegreeOfFunctional f (T := op (Over.mk π))
    ((InvertibleSheaf.pullback σ).obj F)
    ((Scheme.Modules.pullback σ).map φ ≫ (Scheme.Modules.pullbackObjUnitIso σ).hom) d
    (h.mono_fiber_pullback φ (fun t ↦ mono_fiber_completeLinearSystemFunctional E f L e t (hne t)))
    ?_
  intro t
  exact (h.eulerDegree_fiber_pullback F t).trans
    ((eulerDegree_fiber_completeLinearSystemFunctional E f L t).trans (congrArg Neg.neg (hdeg t)))

/-- The divisor is defined by the tautological zero ideal after swapping the pullback factors. -/
@[simp]
theorem relativeEffectiveCartierDegreeOfCompleteLinearSystem_val
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ, completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0)
    (hdeg : ∀ s : projectiveBundle S Eᵛ, letI := f.fiberOverSpecResidueField (π s)
      InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) = (d : ℤ)) :
    (relativeEffectiveCartierDegreeOfCompleteLinearSystem E f L e d hInt hne hdeg).val.val =
      (completeLinearSystemZeroIdealSheaf E f L e).comap σ := by
  calc
    _ = (((Scheme.Modules.pullback σ).map φ ≫
        (Scheme.Modules.pullbackObjUnitIso σ).hom)).imageIdealSheaf :=
      relativeEffectiveCartierDegreeOfFunctional_val _ _ _ _ _ _
    _ = (φ).imageIdealSheaf.comap σ := Scheme.Modules.Hom.imageIdealSheaf_pullback φ σ
    _ = _ := congrArg (fun J ↦ J.comap σ) (completeLinearSystemZeroIdealSheaf_def E f L e).symm

variable {H : Over S}
  (eH : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)

/-- The map from the complete linear system to a scheme representing degree-`d` divisors. -/
def completeLinearSystemDivisorClassifyingHom
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ, completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0)
    (hdeg : ∀ s : projectiveBundle S Eᵛ, letI := f.fiberOverSpecResidueField (π s)
      InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) = (d : ℤ)) :
    Over.mk π ⟶ H :=
  eH.homEquiv.symm (relativeEffectiveCartierDegreeOfCompleteLinearSystem E f L e d hInt hne hdeg)

/-- Under the representing equivalence, the classifying map is the divisor cut out by
tautological evaluation. -/
@[simp↓]
theorem homEquiv_completeLinearSystemDivisorClassifyingHom
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ, completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0)
    (hdeg : ∀ s : projectiveBundle S Eᵛ, letI := f.fiberOverSpecResidueField (π s)
      InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) = (d : ℤ)) :
    eH.homEquiv (completeLinearSystemDivisorClassifyingHom E f L e d eH hInt hne hdeg) =
      relativeEffectiveCartierDegreeOfCompleteLinearSystem E f L e d hInt hne hdeg :=
  Equiv.apply_symm_apply _ _

/-- The universal ideal pulls back along the classifying morphism to the tautological zero
ideal, in the factor order of the relative divisor functor. -/
theorem universalIdeal_comap_completeLinearSystemDivisorClassifyingHom
    (hInt : ∀ s : projectiveBundle S Eᵛ, IsIntegral ((q).fiber s))
    (hne : ∀ s : projectiveBundle S Eᵛ, completeLinearSystemSectionMap E f L e (wₛ s) ≠ 0)
    (hdeg : ∀ s : projectiveBundle S Eᵛ, letI := f.fiberOverSpecResidueField (π s)
      InvertibleSheaf.eulerDegree (S.residueField (π s))
        ((InvertibleSheaf.pullback (f.fiberι (π s))).obj L) = (d : ℤ)) :
    (eH.universalIdeal (relativeEffectiveCartierDegreeIdealInclusion f d)).comap
      ((Over.pullback f).map
        (completeLinearSystemDivisorClassifyingHom E f L e d eH hInt hne hdeg)).left =
      (completeLinearSystemZeroIdealSheaf E f L e).comap σ := by
  rw [Functor.RepresentableBy.universalIdeal_comap_relativeEffectiveCartierDegreeIdealInclusion,
    homEquiv_completeLinearSystemDivisorClassifyingHom,
    relativeEffectiveCartierDegreeOfCompleteLinearSystem_val]

end Curve

end TauCeti.AlgebraicGeometry
