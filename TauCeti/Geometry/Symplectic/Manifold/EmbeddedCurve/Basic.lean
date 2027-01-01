/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Data.Finsupp.Single
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Embedded pseudoholomorphic curves, their classes and their configurations

Taubes's count of pseudoholomorphic curves in a symplectic four-manifold `X` with a compatible
almost complex structure `J` runs over *configurations*: finite unordered families `{(C_a, m_a)}`
of distinct, mutually disjoint, connected, closed, embedded `J`-holomorphic images `C_a` with
positive integer multiplicities `m_a`, whose total class `∑ m_a [C_a]` is a given integral class
`A ∈ H₂(X; ℤ)`. A configuration records images, not parametrizations, so the class `[C_a]` of an
image has to be read off any of its parametrizations. This file constructs these objects for an
almost complex manifold `(X, J)` modelled on a real normed space.

* An **embedded pseudoholomorphic curve** (`TauCeti.EmbeddedPseudoholomorphicCurve J`) is a
  compact connected Riemann surface `Σ` with an injective `C¹` immersion `u : Σ → X` which is
  `J`-holomorphic. Since `Σ` is compact, `u` is a `C¹` embedding as soon as `X` is Hausdorff
  (`TauCeti.EmbeddedPseudoholomorphicCurve.isSmoothEmbedding`). Its class is
  `u_*[Σ] ∈ H₂(X; ℤ)` (`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass`), the image of the
  fundamental class of `Σ` for its complex orientation (`TauCeti.complexFundamentalClass`). Read
  with integer coefficients it is the image `u_*[Σ]_ℤ` of the integral fundamental class
  (`TauCeti.EmbeddedPseudoholomorphicCurve.uliftIntHomologyIso_homologyClass`).
  An injective `C¹` pseudoholomorphic map with injective differentials gives such a curve
  (`TauCeti.EmbeddedPseudoholomorphicCurve.ofInjective`).
* **Immersed surfaces inside an embedded curve have invariant tangent planes.** Where a `C¹` map
  from a surface into the image of `u` is immersive, its tangent plane is that of `u`, so it is
  invariant under `J`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.mapsTo_range_mfderiv_of_range_subset`).
* **Two parametrizations of one image differ by a biholomorphism.** If `u : Σ → X` and
  `u' : Σ' → X` are embedded pseudoholomorphic curves with the same image, then `e = u'⁻¹ ∘ u` is
  a homeomorphism; it is `C¹` because `u'` is an immersion (`ContMDiff.iff_comp_isImmersion`),
  and its derivative is complex linear because `du' ∘ de = du` intertwines the complex structures
  of `Σ` and `Σ'` with `J` and `du'` is injective (`TauCeti.IsPseudoholomorphicAt.of_comp`). So
  `e` is a biholomorphism `Σ ≃ Σ'` with `u' ∘ e = u`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.reparam`). Conversely, precomposing `u` with a
  biholomorphism gives an embedded curve with the same image
  (`TauCeti.EmbeddedPseudoholomorphicCurve.compDiffeomorph`). Biholomorphisms preserve the complex
  orientation, hence the fundamental class, so **the class depends only on the image**:
  `u_*[Σ] = u'_*[Σ']` (`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_eq_of_range_eq`).
  Here the `J`-holomorphicity of both maps matters: it makes the reparametrization holomorphic,
  hence orientation preserving, and not merely a diffeomorphism.
* An **embedded pseudoholomorphic image** (`TauCeti.IsEmbeddedPseudoholomorphicImage J S`) is a
  subset `S ⊆ X` which is the image of an embedded pseudoholomorphic curve. It is nonempty,
  infinite (`TauCeti.IsEmbeddedPseudoholomorphicImage.infinite`), compact and connected, and
  closed when `X` is Hausdorff. Its class
  `TauCeti.embeddedCurveClass J S` is the class of any of its parametrizations
  (`TauCeti.embeddedCurveClass_range`).
* **Classes are carried by images.** Since `u` factors through its image, `u_*[Σ]` is the image
  of a class of `H₂(u(Σ); ℤ)` (`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_mem_range`),
  so the class of every subset `S` is the image of a class of `H₂(S; ℤ)`
  (`TauCeti.embeddedCurveClass_mem_range`).
* The **configurations** in class `A` (`TauCeti.embeddedCurveConfigurations J A`) are the
  multiplicity functions `l : Set X →₀ ℕ` whose support consists of pairwise disjoint embedded
  pseudoholomorphic images with `∑ l S • [S] = A`
  (`TauCeti.mem_embeddedCurveConfigurations`). Finitely many embedded curves with pairwise disjoint
  images and multiplicities give one
  (`TauCeti.sum_single_range_mem_embeddedCurveConfigurations`), and a point configuration
  (`TauCeti.pointConfigurations`) if the multiplicities are positive and every point lies on one of
  the images (`TauCeti.sum_single_range_mem_pointConfigurations`). The configurations are the set
  `TauCeti.compatibleConfigurations` of the abstract weighted count
  (`TauCeti.configurationCount`), with the images as candidates, their classes and disjointness
  as compatibility. An image `S` taken with multiplicity `m` is a configuration in class
  `m • [S]` (`TauCeti.single_mem_embeddedCurveConfigurations_iff`); it is a different
  configuration from a single embedded image whose class is the divisible class `m • [S]`.

Every compact connected Riemann surface is an embedded pseudoholomorphic curve in itself, through
the identity, with class its fundamental class
(`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_id`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), §2.1.
-/

public section

noncomputable section

open Set Topology CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

variable (J : SmoothAlmostComplexStructure I X)

/-- An **embedded closed pseudoholomorphic curve** in an almost complex manifold `(X, J)`: a
compact connected Riemann surface `Σ` with an injective immersion `u : Σ → X` which is
`J`-holomorphic for the complex structure of `Σ`. -/
structure EmbeddedPseudoholomorphicCurve where
  /-- The parametrizing Riemann surface. -/
  carrier : Type
  /-- The topology of the Riemann surface. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The Riemann surface is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The holomorphic charts of the Riemann surface. -/
  [chartedSpace : ChartedSpace ℂ carrier]
  /-- The charts form a complex manifold. -/
  [isManifold : IsManifold 𝓘(ℂ) ∞ carrier]
  /-- The Riemann surface is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The Riemann surface is connected. -/
  [connectedSpace : ConnectedSpace carrier]
  /-- The parametrization. -/
  toFun : carrier → X
  /-- The parametrization is a `C¹` immersion of the underlying real surface. -/
  isImmersion : Manifold.IsImmersion 𝓘(ℝ, ℂ) I 1 toFun
  /-- The parametrization is injective. -/
  injective : Function.Injective toFun
  /-- The parametrization is `J`-holomorphic. -/
  isPseudoholomorphic : IsPseudoholomorphic (ofComplexManifold ℂ carrier) J toFun

namespace EmbeddedPseudoholomorphicCurve

attribute [instance] topologicalSpace t2Space chartedSpace isManifold compactSpace connectedSpace

variable {J} (C C' : EmbeddedPseudoholomorphicCurve J)

/-- The parametrization of an embedded pseudoholomorphic curve is continuous. -/
theorem continuous : Continuous C.toFun :=
  C.isImmersion.contMDiff.continuous

/-- The differential of an embedded pseudoholomorphic curve vanishes nowhere. -/
theorem mfderiv_ne_zero (x : C.carrier) : mfderiv 𝓘(ℝ, ℂ) I C.toFun x ≠ 0 :=
  mfderiv_ne_zero_of_injective (C.isImmersion.mfderiv_injective one_ne_zero x)

/-- The parametrization as a continuous map. -/
def toContinuousMap : C(C.carrier, X) :=
  ⟨C.toFun, C.continuous⟩

@[simp]
theorem coe_toContinuousMap : ⇑C.toContinuousMap = C.toFun :=
  (rfl)

/-- As `D` is injective, the points it maps into `C` are as many as the common points of the
images. -/
theorem ncard_preimage_range (D : EmbeddedPseudoholomorphicCurve J) :
    (D.toContinuousMap ⁻¹' range C.toFun).ncard = (range C.toFun ∩ range D.toFun).ncard := by
  rw [coe_toContinuousMap, inter_comm, ← image_preimage_eq_range_inter,
    ncard_image_of_injective _ D.injective]

/-- The parametrization of an embedded curve, as a continuous map, is of class `C¹`. -/
theorem contMDiff_toContinuousMap : ContMDiff 𝓘(ℝ, ℂ) I 1 C.toContinuousMap := by
  rw [coe_toContinuousMap]
  exact C.isImmersion.contMDiff

/-- The parametrization of an embedded curve, as a continuous map, is pseudoholomorphic. -/
theorem isPseudoholomorphic_toContinuousMap :
    IsPseudoholomorphic (ofComplexManifold ℂ C.carrier) J C.toContinuousMap := by
  rw [coe_toContinuousMap]
  exact C.isPseudoholomorphic

/-- The **homology class** `u_*[Σ] ∈ H₂(X; ℤ)` of an embedded pseudoholomorphic curve: the image
of the fundamental class of the parametrizing Riemann surface, for its complex orientation. -/
def homologyClass : secondHomology X :=
  (complexHomologicalOrientation C.carrier).mapFundamentalClass Complex.finrank_real_complex
    C.toContinuousMap

theorem homologyClass_def :
    C.homologyClass = (complexHomologicalOrientation C.carrier).mapFundamentalClass
      Complex.finrank_real_complex C.toContinuousMap :=
  (rfl)

/-- The class of an embedded pseudoholomorphic curve, read with integer coefficients, is the image
`u_*[Σ]_ℤ` of the integral fundamental class of its parametrizing surface. -/
theorem uliftIntHomologyIso_homologyClass :
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom C.homologyClass =
      ContinuousMap.singularHomologyMap ℤ 2 C.toContinuousMap
        ((complexHomologicalOrientation C.carrier).intFundamentalClass
          Complex.finrank_real_complex) := by
  rw [uliftIntHomologyIso_hom, homologyClass_def]
  -- The map of the singular homology functor on `TopCat.ofHom u` is
  -- `ContinuousMap.singularHomologyMap` by definition.
  exact (complexHomologicalOrientation C.carrier).map_uliftIntIso_mapFundamentalClass _
    C.toContinuousMap

/-- **The class of an embedded pseudoholomorphic curve is carried by its image**: `u_*[Σ]` is the
image of a class of `H₂(u(Σ); ℤ)` under the inclusion, since `u` factors through its image. -/
theorem homologyClass_mem_range :
    C.homologyClass ∈ range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (range C.toFun) ⟶ TopCat.of X)).hom := by
  rw [homologyClass_def]
  exact (complexHomologicalOrientation C.carrier).mapFundamentalClass_mem_range
    Complex.finrank_real_complex C.toContinuousMap

/-- **Lifts through an embedded curve are holomorphic.** Let `g : S → X` be a pseudoholomorphic map
of class `C¹` from a Riemann surface and `e : S → Σ` a continuous map to the parametrizing surface
of an embedded pseudoholomorphic curve `u : Σ → X` with `u ∘ e = g`. Then `e` is holomorphic: the
immersion `u` makes `e` a `C¹` map, and the Cauchy–Riemann equations of `g` and `u` together with
the injectivity of `du` make its derivative complex linear. -/
theorem mdifferentiable_of_toFun_comp_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] {g : S → X} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {e : S → C.carrier}
    (he : Continuous e) (hcomp : C.toFun ∘ e = g) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := fun x ↦ by
  subst hcomp
  exact isPseudoholomorphicAt_ofComplexManifold_iff.1 <| IsPseudoholomorphicAt.of_comp
    (isPseudoholomorphic_iff.1 hJg x) (isPseudoholomorphic_iff.1 C.isPseudoholomorphic (e x))
    (C.isImmersion.mfderiv_injective one_ne_zero (e x))
    (((ContMDiff.iff_comp_isImmersion C.isImmersion).2 ⟨he, hg⟩).mdifferentiable one_ne_zero x)

/-- **Reparametrization of an embedded curve.** The composite of an embedded pseudoholomorphic curve
`u : Σ → X` with a biholomorphism `e : S ≃ Σ` is an embedded pseudoholomorphic curve parametrized
by `S`. -/
@[expose] def compDiffeomorph {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] {n : ℕ∞ω} (hn : n ≠ 0) (e : S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ C.carrier) :
    EmbeddedPseudoholomorphicCurve J where
  carrier := S
  t2Space := e.toHomeomorph.symm.t2Space
  compactSpace := e.toHomeomorph.symm.compactSpace
  connectedSpace := e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  toFun := C.toFun ∘ e
  isImmersion := by
    have h := isImmersion_comp_diffeomorph
      ((e.ofLE (ENat.one_le_iff_ne_zero_withTop.2 hn)).restrictScalarsSelf ℝ) C.isImmersion
    rwa [Diffeomorph.coe_restrictScalarsSelf, Diffeomorph.coe_ofLE] at h
  injective := C.injective.comp e.injective
  isPseudoholomorphic := C.isPseudoholomorphic.comp
    (isPseudoholomorphic_ofComplexManifold_iff.2 (e.contMDiff.mdifferentiable hn))

@[simp]
theorem toFun_compDiffeomorph {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] {n : ℕ∞ω} (hn : n ≠ 0) (e : S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ C.carrier) :
    (C.compDiffeomorph hn e).toFun = C.toFun ∘ e :=
  (rfl)

/-- Reparametrizing an embedded curve does not change its image. -/
theorem range_toFun_compDiffeomorph {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] {n : ℕ∞ω} (hn : n ≠ 0) (e : S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ C.carrier) :
    range (C.compDiffeomorph hn e).toFun = range C.toFun := by
  rw [toFun_compDiffeomorph]
  exact e.surjective.range_comp C.toFun

section OfInjective

variable [FiniteDimensional ℝ E] [I.Boundaryless] {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S] (u : C(S, X))
  (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
  (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) (hinj : Function.Injective u)

/-- An injective `C¹` pseudoholomorphic map with injective differentials from a compact connected
Riemann surface, as an embedded pseudoholomorphic curve. -/
@[expose] def ofInjective : EmbeddedPseudoholomorphicCurve J where
  carrier := S
  toFun := u
  isImmersion := by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ S := .restrictScalars ℝ ‹_›
    have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
    have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
    exact hu.isImmersion_of_injective_mfderiv le_rfl himm
  injective := hinj
  isPseudoholomorphic := hJu

@[simp]
theorem toFun_ofInjective : (ofInjective u hu hJu himm hinj).toFun = u := (rfl)

/-- The image of the embedded curve given by an injective immersion `u` is the image of `u`. -/
theorem range_toFun_ofInjective : range (ofInjective u hu hJu himm hinj).toFun = range u := (rfl)

/-- The class of the embedded curve given by an injective immersion `u : S → X` is `u_*[S]`. -/
@[simp]
theorem homologyClass_ofInjective : (ofInjective u hu hJu himm hinj).homologyClass =
    (complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex u :=
  (homologyClass_def _).trans <| congrArg _ <| ContinuousMap.ext <| congrFun <|
    coe_toContinuousMap (ofInjective u hu hJu himm hinj)

end OfInjective

variable [T2Space X]

/-- The parametrization of an embedded pseudoholomorphic curve is a `C¹` embedding: an injective
continuous map from a compact space to a Hausdorff one is a topological embedding. -/
theorem isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I 1 C.toFun :=
  ⟨C.isImmersion, (C.continuous.isClosedEmbedding C.injective).isEmbedding⟩

/-- **Immersed surfaces in an embedded curve have invariant tangent planes.** If a `C¹` map `w` from
a surface takes its values in the image of an embedded pseudoholomorphic curve and has injective
differential at `y`, then the image of that differential is invariant under `J`: it is the tangent
plane of the curve. -/
theorem mapsTo_range_mfderiv_of_range_subset {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {w : S → X} (hw : ContMDiff 𝓘(ℝ, ℂ) I 1 w) (hwC : range w ⊆ range C.toFun) {y : S}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I w y)) :
    MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y)) := by
  -- Factor `w` through the curve, by a differentiable map `ψ` of surfaces.
  choose ψ hψ using range_subset_iff.1 hwC
  obtain rfl : C.toFun ∘ ψ = w := funext hψ
  have hcomp := mfderiv_comp y (C.isImmersion.contMDiff.mdifferentiableAt one_ne_zero)
    ((C.isSmoothEmbedding.contMDiff_iff_comp.2 hw).mdifferentiableAt one_ne_zero)
  -- The differential of `ψ` is an injective endomorphism of the plane, hence surjective.
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y) := by
    rw [hcomp] at hinj
    exact ((isInvertible_mfderiv_iff_injective rfl).2 (Function.Injective.of_comp hinj)).surjective
  have hrange : range (mfderiv 𝓘(ℝ, ℂ) I (C.toFun ∘ ψ) y) =
      range (mfderiv 𝓘(ℝ, ℂ) I C.toFun (ψ y)) := by
    rw [hcomp]
    exact hsurj.range_comp _
  rw [hrange]
  exact (C.isPseudoholomorphic.isPseudoholomorphicAt (ψ y)).mapsTo_range_mfderiv

/-- The reparametrization between two embedded pseudoholomorphic curves with the same image, as a
homeomorphism of the parametrizing surfaces. -/
private def reparamHomeomorph (h : range C.toFun = range C'.toFun) : C.carrier ≃ₜ C'.carrier :=
  ((C.continuous.isClosedEmbedding C.injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr h)).trans
    (C'.continuous.isClosedEmbedding C'.injective).isEmbedding.toHomeomorph.symm

private theorem toFun_reparamHomeomorph (h : range C.toFun = range C'.toFun) (x : C.carrier) :
    C'.toFun (reparamHomeomorph C C' h x) = C.toFun x :=
  congrArg Subtype.val
    ((C'.continuous.isClosedEmbedding C'.injective).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨C.toFun x, h ▸ mem_range_self x⟩)

/-- **Parametrizations of an embedded image differ by a biholomorphism.** Two embedded
pseudoholomorphic curves `u : Σ → X` and `u' : Σ' → X` with the same image are related by the
biholomorphism `u'⁻¹ ∘ u : Σ ≃ Σ'` (`TauCeti.EmbeddedPseudoholomorphicCurve.toFun_reparam`). -/
def reparam (h : range C.toFun = range C'.toFun) :
    C.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ C'.carrier where
  toEquiv := (reparamHomeomorph C C' h).toEquiv
  contMDiff_toFun := (C'.mdifferentiable_of_toFun_comp_eq C.isImmersion.contMDiff
    C.isPseudoholomorphic (reparamHomeomorph C C' h).continuous
    (funext (toFun_reparamHomeomorph C C' h))).contMDiff
  contMDiff_invFun := by
    refine (C.mdifferentiable_of_toFun_comp_eq C'.isImmersion.contMDiff C'.isPseudoholomorphic
      (reparamHomeomorph C C' h).symm.continuous ?_).contMDiff
    funext y
    rw [Function.comp_apply, ← toFun_reparamHomeomorph C C' h, Homeomorph.apply_symm_apply]

/-- The reparametrization `e : Σ ≃ Σ'` between two parametrizations of one image satisfies
`u' ∘ e = u`. -/
@[simp]
theorem toFun_reparam (h : range C.toFun = range C'.toFun) (x : C.carrier) :
    C'.toFun (reparam C C' h x) = C.toFun x :=
  toFun_reparamHomeomorph C C' h x

/-- The inverse of the reparametrization `e : Σ ≃ Σ'` satisfies `u ∘ e⁻¹ = u'`. -/
@[simp]
theorem toFun_reparam_symm (h : range C.toFun = range C'.toFun) (y : C'.carrier) :
    C.toFun ((reparam C C' h).symm y) = C'.toFun y := by
  rw [← toFun_reparam C C' h, Diffeomorph.apply_symm_apply]

/-- **The class of an embedded curve depends only on its image.** Two embedded pseudoholomorphic
curves with the same image have the same homology class. -/
theorem homologyClass_eq_of_range_eq (h : range C.toFun = range C'.toFun) :
    C.homologyClass = C'.homologyClass := by
  have hcomp :
      C'.toContinuousMap.comp (reparam C C' h).toHomeomorph.toContinuousMap =
        C.toContinuousMap := by
    ext x
    exact toFun_reparam C C' h x
  rw [homologyClass_def, homologyClass_def, ← hcomp]
  exact (reparam C C' h).mapFundamentalClass_complexHomologicalOrientation_comp
    C'.toContinuousMap

/-- Reparametrizing an embedded curve does not change its class. -/
@[simp]
theorem homologyClass_compDiffeomorph {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] {n : ℕ∞ω} (hn : n ≠ 0) (e : S ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ C.carrier) :
    (C.compDiffeomorph hn e).homologyClass = C.homologyClass :=
  homologyClass_eq_of_range_eq _ _ (C.range_toFun_compDiffeomorph hn e)

/-- **A compact connected Riemann surface in itself.** The identity of a compact connected Riemann
surface `Σ` is an embedded pseudoholomorphic curve for the almost complex structure of `Σ`. -/
protected def id (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S] :
    EmbeddedPseudoholomorphicCurve (ofComplexManifold ℂ S) where
  carrier := S
  toFun := _root_.id
  isImmersion := Manifold.IsImmersion.id
  injective := Function.injective_id
  isPseudoholomorphic := isPseudoholomorphic_ofComplexManifold_iff.2 mdifferentiable_id

/-- The class of a compact connected Riemann surface in itself is its fundamental class. -/
@[simp]
theorem homologyClass_id (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S] :
    (EmbeddedPseudoholomorphicCurve.id S).homologyClass = complexFundamentalClass S := by
  rw [complexFundamentalClass_def,
    ← (complexHomologicalOrientation S).mapFundamentalClass_id Complex.finrank_real_complex]
  -- The parametrizing surface of `EmbeddedPseudoholomorphicCurve.id S` is `S`, and its
  -- parametrization is the identity.
  rfl

end EmbeddedPseudoholomorphicCurve

/-! ### Embedded pseudoholomorphic images -/

/-- A subset `S` of `X` is an **embedded pseudoholomorphic image** when it is the image of an
embedded pseudoholomorphic curve: a connected closed embedded `J`-holomorphic curve, with its
parametrization forgotten. -/
def IsEmbeddedPseudoholomorphicImage (S : Set X) : Prop :=
  ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S

/-- The **class** `[S] ∈ H₂(X; ℤ)` of an embedded pseudoholomorphic image `S`: the class `u_*[Σ]`
of any embedded pseudoholomorphic curve `u : Σ → X` with image `S` when `X` is Hausdorff
(`TauCeti.embeddedCurveClass_range`). It is `0` for a subset which is not such an image. -/
def embeddedCurveClass (S : Set X) : secondHomology X :=
  open Classical in
  if h : IsEmbeddedPseudoholomorphicImage J S then h.choose.homologyClass else 0

/-- The **configurations of embedded pseudoholomorphic curves** in class `A ∈ H₂(X; ℤ)`: the finite
unordered families `{(C_a, m_a)}` of distinct, mutually disjoint embedded pseudoholomorphic
images `C_a` with positive multiplicities `m_a` and `∑ m_a [C_a] = A`. A configuration is recorded
as its multiplicity function `Set X →₀ ℕ`, which forgets the parametrizations of the images. -/
def embeddedCurveConfigurations (A : secondHomology X) : Set (Set X →₀ ℕ) :=
  compatibleConfigurations Disjoint (embeddedCurveClass J)
    {S | IsEmbeddedPseudoholomorphicImage J S} A

variable {J}

/-- A subset is an embedded pseudoholomorphic image exactly when it is the image of an embedded
pseudoholomorphic curve. -/
theorem isEmbeddedPseudoholomorphicImage_iff {S : Set X} :
    IsEmbeddedPseudoholomorphicImage J S ↔
      ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S :=
  Iff.rfl

/-- The configurations of embedded pseudoholomorphic curves are the compatible configurations of
pairwise disjoint embedded pseudoholomorphic images. -/
theorem embeddedCurveConfigurations_def (A : secondHomology X) :
    embeddedCurveConfigurations J A =
      compatibleConfigurations Disjoint (embeddedCurveClass J)
        {S | IsEmbeddedPseudoholomorphicImage J S} A :=
  (rfl)

/-- The image of an embedded pseudoholomorphic curve is an embedded pseudoholomorphic image. -/
theorem EmbeddedPseudoholomorphicCurve.isEmbeddedPseudoholomorphicImage
    (C : EmbeddedPseudoholomorphicCurve J) : IsEmbeddedPseudoholomorphicImage J (range C.toFun) :=
  ⟨C, rfl⟩

namespace IsEmbeddedPseudoholomorphicImage

variable {S : Set X}

/-- An embedded pseudoholomorphic image is compact. -/
theorem isCompact (hS : IsEmbeddedPseudoholomorphicImage J S) : IsCompact S := by
  obtain ⟨C, rfl⟩ := hS
  exact isCompact_range C.continuous

/-- An embedded pseudoholomorphic image is connected, in particular nonempty. -/
theorem isConnected (hS : IsEmbeddedPseudoholomorphicImage J S) : IsConnected S := by
  obtain ⟨C, rfl⟩ := hS
  exact isConnected_range C.continuous

/-- An embedded pseudoholomorphic image is nonempty. -/
theorem nonempty (hS : IsEmbeddedPseudoholomorphicImage J S) : S.Nonempty :=
  hS.isConnected.nonempty

/-- An embedded pseudoholomorphic image is infinite: it is the injective image of a nonempty
Riemann surface, which has infinitely many points. -/
theorem infinite (hS : IsEmbeddedPseudoholomorphicImage J S) : S.Infinite := by
  obtain ⟨C, rfl⟩ := hS
  have := 𝓘(ℝ, ℂ).infinite_of_nontrivial (M := C.carrier)
  exact Set.infinite_range_of_injective C.injective

/-- An embedded pseudoholomorphic image in a Hausdorff manifold is closed. -/
theorem isClosed [T2Space X] (hS : IsEmbeddedPseudoholomorphicImage J S) : IsClosed S :=
  hS.isCompact.isClosed

end IsEmbeddedPseudoholomorphicImage

theorem embeddedCurveClass_of_not {S : Set X} (hS : ¬IsEmbeddedPseudoholomorphicImage J S) :
    embeddedCurveClass J S = 0 :=
  dite_eq_right hS

/-- A subset of nonzero class is an embedded pseudoholomorphic image: every other subset has
class `0`. -/
theorem isEmbeddedPseudoholomorphicImage_of_embeddedCurveClass_ne_zero {S : Set X}
    (h : embeddedCurveClass J S ≠ 0) : IsEmbeddedPseudoholomorphicImage J S :=
  not_not.1 fun hS ↦ h (embeddedCurveClass_of_not hS)

variable {A : secondHomology X} {l : Set X →₀ ℕ}

/-- A configuration in class `A` is a finitely supported multiplicity function on pairwise
disjoint embedded pseudoholomorphic images, the sum of whose classes with these multiplicities
is `A`. -/
@[simp]
theorem mem_embeddedCurveConfigurations :
    l ∈ embeddedCurveConfigurations J A ↔
      (∀ S ∈ l.support, IsEmbeddedPseudoholomorphicImage J S) ∧
        (l.support : Set (Set X)).Pairwise Disjoint ∧
          ∑ S ∈ l.support, l S • embeddedCurveClass J S = A := by
  simp only [embeddedCurveConfigurations, mem_compatibleConfigurations, Set.subset_def,
    Finset.mem_coe, Set.mem_ofPred_eq, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The empty configuration is a configuration exactly in class `0`. -/
theorem zero_mem_embeddedCurveConfigurations_iff : 0 ∈ embeddedCurveConfigurations J A ↔ A = 0 :=
  zero_mem_compatibleConfigurations_iff

/-- A single image `S` taken with multiplicity `m ≠ 0` is a configuration exactly in the class
`m • [S]`. -/
theorem single_mem_embeddedCurveConfigurations_iff {S : Set X} {m : ℕ} (hm : m ≠ 0) :
    Finsupp.single S m ∈ embeddedCurveConfigurations J A ↔
      IsEmbeddedPseudoholomorphicImage J S ∧ m • embeddedCurveClass J S = A := by
  simp [mem_embeddedCurveConfigurations, Finsupp.support_single _ hm]

/-- **The class of a subset is carried by it**: `TauCeti.embeddedCurveClass J S` is the image of a
class of `H₂(S; ℤ)` under the inclusion. For an embedded pseudoholomorphic image this is
`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass_mem_range`; otherwise the class is `0`. -/
theorem embeddedCurveClass_mem_range (S : Set X) :
    embeddedCurveClass J S ∈ range
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of S ⟶ TopCat.of X)).hom := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · have hCS := hS.choose_spec
    rw [embeddedCurveClass, dite_eq_left hS]
    generalize hS.choose = C at hCS ⊢
    subst hCS
    exact C.homologyClass_mem_range
  · rw [embeddedCurveClass_of_not hS]
    exact ⟨0, map_zero _⟩

variable [T2Space X]

/-- The class of the image of an embedded pseudoholomorphic curve is the class of the curve. -/
@[simp]
theorem embeddedCurveClass_range (C : EmbeddedPseudoholomorphicCurve J) :
    embeddedCurveClass J (range C.toFun) = C.homologyClass := by
  rw [embeddedCurveClass, dite_eq_left C.isEmbeddedPseudoholomorphicImage]
  exact C.isEmbeddedPseudoholomorphicImage.choose.homologyClass_eq_of_range_eq C
    C.isEmbeddedPseudoholomorphicImage.choose_spec

/-- The class of the image of an injective immersed closed pseudoholomorphic curve `u : S → X` is
`u_*[S]`. -/
theorem embeddedCurveClass_range_of_injective [FiniteDimensional ℝ E] [I.Boundaryless]
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
    [CompactSpace S] [ConnectedSpace S] {u : C(S, X)} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) (hinj : Function.Injective u) :
    embeddedCurveClass J (range u) =
      (complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex u := by
  rw [← EmbeddedPseudoholomorphicCurve.range_toFun_ofInjective u hu hJu himm hinj,
    embeddedCurveClass_range, EmbeddedPseudoholomorphicCurve.homologyClass_ofInjective]

/-- **Disjoint embedded curves with multiplicities are a configuration.** For finitely many embedded
curves `C i` with pairwise disjoint images and multiplicities `m i`, possibly zero, the images with
these multiplicities are a configuration in the class `∑ i, m i • [C i]`. -/
theorem sum_single_range_mem_embeddedCurveConfigurations {κ : Type*} [Fintype κ]
    {C : κ → EmbeddedPseudoholomorphicCurve J} {m : κ → ℕ}
    (hC : Pairwise fun i j ↦ Disjoint (range (C i).toFun) (range (C j).toFun)) :
    ∑ i, Finsupp.single (range (C i).toFun) (m i) ∈
      embeddedCurveConfigurations J (∑ i, m i • (C i).homologyClass) := by
  rw [embeddedCurveConfigurations_def, mem_compatibleConfigurations]
  refine ⟨fun T hT ↦ ?_, fun T hT T' hT' hTT' ↦ ?_, by simp [map_sum]⟩
  · obtain ⟨i, -, -, rfl⟩ := Finsupp.mem_support_finsetSum_single_iff.1 hT
    exact (C i).isEmbeddedPseudoholomorphicImage
  · obtain ⟨i, -, -, rfl⟩ := Finsupp.mem_support_finsetSum_single_iff.1 hT
    obtain ⟨j, -, -, rfl⟩ := Finsupp.mem_support_finsetSum_single_iff.1 hT'
    exact hC fun h ↦ hTT' (h ▸ rfl)

/-- **Disjoint embedded curves through the points are a point configuration.** Let `C i` be finitely
many embedded closed pseudoholomorphic curves with pairwise disjoint images, and `m i` positive
multiplicities. If every point lies on one of the images, the images with the multiplicities `m i`
are a point configuration of embedded pseudoholomorphic images in the class `∑ i, m i • [C i]`. -/
theorem sum_single_range_mem_pointConfigurations {κ P : Type*} [Fintype κ]
    {C : κ → EmbeddedPseudoholomorphicCurve J} {m : κ → ℕ}
    (hC : Pairwise fun i j ↦ Disjoint (range (C i).toFun) (range (C j).toFun)) (hm : ∀ i, 0 < m i)
    {pts : Set X → Finset P} (hcov : ∀ p, ∃ i, p ∈ pts (range (C i).toFun)) :
    ∑ i, Finsupp.single (range (C i).toFun) (m i) ∈
      pointConfigurations Disjoint (embeddedCurveClass J) pts
        {T | IsEmbeddedPseudoholomorphicImage J T} (∑ i, m i • (C i).homologyClass) := by
  refine mem_pointConfigurations.2 ⟨?_, fun p ↦ ?_⟩
  · rw [← embeddedCurveConfigurations_def]
    exact sum_single_range_mem_embeddedCurveConfigurations hC
  · obtain ⟨i, hi⟩ := hcov p
    exact ⟨_, Finsupp.mem_support_finsetSum_single_iff.2 ⟨i, Finset.mem_univ i, hm i, rfl⟩, hi⟩

end TauCeti
