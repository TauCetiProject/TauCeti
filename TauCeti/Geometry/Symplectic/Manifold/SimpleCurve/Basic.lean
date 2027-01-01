/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Geometry.Manifold.MFDeriv.InjectivePoint
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Simple closed pseudoholomorphic curves, their images and their classes

A **simple closed pseudoholomorphic curve** (`TauCeti.SimplePseudoholomorphicCurve J`) in an almost
complex manifold `(X, J)` is a compact connected Riemann surface `Σ` with a `C¹` map `u : Σ → X`
which is `J`-holomorphic and somewhere injective. Unlike an embedded curve
(`TauCeti.EmbeddedPseudoholomorphicCurve`) it may have double points and critical points. Every
nonconstant closed pseudoholomorphic curve covers a simple one, so these are the building blocks of
the cycles that arise as limits of pseudoholomorphic curves.

This file shows that a simple curve is determined by its image, and records the data that therefore
belong to the image. The comparison results below assume that `X` is Hausdorff and modelled on a
finite-dimensional space without boundary.

* **Curves inside a simple curve.** A nonconstant closed pseudoholomorphic curve with image inside
  that of a simple curve `C` is `C ∘ φ` for a finite holomorphic map `φ`
  (`TauCeti.SimplePseudoholomorphicCurve.exists_finiteHolomorphicMap_comp_eq`). If it is simple too,
  `φ` is a biholomorphism
  (`TauCeti.SimplePseudoholomorphicCurve.exists_biholomorph_of_range_subset`).
* **Dependence on the image.** So the class `u_*[Σ] ∈ H₂(X; ℤ)` and the genus of a simple curve
  depend only on its image (`TauCeti.SimplePseudoholomorphicCurve.homologyClass_eq_of_range_eq`,
  `TauCeti.SimplePseudoholomorphicCurve.genus_eq_of_range_eq`).
* **Simple images.** `TauCeti.IsSimplePseudoholomorphicImage J S` says that `S` is the image of a
  simple curve, and `TauCeti.simpleCurveClass J S` is the class of any of its parametrizations
  (`TauCeti.simpleCurveClass_range`). No simple image properly contains another one
  (`TauCeti.IsSimplePseudoholomorphicImage.eq_of_subset`).
* **Embedded curves are simple** (`TauCeti.EmbeddedPseudoholomorphicCurve.toSimple`), and embedded
  images have the same class as simple images (`TauCeti.simpleCurveClass_eq_embeddedCurveClass`). A
  simple curve is an injective immersion exactly when its image is an embedded one
  (`TauCeti.SimplePseudoholomorphicCurve.isEmbeddedPseudoholomorphicImage_range_iff`), whichever
  simple parametrization is chosen.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), §2.4 and §2.5.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Set Topology AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure
open RiemannSurface (FiniteHolomorphicMap)

section Defs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- A **simple closed pseudoholomorphic curve** in an almost complex manifold `(X, J)`: a compact
connected Riemann surface `Σ` with a somewhere injective `C¹` map `u : Σ → X` which is
`J`-holomorphic for the complex structure of `Σ`. -/
structure SimplePseudoholomorphicCurve (J : SmoothAlmostComplexStructure I X) where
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
  /-- The parametrization is of class `C¹`. It is then smooth when `X` is modelled on a
  finite-dimensional space without boundary, by elliptic regularity
  (`TauCeti.SimplePseudoholomorphicCurve.contMDiff`). -/
  contMDiff_one : ContMDiff 𝓘(ℝ, ℂ) I 1 toFun
  /-- The parametrization has an injective point. -/
  isSomewhereInjective : IsSomewhereInjective 𝓘(ℝ, ℂ) I toFun
  /-- The parametrization is `J`-holomorphic. -/
  isPseudoholomorphic : IsPseudoholomorphic (ofComplexManifold ℂ carrier) J toFun

variable {J : SmoothAlmostComplexStructure I X}

namespace SimplePseudoholomorphicCurve

attribute [instance] topologicalSpace t2Space chartedSpace isManifold compactSpace connectedSpace

variable (C : SimplePseudoholomorphicCurve J)

/-- The parametrization of a simple pseudoholomorphic curve is continuous. -/
theorem continuous : Continuous C.toFun :=
  C.contMDiff_one.continuous

/-- The parametrization as a continuous map. -/
def toContinuousMap : C(C.carrier, X) :=
  ⟨C.toFun, C.continuous⟩

@[simp]
theorem coe_toContinuousMap : ⇑C.toContinuousMap = C.toFun :=
  (rfl)

/-- The **homology class** `u_*[Σ] ∈ H₂(X; ℤ)` of a simple pseudoholomorphic curve: the image of
the fundamental class of the parametrizing Riemann surface, for its complex orientation. -/
def homologyClass : secondHomology X :=
  (complexHomologicalOrientation C.carrier).mapFundamentalClass Complex.finrank_real_complex
    C.toContinuousMap

theorem homologyClass_def :
    C.homologyClass = (complexHomologicalOrientation C.carrier).mapFundamentalClass
      Complex.finrank_real_complex C.toContinuousMap :=
  (rfl)

end SimplePseudoholomorphicCurve

/-- An embedded pseudoholomorphic curve is simple: all its points are injective. -/
@[expose] def EmbeddedPseudoholomorphicCurve.toSimple (C : EmbeddedPseudoholomorphicCurve J) :
    SimplePseudoholomorphicCurve J where
  carrier := C.carrier
  toFun := C.toFun
  contMDiff_one := C.isImmersion.contMDiff
  isSomewhereInjective := isSomewhereInjective_iff.2 ⟨Classical.arbitrary C.carrier,
    C.injective.isInjectivePoint_iff.2 (C.isImmersion.mfderiv_injective one_ne_zero _)⟩
  isPseudoholomorphic := C.isPseudoholomorphic

@[simp]
theorem EmbeddedPseudoholomorphicCurve.toFun_toSimple (C : EmbeddedPseudoholomorphicCurve J) :
    C.toSimple.toFun = C.toFun :=
  (rfl)

/-- Regarding an embedded curve as a simple one does not change its image. -/
theorem EmbeddedPseudoholomorphicCurve.range_toFun_toSimple
    (C : EmbeddedPseudoholomorphicCurve J) : range C.toSimple.toFun = range C.toFun :=
  (rfl)

@[simp]
theorem EmbeddedPseudoholomorphicCurve.homologyClass_toSimple
    (C : EmbeddedPseudoholomorphicCurve J) : C.toSimple.homologyClass = C.homologyClass := by
  rw [SimplePseudoholomorphicCurve.homologyClass_def, homologyClass_def]
  exact congrArg _ (ContinuousMap.ext fun x ↦
    (congrFun C.toSimple.coe_toContinuousMap x).trans (congrFun C.coe_toContinuousMap x).symm)

/-- Regarding an embedded curve as a simple one does not change the genus of its domain. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.genus_toSimple (C : EmbeddedPseudoholomorphicCurve J) :
    RiemannSurface.genus C.toSimple.carrier = RiemannSurface.genus C.carrier :=
  (rfl)

/-! ### Simple images -/

variable (J) in
/-- A subset `S` of `X` is a **simple pseudoholomorphic image** when it is the image of a simple
closed pseudoholomorphic curve. -/
def IsSimplePseudoholomorphicImage (S : Set X) : Prop :=
  ∃ C : SimplePseudoholomorphicCurve J, range C.toFun = S

variable (J) in
/-- The **class** `[S] ∈ H₂(X; ℤ)` of a simple pseudoholomorphic image `S`: the class `u_*[Σ]` of
any simple curve `u : Σ → X` with image `S` when `X` is Hausdorff and modelled on a
finite-dimensional space without boundary (`TauCeti.simpleCurveClass_range`). It is `0` for a
subset which is not such an image. -/
def simpleCurveClass (S : Set X) : secondHomology X :=
  open Classical in
  if h : IsSimplePseudoholomorphicImage J S then h.choose.homologyClass else 0

/-- A subset is a simple pseudoholomorphic image exactly when it is the image of a simple closed
pseudoholomorphic curve. -/
theorem isSimplePseudoholomorphicImage_iff {S : Set X} :
    IsSimplePseudoholomorphicImage J S ↔
      ∃ C : SimplePseudoholomorphicCurve J, range C.toFun = S :=
  Iff.rfl

/-- The image of a simple pseudoholomorphic curve is a simple pseudoholomorphic image. -/
theorem SimplePseudoholomorphicCurve.isSimplePseudoholomorphicImage
    (C : SimplePseudoholomorphicCurve J) : IsSimplePseudoholomorphicImage J (range C.toFun) :=
  ⟨C, rfl⟩

/-- An embedded pseudoholomorphic image is a simple one. -/
theorem IsEmbeddedPseudoholomorphicImage.isSimplePseudoholomorphicImage {S : Set X}
    (hS : IsEmbeddedPseudoholomorphicImage J S) : IsSimplePseudoholomorphicImage J S := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  exact ⟨C.toSimple, C.range_toFun_toSimple⟩

theorem simpleCurveClass_of_not {S : Set X} (hS : ¬IsSimplePseudoholomorphicImage J S) :
    simpleCurveClass J S = 0 :=
  dite_eq_right hS

end Defs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}

namespace SimplePseudoholomorphicCurve

variable (C : SimplePseudoholomorphicCurve J)

/-- **Simple pseudoholomorphic curves are smooth**, by elliptic regularity. -/
theorem contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ∞ C.toFun :=
  C.isPseudoholomorphic.contMDiff C.contMDiff_one

variable [T2Space X]

/-- **A closed curve inside a simple curve is a branched cover of it.** A nonconstant
pseudoholomorphic map from a compact connected Riemann surface with values in the image of a simple
pseudoholomorphic curve `C` is `C ∘ φ` for a finite holomorphic map `φ`. -/
theorem exists_finiteHolomorphicMap_comp_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [PreconnectedSpace S] {g : S → X}
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g)
    (hne : ∃ x x', g x ≠ g x') (hgC : range g ⊆ range C.toFun) :
    ∃ φ : FiniteHolomorphicMap S C.carrier, C.toFun ∘ φ = g := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  obtain ⟨φ, hφ, rfl⟩ := C.isSomewhereInjective.exists_mdifferentiable_comp_eq_of_range_subset
    (C.contMDiff.of_le (by simp)) C.isPseudoholomorphic (hJg.contMDiff_two hg) hJg hne hgC
  obtain ⟨x, x', hx⟩ := hne
  exact ⟨.ofMDifferentiable hφ ⟨x, x', fun h ↦ hx (congrArg C.toFun h)⟩, by
    rw [FiniteHolomorphicMap.coe_ofMDifferentiable]⟩

variable {C} {D : SimplePseudoholomorphicCurve J}

/-- **Simple curves with the same image differ by a biholomorphism.** If the image of a simple
pseudoholomorphic curve `C` is contained in that of another one `D`, there is a biholomorphism `a`
of the parametrizing surfaces with `D ∘ a = C`. -/
theorem exists_biholomorph_of_range_subset (h : range C.toFun ⊆ range D.toFun) :
    ∃ a : C.carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.carrier, D.toFun ∘ a = C.toFun :=
  D.isSomewhereInjective.exists_biholomorph_comp_eq_of_range_subset (D.contMDiff.of_le (by simp))
    D.isPseudoholomorphic C.isSomewhereInjective (C.contMDiff.of_le (by simp))
    C.isPseudoholomorphic h

/-- If the image of a simple curve is contained in that of another one, the two images are equal. -/
theorem range_eq_of_range_subset (h : range C.toFun ⊆ range D.toFun) :
    range C.toFun = range D.toFun := by
  obtain ⟨a, ha⟩ := exists_biholomorph_of_range_subset h
  rw [← ha]
  exact a.surjective.range_comp D.toFun

/-- **The class of a simple curve depends only on its image.** -/
theorem homologyClass_eq_of_range_eq (h : range C.toFun = range D.toFun) :
    C.homologyClass = D.homologyClass := by
  obtain ⟨a, ha⟩ := exists_biholomorph_of_range_subset h.subset
  have hcomp : D.toContinuousMap.comp a.toHomeomorph.toContinuousMap = C.toContinuousMap :=
    ContinuousMap.ext (congrFun ha)
  rw [homologyClass_def, homologyClass_def, ← hcomp]
  exact a.mapFundamentalClass_complexHomologicalOrientation_comp D.toContinuousMap

/-- **The genus of a simple curve depends only on its image.** -/
theorem genus_eq_of_range_eq (h : range C.toFun = range D.toFun) :
    RiemannSurface.genus C.carrier = RiemannSurface.genus D.carrier := by
  obtain ⟨a, -⟩ := exists_biholomorph_of_range_subset h.subset
  exact a.toHomeomorph.toHomotopyEquiv.genus_eq

/-- **Embeddedness can be read off any simple parametrization.** The image of a simple curve is an
embedded pseudoholomorphic image exactly when the given parametrization is an injective immersion:
an embedded curve with this image differs from it by a biholomorphism. -/
theorem isEmbeddedPseudoholomorphicImage_range_iff :
    IsEmbeddedPseudoholomorphicImage J (range C.toFun) ↔
      Manifold.IsImmersion 𝓘(ℝ, ℂ) I 1 C.toFun ∧ Function.Injective C.toFun := by
  refine ⟨fun h ↦ ?_, fun ⟨himm, hinj⟩ ↦ isEmbeddedPseudoholomorphicImage_iff.2
    ⟨{ carrier := C.carrier
       toFun := C.toFun
       isImmersion := himm
       injective := hinj
       isPseudoholomorphic := C.isPseudoholomorphic }, rfl⟩⟩
  obtain ⟨D, hD⟩ := isEmbeddedPseudoholomorphicImage_iff.1 h
  obtain ⟨a, ha⟩ := exists_biholomorph_of_range_subset (C := C) (D := D.toSimple)
    (hD.symm.trans D.range_toFun_toSimple.symm).subset
  rw [← ha]
  exact ⟨(D.compDiffeomorph (by simp) a).isImmersion, (D.compDiffeomorph (by simp) a).injective⟩

end SimplePseudoholomorphicCurve

variable [T2Space X]

/-- The class of the image of a simple pseudoholomorphic curve is the class of the curve. -/
@[simp]
theorem simpleCurveClass_range (C : SimplePseudoholomorphicCurve J) :
    simpleCurveClass J (range C.toFun) = C.homologyClass := by
  rw [simpleCurveClass, dite_eq_left C.isSimplePseudoholomorphicImage]
  exact SimplePseudoholomorphicCurve.homologyClass_eq_of_range_eq
    C.isSimplePseudoholomorphicImage.choose_spec

/-- On embedded pseudoholomorphic images, the class as a simple image is the class as an embedded
image. -/
theorem simpleCurveClass_eq_embeddedCurveClass {S : Set X}
    (hS : IsEmbeddedPseudoholomorphicImage J S) :
    simpleCurveClass J S = embeddedCurveClass J S := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  rw [embeddedCurveClass_range, ← C.homologyClass_toSimple, ← simpleCurveClass_range,
    C.range_toFun_toSimple]

/-- **No simple pseudoholomorphic image properly contains another one.** -/
theorem IsSimplePseudoholomorphicImage.eq_of_subset {S T : Set X}
    (hS : IsSimplePseudoholomorphicImage J S) (hT : IsSimplePseudoholomorphicImage J T)
    (h : S ⊆ T) : S = T := by
  obtain ⟨C, rfl⟩ := hS
  obtain ⟨D, rfl⟩ := hT
  exact SimplePseudoholomorphicCurve.range_eq_of_range_subset h

end TauCeti
