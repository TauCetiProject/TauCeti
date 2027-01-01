/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Frame
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Weight
import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus.Uniformization
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient

/-!
# Embedded square-zero tori are framed lattice tori

In Taubes's count of pseudoholomorphic curves in an almost complex four-manifold `X`, an embedded
torus `C` of square zero is weighted by the determinant signs of its normal Cauchy–Riemann operator
twisted by the four real sign lines of `C`. These operators are defined on a torus `ℂ ⧸ Λ`, on
functions, so to read them on `C` one needs a uniformization `f : ℂ ⧸ Λ → X` of `C` and a smooth
nowhere vanishing section of its complex normal line. This file proves that every embedded
square-zero torus has both, and that no other curve does.

* **Uniformization.** An embedded pseudoholomorphic curve has genus one exactly when it is the image
  of a smooth `J`-holomorphic embedding of some `ℂ ⧸ Λ`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.genus_eq_one_iff_exists_range_eq`).
* **Smooth normal frames.** The normal line of a smooth `J`-holomorphic embedding of `ℂ ⧸ Λ` has a
  smooth nowhere vanishing section exactly when its normal Chern number vanishes
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `normalChernNumber_ofSmoothEmbedding_eq_zero_iff_exists_contMDiff_forall_ne_zero`), that is,
  when `X` is closed, exactly when the torus has square zero
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `intersectionForm_ofSmoothEmbedding_self_eq_zero_iff_exists_contMDiff_forall_ne_zero`).
* **Framed tori.** So a curve is a square-zero torus exactly when it is the image of such an
  embedding with a smooth normal frame
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `genus_eq_one_and_intersectionForm_self_eq_zero_iff_exists_contMDiff_forall_ne_zero`). In
  terms of classes, a subset `S` is the image of a framed torus exactly when it is an embedded
  pseudoholomorphic image with `[S] · [S] = 0` and `⟨c₁(TX, J), [S]⟩ = 0`
  (`TauCeti.IsEmbeddedPseudoholomorphicImage.`
  `and_intersectionForm_self_eq_zero_and_singularKronecker_firstChernClass_eq_zero_iff`).
  These are the images that may carry a multiplicity above one in the count: the members of
  `TauCeti.squareZeroTorusImages` are the images of the framed tori
  `TauCeti.NormallyFramedTorus`
  (`TauCeti.mem_squareZeroTorusImages_iff_exists_normallyFramedTorus`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (real Cauchy–Riemann operators in a trivialization).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X]

section Uniformization

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

namespace EmbeddedPseudoholomorphicCurve

variable (C : EmbeddedPseudoholomorphicCurve J)

/-- **Uniformization of embedded tori.** An embedded pseudoholomorphic curve has genus one exactly
when it is the image of a smooth pseudoholomorphic embedding of a complex torus `ℂ ⧸ Λ`. -/
theorem genus_eq_one_iff_exists_range_eq :
    RiemannSurface.genus C.carrier = 1 ↔
      ∃ (Λ : AddSubgroup ℂ) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ.toIntSubmodule)
        (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ (ℂ ⧸ Λ) X),
        IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f ∧ range f = range C.toFun := by
  have : IsManifold 𝓘(ℂ) 1 C.carrier := IsManifold.of_le (n := ∞) (by simp)
  constructor
  · intro hg
    obtain ⟨Λ, _, _, ⟨e⟩⟩ :=
      RiemannSurface.genus_eq_one_iff_exists_addSubgroup_nonempty_diffeomorph.1 hg
    let D := C.compDiffeomorph (by simp) e.symm
    refine ⟨Λ, ‹_›, ‹_›, D.toSmoothEmbedding, D.isPseudoholomorphic_toSmoothEmbedding, ?_⟩
    exact (congrArg range D.coe_toSmoothEmbedding).trans (C.range_toFun_compDiffeomorph _ e.symm)
  · rintro ⟨Λ, _, _, f, hf, hr⟩
    rw [← ((ofSmoothEmbedding f hf).reparam C hr).toHomeomorph.toHomotopyEquiv.genus_eq]
    exact Λ.genus_quotient

end EmbeddedPseudoholomorphicCurve

end Uniformization

variable {I : ModelWithCorners ℝ E E} [I.Boundaryless] [ChartedSpace E X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexFramedTorus : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

namespace EmbeddedPseudoholomorphicCurve

variable (C : EmbeddedPseudoholomorphicCurve J)

/-- **Smooth normal frames of embedded lattice tori.** Let `f : ℂ ⧸ Λ → X` be a smooth
pseudoholomorphic embedding of a complex torus in an almost complex four-manifold. Its normal
Chern number vanishes exactly when the normal line of `f`, with the complex structure `J_N` induced
by `J`, has a smooth nowhere vanishing section. -/
theorem normalChernNumber_ofSmoothEmbedding_eq_zero_iff_exists_contMDiff_forall_ne_zero
    (hE : finrank ℝ E = 4) {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ.toIntSubmodule] (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ (ℂ ⧸ Λ) X)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f) :
    letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
    letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
    let JN := f.normalComplexStructure (P := ℂ) (by simp) J (by simp [hE])
      fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (hf.isPseudoholomorphicAt x)
    (ofSmoothEmbedding f hf).normalChernNumber hE = 0 ↔
      ∃ e : Π x, JN.Fiber x, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun x ↦ TotalSpace.mk' ℂ x (e x)) ∧ ∀ x, e x ≠ 0 := by
  let := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
  let := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
  intro JN
  let := VectorBundle.restrictScalars ℝ ℂ ℂ JN.Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure (by simp) J ℂ (m := ∞) (by simp)
    (show finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ by simp [hE])
    fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
      (hf.isPseudoholomorphicAt x)
  -- `Λ` and `Λ.toIntSubmodule` have the same elements by definition, hence the same subspace
  -- topology.
  have : DiscreteTopology Λ.toIntSubmodule := ‹DiscreteTopology Λ›
  -- The lattice is spanned by a real basis of `ℂ`, which cuts the torus open along a square.
  obtain ⟨L, hL⟩ := Λ.toIntSubmodule.exists_periodPair_lattice_eq_of_isZLattice
  have hb : (Submodule.span ℤ (range L.basis)).toAddSubgroup = Λ := by
    rw [← L.lattice_eq_span_range_basis, hL, AddSubgroup.toIntSubmodule_toAddSubgroup]
  rw [normalChernNumber_ofSmoothEmbedding f hf hE,
    firstChernClass_eq_lineFirstChernClass (finrank_self ℂ)]
  refine Iff.trans
    (evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_contMDiffSection_forall_ne_zero
      (n := ⊤) (V := JN.Fiber) hb) ?_
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, e.contMDiff, he⟩, fun ⟨e, he, h0⟩ ↦ ⟨⟨e, he⟩, h0⟩⟩

variable [CompactSpace X]

/-- **Smooth normal frames of embedded square-zero lattice tori.** Let `f : ℂ ⧸ Λ → X` be a smooth
pseudoholomorphic embedding of a complex torus in a closed almost complex four-manifold, in the
class `A`. For every orientation of `X`, `A · A = 0` exactly when the normal line of `f`, with the
complex structure `J_N` induced by `J`, has a smooth nowhere vanishing section. -/
theorem intersectionForm_ofSmoothEmbedding_self_eq_zero_iff_exists_contMDiff_forall_ne_zero
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4) {Λ : AddSubgroup ℂ}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
    (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ (ℂ ⧸ Λ) X)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f) :
    letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
    letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
    let JN := f.normalComplexStructure (P := ℂ) (by simp) J (by simp [hE])
      fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (hf.isPseudoholomorphicAt x)
    o.intersectionForm hE rfl (ofSmoothEmbedding f hf).homologyClass
        (ofSmoothEmbedding f hf).homologyClass = 0 ↔
      ∃ e : Π x, JN.Fiber x, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun x ↦ TotalSpace.mk' ℂ x (e x)) ∧ ∀ x, e x ≠ 0 := by
  rw [intersectionForm_homologyClass_self_eq_zero_iff _ o hE]
  exact normalChernNumber_ofSmoothEmbedding_eq_zero_iff_exists_contMDiff_forall_ne_zero hE f hf

/-- **Embedded square-zero tori are framed lattice tori.** An embedded pseudoholomorphic curve in a
closed almost complex four-manifold has genus one and square zero, with respect to a given
orientation `o` of `X`, exactly when it is the image of a smooth pseudoholomorphic embedding `f` of
a complex torus `ℂ ⧸ Λ` whose normal line, with the complex structure induced by `J`, has a smooth
nowhere vanishing section. -/
theorem genus_eq_one_and_intersectionForm_self_eq_zero_iff_exists_contMDiff_forall_ne_zero
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4) :
    (RiemannSurface.genus C.carrier = 1 ∧
      o.intersectionForm hE rfl C.homologyClass C.homologyClass = 0) ↔
    ∃ (Λ : AddSubgroup ℂ) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ.toIntSubmodule)
      (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ (ℂ ⧸ Λ) X)
      (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f),
      letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
      letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
      let JN := f.normalComplexStructure (P := ℂ) (by simp) J (by simp [hE])
        fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          (hf.isPseudoholomorphicAt x)
      range f = range C.toFun ∧ ∃ e : Π x, JN.Fiber x,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun x ↦ TotalSpace.mk' ℂ x (e x)) ∧
          ∀ x, e x ≠ 0 := by
  constructor
  · rintro ⟨hg, h0⟩
    obtain ⟨Λ, _, _, f, hf, hr⟩ := C.genus_eq_one_iff_exists_range_eq.1 hg
    refine ⟨Λ, ‹_›, ‹_›, f, hf, hr,
      (intersectionForm_ofSmoothEmbedding_self_eq_zero_iff_exists_contMDiff_forall_ne_zero
        o hE f hf).1 ?_⟩
    rwa [(ofSmoothEmbedding f hf).homologyClass_eq_of_range_eq C hr]
  · rintro ⟨Λ, _, _, f, hf, hr, he⟩
    refine ⟨C.genus_eq_one_iff_exists_range_eq.2 ⟨Λ, ‹_›, ‹_›, f, hf, hr⟩, ?_⟩
    rw [← (ofSmoothEmbedding f hf).homologyClass_eq_of_range_eq C hr]
    exact (intersectionForm_ofSmoothEmbedding_self_eq_zero_iff_exists_contMDiff_forall_ne_zero
      o hE f hf).2 he

end EmbeddedPseudoholomorphicCurve

namespace IsEmbeddedPseudoholomorphicImage

/-- **The images of framed lattice tori, by their classes.** A subset `S` of a closed almost complex
four-manifold is an embedded pseudoholomorphic image with `[S] · [S] = 0`, with respect to a given
orientation `o` of `X`, and `⟨c₁(TX, J), [S]⟩ = 0` exactly when it is the image of a smooth
pseudoholomorphic embedding of a complex torus `ℂ ⧸ Λ` whose normal line, with the complex structure
induced by `J`, has a smooth nowhere vanishing section. -/
theorem and_intersectionForm_self_eq_zero_and_singularKronecker_firstChernClass_eq_zero_iff
    [CompactSpace X] (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E = 2 * finrank ℂ G')] (o : HomologicalOrientation X E 4)
    (hE : finrank ℝ E = 4) (S : Set X) :
    (IsEmbeddedPseudoholomorphicImage J S ∧
      o.intersectionForm hE rfl (embeddedCurveClass J S) (embeddedCurveClass J S) = 0 ∧
      (((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          (embeddedCurveClass J S)).down = 0) ↔
    ∃ (Λ : AddSubgroup ℂ) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ.toIntSubmodule)
      (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ (ℂ ⧸ Λ) X)
      (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f),
      letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
      letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hE])
      let JN := f.normalComplexStructure (P := ℂ) (by simp) J (by simp [hE])
        fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          (hf.isPseudoholomorphicAt x)
      range f = S ∧ ∃ e : Π x, JN.Fiber x,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun x ↦ TotalSpace.mk' ℂ x (e x)) ∧
          ∀ x, e x ≠ 0 := by
  constructor
  · rintro ⟨hS, h0, h1⟩
    obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [embeddedCurveClass_range] at h0 h1
    exact (C.genus_eq_one_and_intersectionForm_self_eq_zero_iff_exists_contMDiff_forall_ne_zero
      o hE).1 ⟨(C.singularKronecker_firstChernClass_homologyClass_eq_zero_iff_genus_eq_one
        G' o hE h0).1 h1, h0⟩
  · rintro ⟨Λ, _, _, f, hf, rfl, he⟩
    let D := EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf
    obtain ⟨hg, h0⟩ :=
      (D.genus_eq_one_and_intersectionForm_self_eq_zero_iff_exists_contMDiff_forall_ne_zero o hE).2
        ⟨Λ, ‹_›, ‹_›, f, hf, rfl, he⟩
    have hD : embeddedCurveClass J (range f) = D.homologyClass := embeddedCurveClass_range D
    rw [hD]
    exact ⟨D.isEmbeddedPseudoholomorphicImage, h0,
      (D.singularKronecker_firstChernClass_homologyClass_eq_zero_iff_genus_eq_one G' o hE h0).2 hg⟩

end IsEmbeddedPseudoholomorphicImage

/-- **The square-zero torus images are the images of the framed tori**, for the intersection form
of any orientation `o` of the closed almost complex four-manifold `X`. -/
theorem mem_squareZeroTorusImages_iff_exists_normallyFramedTorus [CompactSpace X]
    (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4) {S : Set X} :
    S ∈ squareZeroTorusImages J (o.intersectionForm hE rfl) ↔
      ∃ T : NormallyFramedTorus J hE, range T.toSmoothEmbedding = S := by
  constructor
  · intro hS
    obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1
      (isEmbeddedPseudoholomorphicImage_of_mem_squareZeroTorusImages hS)
    rw [C.range_mem_squareZeroTorusImages_iff,
      C.genus_eq_one_and_intersectionForm_self_eq_zero_iff_exists_contMDiff_forall_ne_zero o hE]
      at hS
    obtain ⟨Λ, _, _, f, hf, hr, e, he, he₀⟩ := hS
    exact ⟨⟨Λ, f, hf, e, he₀, he⟩, hr⟩
  · rintro ⟨T, rfl⟩
    obtain ⟨C, hC⟩ := isEmbeddedPseudoholomorphicImage_iff.1 T.isEmbeddedPseudoholomorphicImage
    rw [← hC, C.range_mem_squareZeroTorusImages_iff,
      C.genus_eq_one_and_intersectionForm_self_eq_zero_iff_exists_contMDiff_forall_ne_zero o hE]
    exact ⟨T.lattice, inferInstance, inferInstance, T.toSmoothEmbedding, T.isPseudoholomorphic,
      hC.symm, T.frame, T.contMDiff_frame, T.frame_ne_zero⟩

end TauCeti
