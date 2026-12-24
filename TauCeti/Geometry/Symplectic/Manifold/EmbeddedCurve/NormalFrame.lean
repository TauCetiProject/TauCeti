/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.TorusClutching

/-!
# Frames of the normal line of an embedded pseudoholomorphic torus

Let `u : Σ → X` be an embedded pseudoholomorphic curve in a closed almost complex four-manifold
whose parametrizing Riemann surface `Σ` is a torus, glued from the square by a quotient map that
identifies exactly the points whose coordinates differ by integers (such as a lattice torus
`ℂ ⧸ Λ` read through `Module.Basis.cubeToQuotient`). Its normal line `N_C`, with the complex
structure induced by `J`, is a complex line bundle over `Σ`. In Taubes's count of
pseudoholomorphic curves a square-zero torus is labelled by the determinant signs of its normal
Cauchy–Riemann operator twisted by the four real sign lines of `Σ`, and these operators are read in
a smooth frame of `N_C`. This file shows that `N_C` has a continuous frame exactly for the
square-zero tori; smooth frames over lattice tori are in
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.FramedTorus`.

* **Frames and the normal Chern number.** On a torus a complex line has a continuous nowhere
  vanishing section exactly when its first Chern number vanishes
  (`TauCeti.evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_continuous_forall_ne_zero`),
  so `N_C` has one exactly when the normal Chern number `⟨c₁(N_C), [Σ]⟩` vanishes
  (`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber_eq_zero_iff_exists_continuous_forall_ne_zero`).
* **Frames and the self-intersection.** The self-intersection `A · A` of the class of the curve is
  the normal Chern number up to sign
  (`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_or_eq_neg`), so
  it vanishes exactly when the normal Chern number does
  (`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_zero_iff`), and
  `N_C` has a continuous frame exactly when `A · A = 0`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `intersectionForm_homologyClass_self_eq_zero_iff_exists_continuous_forall_ne_zero`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
-/

public section

noncomputable section

open Bundle Module Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance (C : EmbeddedPseudoholomorphicCurve J) : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **The normal line of an embedded torus has a frame exactly when its Chern number vanishes.**
Let `u : Σ → X` be an embedded pseudoholomorphic curve in an almost complex four-manifold whose
parametrizing surface is glued from the square by a quotient map `u'` identifying exactly the
points whose coordinates differ by integers. Its normal line `N_C`, with the complex structure
`J_N` induced by `J`, has a continuous nowhere vanishing section exactly when the normal Chern
number `⟨c₁(N_C), [Σ]⟩` vanishes. -/
theorem normalChernNumber_eq_zero_iff_exists_continuous_forall_ne_zero (hE : finrank ℝ E = 4)
    {u' : C(Fin 2 → unitInterval, C.carrier)} (hu' : IsQuotientMap u')
    (hfib : ∀ y y', u' y = u' y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    -- The normal line as a complex line bundle; it is named so that the instances of its total
    -- space are found for the bound variable rather than for a term with pending proofs.
    let JN := C.toSmoothEmbedding.normalComplexStructure (by simp) J (P := ℂ) (by simp [hE])
      fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)
    C.normalChernNumber hE = 0 ↔
      ∃ s : Π x, JN.Fiber x, (Continuous fun x ↦ TotalSpace.mk' ℂ x (s x)) ∧ ∀ x, s x ≠ 0 := by
  rw [normalChernNumber_def, firstChernClass_eq_lineFirstChernClass (finrank_self ℂ)]
  exact evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_continuous_forall_ne_zero
    hu' hfib

/-- **The normal line of an embedded torus has a frame exactly when the torus has square zero.**
Let `u : Σ → X` be an embedded pseudoholomorphic curve in a closed almost complex four-manifold,
in the class `A`, whose parametrizing surface is glued from the square by a quotient map `u'`
identifying exactly the points whose coordinates differ by integers. For every orientation of `X`,
`A · A = 0` exactly when the normal line `N_C`, with the complex structure `J_N` induced by `J`,
has a continuous nowhere vanishing section. -/
theorem intersectionForm_homologyClass_self_eq_zero_iff_exists_continuous_forall_ne_zero
    [CompactSpace X] (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)
    {u' : C(Fin 2 → unitInterval, C.carrier)} (hu' : IsQuotientMap u')
    (hfib : ∀ y y', u' y = u' y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    let JN := C.toSmoothEmbedding.normalComplexStructure (by simp) J (P := ℂ) (by simp [hE])
      fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)
    o.intersectionForm hE rfl C.homologyClass C.homologyClass = 0 ↔
      ∃ s : Π x, JN.Fiber x, (Continuous fun x ↦ TotalSpace.mk' ℂ x (s x)) ∧ ∀ x, s x ≠ 0 := by
  rw [C.intersectionForm_homologyClass_self_eq_zero_iff o hE]
  exact C.normalChernNumber_eq_zero_iff_exists_continuous_forall_ne_zero hE hu' hfib

end EmbeddedPseudoholomorphicCurve

end TauCeti
