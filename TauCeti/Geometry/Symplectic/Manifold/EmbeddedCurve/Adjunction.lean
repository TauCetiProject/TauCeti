/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.NormalTube
import TauCeti.Topology.VectorBundle.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Complex.Orientation

/-!
# The adjunction formula for embedded pseudoholomorphic curves

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`u : Σ → X` be an embedded `J`-holomorphic curve of genus `g`, in the class `A = u_*[Σ]`. This
file proves that the self-intersection of `A` is the first Chern number of the normal bundle
`N_C` with its complex structure,

`A · A = ⟨c₁(N_C), [Σ]⟩`

(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`),
which fixes the sign left open in
`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_or_eq_neg`. With
the adjunction identity `⟨c₁(TX, J), A⟩ = 2 - 2g + ⟨c₁(N_C), [Σ]⟩` it gives the **adjunction
formula** `2 g - 2 = A · A + κ · A` for the canonical class `κ = -c₁(TX, J)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq`).

**The proof.** The self-intersection is the Euler number of the Thom class of the complex
orientation of `N_C`, paired with the shriek image of `[X]` under the normal tube of the curve
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self`). That shriek image
is `[Σ]`, since the normal tube is compatible with the complex orientations of `Σ`, `N_C` and `X`
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass`).

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`:
  `A · A = ⟨c₁(N_C), [Σ]⟩` for the complex orientation of `X`.
* `TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq`: the adjunction formula
  `2 g - 2 = A · A - ⟨c₁(TX, J), A⟩`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

namespace EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance instIsManifoldRealCarrierAdjunction (C : EmbeddedPseudoholomorphicCurve J) :
    IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexAdjunction : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

/-- **The self-intersection of an embedded pseudoholomorphic curve is its normal Chern number.**
For an embedded pseudoholomorphic curve in the class `A` of a closed almost complex
four-manifold `X`, oriented by its almost complex structure, `A · A = ⟨c₁(N_C), [Σ]⟩`. -/
theorem intersectionForm_homologyClass_self_eq_normalChernNumber (hE : finrank ℝ E = 4) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
      C.homologyClass = C.normalChernNumber hE := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  have hn : (∞ : ℕ∞ω) ≠ 0 := NeZero.ne _
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn) := fun x ↦
    SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
      (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)
  set N : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x hn
  set JN := f.normalComplexStructure hn J hdim hJ
  set oN := JN.orientation Complex.finrank_real_complex
  have hΦf : ∀ b, f.tube hdim (zeroSection ℂ N b) = C.toContinuousMap b := fun b ↦
    (f.tube_zeroSection hdim b).trans
      ((congrFun C.coe_toSmoothEmbedding b).trans (congrFun C.coe_toContinuousMap b).symm)
  -- The self-intersection is the Euler number of the Thom class of `oN`, read in `ULift ℤ`.
  rw [C.intersectionForm_homologyClass_self _ hE rfl (f.isOpenEmbedding_tube hdim) hΦf
      Complex.finrank_real_complex (oN.isThomClass_intThomClass Complex.finrank_real_complex),
    C.tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass hE hn hdim hJ hΦf,
    oN.intThomClass_def, singularKronecker_eulerClass_eqToHom _ _ (Subsingleton.elim _ _),
    singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass, normalChernNumber_def,
    JN.firstChernClass_fiber_eq_eulerClass ℂ Complex.finrank_real_complex,
    VectorBundleOrientation.eulerClass_def]

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **The adjunction formula.** For an embedded pseudoholomorphic curve of genus `g` in the class
`A` of a closed almost complex four-manifold, oriented by its almost complex structure,
`2 g - 2 = A · A - ⟨c₁(TX, J), A⟩`, that is `2 g - 2 = A · A + κ · A` for the canonical class
`κ = -c₁(TX, J)`. -/
theorem two_mul_genus_sub_two_eq (hE : finrank ℝ E = 4) :
    2 * (RiemannSurface.genus C.carrier : ℤ) - 2 =
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
          C.homologyClass -
        (((TopCat.of X).singularKronecker ℤ 2
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
            C.homologyClass).down := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE,
    C.singularKronecker_firstChernClass_homologyClass_eq G' hE]
  ring

end EmbeddedPseudoholomorphicCurve

end TauCeti
