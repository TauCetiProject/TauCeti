/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SelfIntersection
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients
import TauCeti.Geometry.Manifold.Complex.CoordinateDisc
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.Tube
import TauCeti.Topology.VectorBundle.Orientation.ComplexFiber
import TauCeti.Topology.VectorBundle.Thom.Tube.Frame

/-!
# The normal tube of an embedded pseudoholomorphic curve and the complex orientations

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`C : Σ → X` be an embedded `J`-holomorphic curve. Its normal bundle `N_C` carries the complex
structure induced by `J`, and a tube `Φ : N_C → X` (`TauCeti.SmoothEmbedding.tube`) identifies it
with a neighbourhood of `C`. This file shows that the three complex orientations, of `Σ`, of `N_C`
and of `X`, are compatible through `Φ`: the shriek map of `Φ`, for the integral Thom class of the
complex orientation of `N_C`, sends `[X]_ℤ` to `[Σ]_ℤ`, and not to `-[Σ]_ℤ`
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass`). This fixes the sign in the
self-intersection of `C` and in its intersection numbers with other curves.

**The proof.** By the criterion
`TauCeti.VectorBundleOrientation.`
`tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame`, the shriek image of `[X]_ℤ`
is `[Σ]_ℤ` once a framed chart `τ : ℂ × ℂ → X`, `(w, v) ↦ Φ (Ψ w v)`, carries the product of the
complex local orientations at the origin to the complex local orientation of `X`. Here `φ : ℂ → Σ`
is a coordinate disc (`TauCeti.exists_isOpenEmbedding_isPseudoholomorphicAt_zero`), an inverse chart
after a radial map, which is complex linear to first order at `0`, and `Ψ w : ℂ ≃ N_(φ w)` a frame
carrying the complex orientation of `ℂ` to that of the fibres. At the origin, `τ` is complex linear
along `ℂ × {0}`, and its fibre derivative is complex linear modulo the tangent plane of the curve,
for the complex structure of `N_(φ 0)` read on `ℂ` through `Ψ 0`, which orients `ℂ` as usual. So `τ`
preserves orientations at the origin
(`TauCeti.SmoothEmbedding.isOrientationPreservingAt_tube_frame`), and, the Koszul sign
`(-1) ^ (2 · 2)` of the product orientation being `1`, it carries the local orientations as required
(`TauCeti.SmoothEmbedding.localHomologyMap_tube_frame_localHomologyCross`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections and the adjunction
  formula).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a tube as the Poincaré dual of its core).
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
local instance instIsManifoldRealCarrierNormalTube (C : EmbeddedPseudoholomorphicCurve J) :
    IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

omit [CompactSpace X] in
/-- The tangent planes of an embedded pseudoholomorphic curve are invariant under `J`, so its
normal bundle inherits a complex structure
(`TauCeti.SmoothEmbedding.normalComplexStructure`). -/
theorem mapsTo_tangentRange_toSmoothEmbedding (hn : (∞ : ℕ∞ω) ≠ 0) (x : C.carrier) :
    MapsTo (J (C.toSmoothEmbedding x)) (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn) :=
  SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
    (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)

omit [CompactSpace X] in
/-- The normal tube of an embedded pseudoholomorphic curve sends the zero section of its normal
bundle onto the curve. -/
theorem toSmoothEmbedding_tube_zeroSection [SecondCountableTopology X] (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ) (b : C.carrier) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    C.toSmoothEmbedding.tube hdim
        (zeroSection ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x hn) b) =
      C.toContinuousMap b :=
  (C.toSmoothEmbedding.tube_zeroSection hdim b).trans
    ((congrFun C.coe_toSmoothEmbedding b).trans (congrFun C.coe_toContinuousMap b).symm)

/-- **The normal tube of an embedded pseudoholomorphic curve is compatible with the complex
orientations.** Let `C` be an embedded pseudoholomorphic curve, parametrized by `Σ`, in a closed
almost complex four-manifold `X`. The shriek map of the normal tube of `C`, for the integral Thom
class of the complex orientation of its normal bundle, sends the fundamental class `[X]_ℤ` of the
orientation of `X` by its almost complex structure to the fundamental class `[Σ]_ℤ` of the complex
orientation of `Σ`. -/
theorem tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass
    [SecondCountableTopology X] (hE : finrank ℝ E = 4) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x))
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn)) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    ∀ hΦf : ∀ b, C.toSmoothEmbedding.tube hdim
        (zeroSection ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x hn) b) =
          C.toContinuousMap b,
      tubeShriek ℂ (fun x ↦ C.toSmoothEmbedding.isImmersion.NormalSpace x hn)
          (𝟙_ (ModuleCat.{0} ℤ)) (C.toSmoothEmbedding.isOpenEmbedding_tube hdim) hΦf
          (isCompact_range C.toContinuousMap.continuous).isClosed 2 2 4 rfl
          (((C.toSmoothEmbedding.normalComplexStructure hn J hdim hJ).orientation
            Complex.finrank_real_complex).intThomClass Complex.finrank_real_complex)
          (((J.orientation hE).toHomologicalOrientation hE).intFundamentalClass hE) =
        (complexHomologicalOrientation C.carrier).intFundamentalClass
          Complex.finrank_real_complex := by
  intro hΦf
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  set N : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x hn
  set JN := f.normalComplexStructure hn J hdim hJ
  set oN := JN.orientation Complex.finrank_real_complex
  set oX := (J.orientation hE).toHomologicalOrientation hE
  have hΦ : IsOpenEmbedding (f.tube hdim) := f.isOpenEmbedding_tube hdim
  -- A frame of `N_C` over a coordinate disc around a point `b` of the curve.
  obtain ⟨b⟩ := (inferInstance : Nonempty C.carrier)
  set e := trivializationAt ℂ N b
  obtain ⟨t, hto, hbt, σ, hσ⟩ := oN.exists_isOpen_map_orientation b
  obtain ⟨φ, hφ, hφ0, hφU, hφJ, hφinj⟩ := exists_isOpenEmbedding_isPseudoholomorphicAt_zero b
    (Filter.inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' b))
      (hto.mem_nhds hbt))
  have hφe : ∀ w, φ w ∈ e.baseSet := fun w ↦ (hφU ⟨w, rfl⟩).1
  let Ψ : ∀ w, ℂ ≃L[ℝ] N (φ w) := fun w ↦ σ.trans (e.continuousLinearEquivAt ℝ (φ w) (hφe w)).symm
  have hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2) :=
    e.continuousOn_symm.comp_continuous ((φ.continuous.comp continuous_fst).prodMk
      (σ.continuous.comp continuous_snd)) fun q ↦ ⟨hφe q.1, mem_univ _⟩
  have hoΨ : Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv = oN (φ 0) :=
    hσ _ (hφe 0) (hφU ⟨0, rfl⟩).2
  have hfib : ∀ q : ℂ × ℂ, (e (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2 := fun q ↦
    (congrArg Prod.snd (e.apply_eq_prod_continuousLinearEquivAt ℝ _ (hφe q.1) _)).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)
  subst hφ0
  -- The framed chart carries the product of the complex local orientations of `ℂ` to the complex
  -- local orientation of `X`.
  have hX := f.localHomologyMap_tube_frame_localHomologyCross hdim hE
    C.isPseudoholomorphic_toSmoothEmbedding φ hφJ hφinj σ
    ((congrFun C.coe_toSmoothEmbedding _).trans (congrFun C.coe_toContinuousMap _).symm) Ψ hΨ hfib
    hoΨ
  -- The coordinate disc carries the complex local orientation of `ℂ` at `0` to that of the curve.
  have hB := localHomologyMap_complexHomologicalOrientation_of_isPseudoholomorphicAt φ rfl
    (fun _ h ↦ hφ.injective h) hφJ hφinj
  rw [complexHomologicalOrientation_complex_zero] at hB
  rw [oN.intThomClass_def]
  exact
    oN.tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame (k := 1) oX hE hΦ hΦf
      (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
      Complex.orientation Complex.finrank_real_complex φ (fun _ h ↦ hφ.injective h) Ψ hΨ hoΨ hB hX

end EmbeddedPseudoholomorphicCurve

end TauCeti
