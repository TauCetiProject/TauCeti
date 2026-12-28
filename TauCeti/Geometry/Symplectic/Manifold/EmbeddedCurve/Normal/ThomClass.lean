/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Tube
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge
import TauCeti.Geometry.MeasureTheory.SmoothImage
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Disc
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.UnitDisc
import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.Tube
import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# The relative Thom class of an embedded pseudoholomorphic curve

Let `C : Σ → X` be an embedded `J`-holomorphic curve in an almost complex four-manifold `X`. Its
normal bundle `N_C` carries the complex structure induced by `J`, hence an orientation and a Thom
class. Through the normal tube of `C` (`TauCeti.SmoothEmbedding.tube`) and excision, the Thom class
is a class of `H²(X, X ∖ C(Σ); ℤ)`, the **relative Thom class** of `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.thomClass`). Its basic properties are the following.

* **It is dual to the curve.** If `X` is closed and oriented by `J`, the image of the relative Thom
  class in `H²(X; ℤ)` is Poincaré dual to `[C] ∈ H₂(X; ℤ)`, with sign `+` and torsion included
  (`TauCeti.EmbeddedPseudoholomorphicCurve.secondPoincareDualEquiv_thomClass`). The sign is that of
  the shriek map of the normal tube
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass`).
* **It has charge `1` on normal discs.** Every neighbourhood of a point of `C` contains a disc
  through the point meeting `C` only there, on which the relative Thom class has charge `1`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_relativeCharge_thomClass_eq_one`).
* **It is positive on pseudoholomorphic discs.** The charge (`TauCeti.relativeCharge`) of the
  relative Thom class on a disc `σ : 𝔻 → X` is the intersection number of `σ` with `C`. If `σ` is
  `C¹`, `J`-holomorphic, and meets `C` in a compact nonempty set, this set is finite
  (`TauCeti.EmbeddedPseudoholomorphicCurve.finite_preimage_range_of_isCompact`) and the charge is
  positive
  (`TauCeti.EmbeddedPseudoholomorphicCurve.relativeCharge_thomClass_pos`): it is the sum of the
  local intersection numbers at the points of `σ⁻¹(C)`, each of which is positive. Such discs exist
  through every point of `C`, in every neighbourhood of the point
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `exists_isPseudoholomorphicOn_and_relativeCharge_thomClass_pos`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a tube as the Poincaré dual of its core).
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Module MonoidalCategory Set Topology
open scoped Complex.UnitDisc ContDiff Manifold MeasureTheory

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}

namespace EmbeddedPseudoholomorphicCurve

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance instIsManifoldRealCarrierThomClass (C : EmbeddedPseudoholomorphicCurve J) :
    IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

variable (C : EmbeddedPseudoholomorphicCurve J) (hE : finrank ℝ E = 4)

/-- **Pseudoholomorphic discs meet an embedded curve finitely often.** Let `σ : 𝔻 → X` be the
restriction of a map `u : ℂ → X` which is `C¹` and `J`-holomorphic on the open unit disc. If `σ`
meets the curve `C` in a compact set of parameters, this set is finite: otherwise its points would
accumulate, `σ` would lie in `C`, and the set would be all of the noncompact `𝔻`. -/
theorem finite_preimage_range_of_isCompact {σ : C(𝔻, X)}
    (hσ : IsCompact (σ ⁻¹' range C.toContinuousMap)) {u : ℂ → X} (hu : ∀ z : 𝔻, u z = σ z)
    (huC : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 1))
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) :
    (σ ⁻¹' range C.toContinuousMap).Finite := by
  rw [C.coe_toContinuousMap] at hσ ⊢
  refine (finite_preimage_range_or_range_subset_range (C.contMDiff.of_le (by simp))
    C.isPseudoholomorphic C.mfderiv_ne_zero (huC.contMDiff_unitDisc hu)
    (hhol.isPseudoholomorphic_unitDisc hu) hσ).resolve_right fun hσC ↦ ?_
  rw [preimage_eq_univ_iff.2 hσC] at hσ
  exact noncompact_univ 𝔻 hσ

section SecondCountable

variable [SecondCountableTopology X]

/-- The **relative Thom class** of an embedded pseudoholomorphic curve `C` in an almost complex
four-manifold `X`: the class of `H²(X, X ∖ C(Σ); ℤ)` which the normal tube of `C` identifies with
the Thom class of the normal bundle of `C`, for the orientation of its complex structure induced by
`J`. -/
def thomClass :
    (TopPair.ofSubset ((range C.toContinuousMap)ᶜ : Set (TopCat.of X))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
    (C.toSmoothEmbedding.isOpenEmbedding_tube hdim) (C.toSmoothEmbedding_tube_zeroSection hn hdim)
    (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
    (((C.toSmoothEmbedding.normalComplexStructure hn J hdim
      (C.mapsTo_tangentRange_toSmoothEmbedding hn)).orientation
        Complex.finrank_real_complex).thomClass Complex.finrank_real_complex)

/-- The relative Thom class of `C` is the Thom class of the complex orientation of its normal
bundle, read through the normal tube. -/
theorem thomClass_def (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    C.thomClass hE =
      (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ _
        (C.toSmoothEmbedding.isOpenEmbedding_tube hdim)
        (C.toSmoothEmbedding_tube_zeroSection hn hdim)
        (isCompact_range C.toContinuousMap.continuous).isClosed 2).inv
        (((C.toSmoothEmbedding.normalComplexStructure hn J hdim
          (C.mapsTo_tangentRange_toSmoothEmbedding hn)).orientation
            Complex.finrank_real_complex).thomClass Complex.finrank_real_complex) :=
  (rfl)

/-- **The relative Thom class has charge `1` on small normal discs.** Every neighbourhood `U` of a
point `y` of the curve `C` contains a disc `σ : 𝔻 → X` with `σ 0 = y`, meeting `C` only at `0`, on
which the relative Thom class of `C` has charge `1`: a positively oriented normal disc of the
normal tube of `C`. -/
theorem exists_relativeCharge_thomClass_eq_one {y : X} (hy : y ∈ range C.toContinuousMap)
    {U : Set X} (hU : U ∈ 𝓝 y) :
    ∃ (σ : C(𝔻, X)) (hσ : IsCompact (σ ⁻¹' range C.toContinuousMap)), σ 0 = y ∧ range σ ⊆ U ∧
      σ ⁻¹' range C.toContinuousMap = {0} ∧ relativeCharge (C.thomClass hE) σ hσ = 1 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  let := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  let := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  have hΦ := C.toSmoothEmbedding.isOpenEmbedding_tube hdim
  have hΦf := C.toSmoothEmbedding_tube_zeroSection hn hdim
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨φ, hφ, hφU⟩ := exists_map_orientation_eq_and_range_tubeNormalDisc_subset
    ((C.toSmoothEmbedding.normalComplexStructure hn J hdim
      (C.mapsTo_tangentRange_toSmoothEmbedding hn)).orientation Complex.finrank_real_complex)
    hΦf a isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  refine ⟨_, isCompact_preimage_tubeNormalDisc_range hΦ.injective hΦf a φ, ?_,
    hφU.trans interior_subset, preimage_tubeNormalDisc_range hΦ.injective hΦf a φ, ?_⟩
  · rw [ContinuousMap.tubeNormalDisc_apply, ← hΦf]
    simp [zeroSection]
  · rw [C.thomClass_def hE hn hdim]
    exact relativeCharge_tubeNormalDisc_thomClass_eq_one _ hΦ hΦf _ a φ hφ

/-- **The relative Thom class is positive on pseudoholomorphic discs.** Let `σ : 𝔻 → X` be the
restriction of a map `u : ℂ → X` which is `C¹` and `J`-holomorphic on the open unit disc. If `σ`
meets the curve `C` in a compact, nonempty set of parameters, the charge of the relative Thom class
of `C` on `σ`, the intersection number of `σ` with `C`, is positive. -/
theorem relativeCharge_thomClass_pos {σ : C(𝔻, X)}
    (hσ : IsCompact (σ ⁻¹' range C.toContinuousMap))
    (hne : (σ ⁻¹' range C.toContinuousMap).Nonempty) {u : ℂ → X} (hu : ∀ z : 𝔻, u z = σ z)
    (huC : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 1))
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) :
    0 < relativeCharge (C.thomClass hE) σ hσ := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  have hfin := C.finite_preimage_range_of_isCompact hσ hu huC hhol
  rw [relativeCharge_eq_sum_localEval (hfin := hfin), C.thomClass_def hE hn hdim]
  refine Finset.sum_pos (fun z hz ↦ ?_) (hfin.toFinset_nonempty.2 hne)
  refine localEval_normalTube_pos hE C hn hdim (C.mapsTo_tangentRange_toSmoothEmbedding hn) σ
    (huC.contMDiff_unitDisc hu) (hhol.isPseudoholomorphic_unitDisc hu) (hfin.mem_toFinset.1 hz) ?_
    (C.toSmoothEmbedding_tube_zeroSection hn hdim)
  filter_upwards [nhdsWithin_le_nhds ((hfin.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
    (by simp)), self_mem_nhdsWithin] with x hx hxz using fun h ↦ hx ⟨h, hxz⟩

/-- **Pseudoholomorphic discs of positive intersection number through the points of a curve.** Let
`U` be a neighbourhood of a point `y` of the embedded pseudoholomorphic curve `C`. There is a
nonconstant disc `σ : 𝔻 → X` with `σ 0 = y` and image in `U`, the restriction of a map `C¹` and
pseudoholomorphic on the open unit disc, which meets `C` in a finite set of parameters and on which
the relative Thom class of `C` has positive charge. -/
theorem exists_isPseudoholomorphicOn_and_relativeCharge_thomClass_pos {y : X}
    (hy : y ∈ range C.toContinuousMap) {U : Set X} (hU : U ∈ 𝓝 y) :
    ∃ (σ : C(𝔻, X)) (hσ : (σ ⁻¹' range C.toContinuousMap).Finite), σ 0 = y ∧ range σ ⊆ U ∧
      (∃ z w, σ z ≠ σ w) ∧ 0 < relativeCharge (C.thomClass hE) σ hσ.isCompact ∧
      ∃ u : ℂ → X, (∀ z : 𝔻, u z = σ z) ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 1) ∧
        IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
          (ball 0 1) := by
  borelize E
  have hcl : IsClosed (range C.toContinuousMap) :=
    (isCompact_range C.toContinuousMap.continuous).isClosed
  -- The curve has finite area near `y`, so a disc `σ` in `U` through `y` meets it in a compact set.
  obtain ⟨V, hV, hVC⟩ : ∃ V ∈ 𝓝 y,
      μH[2] (extChartAt I y '' (range C.toContinuousMap ∩ V)) < ⊤ := by
    obtain ⟨a, rfl⟩ := hy
    have h := (C.isImmersion.contMDiff a).exists_mem_nhds_hausdorffMeasure_image_extChartAt_lt_top
      C.isSmoothEmbedding.isEmbedding.isInducing
    rwa [Complex.finrank_real_complex, Nat.cast_ofNat, ← C.coe_toContinuousMap] at h
  obtain ⟨σ, hσ, -, hσ0, hσU, hσnc, u, hu, huC, hhol, -⟩ :=
    exists_isCompact_preimage_and_isPseudoholomorphicOn hE.ge J hcl (Filter.inter_mem hU hV)
      (ne_top_of_le_ne_top hVC.ne (MeasureTheory.measure_mono
        (image_mono (inter_subset_inter_right _ inter_subset_right))))
  exact ⟨σ, C.finite_preimage_range_of_isCompact hσ hu huC hhol, hσ0, hσU.trans inter_subset_left,
    hσnc, C.relativeCharge_thomClass_pos hE hσ ⟨0, by rwa [mem_preimage, hσ0]⟩ hu huC hhol, u, hu,
    huC, hhol⟩

end SecondCountable

variable [CompactSpace X] [SecondCountableTopology X]

/-- **The relative Thom class is Poincaré dual to the curve.** On a closed four-manifold `X`
oriented by its almost complex structure `J`, the image in `H²(X; ℤ)` of the relative Thom class of
an embedded `J`-holomorphic curve `C`, read in unit coefficients, is Poincaré dual to the class
`[C] ∈ H₂(X; ℤ)`. -/
theorem secondPoincareDualEquiv_thomClass :
    ((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
          ((TopPair.ofSubset ((range C.toContinuousMap)ᶜ :
            Set (TopCat.of X))).singularCohomologyπ _ ℤ _ 2 (C.thomClass hE))) =
      C.homologyClass := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  let := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  let := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  have hJ := C.mapsTo_tangentRange_toSmoothEmbedding hn
  apply (uliftIntHomologyIso (TopCat.of X) 2).toLinearEquiv.injective
  refine (HomologicalOrientation.uliftIntHomologyIso_hom_secondPoincareDualEquiv _ hE rfl _).trans
    (Eq.trans ?_ C.uliftIntHomologyIso_homologyClass.symm)
  rw [C.thomClass_def hE hn hdim, ← tubeExtension_apply,
    VectorBundleOrientation.uliftIntegralCohomologyEquiv_tubeExtension_thomClass,
    ← C.tubeShriek_intThomClass_normalComplexStructure_intFundamentalClass hE hn hdim hJ
      (C.toSmoothEmbedding_tube_zeroSection hn hdim)]
  exact poincareDualEquiv_tubeExtension _ hE _ _ _ rfl _

end EmbeddedPseudoholomorphicCurve

end TauCeti
