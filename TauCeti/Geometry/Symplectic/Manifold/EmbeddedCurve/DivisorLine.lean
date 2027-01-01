/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.LimitCycle
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.DivisorLine
public import TauCeti.Topology.VectorBundle.Core.ContinuousLocalEquations
import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.LineClassification

/-!
# The line bundle `𝒪(Σ mᵢ Cᵢ)` of embedded pseudoholomorphic curves

Let `X` be a σ-compact four-manifold with an almost complex structure `J`, let `C i` be finitely
many embedded `J`-holomorphic curves with pairwise disjoint images, and let `m i` be natural
numbers. The curves with these multiplicities form a divisor, given by `1` off the curves
(`TauCeti.EmbeddedPseudoholomorphicCurve.divisorEquations_eqn_none`) and near a point of `C i` by
the power `mᵢ` of a complex normal coordinate
(`TauCeti.EmbeddedPseudoholomorphicCurve.divisorEquations`,
`TauCeti.EmbeddedPseudoholomorphicCurve.divisorEquations_eqn_some`), on the domain described by
`TauCeti.EmbeddedPseudoholomorphicCurve.divisorEquations_baseSet_some`. Its complex line bundle
`𝒪(Σ mᵢ C i)` has a canonical section, which vanishes exactly on the curves with `mᵢ ≠ 0`. When
`X` is closed, the first Chern class of `𝒪(Σ mᵢ C i)` is Poincaré dual to `∑ i, mᵢ [C i]`
(`TauCeti.EmbeddedPseudoholomorphicCurve.secondPoincareDualEquiv_firstChernClass_divisorEquations`).
Complex line bundles over a closed `X` are classified by `c₁`, so a line bundle `L` is isomorphic
to `𝒪(Σ mᵢ C i)` exactly when `PD(c₁(L)) = ∑ i, mᵢ [C i]` in `H₂(X; ℤ)`, torsion included
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`secondPoincareDualEquiv_firstChernClass_eq_iff_exists_continuousLinearEquiv`).

**The line of a limit.** Let `X` be closed, and let sections of `L` form a section zero-charge limit
with closed support `Z` in the union of the `C i`, with positive charges on the nonconstant
`J`-holomorphic discs meeting `Z` in a compact set. Then `L ≃ 𝒪(Σ mᵢ C i)`, where the `mᵢ` are the
multiplicities of the limit cycle, which express the limit charge of a disc `σ` as
`∑ i, mᵢ (σ · C i)`, and `Z` is the union of the curves with `mᵢ ≠ 0`
(`TauCeti.IsSectionZeroChargeLimit.exists_continuousLinearEquiv_divisorEquations`). So `L` has a
continuous section vanishing exactly on `Z`. In Taubes's proof of *SW ⇒ Gr*, `L` is the line `E` of
a `Spinᶜ` structure and the sections are the components `α` of solutions of the Seiberg-Witten
equations at large parameter.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the line bundle of a divisor and its canonical section).
-/

public section

noncomputable section

open Bundle Filter Function Metric Module Set Topology
open scoped Complex.UnitDisc ContDiff Manifold

namespace TauCeti

attribute [local instance] EmbeddedPseudoholomorphicCurve.instIsManifoldRealCarrierNormalTube

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {κ : Type*} (C : κ → EmbeddedPseudoholomorphicCurve J) (hE : finrank ℝ E = 4)

namespace EmbeddedPseudoholomorphicCurve

local instance instFactFinrankComplexCurveDivisorLine : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

/-- **The divisor `∑ i, m i • C i`** of finitely many embedded pseudoholomorphic curves with
pairwise disjoint images in an almost complex four-manifold, as a system of local equations: `1` off
the curves, and near a point of `C i` the power `m i` of the fibre coordinate of the normal tube of
`C i`, in a trivialization of the normal bundle as a complex line bundle. The line bundle
`𝒪(Σ mᵢ C i)` is that of these equations, `TauCeti.ContinuousLocalEquations.core`. -/
def divisorEquations [SigmaCompactSpace X] [Finite κ]
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (m : κ → ℕ) :
    ContinuousLocalEquations ℂ X (Option (Σ i, (C i).carrier)) :=
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  haveI := ChartedSpace.secondCountable_of_sigmaCompact E X
  letI := fun i ↦ (C i).toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  letI := fun i ↦ (C i).toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  letI K := fun i ↦ (C i).toSmoothEmbedding.normalComplexStructure hn J hdim
    ((C i).mapsTo_tangentRange_toSmoothEmbedding hn)
  tubeLocalEquations (f := fun i ↦ (C i).toContinuousMap)
    (Φ := fun i ↦ (K i).complexTube ℂ ((C i).toSmoothEmbedding.tube hdim))
    (fun i ↦ (K i).isOpenEmbedding_complexTube ℂ
      ((C i).toSmoothEmbedding.isOpenEmbedding_tube hdim))
    (fun i x ↦ ((K i).complexTube_zeroSection ℂ _ x).trans
      ((C i).toSmoothEmbedding_tube_zeroSection hn hdim x))
    (fun i ↦ (isCompact_range (C i).toContinuousMap.continuous).isClosed)
    (locallyFinite_of_finite _) (by simpa using hC) m

variable (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (m : κ → ℕ)

/-- **Unfolding lemma** for `TauCeti.EmbeddedPseudoholomorphicCurve.divisorEquations`: it is
`TauCeti.tubeLocalEquations` for the normal tubes of the curves, read on the normal bundles as
complex line bundles, with the instances that its definition builds. -/
theorem divisorEquations_def [SigmaCompactSpace X] [Finite κ] :
    haveI hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    haveI hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
    haveI := ChartedSpace.secondCountable_of_sigmaCompact E X
    letI := fun i ↦ (C i).toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := fun i ↦ (C i).toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    letI K := fun i ↦ (C i).toSmoothEmbedding.normalComplexStructure hn J hdim
      ((C i).mapsTo_tangentRange_toSmoothEmbedding hn)
    divisorEquations C hE hC m = tubeLocalEquations (f := fun i ↦ (C i).toContinuousMap)
      (Φ := fun i ↦ (K i).complexTube ℂ ((C i).toSmoothEmbedding.tube hdim))
      (fun i ↦ (K i).isOpenEmbedding_complexTube ℂ
        ((C i).toSmoothEmbedding.isOpenEmbedding_tube hdim))
      (fun i x ↦ ((K i).complexTube_zeroSection ℂ _ x).trans
        ((C i).toSmoothEmbedding_tube_zeroSection hn hdim x))
      (fun i ↦ (isCompact_range (C i).toContinuousMap.continuous).isClosed)
      (locallyFinite_of_finite _) (by simpa using hC) m :=
  (rfl)

/-- The canonical section of `𝒪(Σ mᵢ C i)` vanishes exactly on the curves `C i` with `m i ≠ 0`. -/
@[simp]
theorem divisorEquations_canonicalSection_eq_zero_iff [SigmaCompactSpace X] [Finite κ] {x : X} :
    (divisorEquations C hE hC m).canonicalSection x = 0 ↔ ∃ i, m i ≠ 0 ∧ x ∈ range (C i).toFun := by
  rw [divisorEquations_def]
  simp only [← coe_toContinuousMap]
  exact tubeLocalEquations_canonicalSection_eq_zero_iff ..

/-- The equations of `∑ i, m i • C i` are indexed by `none` on the complement of the curves. -/
@[simp]
theorem divisorEquations_baseSet_none [SigmaCompactSpace X] [Finite κ] :
    (divisorEquations C hE hC m).baseSet none = (⋃ i, range (C i).toFun)ᶜ := by
  rw [divisorEquations_def]
  simp only [← coe_toContinuousMap]
  exact tubeLocalEquations_baseSet_none ..

/-- **The domains of the equations of `∑ i, m i • C i` near `C i`.** The equation indexed by
`some ⟨i, x⟩`, given by `TauCeti.EmbeddedPseudoholomorphicCurve.divisorEquations_eqn_some`, lives on
the part of the normal tube of `C i` over the domain of the preferred trivialization at `x` of the
normal bundle as a complex line bundle, off the other curves. -/
theorem divisorEquations_baseSet_some [SigmaCompactSpace X] [Finite κ] (i : κ)
    (x : (C i).carrier) :
    haveI hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    haveI hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
    haveI := ChartedSpace.secondCountable_of_sigmaCompact E X
    letI := (C i).toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := (C i).toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    letI K := (C i).toSmoothEmbedding.normalComplexStructure hn J hdim
      ((C i).mapsTo_tangentRange_toSmoothEmbedding hn)
    (divisorEquations C hE hC m).baseSet (some ⟨i, x⟩) =
      K.complexTube ℂ ((C i).toSmoothEmbedding.tube hdim) ''
        (trivializationAt ℂ K.Fiber x).source ∩ (⋃ l : {l // l ≠ i}, range (C l).toFun)ᶜ := by
  rw [divisorEquations_def]
  simp only [← coe_toContinuousMap]
  exact tubeLocalEquations_baseSet_some ..

/-- Off the curves, the equation of `∑ i, m i • C i` is `1`. -/
@[simp]
theorem divisorEquations_eqn_none [SigmaCompactSpace X] [Finite κ] {x : X}
    (hx : ∀ i y, (C i).toFun y ≠ x) : (divisorEquations C hE hC m).eqn none x = 1 := by
  rw [divisorEquations_def]
  simp only [← coe_toContinuousMap] at hx
  exact tubeLocalEquations_eqn_none _ _ _ _ _ _ hx

/-- **The equations of `∑ i, m i • C i` near `C i`.** On its domain, the equation indexed by
`some ⟨i, x⟩` is the power `m i` of the fibre coordinate, in the preferred trivialization at `x`, of
the normal tube of `C i` read on the normal bundle as a complex line bundle. -/
theorem divisorEquations_eqn_some [SigmaCompactSpace X] [Finite κ] {i : κ} {x : (C i).carrier}
    {y : X} (hy : y ∈ (divisorEquations C hE hC m).baseSet (some ⟨i, x⟩)) :
    haveI hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    haveI hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
    haveI := ChartedSpace.secondCountable_of_sigmaCompact E X
    letI := (C i).toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := (C i).toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    (divisorEquations C hE hC m).eqn (some ⟨i, x⟩) y =
      tubeFiberCoord (((C i).toSmoothEmbedding.normalComplexStructure hn J hdim
        ((C i).mapsTo_tangentRange_toSmoothEmbedding hn)).complexTube ℂ
          ((C i).toSmoothEmbedding.tube hdim)) x y ^ m i := by
  rw [divisorEquations_def] at hy ⊢
  exact tubeLocalEquations_eqn_some _ _ _ _ _ _ hy

/-- The index of the equations of `∑ i, m i • C i` chosen at the point of `C i` with parameter `x`
is `some ⟨i, x⟩`. -/
@[simp]
theorem divisorEquations_indexAt_apply [SigmaCompactSpace X] [Finite κ] (i : κ)
    (x : (C i).carrier) :
    (divisorEquations C hE hC m).indexAt ((C i).toFun x) = some ⟨i, x⟩ := by
  rw [divisorEquations_def]
  simp only [← coe_toContinuousMap]
  exact tubeLocalEquations_indexAt_apply ..

/-- The index of the equations of `∑ i, m i • C i` chosen at a point off the curves is `none`. -/
theorem divisorEquations_indexAt_of_notMem [SigmaCompactSpace X] [Finite κ] {x : X}
    (hx : ∀ i, x ∉ range (C i).toFun) : (divisorEquations C hE hC m).indexAt x = none := by
  rw [divisorEquations_def]
  simp only [← coe_toContinuousMap] at hx
  exact tubeLocalEquations_indexAt_of_notMem _ _ _ _ _ _ hx

/-- **`c₁(𝒪(Σ mᵢ C i))` is Poincaré dual to `∑ i, mᵢ [C i]`** in `H₂(X; ℤ)`, for finitely many
embedded pseudoholomorphic curves `C i` with pairwise disjoint images in a closed four-manifold
oriented by its almost complex structure. -/
theorem secondPoincareDualEquiv_firstChernClass_divisorEquations [CompactSpace X] [Fintype κ] :
    ((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
          (firstChernClass ℂ (divisorEquations C hE hC m).core.Fiber)) =
      ∑ i, m i • (C i).homologyClass := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  let := fun i ↦ (C i).toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  let := fun i ↦ (C i).toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  have (i : κ) : PathConnectedSpace (C i).carrier :=
    have := ChartedSpace.locallyPathConnectedSpace ℂ (C i).carrier
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h := firstChernClass_tubeLocalEquations_complexTube
    (fun i ↦ (C i).toSmoothEmbedding.normalComplexStructure hn J hdim
      ((C i).mapsTo_tangentRange_toSmoothEmbedding hn))
    (fun i ↦ (C i).toSmoothEmbedding.isOpenEmbedding_tube hdim)
    (fun i x ↦ (C i).toSmoothEmbedding_tube_zeroSection hn hdim x)
    (fun i ↦ (isCompact_range (C i).toContinuousMap.continuous).isClosed) (by simpa using hC) m
  rw [divisorEquations_def]
  refine (congrArg _ (congrArg _ h)).trans ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_nsmul, map_nsmul, ← (C i).secondPoincareDualEquiv_thomClass hE,
    (C i).thomClass_def hE hn hdim, tubeExtension_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {L : X → Type} [TopologicalSpace (TotalSpace F L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℂ (L x)] [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [VectorBundle ℂ F L]

/-- **The line bundles in the class of a divisor.** A complex line bundle `L` over a closed almost
complex four-manifold satisfies `PD(c₁(L)) = ∑ i, m i • [C i]` in `H₂(X; ℤ)` exactly when it is
isomorphic to `𝒪(Σ mᵢ C i)`. -/
theorem secondPoincareDualEquiv_firstChernClass_eq_iff_exists_continuousLinearEquiv [CompactSpace X]
    [Fintype κ] (hF : finrank ℂ F = 1) :
    ((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2 (firstChernClass F L)) =
      ∑ i, m i • (C i).homologyClass ↔
    ∃ Φ : ∀ x, (divisorEquations C hE hC m).core.Fiber x ≃L[ℂ] L x,
      Continuous fun v : TotalSpace ℂ (divisorEquations C hE hC m).core.Fiber ↦
        TotalSpace.mk' F v.proj (Φ v.proj v.snd) := by
  rw [← secondPoincareDualEquiv_firstChernClass_divisorEquations C hE hC m,
    EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  exact firstChernClass_eq_iff_exists_continuousLinearEquiv I (finrank_self ℂ) hF

end EmbeddedPseudoholomorphicCurve

namespace IsSectionZeroChargeLimit

open EmbeddedPseudoholomorphicCurve

variable {C} {ι : Type*} {l : Filter ι} [l.NeBot]
  {L : X → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  {s : ι → ∀ y, L y} {hs : ∀ k, Continuous fun y ↦ TotalSpace.mk' ℂ y (s k y)} {Z : Set X}

/-- **The line of a limit is the line of its limit cycle.** Let `X` be a closed four-manifold with
an almost complex structure `J`, and let sections of a complex line bundle `L` form a section
zero-charge limit whose support `Z` is closed and lies in a finite disjoint union of embedded
`J`-holomorphic curves `C i`. Suppose that the limit zero charges are positive on the nonconstant
`J`-holomorphic discs meeting `Z` in a compact set. There are natural numbers `m i`, the
multiplicities of the limit cycle, such that the limit zero charge of every disc meeting each `C i`
in a compact set is the sum of its intersection numbers with the `C i`, the charges of their
relative Thom classes, weighted by the `m i`; `Z` is the union of the curves `C i` with `m i ≠ 0`,
that is the zero set of the canonical section of `𝒪(Σ mᵢ C i)`; and `L` is isomorphic to
`𝒪(Σ mᵢ C i)`. -/
theorem exists_continuousLinearEquiv_divisorEquations [CompactSpace X] [Fintype κ]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (hZ : Z ⊆ ⋃ i, range (C i).toFun)
    (hZc : IsClosed Z)
    (hpos : ∀ (σ : C(𝔻, X)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → X, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) →
          0 < limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ) :
    ∃ m : κ → ℕ,
      (haveI := ChartedSpace.secondCountable_of_sigmaCompact E X
        ∀ (σ : C(𝔻, X)) (hσ : ∀ i, IsCompact (σ ⁻¹' range (C i).toContinuousMap)),
          limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
            ∑ i, (m i : ℤ) * relativeCharge ((C i).thomClass hE) σ (hσ i)) ∧
      (∀ x, x ∈ Z ↔ (divisorEquations C hE hC m).canonicalSection x = 0) ∧
      ∃ Φ : ∀ x, (divisorEquations C hE hC m).core.Fiber x ≃L[ℂ] L x,
        Continuous fun v : TotalSpace ℂ (divisorEquations C hE hC m).core.Fiber ↦
          TotalSpace.mk' ℂ v.proj (Φ v.proj v.snd) := by
  obtain ⟨m, hPD, hcharge, hm⟩ :=
    h.exists_nat_secondPoincareDualEquiv_lineFirstChernClass_eq_sum_smul hE hC hZ hZc hpos
  rw [← firstChernClass_eq_lineFirstChernClass] at hPD
  refine ⟨m, hcharge, fun x ↦ ?_,
    (secondPoincareDualEquiv_firstChernClass_eq_iff_exists_continuousLinearEquiv C hE hC m
      (finrank_self ℂ)).1 hPD⟩
  rw [divisorEquations_canonicalSection_eq_zero_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi, hx⟩ ↦ ((hm i).resolve_right fun h ↦ hi h.2).1 hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hZ hx)
  exact ⟨i, ((hm i).resolve_right fun h ↦ Set.disjoint_left.1 h.1 hi hx).2.ne', hi⟩

end IsSectionZeroChargeLimit

end TauCeti
