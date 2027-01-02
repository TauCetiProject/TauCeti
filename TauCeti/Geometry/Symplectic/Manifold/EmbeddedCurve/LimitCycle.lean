/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.ThomClass
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge.FirstChernClass
import TauCeti.Data.Finsupp.Single
import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge.RelativeChernClass
import TauCeti.Topology.LocallyFinite.Basic

/-!
# The limit cycle of a line bundle on an almost complex four-manifold

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`L → X` be a complex line bundle with sections `s k` forming a section zero-charge limit with
support `Z` (`TauCeti.IsSectionZeroChargeLimit`). In Taubes's proof of *SW ⇒ Gr*, `X` is symplectic,
`L` is the line `E` of a `Spinᶜ` structure, the `s k` are the components `α` of solutions of the
Seiberg-Witten equations at large parameter, and the limit charges are positive on the nonconstant
`J`-holomorphic discs meeting `Z` in a compact set. The conclusion sought is that `Z` is a union of
pseudoholomorphic curves which, with suitable multiplicities, represent the Poincaré dual of
`c₁(L)`. This file proves the cohomological part of that conclusion for a support contained in
finitely many disjoint embedded `J`-holomorphic curves `C i`.

* **The class.** There are integers `mᵢ` with `PD(c₁(L)) = ∑ i, mᵢ [C i]` in `H₂(X; ℤ)`, torsion
  included, and the limit zero charge of every disc `σ` meeting each `C i` in a compact set is
  `∑ i, mᵢ (σ · C i)`, where `σ · C i` is the charge on `σ` of the relative Thom class of `C i`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.thomClass`)
  (`TauCeti.IsSectionZeroChargeLimit.`
  `exists_secondPoincareDualEquiv_lineFirstChernClass_eq_sum_smul`). Positivity is not used. The
  signs are fixed by the complex orientations.
* **The support.** If `Z` is closed and the limit charges are positive, `Z` contains a curve `C i`
  entirely or misses it, `mᵢ > 0` in the first case, and `mᵢ = 0` in the second, for the same `mᵢ`
  (`TauCeti.IsSectionZeroChargeLimit.`
  `exists_nat_secondPoincareDualEquiv_lineFirstChernClass_eq_sum_smul`). So the curves in `Z`
  with the multiplicities `mᵢ` are a configuration of embedded pseudoholomorphic curves
  (`TauCeti.embeddedCurveConfigurations`) in the class `PD(c₁(L))`, with union `Z`
  (`TauCeti.IsSectionZeroChargeLimit.`
  `exists_mem_embeddedCurveConfigurations_biUnion_support_eq`). If finitely many marked
  points lie in `Z`, the curves of this configuration pass through them
  (`TauCeti.IsSectionZeroChargeLimit.exists_mem_pointConfigurations_biUnion_support_eq`), so it is
  one of those over which Taubes's count of curves through the points runs.
* **Torsion.** If moreover `Z` is closed, the limit charges are positive, a closed two-form tames
  `J`, and `c₁(L)` is a torsion class, then `Z` is empty and `c₁(L) = 0`
  (`TauCeti.IsSectionZeroChargeLimit.`
  `eq_empty_and_lineFirstChernClass_eq_zero_of_isOfFinAddOrder`).

**The proof.** The first item is the expansion of `c₁(L)` and of the limit charges for tubes with
disjoint cores (`TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge.RelativeChernClass`), applied
to the normal tubes of the curves, whose images may overlap. For the second, through every point `y`
of `C i` there is a small pseudoholomorphic disc missing the other curves with `σ · C i > 0`
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`exists_isPseudoholomorphicOn_and_relativeCharge_thomClass_pos`), and its limit charge is
`mᵢ (σ · C i)`. It is positive if `y ∈ Z`, and zero if `y ∉ Z` and the disc is small enough to
miss `Z`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §1.
-/

public section

open Bundle CategoryTheory Filter Function Metric Module MonoidalCategory Set Topology
open scoped Complex.UnitDisc ContDiff Manifold

namespace TauCeti

attribute [local instance] EmbeddedPseudoholomorphicCurve.instIsManifoldRealCarrierNormalTube

namespace IsSectionZeroChargeLimit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {ι : Type*} {l : Filter ι} [l.NeBot]
  {L : X → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  {s : ι → ∀ y, L y} {hs : ∀ k, Continuous fun y ↦ TotalSpace.mk' ℂ y (s k y)} {Z : Set X}
  {κ : Type*} {C : κ → EmbeddedPseudoholomorphicCurve J} (hE : finrank ℝ E = 4)

/-- **The first Chern class of a line is Poincaré dual to the limit cycle.** Let `X` be a closed
four-manifold oriented by its almost complex structure `J`, and let sections of a complex line
bundle `L` form a section zero-charge limit whose support `Z` lies in the union of finitely many
embedded `J`-holomorphic curves `C i` with pairwise disjoint images. There are integers `m i` such
that `PD(c₁(L)) = ∑ i, m i • [C i]` in `H₂(X; ℤ)`, with `c₁(L)` read in unit coefficients, and such
that the limit zero charge of every disc meeting each `C i` in a compact set is the sum of its
intersection numbers with the `C i`, the charges of their relative Thom classes, weighted by the
`m i`. -/
theorem exists_secondPoincareDualEquiv_lineFirstChernClass_eq_sum_smul [Fintype κ]
    [SecondCountableTopology X]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (hZ : Z ⊆ ⋃ i, range (C i).toFun) :
    ∃ m : κ → ℤ,
      ((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
          (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
            (lineFirstChernClass ℂ L (finrank_self ℂ))) = ∑ i, m i • (C i).homologyClass ∧
      ∀ (σ : C(𝔻, X)) (hσ : ∀ i, IsCompact (σ ⁻¹' range (C i).toContinuousMap)),
        limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
          ∑ i, m i * relativeCharge ((C i).thomClass hE) σ (hσ i) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  let : ∀ i, FiberBundle ℂ fun x ↦ (C i).toSmoothEmbedding.isImmersion.NormalSpace x hn :=
    fun i ↦ (C i).toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  let : ∀ i, VectorBundle ℝ ℂ fun x ↦ (C i).toSmoothEmbedding.isImmersion.NormalSpace x hn :=
    fun i ↦ (C i).toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  have (i : κ) : PathConnectedSpace (C i).carrier :=
    have := ChartedSpace.locallyPathConnectedSpace ℂ (C i).carrier
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- Apply the expansion of the limit charges to the normal tubes of the curves.
  let oN (i : κ) := ((C i).toSmoothEmbedding.normalComplexStructure hn J hdim
    ((C i).mapsTo_tangentRange_toSmoothEmbedding hn)).orientation Complex.finrank_real_complex
  have hΦ (i : κ) := (C i).toSmoothEmbedding.isOpenEmbedding_tube hdim
  have hΦf (i : κ) := (C i).toSmoothEmbedding_tube_zeroSection hn hdim
  have hf (i : κ) := (isCompact_range (C i).toContinuousMap.continuous).isClosed
  have hd : Pairwise (Disjoint on fun i ↦ range (C i).toContinuousMap) := by simpa using hC
  have hZ' : Z ⊆ ⋃ i, range (C i).toContinuousMap := by simpa using hZ
  let x (i : κ) : (C i).carrier := Classical.arbitrary _
  choose φ hφ hφd using fun i ↦
    exists_map_orientation_eq_and_disjoint_range_tubeNormalDisc
      (Φ := fun i ↦ (C i).toSmoothEmbedding.tube hdim) (oN i) (hΦf i) hf hd (x i)
  refine ⟨fun i ↦ limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
    (((C i).toSmoothEmbedding.tube hdim).tubeNormalDisc (x i) (φ i)), ?_, fun σ hσ ↦ ?_⟩
  · rw [h.lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension_of_disjoint oN hΦ
      hΦf hd hZ' x φ hφ hφd, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, ← (C i).secondPoincareDualEquiv_thomClass hE,
      (C i).thomClass_def hE hn hdim, tubeExtension_apply]
  · rw [h.limitSectionZeroCharge_eq_sum_mul_relativeCharge oN hΦ hΦf hd hZ' x φ hφ hφd hσ]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(C i).thomClass_def hE hn hdim]

omit [CompactSpace X] in
/-- **The constancy theorem for a limit supported on embedded curves.** Let the limit charges of a
section zero-charge limit with closed support `Z` be positive on the nonconstant pseudoholomorphic
discs meeting `Z`, and let them be the intersection numbers with disjoint embedded curves `C i`
weighted by integers `m i`. Then each curve lies in `Z` and has `m i > 0`, or misses `Z` and has
`m i = 0`: read the charge of a small disc through a point of the curve on or off `Z`. -/
private theorem range_subset_and_pos_or_disjoint_and_eq_zero [Fintype κ]
    [SecondCountableTopology X]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (hZ : Z ⊆ ⋃ i, range (C i).toFun)
    (hZc : IsClosed Z)
    (hpos : ∀ (σ : C(𝔻, X)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → X, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) →
          0 < limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ)
    {m : κ → ℤ} (hm : ∀ (σ : C(𝔻, X)) (hσ : ∀ i, IsCompact (σ ⁻¹' range (C i).toContinuousMap)),
      limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
        ∑ i, m i * relativeCharge ((C i).thomClass hE) σ (hσ i)) (i : κ) :
    (range (C i).toFun ⊆ Z ∧ 0 < m i) ∨ (Disjoint (range (C i).toFun) Z ∧ m i = 0) := by
  -- A small disc `σ` through a point `y` of `C i` misses the other curves, so its limit charge is
  -- `m i` times its positive intersection number with `C i`.
  have key {y : X} (hy : y ∈ range (C i).toFun) {U : Set X} (hU : U ∈ 𝓝 y) :
      ∃ σ : C(𝔻, X), σ 0 = y ∧ range σ ⊆ U ∧ (y ∈ Z → 0 < limitSectionZeroCharge l
          (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ) ∧ ∃ n > 0,
        limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
          m i * n := by
    obtain ⟨W, hW, hyW, hWd⟩ :=
      (locallyFinite_of_finite _).exists_isOpen_mem_forall_ne_disjoint
        (fun j ↦ (isCompact_range (C j).continuous).isClosed) hC hy
    obtain ⟨σ, hσ, hσ0, hσU, hσnc, hn, u, hu, -, hhol⟩ :=
      (C i).exists_isPseudoholomorphicOn_and_relativeCharge_thomClass_pos hE
        (by rwa [(C i).coe_toContinuousMap]) (Filter.inter_mem hU (hW.mem_nhds hyW))
    have hσj (j : κ) (hj : j ≠ i) (z : 𝔻) : σ z ∉ range (C j).toContinuousMap := by
      rw [(C j).coe_toContinuousMap]
      exact (hWd j hj).notMem_of_mem_left (hσU (mem_range_self z)).2
    have hσc (j : κ) : IsCompact (σ ⁻¹' range (C j).toContinuousMap) := by
      rcases eq_or_ne j i with rfl | hj
      · exact hσ.isCompact
      · rw [eq_empty_of_forall_notMem (s := σ ⁻¹' range (C j).toContinuousMap) (hσj j hj)]
        exact isCompact_empty
    refine ⟨σ, hσ0, hσU.trans inter_subset_left, fun hyZ ↦ ?_, _, hn, ?_⟩
    · refine hpos σ (hσ.isCompact.of_isClosed_subset (hZc.preimage σ.continuous) fun z hz ↦ ?_) u
        hu hhol hσnc ⟨0, hσ0 ▸ hyZ⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hZ hz)
      rw [← (C j).coe_toContinuousMap] at hj
      obtain rfl : j = i := by_contra fun hji ↦ hσj j hji z hj
      exact hj
    · rw [hm σ hσc]
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by
        rw [relativeCharge_eq_zero _ _ (hσj j hj), mul_zero]
  -- Hence `m i > 0` if the curve meets `Z`, and `m i = 0` if it has a point off `Z`.
  have hpos' {y : X} (hy : y ∈ range (C i).toFun) (hyZ : y ∈ Z) : 0 < m i := by
    obtain ⟨σ, -, -, hσ, n, hn, hσn⟩ := key hy Filter.univ_mem
    exact pos_of_mul_pos_left (hσn ▸ hσ hyZ) hn.le
  have hzero {y : X} (hy : y ∈ range (C i).toFun) (hyZ : y ∉ Z) : m i = 0 := by
    obtain ⟨σ, -, hσU, -, n, hn, hσn⟩ := key hy (hZc.isOpen_compl.mem_nhds hyZ)
    rw [h.limitSectionZeroCharge_eq_zero fun z ↦ hσU (mem_range_self z)] at hσn
    exact (mul_eq_zero.1 hσn.symm).resolve_right hn.ne'
  by_cases hsub : range (C i).toFun ⊆ Z
  · exact .inl ⟨hsub, hpos' (mem_range_self (Classical.arbitrary _)) (hsub (mem_range_self _))⟩
  · obtain ⟨y, hy, hyZ⟩ := not_subset.1 hsub
    exact .inr ⟨Set.disjoint_left.2 fun x hx hxZ ↦ (hpos' hx hxZ).ne' (hzero hy hyZ),
      hzero hy hyZ⟩

/-- **The multiplicities of the limit cycle.** Let `X` be a closed four-manifold oriented by its
almost complex structure `J`, and let sections of a complex line bundle `L` form a section
zero-charge limit whose support `Z` is closed and lies in a finite disjoint union of embedded
`J`-holomorphic curves `C i`. Suppose that the limit zero charges are positive on the nonconstant
`J`-holomorphic discs meeting `Z` in a compact set. There are natural numbers `m i` with
`PD(c₁(L)) = ∑ i, m i • [C i]` in `H₂(X; ℤ)`, such that the limit zero charge of every disc meeting
each `C i` in a compact set is the sum of its intersection numbers with the `C i`, the charges of
their relative Thom classes, weighted by the `m i`, and such that `Z` contains the curves with
`m i > 0` and misses those with `m i = 0`. -/
theorem exists_nat_secondPoincareDualEquiv_lineFirstChernClass_eq_sum_smul [Fintype κ]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (hZ : Z ⊆ ⋃ i, range (C i).toFun)
    (hZc : IsClosed Z)
    (hpos : ∀ (σ : C(𝔻, X)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → X, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) →
          0 < limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ) :
    ∃ m : κ → ℕ,
      ((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
          (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
            (lineFirstChernClass ℂ L (finrank_self ℂ))) = ∑ i, m i • (C i).homologyClass ∧
      (haveI := ChartedSpace.secondCountable_of_sigmaCompact E X
        ∀ (σ : C(𝔻, X)) (hσ : ∀ i, IsCompact (σ ⁻¹' range (C i).toContinuousMap)),
          limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
            ∑ i, (m i : ℤ) * relativeCharge ((C i).thomClass hE) σ (hσ i)) ∧
      ∀ i, (range (C i).toFun ⊆ Z ∧ 0 < m i) ∨ (Disjoint (range (C i).toFun) Z ∧ m i = 0) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨m, hPD, hm⟩ := h.exists_secondPoincareDualEquiv_lineFirstChernClass_eq_sum_smul hE hC hZ
  have hdich := h.range_subset_and_pos_or_disjoint_and_eq_zero hE hC hZ hZc hpos hm
  lift m to κ → ℕ using fun i ↦ (hdich i).elim (fun h ↦ h.2.le) fun h ↦ h.2.ge
  exact ⟨m, by simpa only [natCast_zsmul] using hPD, hm, fun i ↦ by simpa using hdich i⟩

/-- **The limit cycle is a configuration of embedded curves.** Let `X` be a closed four-manifold
oriented by its almost complex structure `J`, and let sections of a complex line bundle `L` form a
section zero-charge limit whose support `Z` is closed and lies in a finite disjoint union of
embedded `J`-holomorphic curves `C i`. Suppose that the limit zero charges are positive on the
nonconstant `J`-holomorphic discs meeting `Z` in a compact set. Then `Z` is the union of the curves
of a configuration of embedded pseudoholomorphic curves with multiplicities
(`TauCeti.embeddedCurveConfigurations`) in the class Poincaré dual to `c₁(L)`: a finite family of
disjoint curves with positive multiplicities and `PD(c₁(L)) = ∑ mₐ [Cₐ]` in `H₂(X; ℤ)`, torsion
included. -/
theorem exists_mem_embeddedCurveConfigurations_biUnion_support_eq [Finite κ]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (hZ : Z ⊆ ⋃ i, range (C i).toFun)
    (hZc : IsClosed Z)
    (hpos : ∀ (σ : C(𝔻, X)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → X, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) →
          0 < limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ) :
    ∃ c ∈ embeddedCurveConfigurations J
      (((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
          (lineFirstChernClass ℂ L (finrank_self ℂ)))), ⋃ S ∈ c.support, S = Z := by
  have := Fintype.ofFinite κ
  obtain ⟨m, hPD, -, hdich⟩ :=
    h.exists_nat_secondPoincareDualEquiv_lineFirstChernClass_eq_sum_smul hE hC hZ hZc hpos
  refine ⟨∑ i, Finsupp.single (range (C i).toFun) (m i), ?_, ?_⟩
  · rw [hPD]
    exact sum_single_range_mem_embeddedCurveConfigurations hC
  · refine Subset.antisymm (iUnion₂_subset fun S hS ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨i, -, hi, rfl⟩ := Finsupp.mem_support_finsetSum_single_iff.1 hS
      exact ((hdich i).resolve_right fun h ↦ hi.ne' h.2).1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hZ hy)
      exact mem_iUnion₂.2 ⟨_, Finsupp.mem_support_finsetSum_single_iff.2 ⟨i, Finset.mem_univ i,
        ((hdich i).resolve_right fun h ↦ Set.disjoint_left.1 h.1 hi hy).2, rfl⟩, hi⟩

/-- **The limit cycle through marked points.** In the setting of
`TauCeti.IsSectionZeroChargeLimit.exists_mem_embeddedCurveConfigurations_biUnion_support_eq`, let
the finitely many points `y p` lie in the support `Z`. Then `Z` is the union of the curves of a
configuration in the class Poincaré dual to `c₁(L)` whose curves pass through all the points
(`TauCeti.pointConfigurations`). These are the configurations over which Taubes's count
`TauCeti.SmoothAlmostComplexStructure.taubesCount` of curves through the points `y p` runs. -/
theorem exists_mem_pointConfigurations_biUnion_support_eq [Finite κ] {P : Type*} [Finite P]
    {y : P → X}
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (hZ : Z ⊆ ⋃ i, range (C i).toFun)
    (hZc : IsClosed Z)
    (hpos : ∀ (σ : C(𝔻, X)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → X, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) →
          0 < limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ)
    (hy : ∀ p, y p ∈ Z) :
    ∃ c ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {p | y p ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S}
      (((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
          (lineFirstChernClass ℂ L (finrank_self ℂ)))), ⋃ S ∈ c.support, S = Z := by
  obtain ⟨c, hc, hcZ⟩ :=
    h.exists_mem_embeddedCurveConfigurations_biUnion_support_eq hE hC hZ hZc hpos
  rw [embeddedCurveConfigurations_def] at hc
  refine ⟨c, mem_pointConfigurations.2 ⟨hc, fun p ↦ ?_⟩, hcZ⟩
  obtain ⟨S, hS, hpS⟩ := mem_iUnion₂.1 (hcZ ▸ hy p)
  exact ⟨S, hS, by simpa using hpS⟩

include hE in
/-- **Torsion first Chern classes give empty limits.** In the setting of
`TauCeti.IsSectionZeroChargeLimit.exists_mem_embeddedCurveConfigurations_biUnion_support_eq`, let
`J` be tamed by a closed two-form. If `c₁(L)` is a torsion class, the support `Z` is empty and
`c₁(L) = 0`: nonzero torsion classes contain no configuration of embedded pseudoholomorphic curves,
and the class `0` only the empty one. -/
theorem eq_empty_and_lineFirstChernClass_eq_zero_of_isOfFinAddOrder [Finite κ]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hC : Pairwise (Disjoint on fun i ↦ range (C i).toFun)) (hZ : Z ⊆ ⋃ i, range (C i).toFun)
    (hZc : IsClosed Z)
    (hpos : ∀ (σ : C(𝔻, X)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → X, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) →
          0 < limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ)
    {β : closedForms I X 2} (hβ : SmoothTwoForm.Tames β.val J)
    (hL : IsOfFinAddOrder (lineFirstChernClass ℂ L (finrank_self ℂ))) :
    Z = ∅ ∧ lineFirstChernClass ℂ L (finrank_self ℂ) = 0 := by
  obtain ⟨c, hc, hcZ⟩ :=
    h.exists_mem_embeddedCurveConfigurations_biUnion_support_eq hE hC hZ hZc hpos
  set PD := ((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
  have hA : IsOfFinAddOrder (PD (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
      (lineFirstChernClass ℂ L (finrank_self ℂ)))) :=
    PD.toLinearMap.toAddMonoidHom.isOfFinAddOrder
      ((TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2).toAddMonoidHom.isOfFinAddOrder hL)
  have hA₀ : PD (TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) 2
      (lineFirstChernClass ℂ L (finrank_self ℂ))) = 0 := by
    by_contra hne
    rw [embeddedCurveConfigurations_eq_empty_of_isOfFinAddOrder hβ hA hne] at hc
    exact hc
  rw [hA₀, embeddedCurveConfigurations_zero hβ, mem_singleton_iff] at hc
  exact ⟨by simpa [hc] using hcZ.symm, by simpa using hA₀⟩

end IsSectionZeroChargeLimit

end TauCeti
