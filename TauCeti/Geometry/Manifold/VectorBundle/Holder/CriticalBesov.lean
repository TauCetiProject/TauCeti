/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.BesselPotential
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.ContDiff
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# The critical embedding of the Besov spaces of sections into `C^k` sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre over a compact
manifold without boundary of dimension `n`. Let `B` be a square chart partition of the dual-density
bundle `V →L |Λ|`, which defines the Besov spaces `B^s_{p,q}(V)` of distributional sections of `V`
(`TauCeti.SquareChartPartition.besovSpace`), and let `A` be a finite bundle atlas of `V`, which
defines the Hölder spaces `C^{k,α}(V)` of sections (`TauCeti.HolderSection`). For every real order
`s` and `1 ≤ p ≤ ∞` with

`k ≤ s - n / p`,

the elements of `B^s_{p,1}(V)` are sections of class `C^k`, and sending an element to its section is
a bounded operator (`TauCeti.SquareChartPartition.besovToHolderSectionExponentZero`) into
`C^{k,0}(V)`, the space of `C^k` sections with a norm equivalent to the `C^k` norm
(`TauCeti.FiniteBundleAtlas.memHolderSection_exponent_zero_iff_contMDiff`). For `p = ∞`, `n / p` is
read as `0`.

This is the borderline case `α = 0` of the Hölder embeddings `B^s_{p,q}(V) ⊆ C^{k,α}(V)`,
`k + α ≤ s - n / p`, which hold for `0 < α < 1` and every `q`
(`TauCeti.SquareChartPartition.besovToHolderSection`). In particular
`B^{k + n / p}_{p,1}(V) ⊆ C^k(V)`.

* **Characterization.** The section of an element is the only continuous section with the
  represented distributional section
  (`TauCeti.SquareChartPartition.toSection_besovToHolderSectionExponentZero_eq_of_ofSection_eq`).
  So it does not depend on `k`, `A`, `B` or the bump function of the Littlewood–Paley partition, and
  it agrees with the section of the Hölder embedding where that is defined
  (`TauCeti.SquareChartPartition.inclusionL_besovToHolderSection_exponent_zero`).
* **Local form.** A distributional section which is `B^s_{p,1}` near every point is the
  distributional section of a `C^k` section
  (`TauCeti.BundleDistribution.exists_contMDiff_ofSection_eq_of_forall_isLocallyMemBesovAt`).
* **Compactness above the critical order.** For `k < s - n / p` the operator is compact
  (`TauCeti.SquareChartPartition.isCompactOperator_besovToHolderSectionExponentZero`).

The Bernstein embedding reduces the statement to `B^k_{∞,1}(V)`. The localizations of an element of
this space are bounded `C^k` functions, by the Euclidean embedding `B^k_{∞,1} ⊆ C^k_b`
(`TauCeti.BesovSpace.toCkHolderSpaceExponentZero`), and they reassemble to a `C^k` section
(`TauCeti.FiniteBundleAtlas.exists_contMDiff_ofSection_eq_of_localization_eq`). The operator is
bounded by the closed graph theorem, since evaluation of the represented distributional sections at
a test is continuous on both spaces.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, Theorem 6.5.1
  (the embeddings of Besov spaces on `ℝⁿ`).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.7.1 (the embedding
  `B^{k + n / p}_{p,1} ⊆ C^k` on `ℝⁿ`).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]

namespace SquareChartPartition

variable {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)}
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **Distributional sections in `B^s_{p,1}(V)` are `C^k` sections.** For `k ≤ s - n / p`, where `n`
is the dimension of the compact manifold `M`, a distributional section of `V` which lies in
`B^s_{p,1}(V)` is the distributional section of a section of class `C^k`. -/
theorem MemBesov.exists_contMDiff_ofSection_eq [CompactSpace M]
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : B.MemBesov φ s p 1 T)
    (h : k ≤ s - finrank ℝ E / p.toReal) :
    ∃ v : ∀ x, V x, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k
      (fun x ↦ TotalSpace.mk' F x (v x)) ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F v = T := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  -- The localizations of `T` are `B^s_{p,1}`, so they are bounded `C^k` functions `gᵢⱼ`.
  have hP := (B.memBesov_iff_memBesov φ (A.dualDensitySquareChartPartition ρ hρ)).1 hT
  choose g hg using fun i j ↦ (hP.localization i j).exists_ckHolderSpace_exponent_zero_eq h
  exact A.exists_contMDiff_ofSection_eq_of_localization_eq ρ hρ (n := k)
    (g := fun i j ↦ (g i j).toBoundedContinuousFunction) (fun i j ↦ (hg i j).symm)
    fun i j ↦ by
      rw [CkHolderSpace.coe_toBoundedContinuousFunction]
      exact (g i j).contDiff

end SquareChartPartition

/-- **Locally `B^s_{p,1}` distributional sections are `C^k` sections.** For `k ≤ s - n / p`, a
distributional section of `V` over a compact manifold of dimension `n` which is `B^s_{p,1}` near
every point is the distributional section of a section of class `C^k`. -/
theorem BundleDistribution.exists_contMDiff_ofSection_eq_of_forall_isLocallyMemBesovAt
    [CompactSpace M] {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : ∀ x, BundleTest.IsLocallyMemBesovAt φ s p 1 T x)
    (h : k ≤ s - finrank ℝ E / p.toReal) :
    ∃ v : ∀ x, V x, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k
      (fun x ↦ TotalSpace.mk' F x (v x)) ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F v = T := by
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (M := M) (F := F →L[ℝ] ℝ)
    (V := fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  exact ((C.memBesov_iff_forall_isLocallyMemBesovAt φ).2 hT).exists_contMDiff_ofSection_eq h

namespace SquareChartPartition

variable (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (φ : ContDiffBump (0 : E)) (A : FiniteBundleAtlas E M F V)
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

private theorem exists_toBundleDistribution_eq (h : k ≤ s - finrank ℝ E / p.toReal)
    (u : B.besovSpace φ s p 1) : ∃ w : HolderSection A k 0,
      HolderSection.toBundleDistribution A k 0 w = B.besovToDistribution φ s p 1 u := by
  have := A.compactSpace
  obtain ⟨v, hv, hvu⟩ := (B.memBesov_besovToDistribution φ u).exists_contMDiff_ofSection_eq h
  exact ⟨.ofSection v ((A.memHolderSection_exponent_zero_iff_contMDiff (n := ∞)
    (by exact_mod_cast le_top)).2 hv), by
      rw [HolderSection.toBundleDistribution_apply, HolderSection.toSection_ofSection, hvu]⟩

variable (k) in
/-- **The critical embedding `B^s_{p,1}(V) ⊆ C^k(V)`.** For `k ≤ s - n / p`, where `n` is the
dimension of `M`, the bounded operator sending an element of the Besov space `B^s_{p,1}(V)` to the
`C^k` section with the same distributional section
(`TauCeti.SquareChartPartition.toBundleDistribution_besovToHolderSectionExponentZero`). The space of
`C^k` sections is `HolderSection A k 0`, whose norm is equivalent to the `C^k` norm. -/
def besovToHolderSectionExponentZero (h : k ≤ s - finrank ℝ E / p.toReal) :
    B.besovSpace φ s p 1 →L[ℝ] HolderSection A k 0 :=
  have hf := B.exists_toBundleDistribution_eq φ A h
  let L : B.besovSpace φ s p 1 →ₗ[ℝ] HolderSection A k 0 :=
    { toFun u := (hf u).choose
      map_add' u v := HolderSection.toBundleDistribution_injective <| by
        rw [(hf _).choose_spec, map_add, map_add, (hf u).choose_spec, (hf v).choose_spec]
      map_smul' c u := HolderSection.toBundleDistribution_injective <| by
        rw [(hf _).choose_spec, map_smul, map_smul, (hf u).choose_spec, RingHom.id_apply] }
  { toLinearMap := L
    cont := L.continuous_of_injective_comp_eq
      (continuous_pi (B.continuous_besovToDistribution_apply φ s p 1))
      (continuous_pi HolderSection.continuous_toBundleDistribution_apply)
      (DFunLike.coe_injective.comp HolderSection.toBundleDistribution_injective)
      fun u ↦ congrArg DFunLike.coe (hf u).choose_spec }

section

variable {h : k ≤ s - finrank ℝ E / p.toReal}

/-- The critical embedding of `B^s_{p,1}(V)` does not change the represented distributional
section. -/
@[simp]
theorem toBundleDistribution_besovToHolderSectionExponentZero (u : B.besovSpace φ s p 1) :
    HolderSection.toBundleDistribution A k 0 (B.besovToHolderSectionExponentZero φ A k h u) =
      B.besovToDistribution φ s p 1 u :=
  (B.exists_toBundleDistribution_eq φ A h u).choose_spec

/-- The `C^k` section of an element of `B^s_{p,1}(V)` has the represented distributional section. -/
@[simp]
theorem ofSection_toSection_besovToHolderSectionExponentZero (u : B.besovSpace φ s p 1) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F
        (HolderSection.toSection (B.besovToHolderSectionExponentZero φ A k h u)) =
      B.besovToDistribution φ s p 1 u := by
  rw [← HolderSection.toBundleDistribution_apply,
    toBundleDistribution_besovToHolderSectionExponentZero]

/-- The section of an element of `B^s_{p,1}(V)` is of class `C^k`. -/
theorem contMDiff_toSection_besovToHolderSectionExponentZero (u : B.besovSpace φ s p 1) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x
      (HolderSection.toSection (B.besovToHolderSectionExponentZero φ A k h u) x) :=
  (A.memHolderSection_exponent_zero_iff_contMDiff (n := ∞) (by exact_mod_cast le_top)).1
    (FiniteBundleAtlas.memHolderSection_toSection _)

/-- `besovToHolderSectionExponentZero` sends `u` to `w` exactly when `w` has the distributional
section represented by `u`. -/
theorem besovToHolderSectionExponentZero_eq_iff {u : B.besovSpace φ s p 1}
    {w : HolderSection A k 0} :
    B.besovToHolderSectionExponentZero φ A k h u = w ↔
      HolderSection.toBundleDistribution A k 0 w = B.besovToDistribution φ s p 1 u := by
  rw [← toBundleDistribution_besovToHolderSectionExponentZero (h := h),
    HolderSection.toBundleDistribution_injective.eq_iff, eq_comm]

/-- The section of `u ∈ B^s_{p,1}(V)` is the only continuous section with the distributional section
represented by `u`. -/
theorem toSection_besovToHolderSectionExponentZero_eq_of_ofSection_eq {u : B.besovSpace φ s p 1}
    {v : ∀ x, V x} (hv : Continuous fun x ↦ TotalSpace.mk' F x (v x))
    (huv : BundleDistribution.ofSection 𝓘(ℝ, E) F v = B.besovToDistribution φ s p 1 u) :
    HolderSection.toSection (B.besovToHolderSectionExponentZero φ A k h u) = v :=
  BundleDistribution.ofSection_injective_of_continuous (HolderSection.continuous_toSection _) hv
    ((B.ofSection_toSection_besovToHolderSectionExponentZero φ A u).trans huv.symm)

/-- The critical embedding of `B^s_{p,1}(V)` is injective. -/
theorem besovToHolderSectionExponentZero_injective :
    Function.Injective (B.besovToHolderSectionExponentZero φ A k h) := fun u v huv ↦
  B.besovToDistribution_injective φ <| by
    rw [← toBundleDistribution_besovToHolderSectionExponentZero (h := h), huv,
      toBundleDistribution_besovToHolderSectionExponentZero]

/-- The critical embeddings are compatible with the inclusions `B^s_{p,1}(V) ⊆ B^{s'}_{p,1}(V)`. -/
@[simp]
theorem besovToHolderSectionExponentZero_besovInclusion {s' : ℝ} (hs : s' ≤ s)
    {h' : k ≤ s' - finrank ℝ E / p.toReal} (u : B.besovSpace φ s p 1) :
    B.besovToHolderSectionExponentZero φ A k h' (B.besovInclusion φ p hs le_rfl u) =
      B.besovToHolderSectionExponentZero φ A k (h'.trans (sub_le_sub_right hs _)) u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The critical embeddings are compatible with the Bernstein embeddings
`B^s_{p,1}(V) ⊆ B^{s - n (1/p - 1/r)}_{r,1}(V)`, `p ≤ r`. -/
@[simp]
theorem besovToHolderSectionExponentZero_besovInclusionOfExponentLE {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hpr : p ≤ r)
    {h' : k ≤ s - finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹) - finrank ℝ E / r.toReal}
    (u : B.besovSpace φ s p 1) :
    B.besovToHolderSectionExponentZero φ A k h' (B.besovInclusionOfExponentLE φ 1 hpr u) =
      B.besovToHolderSectionExponentZero φ A k (h'.trans_eq (by ring)) u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The critical embeddings do not depend on the square chart partition: they are compatible with
the identification of the Besov spaces of two partitions. -/
@[simp]
theorem besovToHolderSectionExponentZero_besovSpaceCongr {ν : Type*} [Fintype ν]
    (B' : SquareChartPartition ν 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)) (u : B.besovSpace φ s p 1) :
    B'.besovToHolderSectionExponentZero φ A k h (B.besovSpaceCongr φ s p 1 B' u) =
      B.besovToHolderSectionExponentZero φ A k h u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The critical embeddings do not depend on the bump function of the Littlewood–Paley
partition. -/
@[simp]
theorem besovToHolderSectionExponentZero_besovBumpEquiv (φ' : ContDiffBump (0 : E))
    (u : B.besovSpace φ s p 1) :
    B.besovToHolderSectionExponentZero φ' A k h (B.besovBumpEquiv φ s p 1 φ' u) =
      B.besovToHolderSectionExponentZero φ A k h u :=
  HolderSection.toBundleDistribution_injective (by simp)

/-- The section of an element of `B^s_{p,1}(V)` does not depend on the order `k`, nor on the finite
bundle atlas. -/
theorem toSection_besovToHolderSectionExponentZero_congr {A' : FiniteBundleAtlas E M F V} {k' : ℕ}
    {h' : k' ≤ s - finrank ℝ E / p.toReal} (u : B.besovSpace φ s p 1) :
    HolderSection.toSection (B.besovToHolderSectionExponentZero φ A k h u) =
      HolderSection.toSection (B.besovToHolderSectionExponentZero φ A' k' h' u) :=
  B.toSection_besovToHolderSectionExponentZero_eq_of_ofSection_eq φ A
    (HolderSection.continuous_toSection _)
    (B.ofSection_toSection_besovToHolderSectionExponentZero φ A' u)

/-- For `0 < α < 1` and `k + α ≤ s - n / p`, the Hölder embedding of `B^s_{p,q}(V)` into
`C^{k,α}(V)`, on elements of `B^s_{p,1}(V)` and followed by the inclusion in `C^k(V)`, is the
embedding of `B^s_{p,1}(V)` into `C^k(V)`. -/
@[simp]
theorem inclusionL_besovToHolderSection_exponent_zero {α : ℝ≥0} {hα0 : 0 < α} {hα1 : α < 1}
    {h' : k + α ≤ s - finrank ℝ E / p.toReal} (u : B.besovSpace φ s p 1) :
    HolderSection.inclusionL A (zero_le : 0 ≤ α) (B.besovToHolderSection φ A 1 k hα0 hα1 h' u) =
      B.besovToHolderSectionExponentZero φ A k ((le_add_of_nonneg_right α.coe_nonneg).trans h') u :=
  HolderSection.ext <| by
    rw [HolderSection.toSection_inclusionL]
    exact (B.toSection_besovToHolderSectionExponentZero_eq_of_ofSection_eq φ A
      (HolderSection.continuous_toSection _)
      (B.ofSection_toSection_besovToHolderSection φ A u)).symm

end

/-- **Compactness above the critical order.** For `k < s - n / p`, the embedding
`B^s_{p,1}(V) ⊆ C^k(V)` is a compact operator. -/
theorem isCompactOperator_besovToHolderSectionExponentZero (h : k < s - finrank ℝ E / p.toReal) :
    IsCompactOperator (B.besovToHolderSectionExponentZero φ A k h.le) := by
  -- Factor through `C^{k,α}(V)` for some `0 < α < 1` with `k + α ≤ s - n / p`.
  obtain ⟨α, hα0, hα⟩ := exists_between (lt_min one_pos (sub_pos.2 h))
  lift α to ℝ≥0 using hα0.le
  have hα1 : α < 1 := NNReal.coe_lt_one.1 (hα.trans_le (min_le_left _ _))
  have hα' : k + (α : ℝ) ≤ s - finrank ℝ E / p.toReal := by
    linarith [hα.trans_le (min_le_right _ _)]
  convert B.isCompactOperator_inclusionL_comp_besovToHolderSection φ A (q := 1)
    (NNReal.coe_pos.1 hα0) hα1 hα' (NNReal.coe_pos.1 hα0) using 1
  ext1 u
  simp

/-- The critical embedding of `B^s_{p,1}(V)` does not change a smooth section. -/
@[simp]
theorem besovToHolderSectionExponentZero_besovOfContMDiffSection
    {h : k ≤ s - finrank ℝ E / p.toReal} (v : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besovToHolderSectionExponentZero φ A k h (B.besovOfContMDiffSection φ s p 1 v) =
      HolderSection.ofContMDiffSection A (by simp) zero_le_one v :=
  (B.besovToHolderSectionExponentZero_eq_iff φ A).2 <| by
    rw [HolderSection.toBundleDistribution_apply, HolderSection.toSection_ofContMDiffSection,
      besovToDistribution_besovOfContMDiffSection]

/-- **Check.** In dimension `3` the space `B^{3/2}_{2,1}(V)` embeds in the continuous sections of
`V`, at the critical order `3/2 = 0 + 3/2`, which the Hölder embeddings do not reach. -/
example (hE : finrank ℝ E = 3) :
    ∃ T : B.besovSpace φ (3 / 2) 2 1 →L[ℝ] HolderSection A 0 0,
      ∀ u, HolderSection.toBundleDistribution A 0 0 (T u) =
        B.besovToDistribution φ (3 / 2) 2 1 u :=
  ⟨B.besovToHolderSectionExponentZero φ A 0 (by rw [hE]; norm_num),
    B.toBundleDistribution_besovToHolderSectionExponentZero φ A⟩

end SquareChartPartition

end TauCeti
