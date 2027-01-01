/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LowerExponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Surjective
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HolderEmbedding
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.ContMDiffSection

/-!
# Smooth sections in the Bessel-potential spaces `H^{s,p}`

Let `V` be a smooth real vector bundle of finite rank over a compact manifold `M` of dimension `n`,
and let `H^{s,p}` be the Bessel-potential spaces of distributional sections of `V`
(`TauCeti.SquareChartPartition.besselPotentialSpace`), for `1 < p < ∞`. A smooth section `u` of `V`
has a class in every `H^{s,p}` (`TauCeti.SquareChartPartition.besselPotentialOfContMDiffSection`),
and for `p = 2` this is its class in the Sobolev space `H^s`. These classes determine the section
and are dense (`besselPotentialOfContMDiffSection_injective`,
`denseRange_besselPotentialOfContMDiffSection`), so that continuous linear maps on `H^{s,p}` are
determined by their values on them (`clm_ext_of_forall_besselPotentialOfContMDiffSection`). The
inclusions and embeddings between the spaces `H^{s,p}` fix them
(`besselPotentialExponentInclusion_besselPotentialOfContMDiffSection`,
`besselPotentialSobolevEmbedding_besselPotentialOfContMDiffSection`). This file collects the
inequalities between the norms of these classes that are used to improve the regularity of families
of solutions of nonlinear elliptic equations.

* **Change of the exponent.** If `2 ≤ p`, then `‖u‖_{H^s} ≤ C ‖u‖_{H^{s,p}}`
  (`TauCeti.SquareChartPartition.exists_norm_ofContMDiffSection_le`). Conversely
  `‖u‖_{H^{s,p}} ≤ C ‖u‖_{H^(s + δ)}` for `1 / p = 1 / 2 - δ / n`
  (`TauCeti.SquareChartPartition.exists_norm_besselPotentialOfContMDiffSection_le`).
* **Pointwise bounds.** `V` carries no metric, and the pointwise bounds on sections are expressed by
  compact subsets `K` of its total space. The sections with values in `K` are bounded in
  `H^{0,p} = Lᵖ`
  (`TauCeti.SquareChartPartition.exists_norm_besselPotentialOfContMDiffSection_zero_le`).
  Conversely, by the Sobolev embedding, a family of sections which is bounded in `H^{k,p}` with
  `k p > n` takes its values in a compact set
  (`exists_isCompact_forall_mem_of_norm_besselPotentialOfContMDiffSection_le`).
* **Components.** For the square chart partition of a finite bundle atlas, the components of the
  class of a smooth section in `H^s` are Schwartz functions, its localizations as a test section
  (`TauCeti.FiniteBundleAtlas.val_ofContMDiffSection_dualDensitySquareChartPartition`).
* **Products.** The bounded bilinear map on `H^{s,p}`, `s p > n`, induced by a smooth fibrewise
  bilinear map is that map on smooth sections
  (`besselPotentialBilinOfFinrankLtL_besselPotentialOfContMDiffSection`).

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, §6 (the spaces `H^{s,p}` and their
  embeddings).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace TauCeti

namespace SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

/-- **Smooth sections in `H^{s,p}`.** Let `1 < p < ∞`. The linear map sending a smooth section of
`V` to the element of the Bessel-potential space `H^{s,p}` representing its distributional section.
For `p = 2` it is `TauCeti.SquareChartPartition.ofContMDiffSection`
(`besselPotentialSpaceTwoEquivSobolevSpace_besselPotentialOfContMDiffSection`). -/
def besselPotentialOfContMDiffSection : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] B.besselPotentialSpace s p where
  toFun u := B.ofMemBesselPotential (B.memBesselPotential_ofSection s hp hp_top u)
  map_add' u v := B.besselPotentialToDistribution_injective <| by
    simp only [besselPotentialToDistribution_ofMemBesselPotential, map_add]
    exact BundleDistribution.ofSection_add
      (u.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
      (v.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
  map_smul' a u := B.besselPotentialToDistribution_injective <| by simp

/-- A smooth section in `H^{s,p}` represents its distributional section. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialOfContMDiffSection
    (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialToDistribution s p (B.besselPotentialOfContMDiffSection s hp hp_top u) =
      BundleDistribution.ofSection 𝓘(ℝ, E) F u :=
  B.besselPotentialToDistribution_ofMemBesselPotential _

/-- The element of `H^{s,p}` representing the distributional section of a smooth section is its
class. -/
@[simp]
theorem ofMemBesselPotential_eq_besselPotentialOfContMDiffSection (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    (h : B.MemBesselPotential s p (BundleDistribution.ofSection 𝓘(ℝ, E) F u)) :
    B.ofMemBesselPotential h = B.besselPotentialOfContMDiffSection s hp hp_top u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- Distinct smooth sections have distinct classes in `H^{s,p}`. -/
theorem besselPotentialOfContMDiffSection_injective :
    Function.Injective (B.besselPotentialOfContMDiffSection s hp hp_top) := fun u v h ↦ by
  have heq :
      BundleDistribution.ofSection 𝓘(ℝ, E) F u = BundleDistribution.ofSection 𝓘(ℝ, E) F v := by
    simpa using congrArg (B.besselPotentialToDistribution s p) h
  ext x
  exact congrFun (BundleDistribution.ofSection_injective_of_continuous
    u.contMDiff.continuous v.contMDiff.continuous heq) x

/-- **Density of smooth sections.** Let `1 < p < ∞`. The classes of smooth sections are dense in
`H^{s,p}`: the reconstructions of Schwartz tuples, which are dense, are smooth sections. -/
theorem denseRange_besselPotentialOfContMDiffSection :
    DenseRange (B.besselPotentialOfContMDiffSection s hp hp_top) :=
  (B.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM s hp hp_top).mono <| by
    rintro _ ⟨f, rfl⟩
    obtain ⟨u, hu⟩ := B.exists_contMDiffSection_reconstruction_schwartzMap f
    refine ⟨u, B.besselPotentialToDistribution_injective ?_⟩
    simpa only [besselPotentialToDistribution_besselPotentialOfContMDiffSection,
      besselPotentialReconstruction_toBesselPotentialSpaceCLM,
      besselPotentialToDistribution_ofMemBesselPotential] using hu.symm

variable {s}

/-- **Extensionality by smooth sections.** Let `1 < p < ∞`. Two continuous linear maps on `H^{s,p}`,
with values in a Hausdorff space, are equal if they agree on smooth sections, since these are
dense. -/
theorem clm_ext_of_forall_besselPotentialOfContMDiffSection {X : Type*} [TopologicalSpace X]
    [T2Space X] [AddCommMonoid X] [Module ℝ X] {S T : B.besselPotentialSpace s p →L[ℝ] X}
    (h : ∀ u, S (B.besselPotentialOfContMDiffSection s hp hp_top u) =
      T (B.besselPotentialOfContMDiffSection s hp hp_top u)) : S = T :=
  DFunLike.coe_injective <| (B.denseRange_besselPotentialOfContMDiffSection s hp hp_top).equalizer
    S.continuous T.continuous (funext h)

/-- Lowering the order does not change a smooth section. -/
@[simp]
theorem besselPotentialInclusion_besselPotentialOfContMDiffSection {r : ℝ} (h : r ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialInclusion h (B.besselPotentialOfContMDiffSection s hp hp_top u) =
      B.besselPotentialOfContMDiffSection r hp hp_top u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- Lowering the exponent does not change a smooth section. -/
@[simp]
theorem besselPotentialExponentInclusion_besselPotentialOfContMDiffSection {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) (hqp : q ≤ p) (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialExponentInclusion s hq hp_top hqp
        (B.besselPotentialOfContMDiffSection s hp hp_top u) =
      B.besselPotentialOfContMDiffSection s hq (ne_top_of_le_ne_top hp_top hqp) u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The Sobolev embedding `H^{s + δ,p} ⊆ H^{s,q}` does not change a smooth section. -/
@[simp]
theorem besselPotentialSobolevEmbedding_besselPotentialOfContMDiffSection {p q : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] {δ : ℝ} (hδ : 0 < δ) (hp : 1 < p)
    (hq : 1 < (q : ℝ≥0∞)) (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - δ / finrank ℝ E)
    (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialSobolevEmbedding s hδ hp hpq
        (B.besselPotentialOfContMDiffSection (s + δ) (by exact_mod_cast hp) ENNReal.coe_ne_top u) =
      B.besselPotentialOfContMDiffSection s hq ENNReal.coe_ne_top u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- For `p = 2` the class of a smooth section in `H^{s,2}` is its class in `H^s`. -/
@[simp]
theorem besselPotentialSpaceTwoEquivSobolevSpace_besselPotentialOfContMDiffSection
    (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.besselPotentialSpaceTwoEquivSobolevSpace s
        (B.besselPotentialOfContMDiffSection s ENNReal.one_lt_two ENNReal.ofNat_ne_top u) =
      B.ofContMDiffSection s u :=
  B.toDistribution_injective s (by simp)

variable (s) in
/-- The components in `H^s` of a smooth section `u` of `V`, for the square chart partition of the
dual-density bundle of a finite bundle atlas `A` of `V`, are the Schwartz functions
`A.ofSectionLocalization ρ hρ i j u`. -/
@[simp]
theorem _root_.TauCeti.FiniteBundleAtlas.val_ofContMDiffSection_dualDensitySquareChartPartition
    (A : FiniteBundleAtlas E M F V) (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ)
    (hρ : ρ.IsSubordinate A.dom) (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    (m : Fin A.n × Fin (finrank ℝ (F →L[ℝ] ℝ))) :
    ((A.dualDensitySquareChartPartition ρ hρ).ofContMDiffSection s u).val m =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (A.ofSectionLocalization ρ hρ m.1 m.2
        (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V u)) := by
  have h : (A.dualDensitySquareChartPartition ρ hρ).ofContMDiffSection s u =
      (A.dualDensitySquareChartPartition ρ hρ).besselPotentialSpaceTwoEquivSobolevSpace s
        (A.bundleTestToBesselPotentialSpace ρ hρ s 2 (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V u)) :=
    toDistribution_injective _ s (by simp)
  rw [h, besselPotentialSpaceTwoEquivSobolevSpace_apply,
    FiniteBundleAtlas.bundleTestToBesselPotentialSpace_apply]

/-- **Lowering the exponent.** Let `2 ≤ p < ∞`. The `H^s` norm of a smooth section is at most a
constant multiple of its `H^{s,p}` norm. -/
theorem exists_norm_ofContMDiffSection_le (hp₂ : 2 ≤ p) :
    ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      ‖B.ofContMDiffSection s u‖ ≤ C * ‖B.besselPotentialOfContMDiffSection s hp hp_top u‖ := by
  let T := (B.besselPotentialSpaceTwoEquivSobolevSpace s).toContinuousLinearMap ∘L
    B.besselPotentialExponentInclusion s ENNReal.one_lt_two hp_top hp₂
  refine ⟨‖T‖, T.opNorm_nonneg, fun u ↦ ?_⟩
  have hT : T (B.besselPotentialOfContMDiffSection s hp hp_top u) = B.ofContMDiffSection s u := by
    simp [T]
  exact hT ▸ T.le_opNorm _

/-- **Raising the exponent.** Let `2 ≤ q < ∞` and `1 / q = 1 / 2 - δ / n` with `δ ≥ 0`, where `n` is
the dimension of `M`. The `H^{s,q}` norm of a smooth section is at most a constant multiple of its
`H^(s + δ)` norm. -/
theorem exists_norm_besselPotentialOfContMDiffSection_le {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : 1 < (q : ℝ≥0∞)) {δ t : ℝ} (hδ : 0 ≤ δ) (hqδ : (q : ℝ)⁻¹ = 2⁻¹ - δ / finrank ℝ E)
    (hst : s + δ = t) :
    ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      ‖B.besselPotentialOfContMDiffSection s hq ENNReal.coe_ne_top u‖ ≤
        C * ‖B.ofContMDiffSection t u‖ := by
  -- The spaces `H^t` and `H^{t,2}` have equivalent norms.
  have h : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)), p = 2 →
      ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
        ‖B.besselPotentialOfContMDiffSection t hp hp_top u‖ ≤
          C * ‖B.ofContMDiffSection t u‖ := by
    rintro _ _ hp hp_top rfl
    let e := (B.besselPotentialSpaceTwoEquivSobolevSpace t).symm.toContinuousLinearMap
    refine ⟨‖e‖, e.opNorm_nonneg, fun u ↦ ?_⟩
    have he : e (B.ofContMDiffSection t u) =
        B.besselPotentialOfContMDiffSection t hp hp_top u :=
      (B.besselPotentialSpaceTwoEquivSobolevSpace t).symm_apply_eq.2 (by simp)
    exact he ▸ e.le_opNorm _
  obtain rfl | hδ := hδ.eq_or_lt
  · have hq₂ : (q : ℝ≥0∞) = 2 := by
      have : (q : ℝ) = 2 := by simpa using hqδ
      exact_mod_cast this
    obtain rfl : s = t := by simpa using hst
    exact h hq ENNReal.coe_ne_top hq₂
  subst hst
  have h₂ : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := ENNReal.coe_ofNat 2
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨h₂ ▸ one_le_two⟩
  let T := B.besselPotentialSobolevEmbedding s (p := 2) (q := q) hδ one_lt_two (by simpa using hqδ)
  obtain ⟨C, hC, h⟩ := h (h₂ ▸ ENNReal.one_lt_two) ENNReal.coe_ne_top h₂
  refine ⟨‖T‖ * C, mul_nonneg T.opNorm_nonneg hC, fun u ↦ ?_⟩
  rw [← B.besselPotentialSobolevEmbedding_besselPotentialOfContMDiffSection hδ one_lt_two hq
    (by simpa using hqδ), mul_assoc]
  exact T.le_opNorm_of_le (h u)

/-- **Sections with values in a compact set are bounded in `H^{0,p} = Lᵖ`.** Let `1 < p < ∞` and
let `K` be a compact subset of the total space of `V`. The smooth sections of `V` with values in `K`
form a bounded subset of `H^{0,p}`. -/
theorem exists_norm_besselPotentialOfContMDiffSection_zero_le {K : Set (TotalSpace F V)}
    (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯, (∀ x, TotalSpace.mk' F x (u x) ∈ K) →
      ‖B.besselPotentialOfContMDiffSection 0 hp hp_top u‖ ≤ C := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  obtain ⟨δ, hδ, hK⟩ := A.exists_forall_norm_coord_le hK
  obtain ⟨C, hC, h⟩ := SobolevSection.exists_forall_norm_ofContMDiffSection_zero_le A volume p
  let T := SobolevSection.toBesselPotentialSpace (A := A) (k := 0) B hp hp_top
  refine ⟨‖T‖ * (C * δ), by positivity, fun u huK ↦ ?_⟩
  set w := SobolevSection.ofContMDiffSection A volume p 0
    ⟨u, u.contMDiff.of_le (by exact_mod_cast le_top)⟩
  have hw : T w = B.besselPotentialOfContMDiffSection ((0 : ℕ) : ℝ) hp hp_top u :=
    B.besselPotentialToDistribution_injective <| by
      rw [SobolevSection.besselPotentialToDistribution_toBesselPotentialSpace,
        besselPotentialToDistribution_besselPotentialOfContMDiffSection]
      exact SobolevSection.toBundleDistribution_ofContMDiffSection A volume p 0 _
  have h₀ : ∀ {s : ℝ}, s = ((0 : ℕ) : ℝ) → ‖B.besselPotentialOfContMDiffSection s hp hp_top u‖ ≤
      ‖T‖ * (C * δ) := by
    rintro _ rfl
    exact hw ▸ T.le_opNorm_of_le (h _ hδ (hK u huK))
  exact h₀ Nat.cast_zero.symm

/-- **`H^{k,p}`-bounded sections take values in a compact set.** Let `1 < p < ∞` and let `k` be a
natural number with `k p > n`, where `n` is the dimension of `M`. For every `R` there is a compact
subset of the total space of `V` which contains the values of all smooth sections of `V` whose
`H^{k,p}` norm is at most `R`. -/
theorem exists_isCompact_forall_mem_of_norm_besselPotentialOfContMDiffSection_le {k : ℕ}
    (hkp : (finrank ℝ E : ℝ≥0∞) < k * p) (R : ℝ) :
    ∃ K : Set (TotalSpace F V), IsCompact K ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      ‖B.besselPotentialOfContMDiffSection k hp hp_top u‖ ≤ R →
        ∀ x, TotalSpace.mk' F x (u x) ∈ K := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  have hc : SobolevSection.HasContinuousRepresentatives A volume p k :=
    .of_finrank_lt_mul hp hkp
  let e := SobolevSection.toBesselPotentialSpaceEquiv (A := A) (k := k) B hp hp_top
  -- The readings in chart `i`, on the closure of its image, as an operator on `H^{k,p}(V)`.
  let T (i : Fin A.n) := SobolevSection.coordRestrictL hc i
    (A.closure_image_subset_target_inter_preimage_baseSet i) ∘L e.symm.toContinuousLinearMap
  obtain ⟨K, hK, hKu⟩ := A.exists_isCompact_forall_mem_of_norm_coord_le fun i ↦ ‖T i‖ * R
  refine ⟨K, hK, fun u huR ↦ hKu u fun i y hy ↦ ?_⟩
  let u' : Cₛ^k⟮𝓘(ℝ, E); F, V⟯ := ⟨u, u.contMDiff.of_le (by exact_mod_cast le_top)⟩
  have hw : e.symm (B.besselPotentialOfContMDiffSection k hp hp_top u) =
      SobolevSection.ofContMDiffSection A volume p k u' :=
    SobolevSection.toBundleDistribution_injective <| by
      rw [SobolevSection.toBundleDistribution_toBesselPotentialSpaceEquiv_symm,
        besselPotentialToDistribution_besselPotentialOfContMDiffSection]
      exact (SobolevSection.toBundleDistribution_ofContMDiffSection A volume p k u').symm
  have hT : T i (B.besselPotentialOfContMDiffSection k hp hp_top u) ⟨y, subset_closure hy⟩ =
      A.coord i u y := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hw,
      SobolevSection.coordRestrictL_apply, SobolevSection.toSection_ofContMDiffSection,
      ContMDiffSection.coeFn_mk]
  rw [← hT]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans ((T i).le_opNorm_of_le huR)

/-- On smooth sections the bilinear map `H^{s,p}(V) × H^{s,p}(V') → H^{s,p}(W)`, `s p > n`, induced
by a smooth fibrewise bilinear map `Q` is given by `Q` fibrewise. -/
@[simp]
theorem besselPotentialBilinOfFinrankLtL_besselPotentialOfContMDiffSection
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
    [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']
    [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, E)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] {κ' κ₂ : Type*} [Fintype κ'] [Fintype κ₂]
    (B' : SquareChartPartition κ' 𝓘(ℝ, E) (F' →L[ℝ] ℝ)
      (fun x ↦ V' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (B₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (Q : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F' →L[ℝ] G, fun x ↦ V x →L[ℝ] V' x →L[ℝ] W x⟯)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 1 < q) (hsq : (finrank ℝ E : ℝ) < s * q)
    (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯) :
    B.besselPotentialBilinOfFinrankLtL B' B₂ Q hq hsq
        (B.besselPotentialOfContMDiffSection s (by exact_mod_cast hq) ENNReal.coe_ne_top u)
        (B'.besselPotentialOfContMDiffSection s (by exact_mod_cast hq) ENNReal.coe_ne_top v) =
      B₂.besselPotentialOfContMDiffSection s (by exact_mod_cast hq) ENNReal.coe_ne_top
        ((Q.clmApply u).clmApply v) := by
  refine B₂.besselPotentialToDistribution_injective ?_
  rw [besselPotentialToDistribution_besselPotentialBilinOfFinrankLtL B B' B₂ Q hq hsq
    (u.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
    (v.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E))
    (B.besselPotentialToDistribution_besselPotentialOfContMDiffSection s _ _ u)
    (B'.besselPotentialToDistribution_besselPotentialOfContMDiffSection s _ _ v),
    besselPotentialToDistribution_besselPotentialOfContMDiffSection]
  congr 1
  ext x
  simp

end SquareChartPartition

end TauCeti
