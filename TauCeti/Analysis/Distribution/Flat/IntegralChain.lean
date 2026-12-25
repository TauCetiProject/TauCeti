/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
public import TauCeti.Analysis.Distribution.Mass.Measure
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Series

/-!
# Integral flat chains and the integral flat norms

Let `Ω` be an open subset of a finite-dimensional real inner product space `V`. A **locally
integral flat `k`-chain** on `Ω` (`Distribution.locallyIntegralFlatChains`) is a current
`T = A + ∂B` with `A` and `B` integer-rectifiable currents on `Ω` of degrees `k` and `k + 1`. It is
an **integral flat chain supported in `K`** (`Distribution.integralFlatChainsIn`) when `A` and `B`
can be chosen of finite mass with supports in `K`, and an **integral flat chain**
(`Distribution.integralFlatChains`) when this holds for some compact `K ⊆ Ω`. These are additive
subgroups of the real currents, closed under the boundary since `∂(A + ∂B) = 0 + ∂A`, and they
contain the locally integral currents, the compactly supported integral currents and the integral
currents supported in `K` respectively.

The **integral flat mass with supports in `K`** (`ContinuousLinearMap.integralFlatMass`) is

`F_K(T) = inf {M(A) + M(B) : T = A + ∂B, A and B integer-rectifiable with supports in K}`,

finite exactly on the integral flat chains supported in `K`. For a set `W` the **local
integral flat mass** (`ContinuousLinearMap.localIntegralFlatMass`) is

`F_W^loc(T) = inf {‖A‖(W) + ‖B‖(W) : T = A + ∂B, A and B integer-rectifiable}`,

with `‖A‖` the mass measure. Both vanish at zero, are symmetric and subadditive, and do not
increase under the boundary; `F_K` decreases as `K` grows, `F_W^loc` increases with `W`, and
`F_W^loc ≤ F_K`. A test form `ω` supported in `W` satisfies
`|T(ω)| ≤ F_W^loc(T) max(sup ‖ω‖, sup ‖dω‖)`, so convergence for the local flat masses on all
compact subsets of `Ω` implies weak convergence, and `F_K(T) = 0` only for `T = 0`. On an integral
current, `F_K` is the infimum over decompositions into integral currents
(`Distribution.IsIntegralCurrent.integralFlatMass_eq_iInf`).

For a closed set `K`, the integral flat chains supported in `K` are **complete** for `F_K`
(`ContinuousLinearMap.exists_tendsto_integralFlatMass_sub_of_cauchy`). A series `∑ Uᵢ` with
`∑ F_K(Uᵢ) < ∞` is written `∑ (Aᵢ + ∂Bᵢ)` with `∑ (M(Aᵢ) + M(Bᵢ)) < ∞`; then `∑ Aᵢ` and `∑ Bᵢ`
converge to integer-rectifiable currents supported in `K`
(`Distribution.exists_isIntegerRectifiable_hasSum_of_tsum_mass_ne_top`), and the tails bound the
flat distance to the sum (`ContinuousLinearMap.exists_hasSum_tendsto_integralFlatMass_sum_sub`).

The masses are extended-valued. The mass and the pointwise form norm are those of
`Distribution.mass`, the comass for the inner product space `V`.

## Main declarations

* `Distribution.locallyIntegralFlatChains`, `Distribution.integralFlatChainsIn`,
  `Distribution.integralFlatChains`: the three groups of integral flat chains.
* `ContinuousLinearMap.integralFlatMass`, `ContinuousLinearMap.localIntegralFlatMass`: the
  integral flat mass with supports in `K` and the local integral flat mass on `W`.
* `ContinuousLinearMap.integralFlatMass_ne_top_iff`: `F_K` is finite exactly on the integral flat
  chains supported in `K`.
* `Distribution.IsIntegralCurrent.integralFlatMass_eq_iInf`: on an integral current, `F_K` uses
  decompositions into integral currents.
* `ContinuousLinearMap.enorm_apply_le_localIntegralFlatMass_mul`,
  `ContinuousLinearMap.enorm_apply_le_integralFlatMass_mul`: the test-form bounds.
* `ContinuousLinearMap.tendsto_apply_of_tendsto_localIntegralFlatMass`: local flat convergence
  implies weak convergence.
* `ContinuousLinearMap.exists_tendsto_integralFlatMass_sub_of_cauchy`: completeness.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.24 (integral flat chains and the flat norms `F_K`).
* A. Marchese and S. Stuvard, *On the structure of flat chains modulo p*, Adv. Calc. Var. **11**
  (2018), 309–323, §2.3, (2.2)–(2.3): integral flat chains and the flat norm in `ℝⁿ`.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2 and §3.
-/

public section

noncomputable section

open Set Filter TopologicalSpace TestFunction ContinuousLinearMap MeasureTheory Distribution
open scoped Distributions ENNReal Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

local notation "Cur" => 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ
local notation "Cur₁" => 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ

namespace Distribution

section Chains

variable (Ω k)

/-- The **locally integral flat `k`-chains** on `Ω`: the currents `A + ∂B` with `A` and `B`
integer-rectifiable currents on `Ω` of degrees `k` and `k + 1`. -/
def locallyIntegralFlatChains : AddSubgroup Cur where
  carrier := {T | ∃ (A : Cur) (B : Cur₁), IsIntegerRectifiable A ∧ IsIntegerRectifiable B ∧
    T = A + B ∘L extDerivCLM}
  zero_mem' := ⟨0, 0, isIntegerRectifiable_zero, isIntegerRectifiable_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
    exact ⟨A + A', B + B', hA.add hA', hB.add hB', by rw [add_comp]; abel⟩
  neg_mem' := by
    rintro _ ⟨A, B, hA, hB, rfl⟩
    exact ⟨-A, -B, hA.neg, hB.neg, by rw [neg_comp]; abel⟩

/-- The **integral flat `k`-chains supported in `K`**: the currents `A + ∂B` with `A` and `B`
integer-rectifiable currents of finite mass on `Ω`, of degrees `k` and `k + 1`, both supported in
`K`. For a compact `K ⊆ Ω` these are Federer's integral flat chains supported in `K`. -/
def integralFlatChainsIn (K : Set V) : AddSubgroup Cur where
  carrier := {T | ∃ (A : Cur) (B : Cur₁), IsIntegerRectifiable A ∧ IsIntegerRectifiable B ∧
    mass A ≠ ⊤ ∧ mass B ≠ ⊤ ∧ dsupport A ⊆ K ∧ dsupport B ⊆ K ∧ T = A + B ∘L extDerivCLM}
  zero_mem' := ⟨0, 0, isIntegerRectifiable_zero, isIntegerRectifiable_zero, by simp, by simp,
    by simp, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, B, hA, hB, hAm, hBm, hAK, hBK, rfl⟩
      ⟨A', B', hA', hB', hAm', hBm', hAK', hBK', rfl⟩
    refine ⟨A + A', B + B', hA.add hA', hB.add hB', ?_, ?_, ?_, ?_, by rw [add_comp]; abel⟩
    · rw [FunLike.coe_add]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hAm, hAm'⟩) mass_add_le
    · rw [FunLike.coe_add]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hBm, hBm'⟩) mass_add_le
    · rw [FunLike.coe_add]
      exact (dsupport_add_subset _ _).trans (union_subset hAK hAK')
    · rw [FunLike.coe_add]
      exact (dsupport_add_subset _ _).trans (union_subset hBK hBK')
  neg_mem' := by
    rintro _ ⟨A, B, hA, hB, hAm, hBm, hAK, hBK, rfl⟩
    refine ⟨-A, -B, hA.neg, hB.neg, ?_, ?_, ?_, ?_, by rw [neg_comp]; abel⟩
    · rwa [FunLike.coe_neg, mass_neg]
    · rwa [FunLike.coe_neg, mass_neg]
    · rwa [FunLike.coe_neg, dsupport_neg]
    · rwa [FunLike.coe_neg, dsupport_neg]

variable {Ω k}

theorem mem_locallyIntegralFlatChains {T : Cur} : T ∈ locallyIntegralFlatChains Ω k ↔
    ∃ (A : Cur) (B : Cur₁), IsIntegerRectifiable A ∧ IsIntegerRectifiable B ∧
      T = A + B ∘L extDerivCLM :=
  Iff.rfl

theorem mem_integralFlatChainsIn {T : Cur} {K : Set V} : T ∈ integralFlatChainsIn Ω k K ↔
    ∃ (A : Cur) (B : Cur₁), IsIntegerRectifiable A ∧ IsIntegerRectifiable B ∧
      mass A ≠ ⊤ ∧ mass B ≠ ⊤ ∧ dsupport A ⊆ K ∧ dsupport B ⊆ K ∧ T = A + B ∘L extDerivCLM :=
  Iff.rfl

/-- The integral flat chains supported in `K` increase with `K`. -/
theorem integralFlatChainsIn_mono {K K' : Set V} (h : K ⊆ K') :
    integralFlatChainsIn Ω k K ≤ integralFlatChainsIn Ω k K' := by
  rintro _ ⟨A, B, hA, hB, hAm, hBm, hAK, hBK, rfl⟩
  exact ⟨A, B, hA, hB, hAm, hBm, hAK.trans h, hBK.trans h, rfl⟩

variable (Ω k)

/-- The **integral flat `k`-chains** on `Ω`: the integral flat chains supported in some compact
subset of `Ω`. -/
def integralFlatChains : AddSubgroup Cur where
  carrier := {T | ∃ K, IsCompact K ∧ K ⊆ Ω ∧ T ∈ integralFlatChainsIn Ω k K}
  zero_mem' := ⟨∅, isCompact_empty, empty_subset _, zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨K, hK, hKΩ, hT⟩ ⟨K', hK', hKΩ', hT'⟩
    exact ⟨K ∪ K', hK.union hK', union_subset hKΩ hKΩ',
      add_mem (integralFlatChainsIn_mono subset_union_left hT)
        (integralFlatChainsIn_mono subset_union_right hT')⟩
  neg_mem' := by
    rintro _ ⟨K, hK, hKΩ, hT⟩
    exact ⟨K, hK, hKΩ, neg_mem hT⟩

variable {Ω k}

theorem mem_integralFlatChains {T : Cur} : T ∈ integralFlatChains Ω k ↔
    ∃ K, IsCompact K ∧ K ⊆ Ω ∧ T ∈ integralFlatChainsIn Ω k K :=
  Iff.rfl

theorem integralFlatChainsIn_le_integralFlatChains {K : Set V} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    integralFlatChainsIn Ω k K ≤ integralFlatChains Ω k :=
  fun _ hT ↦ ⟨K, hK, hKΩ, hT⟩

theorem integralFlatChainsIn_le_locallyIntegralFlatChains (K : Set V) :
    integralFlatChainsIn Ω k K ≤ locallyIntegralFlatChains Ω k := by
  rintro _ ⟨A, B, hA, hB, -, -, -, -, rfl⟩
  exact ⟨A, B, hA, hB, rfl⟩

theorem integralFlatChains_le_locallyIntegralFlatChains :
    integralFlatChains Ω k ≤ locallyIntegralFlatChains Ω k := by
  rintro _ ⟨K, -, -, hT⟩
  exact integralFlatChainsIn_le_locallyIntegralFlatChains K hT

/-- An integer-rectifiable current of finite mass supported in `K` is an integral flat chain
supported in `K`. -/
theorem IsIntegerRectifiable.mem_integralFlatChainsIn {A : Cur} (hA : IsIntegerRectifiable A)
    (hAm : mass A ≠ ⊤) {K : Set V} (hAK : dsupport A ⊆ K) : A ∈ integralFlatChainsIn Ω k K :=
  ⟨A, 0, hA, isIntegerRectifiable_zero, hAm, by simp, hAK, by simp, by simp⟩

/-- The boundary of an integer-rectifiable current of finite mass supported in `K` is an integral
flat chain supported in `K`. -/
theorem IsIntegerRectifiable.comp_extDerivCLM_mem_integralFlatChainsIn {B : Cur₁}
    (hB : IsIntegerRectifiable B) (hBm : mass B ≠ ⊤) {K : Set V} (hBK : dsupport B ⊆ K) :
    B ∘L extDerivCLM ∈ integralFlatChainsIn Ω k K :=
  ⟨0, B, isIntegerRectifiable_zero, hB, by simp, hBm, by simp, hBK, by simp⟩

/-- An integral current supported in `K` is an integral flat chain supported in `K`. -/
theorem IsIntegralCurrent.mem_integralFlatChainsIn {T : Cur} (hT : IsIntegralCurrent T)
    {K : Set V} (hTK : dsupport T ⊆ K) : T ∈ integralFlatChainsIn Ω k K :=
  hT.isLocallyIntegral.isIntegerRectifiable.mem_integralFlatChainsIn hT.isNormal.mass_ne_top hTK

/-- Locally integral currents are locally integral flat chains. -/
theorem locallyIntegralCurrents_le_locallyIntegralFlatChains :
    locallyIntegralCurrents Ω k ≤ locallyIntegralFlatChains Ω k :=
  fun T hT ↦ ⟨T, 0, (mem_locallyIntegralCurrents.1 hT).isIntegerRectifiable,
    isIntegerRectifiable_zero, by simp⟩

/-- Compactly supported integral currents are integral flat chains. -/
theorem compactlySupportedIntegralCurrents_le_integralFlatChains :
    compactlySupportedIntegralCurrents Ω k ≤ integralFlatChains Ω k := by
  intro T hT
  have hT := mem_compactlySupportedIntegralCurrents.1 hT
  exact ⟨dsupport T, hT.isCompact_dsupport, hT.dsupport_subset,
    hT.isIntegralCurrent.mem_integralFlatChainsIn subset_rfl⟩

/-- An integral flat chain supported in `K` has support in `K`. -/
theorem dsupport_subset_of_mem_integralFlatChainsIn {T : Cur} {K : Set V}
    (hT : T ∈ integralFlatChainsIn Ω k K) : dsupport T ⊆ K := by
  obtain ⟨A, B, -, -, -, -, hAK, hBK, rfl⟩ := hT
  rw [FunLike.coe_add]
  exact (dsupport_add_subset _ _).trans
    (union_subset hAK ((dsupport_comp_extDerivCLM_subset _).trans hBK))

/-- The boundary of a locally integral flat chain is one: `∂(A + ∂B) = 0 + ∂A`. -/
theorem comp_extDerivCLM_mem_locallyIntegralFlatChains {T : Cur₁}
    (hT : T ∈ locallyIntegralFlatChains Ω (k + 1)) :
    T ∘L extDerivCLM ∈ locallyIntegralFlatChains Ω k := by
  obtain ⟨A, B, hA, -, rfl⟩ := hT
  exact ⟨0, A, isIntegerRectifiable_zero, hA, by
    rw [add_comp, comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero, add_zero, zero_add]⟩

/-- The boundary of an integral flat chain supported in `K` is one: `∂(A + ∂B) = 0 + ∂A`. -/
theorem comp_extDerivCLM_mem_integralFlatChainsIn {T : Cur₁} {K : Set V}
    (hT : T ∈ integralFlatChainsIn Ω (k + 1) K) :
    T ∘L extDerivCLM ∈ integralFlatChainsIn Ω k K := by
  obtain ⟨A, B, hA, -, hAm, -, hAK, -, rfl⟩ := hT
  rw [add_comp, comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero, add_zero]
  exact hA.comp_extDerivCLM_mem_integralFlatChainsIn hAm hAK

/-- The boundary of an integral flat chain is one. -/
theorem comp_extDerivCLM_mem_integralFlatChains {T : Cur₁}
    (hT : T ∈ integralFlatChains Ω (k + 1)) : T ∘L extDerivCLM ∈ integralFlatChains Ω k := by
  obtain ⟨K, hK, hKΩ, hT⟩ := hT
  exact ⟨K, hK, hKΩ, comp_extDerivCLM_mem_integralFlatChainsIn hT⟩

/-- In a decomposition `T = A + ∂B` of an integral current into integer-rectifiable currents of
finite mass, `A` and `B` are integral currents: `∂A = ∂T` and `∂B = T - A`. -/
theorem IsIntegralCurrent.isIntegralCurrent_and_isIntegralCurrent_of_eq_add_comp_extDerivCLM
    {T : Cur} (hT : IsIntegralCurrent T) {A : Cur} {B : Cur₁} (hA : IsIntegerRectifiable A)
    (hB : IsIntegerRectifiable B) (hAm : mass A ≠ ⊤) (hBm : mass B ≠ ⊤)
    (h : T = A + B ∘L extDerivCLM) : IsIntegralCurrent A ∧ IsIntegralCurrent B := by
  have hTi := hT.isLocallyIntegral.isIntegerRectifiable
  have hBd : B ∘L extDerivCLM = T - A := by rw [h]; abel
  refine ⟨?_, isIntegralCurrent_iff.2 ⟨isLocallyIntegral_succ_iff.2 ⟨hB, ?_⟩,
    isNormal_succ_iff.2 ⟨hBm, ?_⟩⟩⟩
  · cases k with
    | zero => exact isIntegralCurrent_iff.2 ⟨isLocallyIntegral_finZero_iff.2 hA,
        isNormal_finZero_iff.2 hAm⟩
    | succ k =>
      have hAd : A ∘L extDerivCLM = T ∘L extDerivCLM := by
        rw [h, add_comp, comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero, add_zero]
      exact isIntegralCurrent_iff.2
        ⟨isLocallyIntegral_succ_iff.2
            ⟨hA, hAd ▸ (isLocallyIntegral_succ_iff.1 hT.isLocallyIntegral).2⟩,
          isNormal_succ_iff.2 ⟨hAm, hAd ▸ (isNormal_succ_iff.1 hT.isNormal).2⟩⟩
  · rw [hBd, sub_eq_add_neg]
    exact hTi.add hA.neg
  · rw [hBd, FunLike.coe_sub]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT.isNormal.mass_ne_top, hAm⟩) mass_sub_le

end Chains

end Distribution

namespace ContinuousLinearMap

section FlatMass

/-- The **integral flat mass with supports in `K`** of a `k`-current `T`: the infimum of
`M(A) + M(B)` over the decompositions `T = A + ∂B` into integer-rectifiable currents `A` and `B`
of degrees `k` and `k + 1` supported in `K`. It is finite exactly on the integral flat chains
supported in `K` (`ContinuousLinearMap.integralFlatMass_ne_top_iff`), where it is the flat norm
`F_K`. -/
def integralFlatMass (T : Cur) (K : Set V) : ℝ≥0∞ :=
  ⨅ (A : Cur) (B : Cur₁) (_ : IsIntegerRectifiable A) (_ : IsIntegerRectifiable B)
    (_ : dsupport A ⊆ K) (_ : dsupport B ⊆ K) (_ : T = A + B ∘L extDerivCLM), mass A + mass B

/-- The **local integral flat mass** of a `k`-current `T` on a set `W`: the infimum of
`‖A‖(W) + ‖B‖(W)` over the decompositions `T = A + ∂B` into integer-rectifiable currents `A` and
`B` of degrees `k` and `k + 1`, where `‖A‖` is the mass measure. It is infinite off the locally
integral flat chains (`ContinuousLinearMap.localIntegralFlatMass_of_notMem`). -/
def localIntegralFlatMass (T : Cur) (W : Set V) : ℝ≥0∞ :=
  ⨅ (A : Cur) (B : Cur₁) (_ : IsIntegerRectifiable A) (_ : IsIntegerRectifiable B)
    (_ : T = A + B ∘L extDerivCLM), massMeasure A ((↑) ⁻¹' W) + massMeasure B ((↑) ⁻¹' W)

variable {T U : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} {K K' W W' : Set V}

/-- Every decomposition with supports in `K` bounds the integral flat mass. -/
theorem integralFlatMass_le_of_eq_add_comp_extDerivCLM {A : Cur} {B : Cur₁}
    (hA : IsIntegerRectifiable A) (hB : IsIntegerRectifiable B) (hAK : dsupport A ⊆ K)
    (hBK : dsupport B ⊆ K) (h : T = A + B ∘L extDerivCLM) :
    T.integralFlatMass K ≤ mass A + mass B :=
  iInf₂_le_of_le A B <| iInf₂_le_of_le hA hB <| iInf₂_le_of_le hAK hBK <| iInf_le_of_le h le_rfl

/-- A lower bound for the masses of all decompositions with supports in `K` bounds the integral
flat mass from below. -/
theorem le_integralFlatMass {c : ℝ≥0∞} (h : ∀ (A : Cur) (B : Cur₁), IsIntegerRectifiable A →
    IsIntegerRectifiable B → dsupport A ⊆ K → dsupport B ⊆ K → T = A + B ∘L extDerivCLM →
      c ≤ mass A + mass B) : c ≤ T.integralFlatMass K :=
  le_iInf₂ fun A B ↦ le_iInf₂ fun hA hB ↦ le_iInf₂ fun hAK hBK ↦ le_iInf fun hT ↦
    h A B hA hB hAK hBK hT

/-- A strict bound for the integral flat mass is witnessed by a decomposition. -/
theorem integralFlatMass_lt_iff {c : ℝ≥0∞} : T.integralFlatMass K < c ↔
    ∃ (A : Cur) (B : Cur₁), IsIntegerRectifiable A ∧ IsIntegerRectifiable B ∧ dsupport A ⊆ K ∧
      dsupport B ⊆ K ∧ T = A + B ∘L extDerivCLM ∧ mass A + mass B < c := by
  simp only [integralFlatMass, iInf_lt_iff, exists_prop]

/-- **The integral flat mass is finite exactly on the integral flat chains supported in `K`.** -/
theorem integralFlatMass_ne_top_iff :
    T.integralFlatMass K ≠ ⊤ ↔ T ∈ integralFlatChainsIn Ω k K := by
  rw [← lt_top_iff_ne_top, integralFlatMass_lt_iff]
  constructor
  · rintro ⟨A, B, hA, hB, hAK, hBK, h, hm⟩
    obtain ⟨hAm, hBm⟩ := ENNReal.add_lt_top.1 hm
    exact ⟨A, B, hA, hB, hAm.ne, hBm.ne, hAK, hBK, h⟩
  · rintro ⟨A, B, hA, hB, hAm, hBm, hAK, hBK, h⟩
    exact ⟨A, B, hA, hB, hAK, hBK, h, ENNReal.add_lt_top.2 ⟨hAm.lt_top, hBm.lt_top⟩⟩

@[simp]
theorem integralFlatMass_zero : (0 : Cur).integralFlatMass K = 0 :=
  nonpos_iff_eq_zero.1 <| (integralFlatMass_le_of_eq_add_comp_extDerivCLM
    isIntegerRectifiable_zero (isIntegerRectifiable_zero (k := k + 1)) (by simp) (by simp)
    (by simp)).trans_eq (by simp)

@[simp]
theorem integralFlatMass_neg : (-T).integralFlatMass K = T.integralFlatMass K := by
  suffices h : ∀ S : Cur, (-S).integralFlatMass K ≤ S.integralFlatMass K from
    le_antisymm (h T) (by simpa using h (-T))
  intro S
  refine le_integralFlatMass fun A B hA hB hAK hBK h ↦ ?_
  refine (integralFlatMass_le_of_eq_add_comp_extDerivCLM hA.neg hB.neg ?_ ?_ ?_).trans_eq ?_
  · rwa [FunLike.coe_neg, dsupport_neg]
  · rwa [FunLike.coe_neg, dsupport_neg]
  · rw [h, neg_comp, neg_add]
  · rw [FunLike.coe_neg, FunLike.coe_neg, mass_neg, mass_neg]

/-- **Subadditivity of the integral flat mass.** -/
theorem integralFlatMass_add_le :
    (T + U).integralFlatMass K ≤ T.integralFlatMass K + U.integralFlatMass K := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  obtain ⟨hT, hU⟩ := ENNReal.add_lt_top.1 hlt
  have hε2 : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨A, B, hA, hB, hAK, hBK, rfl, hm⟩ := integralFlatMass_lt_iff.1
    (ENNReal.lt_add_right hT.ne hε2)
  obtain ⟨A', B', hA', hB', hAK', hBK', rfl, hm'⟩ := integralFlatMass_lt_iff.1
    (ENNReal.lt_add_right hU.ne hε2)
  calc _ ≤ mass (A + A') + mass (B + B') := by
        refine integralFlatMass_le_of_eq_add_comp_extDerivCLM (hA.add hA') (hB.add hB') ?_ ?_
          (by rw [add_comp]; abel)
        · rw [FunLike.coe_add]
          exact (dsupport_add_subset _ _).trans (union_subset hAK hAK')
        · rw [FunLike.coe_add]
          exact (dsupport_add_subset _ _).trans (union_subset hBK hBK')
    _ ≤ (mass A + mass B) + (mass A' + mass B') := by
        rw [FunLike.coe_add, FunLike.coe_add, add_add_add_comm]
        exact add_le_add mass_add_le mass_add_le
    _ ≤ (A + B ∘L extDerivCLM).integralFlatMass K + ε / 2 +
          ((A' + B' ∘L extDerivCLM).integralFlatMass K + ε / 2) := add_le_add hm.le hm'.le
    _ = _ := by rw [add_add_add_comm, ENNReal.add_halves]

theorem integralFlatMass_sub_le :
    (T - U).integralFlatMass K ≤ T.integralFlatMass K + U.integralFlatMass K := by
  simpa [sub_eq_add_neg] using integralFlatMass_add_le (T := T) (U := -U) (K := K)

theorem integralFlatMass_sub_comm : (T - U).integralFlatMass K = (U - T).integralFlatMass K := by
  rw [← neg_sub, integralFlatMass_neg]

/-- The integral flat mass decreases as the allowed supports grow. -/
theorem integralFlatMass_anti (h : K ⊆ K') : T.integralFlatMass K' ≤ T.integralFlatMass K :=
  le_integralFlatMass fun _ _ hA hB hAK hBK hT ↦
    integralFlatMass_le_of_eq_add_comp_extDerivCLM hA hB (hAK.trans h) (hBK.trans h) hT

/-- An integer-rectifiable current supported in `K` has integral flat mass at most its mass. -/
theorem integralFlatMass_le_mass (hT : IsIntegerRectifiable T) (hTK : dsupport T ⊆ K) :
    T.integralFlatMass K ≤ mass T :=
  (integralFlatMass_le_of_eq_add_comp_extDerivCLM (B := (0 : Cur₁)) hT isIntegerRectifiable_zero
    hTK (by simp) (by simp)).trans_eq (by simp)

/-- **The boundary does not increase the integral flat mass**, since `∂(A + ∂B) = 0 + ∂A`. -/
theorem integralFlatMass_comp_extDerivCLM_le (T : Cur₁) :
    (T ∘L extDerivCLM).integralFlatMass K ≤ T.integralFlatMass K :=
  le_integralFlatMass fun A B hA _ hAK _ hT ↦ by
    refine (integralFlatMass_le_of_eq_add_comp_extDerivCLM (A := (0 : Cur))
      isIntegerRectifiable_zero hA (by simp) hAK ?_).trans ?_
    · rw [hT, add_comp, comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero, add_zero, zero_add]
    · simp

/-- Every decomposition bounds the local integral flat mass. -/
theorem localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM {A : Cur} {B : Cur₁}
    (hA : IsIntegerRectifiable A) (hB : IsIntegerRectifiable B) (h : T = A + B ∘L extDerivCLM) :
    T.localIntegralFlatMass W ≤ massMeasure A ((↑) ⁻¹' W) + massMeasure B ((↑) ⁻¹' W) :=
  iInf₂_le_of_le A B <| iInf₂_le_of_le hA hB <| iInf_le_of_le h le_rfl

/-- A lower bound for the local masses of all decompositions bounds the local integral flat mass
from below. -/
theorem le_localIntegralFlatMass {c : ℝ≥0∞} (h : ∀ (A : Cur) (B : Cur₁), IsIntegerRectifiable A →
    IsIntegerRectifiable B → T = A + B ∘L extDerivCLM →
      c ≤ massMeasure A ((↑) ⁻¹' W) + massMeasure B ((↑) ⁻¹' W)) :
    c ≤ T.localIntegralFlatMass W :=
  le_iInf₂ fun A B ↦ le_iInf₂ fun hA hB ↦ le_iInf fun hT ↦ h A B hA hB hT

/-- A strict bound for the local integral flat mass is witnessed by a decomposition. -/
theorem localIntegralFlatMass_lt_iff {c : ℝ≥0∞} : T.localIntegralFlatMass W < c ↔
    ∃ (A : Cur) (B : Cur₁), IsIntegerRectifiable A ∧ IsIntegerRectifiable B ∧
      T = A + B ∘L extDerivCLM ∧ massMeasure A ((↑) ⁻¹' W) + massMeasure B ((↑) ⁻¹' W) < c := by
  simp only [localIntegralFlatMass, iInf_lt_iff, exists_prop]

/-- The local integral flat mass is infinite off the locally integral flat chains. -/
theorem localIntegralFlatMass_of_notMem (hT : T ∉ locallyIntegralFlatChains Ω k) :
    T.localIntegralFlatMass W = ⊤ :=
  top_le_iff.1 <| le_localIntegralFlatMass fun A B hA hB h ↦ (hT ⟨A, B, hA, hB, h⟩).elim

@[simp]
theorem localIntegralFlatMass_zero : (0 : Cur).localIntegralFlatMass W = 0 :=
  nonpos_iff_eq_zero.1 <| (localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM (B := (0 : Cur₁))
    isIntegerRectifiable_zero isIntegerRectifiable_zero (by simp)).trans_eq (by simp)

@[simp]
theorem localIntegralFlatMass_neg : (-T).localIntegralFlatMass W = T.localIntegralFlatMass W := by
  suffices h : ∀ S : Cur, (-S).localIntegralFlatMass W ≤ S.localIntegralFlatMass W from
    le_antisymm (h T) (by simpa using h (-T))
  exact fun S ↦ le_localIntegralFlatMass fun A B hA hB h ↦
    (localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM hA.neg hB.neg
      (by rw [h, neg_comp, neg_add])).trans_eq (by simp)

/-- **Subadditivity of the local integral flat mass.** -/
theorem localIntegralFlatMass_add_le :
    (T + U).localIntegralFlatMass W ≤ T.localIntegralFlatMass W + U.localIntegralFlatMass W := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  obtain ⟨hT, hU⟩ := ENNReal.add_lt_top.1 hlt
  have hε2 : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨A, B, hA, hB, rfl, hm⟩ := localIntegralFlatMass_lt_iff.1
    (ENNReal.lt_add_right hT.ne hε2)
  obtain ⟨A', B', hA', hB', rfl, hm'⟩ := localIntegralFlatMass_lt_iff.1
    (ENNReal.lt_add_right hU.ne hε2)
  have hAA := massMeasure_add_le hA.hasLocallyFiniteMass hA'.hasLocallyFiniteMass
  have hBB := massMeasure_add_le hB.hasLocallyFiniteMass hB'.hasLocallyFiniteMass
  calc _ ≤ massMeasure (A + A') ((↑) ⁻¹' W) + massMeasure (B + B') ((↑) ⁻¹' W) :=
        localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM (hA.add hA') (hB.add hB')
          (by rw [add_comp]; abel)
    _ ≤ (massMeasure A ((↑) ⁻¹' W) + massMeasure B ((↑) ⁻¹' W)) +
          (massMeasure A' ((↑) ⁻¹' W) + massMeasure B' ((↑) ⁻¹' W)) := by
        rw [add_add_add_comm]
        exact add_le_add (hAA _) (hBB _)
    _ ≤ (A + B ∘L extDerivCLM).localIntegralFlatMass W + ε / 2 +
          ((A' + B' ∘L extDerivCLM).localIntegralFlatMass W + ε / 2) := add_le_add hm.le hm'.le
    _ = _ := by rw [add_add_add_comm, ENNReal.add_halves]

theorem localIntegralFlatMass_sub_le :
    (T - U).localIntegralFlatMass W ≤ T.localIntegralFlatMass W + U.localIntegralFlatMass W := by
  simpa [sub_eq_add_neg] using localIntegralFlatMass_add_le (T := T) (U := -U) (W := W)

theorem localIntegralFlatMass_sub_comm :
    (T - U).localIntegralFlatMass W = (U - T).localIntegralFlatMass W := by
  rw [← neg_sub, localIntegralFlatMass_neg]

/-- The local integral flat mass increases with the set. -/
theorem localIntegralFlatMass_mono (h : W ⊆ W') :
    T.localIntegralFlatMass W ≤ T.localIntegralFlatMass W' :=
  le_localIntegralFlatMass fun _ _ hA hB hT ↦
    (localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM hA hB hT).trans
      (add_le_add (measure_mono (preimage_mono h)) (measure_mono (preimage_mono h)))

/-- An integer-rectifiable current has local integral flat mass at most its mass measure. -/
theorem localIntegralFlatMass_le_massMeasure (hT : IsIntegerRectifiable T) :
    T.localIntegralFlatMass W ≤ massMeasure T ((↑) ⁻¹' W) :=
  (localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM (B := (0 : Cur₁)) hT
    isIntegerRectifiable_zero (by simp)).trans_eq (by simp)

/-- **The boundary does not increase the local integral flat mass.** -/
theorem localIntegralFlatMass_comp_extDerivCLM_le (T : Cur₁) :
    (T ∘L extDerivCLM).localIntegralFlatMass W ≤ T.localIntegralFlatMass W :=
  le_localIntegralFlatMass fun A B hA _ hT ↦ by
    refine (localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM (A := (0 : Cur))
      isIntegerRectifiable_zero hA ?_).trans ?_
    · rw [hT, add_comp, comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero, add_zero, zero_add]
    · simp

/-- **The integral flat mass of an integral current** is the infimum of `M(A) + M(B)` over its
decompositions `T = A + ∂B` into integral currents `A` and `B` supported in `K`. -/
theorem _root_.Distribution.IsIntegralCurrent.integralFlatMass_eq_iInf (hT : IsIntegralCurrent T) :
    T.integralFlatMass K = ⨅ (A : Cur) (B : Cur₁) (_ : IsIntegralCurrent A)
      (_ : IsIntegralCurrent B) (_ : dsupport A ⊆ K) (_ : dsupport B ⊆ K)
      (_ : T = A + B ∘L extDerivCLM), mass A + mass B := by
  refine le_antisymm (le_iInf₂ fun A B ↦ le_iInf₂ fun hA hB ↦ le_iInf₂ fun hAK hBK ↦
    le_iInf fun h ↦ integralFlatMass_le_of_eq_add_comp_extDerivCLM
      hA.isLocallyIntegral.isIntegerRectifiable hB.isLocallyIntegral.isIntegerRectifiable hAK hBK
      h) (le_integralFlatMass fun A B hA hB hAK hBK h ↦ ?_)
  by_cases hfin : mass A + mass B = ⊤
  · simp [hfin]
  obtain ⟨hAm, hBm⟩ := ENNReal.add_ne_top.1 hfin
  obtain ⟨hA', hB'⟩ :=
    hT.isIntegralCurrent_and_isIntegralCurrent_of_eq_add_comp_extDerivCLM hA hB hAm hBm h
  exact iInf₂_le_of_le A B <| iInf₂_le_of_le hA' hB' <| iInf₂_le_of_le hAK hBK <|
    iInf_le_of_le h le_rfl

/-- The local integral flat mass on any set is at most the integral flat mass with supports in
any set. -/
theorem localIntegralFlatMass_le_integralFlatMass :
    T.localIntegralFlatMass W ≤ T.integralFlatMass K :=
  le_integralFlatMass fun _ _ hA hB _ _ hT ↦
    (localIntegralFlatMass_le_of_eq_add_comp_extDerivCLM hA hB hT).trans
      (add_le_add (massMeasure_le_mass _) (massMeasure_le_mass _))

/-- **The test-form bound for the local integral flat mass.** A test form `ω` supported in `W`
satisfies `|T(ω)| ≤ F_W^loc(T) max(sup ‖ω‖, sup ‖dω‖)`. -/
theorem enorm_apply_le_localIntegralFlatMass_mul {φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)}
    (hφW : tsupport φ ⊆ W) : ‖T φ‖ₑ ≤ T.localIntegralFlatMass W *
      max ‖φ.toBoundedContinuousFunction‖ₑ ‖(extDerivCLM φ).toBoundedContinuousFunction‖ₑ := by
  set c := max ‖φ.toBoundedContinuousFunction‖ₑ ‖(extDerivCLM φ).toBoundedContinuousFunction‖ₑ
  have hdW : tsupport (extDerivCLM φ : V → _) ⊆ W := (tsupport_extDerivCLM_subset φ).trans hφW
  -- Each decomposition `T = A + ∂B` bounds `‖T φ‖` by `(‖A‖(W) + ‖B‖(W)) c`.
  have key (A : Cur) (B : Cur₁) (hA : IsIntegerRectifiable A) (hB : IsIntegerRectifiable B)
      (h : T = A + B ∘L extDerivCLM) :
      ‖T φ‖ₑ ≤ (massMeasure A ((↑) ⁻¹' W) + massMeasure B ((↑) ⁻¹' W)) * c := by
    rw [h, add_apply, comp_apply, add_mul]
    exact (eNorm_add_le _ _).trans (add_le_add
      ((enorm_apply_le_massMeasure_mul hA.hasLocallyFiniteMass hφW).trans
        (by gcongr; exact le_max_left _ _))
      ((enorm_apply_le_massMeasure_mul hB.hasLocallyFiniteMass hdW).trans
        (by gcongr; exact le_max_right _ _)))
  rcases eq_or_ne c 0 with hc | hc
  · -- Then `φ = 0`.
    have hφ : φ.toBoundedContinuousFunction = 0 :=
      eNorm_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hc.le) zero_le)
    have hφ0 : φ = 0 := TestFunction.ext fun x ↦ by
      simpa [TestFunction.coe_toBoundedContinuousFunction] using
        DFunLike.congr_fun hφ x
    simp [hφ0]
  · have hc' : c ≠ ⊤ := max_ne_top eNorm_ne_top eNorm_ne_top
    simp only [localIntegralFlatMass, ENNReal.iInf_mul_of_ne hc hc']
    exact le_iInf₂ fun A B ↦ le_iInf₂ fun hA hB ↦ le_iInf fun h ↦ key A B hA hB h

/-- **The test-form bound for the integral flat mass.** Every test form `ω` satisfies
`|T(ω)| ≤ F_K(T) max(sup ‖ω‖, sup ‖dω‖)`. -/
theorem enorm_apply_le_integralFlatMass_mul (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    ‖T φ‖ₑ ≤ T.integralFlatMass K *
      max ‖φ.toBoundedContinuousFunction‖ₑ ‖(extDerivCLM φ).toBoundedContinuousFunction‖ₑ :=
  (enorm_apply_le_localIntegralFlatMass_mul (subset_univ _)).trans
    (by gcongr; exact localIntegralFlatMass_le_integralFlatMass)

/-- **Nondegeneracy.** A current of integral flat mass zero is zero. -/
@[simp]
theorem integralFlatMass_eq_zero_iff : T.integralFlatMass K = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ext fun φ ↦ ?_, fun h ↦ h ▸ integralFlatMass_zero⟩
  simpa [h] using enorm_apply_le_integralFlatMass_mul (K := K) (T := T) φ

/-- **Local flat convergence implies weak convergence.** If `F_K^loc(Sᵢ - T) → 0` for every
compact `K ⊆ Ω`, then `Sᵢ(ω) → T(ω)` for every test form `ω`. -/
theorem tendsto_apply_of_tendsto_localIntegralFlatMass {ι : Type*} {l : Filter ι}
    {S : ι → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ (S i - T).localIntegralFlatMass K) l (𝓝 0))
    (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) : Tendsto (fun i ↦ S i φ) l (𝓝 (T φ)) := by
  set c := max ‖φ.toBoundedContinuousFunction‖ₑ ‖(extDerivCLM φ).toBoundedContinuousFunction‖ₑ
  have hc : c ≠ ⊤ := max_ne_top eNorm_ne_top eNorm_ne_top
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ 0)
    (h := fun i ↦ (S i - T).localIntegralFlatMass (tsupport φ) * c) tendsto_const_nhds ?_
    (fun _ ↦ zero_le) fun i ↦ ?_
  · simpa using ENNReal.Tendsto.mul_const
      (h _ φ.hasCompactSupport.isCompact φ.tsupport_subset) (Or.inr hc)
  · rw [eDist_eq_eNorm_sub, ← sub_apply]
    exact enorm_apply_le_localIntegralFlatMass_mul subset_rfl

/-- **Flat convergence implies weak convergence.** If `F_K(Sᵢ - T) → 0`, then `Sᵢ(ω) → T(ω)` for
every test form `ω`. -/
theorem tendsto_apply_of_tendsto_integralFlatMass {ι : Type*} {l : Filter ι}
    {S : ι → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : Tendsto (fun i ↦ (S i - T).integralFlatMass K) l (𝓝 0))
    (φ : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) : Tendsto (fun i ↦ S i φ) l (𝓝 (T φ)) :=
  tendsto_apply_of_tendsto_localIntegralFlatMass (fun _ _ _ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun _ ↦ localIntegralFlatMass_le_integralFlatMass) φ

end FlatMass

section Completeness

variable {K : Set V}

/-- Two series `∑ Aᵢ` and `∑ Bᵢ` of integer-rectifiable currents supported in a closed set `K`,
with `M(Aᵢ) + M(Bᵢ) ≤ fᵢ` and `∑ fᵢ < ∞`, converge to integer-rectifiable currents supported in `K`
whose masses add up to at most `∑ fᵢ`. -/
private theorem exists_hasSum_hasSum_of_mass_add_mass_le (hK : IsClosed K)
    (A : ℕ → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) (B : ℕ → 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (hA : ∀ i, IsIntegerRectifiable (A i)) (hB : ∀ i, IsIntegerRectifiable (B i))
    (hAK : ∀ i, dsupport (A i) ⊆ K) (hBK : ∀ i, dsupport (B i) ⊆ K) {f : ℕ → ℝ≥0∞}
    (hf : ∑' i, f i ≠ ⊤) (hm : ∀ i, mass (A i) + mass (B i) ≤ f i) :
    ∃ (A' : Cur) (B' : Cur₁), IsIntegerRectifiable A' ∧ IsIntegerRectifiable B' ∧
      mass A' + mass B' ≤ ∑' i, f i ∧ dsupport A' ⊆ K ∧ dsupport B' ⊆ K ∧
      (∀ φ, HasSum (fun i ↦ A i φ) (A' φ)) ∧ ∀ φ, HasSum (fun i ↦ B i φ) (B' φ) := by
  obtain ⟨A', hA', hmA', hA'K, hsA⟩ := exists_isIntegerRectifiable_hasSum_of_tsum_mass_ne_top hK
    A hA hAK (ne_top_of_le_ne_top hf (tsum_le_tsum fun i ↦ le_self_add.trans (hm i)))
  obtain ⟨B', hB', hmB', hB'K, hsB⟩ := exists_isIntegerRectifiable_hasSum_of_tsum_mass_ne_top hK
    B hB hBK (ne_top_of_le_ne_top hf (tsum_le_tsum fun i ↦ le_add_self.trans (hm i)))
  refine ⟨A', B', hA', hB', ?_, hA'K, hB'K, hsA, hsB⟩
  calc mass A' + mass B' ≤ ∑' i, mass (A i) + ∑' i, mass (B i) := add_le_add hmA' hmB'
    _ = ∑' i, (mass (A i) + mass (B i)) := tsum_add.symm
    _ ≤ _ := tsum_le_tsum hm

/-- **Flat-summable series converge.** If `K` is closed and `∑ᵢ F_K(Uᵢ) < ∞`, then `∑ᵢ Uᵢ(ω)`
converges for every test form `ω` to an integral flat chain `U` supported in `K`, and the partial
sums converge to `U` for the integral flat mass with supports in `K`. -/
theorem exists_hasSum_tendsto_integralFlatMass_sum_sub (hK : IsClosed K)
    (U : ℕ → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) (hU : ∑' i, (U i).integralFlatMass K ≠ ⊤) :
    ∃ U' ∈ integralFlatChainsIn Ω k K, (∀ φ, HasSum (fun i ↦ U i φ) (U' φ)) ∧
      Tendsto (fun n ↦ (∑ i ∈ Finset.range n, U i - U').integralFlatMass K) atTop (𝓝 0) := by
  set f : ℕ → ℝ≥0∞ := fun i ↦ (U i).integralFlatMass K + 2⁻¹ ^ i
  have hf : ∑' i, f i ≠ ⊤ := by
    simp only [f, tsum_add, ENNReal.tsum_geometric_two]
    exact ENNReal.add_ne_top.2 ⟨hU, ENNReal.ofNat_ne_top⟩
  -- Decompose each `Uᵢ = Aᵢ + ∂Bᵢ` with `M(Aᵢ) + M(Bᵢ) < F_K(Uᵢ) + 2⁻ⁱ`.
  have hdec (i : ℕ) := integralFlatMass_lt_iff.1
    (ENNReal.lt_add_right (ne_top_of_tsum_ne_top hU i) (pow_ne_zero i (by simp)) :
      (U i).integralFlatMass K < f i)
  choose A B hA hB hAK hBK hUAB hm using hdec
  -- For each `n`, the tails `∑ᵢ A (i + n)` and `∑ᵢ B (i + n)` converge, with masses bounded by
  -- `∑ᵢ f (i + n)`.
  have htail (n : ℕ) := exists_hasSum_hasSum_of_mass_add_mass_le hK (fun i ↦ A (i + n))
    (fun i ↦ B (i + n)) (fun i ↦ hA _) (fun i ↦ hB _) (fun i ↦ hAK _) (fun i ↦ hBK _)
    (ne_top_of_le_ne_top hf (tsum_comp_le_tsum_of_injective (add_left_injective n) f))
    (fun i ↦ (hm (i + n)).le)
  choose A' B' hA' hB' hm' hA'K hB'K hsA hsB using htail
  have hfin : mass (A' 0) + mass (B' 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simpa using hf) (hm' 0)
  -- The tail after `n` terms is `-(A' n + ∂B' n)`.
  have heq (n : ℕ) : ∑ i ∈ Finset.range n, U i - (A' 0 + B' 0 ∘L extDerivCLM) =
      -(A' n + B' n ∘L extDerivCLM) := by
    ext φ
    set ψ : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) := extDerivCLM φ
    have hA0 : HasSum (fun i ↦ A i φ) (A' 0 φ) := by simpa using hsA 0 φ
    have hB0 : HasSum (fun i ↦ B i ψ) (B' 0 ψ) := by simpa using hsB 0 ψ
    have eA : A' 0 φ - ∑ i ∈ Finset.range n, A i φ = A' n φ :=
      ((hasSum_nat_add_iff' (f := fun i ↦ A i φ) n).2 hA0).unique (hsA n φ)
    have eB : B' 0 ψ - ∑ i ∈ Finset.range n, B i ψ = B' n ψ :=
      ((hasSum_nat_add_iff' (f := fun i ↦ B i ψ) n).2 hB0).unique (hsB n ψ)
    have hUφ : (∑ i ∈ Finset.range n, U i) φ =
        ∑ i ∈ Finset.range n, A i φ + ∑ i ∈ Finset.range n, B i ψ := by
      simp only [sum_apply, hUAB, add_apply, comp_apply, Finset.sum_add_distrib, ψ]
    simp only [sub_apply, add_apply, neg_apply, comp_apply, hUφ]
    linear_combination -eA - eB
  refine ⟨A' 0 + B' 0 ∘L extDerivCLM, ⟨A' 0, B' 0, hA' 0, hB' 0,
    (ENNReal.add_ne_top.1 hfin).1, (ENNReal.add_ne_top.1 hfin).2, hA'K 0, hB'K 0, rfl⟩,
    fun φ ↦ ?_, ?_⟩
  · simpa [hUAB] using (hsA 0 φ).add (hsB 0 (extDerivCLM φ))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add f hf) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [heq, integralFlatMass_neg]
    exact (integralFlatMass_le_of_eq_add_comp_extDerivCLM (hA' n) (hB' n) (hA'K n) (hB'K n)
      rfl).trans (hm' n)

/-- **Completeness of the integral flat chains supported in a closed set.** If `K` is closed, a
sequence of integral flat chains supported in `K` which is Cauchy for the integral flat mass `F_K`
converges for `F_K` to an integral flat chain supported in `K`. -/
theorem exists_tendsto_integralFlatMass_sub_of_cauchy (hK : IsClosed K)
    (T : ℕ → 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) (hT : ∀ i, T i ∈ integralFlatChainsIn Ω k K)
    (hcau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (T m - T n).integralFlatMass K < ε) :
    ∃ T' ∈ integralFlatChainsIn Ω k K,
      Tendsto (fun i ↦ (T i - T').integralFlatMass K) atTop (𝓝 0) := by
  -- `F_K(T m - T n) < 2⁻ʲ` for `m, n ≥ N j`; the indices `M j ≥ j` satisfy `N i ≤ M j` for `i ≤ j`.
  choose N hN using fun j : ℕ ↦ hcau (2⁻¹ ^ j) (ENNReal.pow_pos (by simp) j)
  set M : ℕ → ℕ := fun j ↦ j + ∑ i ∈ Finset.range (j + 1), N i
  have hNM (j i : ℕ) (hij : i ≤ j) : N i ≤ M j :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans
      le_add_self
  -- The differences `T (M (j + 1)) - T (M j)` form a flat-summable series.
  set U := fun j ↦ T (M (j + 1)) - T (M j)
  have hU : ∑' j, (U j).integralFlatMass K ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top)
    (tsum_le_tsum fun j ↦ (hN j _ (hNM _ _ (Nat.le_succ j)) _ (hNM _ _ le_rfl)).le)
  obtain ⟨U', hU'mem, -, hlim⟩ := exists_hasSum_tendsto_integralFlatMass_sum_sub hK U hU
  refine ⟨T (M 0) + U', add_mem (hT _) hU'mem, ?_⟩
  have hsum (n : ℕ) : T (M n) - (T (M 0) + U') = ∑ j ∈ Finset.range n, U j - U' := by
    rw [Finset.sum_range_sub (fun j ↦ T (M j))]
    abel
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N₀, hN₀⟩ := hcau (ε / 2) hε2
  -- Compare with `T (M n)` for an `n` with `M n ≥ N₀` and `F_K(T (M n) - T') ≤ ε / 2`.
  obtain ⟨n, hn, hMn⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim (ε / 2) hε2).and
    ((eventually_ge_atTop N₀).mono fun n hn ↦ hn.trans (le_self_add : n ≤ M n))).exists
  filter_upwards [eventually_ge_atTop N₀] with i hi
  calc (T i - (T (M 0) + U')).integralFlatMass K
      ≤ (T i - T (M n)).integralFlatMass K + (T (M n) - (T (M 0) + U')).integralFlatMass K := by
        simpa using integralFlatMass_add_le (T := T i - T (M n))
          (U := T (M n) - (T (M 0) + U')) (K := K)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₀ _ hi _ hMn).le (by rwa [hsum])
    _ = ε := ENNReal.add_halves ε

end Completeness

end ContinuousLinearMap
