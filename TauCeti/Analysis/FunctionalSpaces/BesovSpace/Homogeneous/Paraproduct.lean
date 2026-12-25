/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.LowPass
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Product
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Homogeneous paraproducts and the homogeneous remainder

Let `n` be the dimension of `E`, and let `Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks
of a bump function `φ`. Let `s₁, s₂ < n / 2` with `0 < s₁ + s₂`, and put `s = s₁ + s₂ - n / 2`. This
file splits the product `\dot B^{s₁}_{2,2} × \dot B^{s₂}_{2,2} → \dot B^s_{2,q}` of
`TauCeti.HomogeneousBesovSpace.smulL` into Bony's three parts. For a frequency gap `N` they are

* the paraproduct `T_u v = ∑ₗ (∑_{j < l - N} Pⱼ u) · Pₗ v`,
* the paraproduct `T_v u = ∑ⱼ Pⱼ u · (∑_{l < j - N} Pₗ v)`,
* the remainder `R(u, v) = ∑_{|j - l| ≤ N} Pⱼ u · Pₗ v`.

Each is a continuous bilinear map with the same domain and target as the product, for every bump
function and every gap, with a bound independent of the gap. The three sets of pairs of indices
partition `ℤ × ℤ`, so the three parts add up to the product. The gap `N = 3` gives the trichotomy
`j ≤ l - 4`, `l ≤ j - 4`, `|j - l| ≤ 3`. The low-frequency part `∑_{j < m} Pⱼ u` and the gap `N`
follow the conventions of `TauCeti.BesovSpace.lowPass` and `TauCeti.BesovSpace.paraproductLpCLM`.

Below the critical order the low-frequency parts `∑_{j < m} Pⱼ u` are bounded functions
(`TauCeti.HomogeneousBesovSpace.lowPass`). So the terms of the two paraproducts are products of a
function in `L^∞` and a function in `L²`.

## Main declarations

* `TauCeti.HomogeneousBesovSpace.paraproductL`, `TauCeti.HomogeneousBesovSpace.paraproductRightL`
  and `TauCeti.HomogeneousBesovSpace.resonantL`: the three parts of the product.
* `TauCeti.HomogeneousBesovSpace.hasSum_paraproductL` and
  `TauCeti.HomogeneousBesovSpace.hasSum_paraproductRightL`: the paraproducts as series of products
  of a low-frequency part and a block.
* `TauCeti.HomogeneousBesovSpace.paraproductL_add_paraproductRightL_add_resonantL`: Bony's
  decomposition of the product.
* `TauCeti.HomogeneousBesovSpace.inclusion_paraproductL`,
  `TauCeti.HomogeneousBesovSpace.inclusion_paraproductRightL` and
  `TauCeti.HomogeneousBesovSpace.inclusion_resonantL`: the three parts do not depend on the fine
  index `q`.
* `TauCeti.HomogeneousBesovSpace.exists_norm_paraproductL_le`,
  `TauCeti.HomogeneousBesovSpace.exists_norm_paraproductRightL_le` and
  `TauCeti.HomogeneousBesovSpace.exists_norm_resonantL_le`: the bounds, uniform in the gap.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.6
  (the homogeneous paraproduct and remainder).
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric TemperedDistribution Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousBesovSpace

/-! ### The three parts of the product -/

variable {φ : ContDiffBump (0 : E)} {s₁ s₂ s : ℝ}
  (hs : s₁ + s₂ = s + (Module.finrank ℝ E : ℝ) / 2)
  (h₁ : s₁ < (Module.finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (Module.finrank ℝ E : ℝ) / 2)
  (h₀ : 0 < s₁ + s₂)

/-- **The homogeneous paraproduct** `T_u v = ∑ₗ (∑_{j < l - N} Pⱼ u) · Pₗ v`, in which `u` has the
lower frequency, as a continuous bilinear map
`\dot B^{s₁}_{2,2} × \dot B^{s₂}_{2,2} → \dot B^s_{2,q}`. -/
def paraproductL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    HomogeneousBesovSpace ℂ φ s₁ 2 2 →L[ℂ] HomogeneousBesovSpace F φ s₂ 2 2 →L[ℂ]
      HomogeneousBesovSpace F φ s 2 q :=
  smulOnL hs h₁ h₂ h₀ {x | x.1 + N < x.2} q

/-- **The homogeneous paraproduct** `T_v u = ∑ⱼ Pⱼ u · (∑_{l < j - N} Pₗ v)`, in which `v` has the
lower frequency, as a continuous bilinear map of `(u, v)`. -/
def paraproductRightL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    HomogeneousBesovSpace ℂ φ s₁ 2 2 →L[ℂ] HomogeneousBesovSpace F φ s₂ 2 2 →L[ℂ]
      HomogeneousBesovSpace F φ s 2 q :=
  smulOnL hs h₁ h₂ h₀ {x | x.2 + N < x.1} q

/-- **The homogeneous remainder** `R(u, v) = ∑_{|j - l| ≤ N} Pⱼ u · Pₗ v`, in which the two
frequencies are comparable, as a continuous bilinear map. -/
def resonantL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    HomogeneousBesovSpace ℂ φ s₁ 2 2 →L[ℂ] HomogeneousBesovSpace F φ s₂ 2 2 →L[ℂ]
      HomogeneousBesovSpace F φ s 2 q :=
  smulOnL hs h₁ h₂ h₀ {x | |x.1 - x.2| ≤ N} q

/-- The paraproduct `T_u v` is the part of the product carried by the pairs `j < l - N`. -/
theorem paraproductL_eq_smulOnL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    paraproductL (F := F) (φ := φ) hs h₁ h₂ h₀ N q =
      smulOnL hs h₁ h₂ h₀ {x | x.1 + N < x.2} q := (rfl)

/-- The paraproduct `T_v u` is the part of the product carried by the pairs `l < j - N`. -/
theorem paraproductRightL_eq_smulOnL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    paraproductRightL (F := F) (φ := φ) hs h₁ h₂ h₀ N q =
      smulOnL hs h₁ h₂ h₀ {x | x.2 + N < x.1} q := (rfl)

/-- The remainder is the part of the product carried by the pairs with `|j - l| ≤ N`. -/
theorem resonantL_eq_smulOnL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    resonantL (F := F) (φ := φ) hs h₁ h₂ h₀ N q =
      smulOnL hs h₁ h₂ h₀ {x | |x.1 - x.2| ≤ N} q := (rfl)

/-- The paraproduct `T_u v` does not depend on the fine index: its distribution is the same in
`\dot B^s_{2,q}` for every `1 ≤ q ≤ ∞`. -/
theorem toDistr_paraproductL_eq_toDistr_paraproductL (N : ℕ) (q q' : ℝ≥0∞) [Fact (1 ≤ q)]
    [Fact (1 ≤ q')] (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (paraproductL hs h₁ h₂ h₀ N q u v).toDistr =
      (paraproductL hs h₁ h₂ h₀ N q' u v).toDistr :=
  toDistr_smulOnL_eq_toDistr_smulOnL hs h₁ h₂ h₀ _ q q' u v

/-- The inclusion `\dot B^s_{2,q} ⊆ \dot B^s_{2,q'}`, `q ≤ q'`, maps the paraproduct `T_u v`
with fine index `q` to the one with fine index `q'`. -/
@[simp]
theorem inclusion_paraproductL (N : ℕ) {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hq : q ≤ q') (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    inclusion F φ s 2 hq (paraproductL hs h₁ h₂ h₀ N q u v) =
      paraproductL hs h₁ h₂ h₀ N q' u v :=
  inclusion_smulOnL hs h₁ h₂ h₀ _ hq u v

/-- The paraproduct `T_u v` vanishes at low frequencies. -/
@[simp]
theorem toDistr_paraproductL_mem_vanishingAtLowFrequencies (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (paraproductL hs h₁ h₂ h₀ N q u v).toDistr ∈ vanishingAtLowFrequencies F φ :=
  toDistr_smulOnL_mem_vanishingAtLowFrequencies hs h₁ h₂ h₀ _ q u v

/-- The paraproduct `T_v u` does not depend on the fine index: its distribution is the same in
`\dot B^s_{2,q}` for every `1 ≤ q ≤ ∞`. -/
theorem toDistr_paraproductRightL_eq_toDistr_paraproductRightL (N : ℕ) (q q' : ℝ≥0∞) [Fact (1 ≤ q)]
    [Fact (1 ≤ q')] (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (paraproductRightL hs h₁ h₂ h₀ N q u v).toDistr =
      (paraproductRightL hs h₁ h₂ h₀ N q' u v).toDistr :=
  toDistr_smulOnL_eq_toDistr_smulOnL hs h₁ h₂ h₀ _ q q' u v

/-- The inclusion `\dot B^s_{2,q} ⊆ \dot B^s_{2,q'}`, `q ≤ q'`, maps the paraproduct `T_v u`
with fine index `q` to the one with fine index `q'`. -/
@[simp]
theorem inclusion_paraproductRightL (N : ℕ) {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hq : q ≤ q') (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    inclusion F φ s 2 hq (paraproductRightL hs h₁ h₂ h₀ N q u v) =
      paraproductRightL hs h₁ h₂ h₀ N q' u v :=
  inclusion_smulOnL hs h₁ h₂ h₀ _ hq u v

/-- The paraproduct `T_v u` vanishes at low frequencies. -/
@[simp]
theorem toDistr_paraproductRightL_mem_vanishingAtLowFrequencies (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (paraproductRightL hs h₁ h₂ h₀ N q u v).toDistr ∈ vanishingAtLowFrequencies F φ :=
  toDistr_smulOnL_mem_vanishingAtLowFrequencies hs h₁ h₂ h₀ _ q u v

/-- The remainder does not depend on the fine index: its distribution is the same in
`\dot B^s_{2,q}` for every `1 ≤ q ≤ ∞`. -/
theorem toDistr_resonantL_eq_toDistr_resonantL (N : ℕ) (q q' : ℝ≥0∞) [Fact (1 ≤ q)]
    [Fact (1 ≤ q')] (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (resonantL hs h₁ h₂ h₀ N q u v).toDistr =
      (resonantL hs h₁ h₂ h₀ N q' u v).toDistr :=
  toDistr_smulOnL_eq_toDistr_smulOnL hs h₁ h₂ h₀ _ q q' u v

/-- The inclusion `\dot B^s_{2,q} ⊆ \dot B^s_{2,q'}`, `q ≤ q'`, maps the remainder
with fine index `q` to the one with fine index `q'`. -/
@[simp]
theorem inclusion_resonantL (N : ℕ) {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hq : q ≤ q') (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    inclusion F φ s 2 hq (resonantL hs h₁ h₂ h₀ N q u v) =
      resonantL hs h₁ h₂ h₀ N q' u v :=
  inclusion_smulOnL hs h₁ h₂ h₀ _ hq u v

/-- The remainder vanishes at low frequencies. -/
@[simp]
theorem toDistr_resonantL_mem_vanishingAtLowFrequencies (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (resonantL hs h₁ h₂ h₀ N q u v).toDistr ∈ vanishingAtLowFrequencies F φ :=
  toDistr_smulOnL_mem_vanishingAtLowFrequencies hs h₁ h₂ h₀ _ q u v

/-- **Bony's decomposition of the product**: `u v = T_u v + T_v u + R(u, v)`, for every
frequency gap `N`. Every pair of indices belongs to exactly one of the three sets `j < l - N`,
`l < j - N` and `|j - l| ≤ N`. -/
theorem paraproductL_add_paraproductRightL_add_resonantL (N : ℕ) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] :
    paraproductL (F := F) (φ := φ) hs h₁ h₂ h₀ N q + paraproductRightL hs h₁ h₂ h₀ N q +
      resonantL hs h₁ h₂ h₀ N q = smulL hs h₁ h₂ h₀ q := by
  have hd : Disjoint {x : ℤ × ℤ | x.1 + N < x.2} {x | x.2 + N < x.1} :=
    Set.disjoint_left.2 fun x hx hx' ↦ by
      simp only [Set.mem_ofPred_eq] at hx hx'
      omega
  have hd' : Disjoint ({x : ℤ × ℤ | x.1 + N < x.2} ∪ {x | x.2 + N < x.1})
      {x | |x.1 - x.2| ≤ N} :=
    Set.disjoint_left.2 fun x hx hx' ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq, abs_le] at hx hx'
      omega
  have hU : ({x : ℤ × ℤ | x.1 + N < x.2} ∪ {x | x.2 + N < x.1}) ∪ {x | |x.1 - x.2| ≤ N} =
      Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, abs_le, Set.mem_univ, iff_true]
    omega
  rw [← smulOnL_univ, ← hU, smulOnL_union hs h₁ h₂ h₀ hd', smulOnL_union hs h₁ h₂ h₀ hd,
    paraproductL, paraproductRightL, resonantL]

/-- **The bound for the paraproduct `T_u v`**, uniform in the frequency gap `N`. -/
theorem exists_norm_paraproductL_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ C : ℝ, ∀ (N : ℕ) (u : HomogeneousBesovSpace ℂ φ s₁ 2 2)
      (v : HomogeneousBesovSpace F φ s₂ 2 2),
      ‖paraproductL hs h₁ h₂ h₀ N q u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  (exists_norm_smulOnL_le hs h₁ h₂ h₀ q).imp fun _ hC _ ↦ hC _

/-- **The bound for the paraproduct `T_v u`**, uniform in the frequency gap `N`. -/
theorem exists_norm_paraproductRightL_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ C : ℝ, ∀ (N : ℕ) (u : HomogeneousBesovSpace ℂ φ s₁ 2 2)
      (v : HomogeneousBesovSpace F φ s₂ 2 2),
      ‖paraproductRightL hs h₁ h₂ h₀ N q u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  (exists_norm_smulOnL_le hs h₁ h₂ h₀ q).imp fun _ hC _ ↦ hC _

/-- **The bound for the remainder**, uniform in the frequency gap `N`. -/
theorem exists_norm_resonantL_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ C : ℝ, ∀ (N : ℕ) (u : HomogeneousBesovSpace ℂ φ s₁ 2 2)
      (v : HomogeneousBesovSpace F φ s₂ 2 2),
      ‖resonantL hs h₁ h₂ h₀ N q u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  (exists_norm_smulOnL_le hs h₁ h₂ h₀ q).imp fun _ hC _ ↦ hC _

/-! ### The paraproducts as series over the higher frequency -/

/-- **The low-frequency series under a linear map.** Let `w` be below the critical regularity, let
`T : L^∞ → L²` be linear and continuous, and let `f j` be the distribution of `T (Pⱼ w)`. Then the
distribution of `T (∑_{j < l - N} Pⱼ w)` is the sum of `f j` over `j + N < l`. -/
private theorem hasSum_indicator_map_lowPass {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {σ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hσ : RealizationCondition E σ p q) (w : HomogeneousBesovSpace G φ σ p q)
    {T : Lp G ∞ (volume : Measure E) →ₗ[ℂ] Lp F 2 (volume : Measure E)} (hT : Continuous T)
    {f : ℤ → 𝓢'(E, F)}
    (hf : ∀ j, (T ((inclusionOfExponentLE G φ q le_top w).block j) : 𝓢'(E, F)) = f j)
    (N : ℕ) (l : ℤ) :
    HasSum ({j : ℤ | j + N < l}.indicator f) (T (w.lowPass (l - N)) : 𝓢'(E, F)) := by
  refine (hasSum_int_iff_sub_natCast (m := l - N - 1) fun j hj ↦
    Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega) f).2 ?_
  refine (((hasSum_block_inclusionOfExponentLE_lowPass hσ w (l - N)).map T hT).map
    (Lp.toTemperedDistributionCLM F volume 2)
    (Lp.toTemperedDistributionCLM F volume 2).continuous).congr_fun fun k ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, Lp.toTemperedDistributionCLM_apply, hf]
  exact Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega) f

/-- The block `Pⱼ u` and the block of index `j` of the image of `u` under the Bernstein embedding
into `L^∞` are the same function. -/
private theorem block_inclusionOfExponentLE_top_ae_eq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {σ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : HomogeneousBesovSpace G φ σ p q) (j : ℤ) :
    (inclusionOfExponentLE G φ q le_top w).block j =ᵐ[volume] w.block j :=
  Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 <| by
    simp only [coe_block, toDistr_inclusionOfExponentLE]

/-- **The paraproduct as a series over the higher frequency**:
`T_u v = ∑ₗ (∑_{j < l - N} Pⱼ u) · Pₗ v`, in the tempered distributions. Each term is the product of
the bounded function `u.lowPass (l - N)` and the `L²` function `Pₗ v`. -/
theorem hasSum_paraproductL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    HasSum (fun l : ℤ ↦
      ((u.lowPass (l - N) • v.block l : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)))
      (paraproductL hs h₁ h₂ h₀ N q u v).toDistr := by
  have h := hasSum_smulOnL hs h₁ h₂ h₀ {x | x.1 + N < x.2} q u v
  rw [← (Equiv.prodComm ℤ ℤ).hasSum_iff] at h
  refine h.prod_fiberwise fun l ↦ ?_
  -- Multiply the series of the low-frequency part, which converges in `L^∞`, by `Pₗ v`.
  have hterm := hasSum_indicator_map_lowPass (.inl (by simpa [div_eq_mul_inv] using h₁)) u
    (T := (Lp.lpSMulₗ (r := 2) ℂ).flip (v.block l))
    (f := fun j ↦ ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
    ((Lp.continuous_lpSMul.comp (continuous_id.prodMk continuous_const)).congr fun g ↦
      (Lp.lpSMulₗ_apply_apply ℂ g (v.block l)).symm)
    (fun j ↦ by
      rw [LinearMap.flip_apply, Lp.lpSMulₗ_apply_apply]
      exact Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq
        (block_inclusionOfExponentLE_top_ae_eq u j) .rfl) N l
  rw [LinearMap.flip_apply, Lp.lpSMulₗ_apply_apply] at hterm
  refine hterm.congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Set.indicator_apply,
    Set.mem_ofPred_eq]

/-- **The paraproduct with `v` at the lower frequency as a series over the higher frequency**:
`T_v u = ∑ⱼ Pⱼ u · (∑_{l < j - N} Pₗ v)`, in the tempered distributions. -/
theorem hasSum_paraproductRightL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    HasSum (fun j : ℤ ↦
      ((u.block j • v.lowPass (j - N) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)))
      (paraproductRightL hs h₁ h₂ h₀ N q u v).toDistr := by
  refine (hasSum_smulOnL hs h₁ h₂ h₀ {x | x.2 + N < x.1} q u v).prod_fiberwise fun j ↦ ?_
  have hterm := hasSum_indicator_map_lowPass (.inl (by simpa [div_eq_mul_inv] using h₂)) v
    (T := Lp.lpSMulₗ (r := 2) ℂ (u.block j))
    (f := fun l ↦ ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
    ((Lp.continuous_lpSMul.comp (continuous_const.prodMk continuous_id)).congr fun g ↦
      (Lp.lpSMulₗ_apply_apply ℂ (u.block j) g).symm)
    (fun l ↦ by
      rw [Lp.lpSMulₗ_apply_apply]
      exact Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq .rfl
        (block_inclusionOfExponentLE_top_ae_eq v l)) N j
  rw [Lp.lpSMulₗ_apply_apply] at hterm
  refine hterm.congr_fun fun l ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- **The remainder as a series**: `R(u, v) = ∑_{|j - l| ≤ N} Pⱼ u · Pₗ v`, which converges
unconditionally in the tempered distributions. -/
theorem hasSum_resonantL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    HasSum (fun x : {x : ℤ × ℤ | |x.1 - x.2| ≤ N} ↦
      ((u.block x.val.1 • v.block x.val.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
      (resonantL hs h₁ h₂ h₀ N q u v).toDistr :=
  hasSum_subtype_iff_indicator.2 (hasSum_smulOnL hs h₁ h₂ h₀ _ q u v)

end TauCeti.HomogeneousBesovSpace
