/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

Below the critical order, `s < n / p`, Bernstein's inequality shows that the low-frequency part
`∑_{j < m} Pⱼ u` of `u ∈ \dot B^s_{p,q}` converges in `L^∞`, with norm at most
`C 2^{m (n/p - s)} ‖u‖`. So the terms of the two paraproducts are products of a function in `L^∞`
and a function in `L²`.

## Main declarations

* `TauCeti.HomogeneousBesovSpace.lowPass`: the low-frequency part `∑_{j < m} Pⱼ u` in `L^∞`, with
  `hasSum_lowPass`, `exists_norm_lowPass_le` and `coe_lowPass_of_mem_vanishingAtLowFrequencies`
  in the same namespace.
* `TauCeti.HomogeneousBesovSpace.paraproductL`, `TauCeti.HomogeneousBesovSpace.paraproductRightL`
  and `TauCeti.HomogeneousBesovSpace.resonantL`: the three parts of the product.
* `TauCeti.HomogeneousBesovSpace.hasSum_paraproductL` and
  `TauCeti.HomogeneousBesovSpace.hasSum_paraproductRightL`: the paraproducts as series of products
  of a low-frequency part and a block.
* `TauCeti.HomogeneousBesovSpace.paraproductL_add_paraproductRightL_add_resonantL`: Bony's
  decomposition of the product.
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

/-! ### Low-frequency parts -/

section LowPass

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Each block of `u` is a bounded function, by Bernstein's inequality. -/
private theorem exists_blockTop (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    ∃ g : Lp F ∞ (volume : Measure E), (u.block j : 𝓢'(E, F)) = g := by
  obtain ⟨_, -, hB⟩ :=
    exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (le_top : p ≤ ∞)
  obtain ⟨g, hg, -⟩ := hB j u.toDistr (u.block j) (coe_block u j).symm
  exact ⟨g, (coe_block u j).trans hg⟩

/-- The block `Pⱼ u` as a bounded function. -/
private def blockTop (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) : Lp F ∞ (volume : Measure E) :=
  (exists_blockTop u j).choose

private theorem coe_blockTop (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (u.blockTop j : 𝓢'(E, F)) = u.block j :=
  (exists_blockTop u j).choose_spec.symm

/-- **The low-frequency part `∑_{j < m} Pⱼ u`** of an element of `\dot B^s_{p,q}`, as a bounded
function. For `s < n / p` the series converges in `L^∞`
(`TauCeti.HomogeneousBesovSpace.hasSum_lowPass`). -/
def lowPass (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) : Lp F ∞ (volume : Measure E) :=
  ∑' k : ℕ, u.blockTop (m - 1 - k)

variable [Fact (1 ≤ q)]

variable (F φ q) in
private theorem exists_hasSum_blockTop_and_norm_le (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HomogeneousBesovSpace F φ s p q) (m : ℤ),
      HasSum (fun k : ℕ ↦ u.blockTop (m - 1 - k)) (u.lowPass m) ∧
        ‖u.lowPass m‖ ≤ C * 2 ^ ((Module.finrank ℝ E * p.toReal⁻¹ - s) * m) * ‖u‖ := by
  obtain ⟨C, hC, hB⟩ :=
    exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (le_top : p ≤ ∞)
  simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hB
  set c : ℝ := Module.finrank ℝ E * p.toReal⁻¹
  set r : ℝ := 2 ^ (-(c - s))
  have hr0 : 0 ≤ r := by positivity
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hle (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) (k : ℕ) :
      ‖u.blockTop (m - k)‖ ≤ C * 2 ^ ((c - s) * m) * ‖u‖ * r ^ k := by
    obtain ⟨g, hg, hgn⟩ := hB (m - k) u.toDistr (u.block (m - k)) (coe_block u _).symm
    obtain rfl : u.blockTop (m - k) = g :=
      Lp.toTemperedDistribution_injective <| by
        dsimp only
        rw [coe_blockTop, coe_block, hg]
    have hw : (2 : ℝ) ^ (c * (m - k : ℤ)) =
        2 ^ ((c - s) * m) * r ^ k * 2 ^ (s * (m - k : ℤ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      push_cast
      ring_nf
    calc ‖u.blockTop (m - k)‖
        ≤ C * 2 ^ (c * (m - k : ℤ)) * ‖u.block (m - k)‖ := hgn
      _ = C * 2 ^ ((c - s) * m) * r ^ k * (2 ^ (s * (m - k : ℤ)) * ‖u.block (m - k)‖) := by
          rw [hw]
          ring
      _ ≤ C * 2 ^ ((c - s) * m) * r ^ k * ‖u‖ := by
          gcongr
          exact rpow_mul_norm_block_le u _
      _ = _ := by ring
  have hgeom := hasSum_geometric_of_lt_one hr0 hr
  refine ⟨C * r * (1 - r)⁻¹, mul_nonneg (mul_nonneg hC hr0) (inv_nonneg.2 (by linarith)),
    fun u m ↦ ?_⟩
  have hb := hgeom.mul_left (C * 2 ^ ((c - s) * (m - 1 : ℤ)) * ‖u‖)
  have hw : (2 : ℝ) ^ ((c - s) * (m - 1 : ℤ)) = 2 ^ ((c - s) * m) * r := by
    rw [← Real.rpow_add two_pos]
    push_cast
    ring_nf
  have hsum : HasSum (fun k : ℕ ↦ u.blockTop (m - 1 - k)) (u.lowPass m) :=
    (hb.summable.of_norm_bounded (hle u (m - 1))).hasSum
  exact ⟨hsum, (hsum.norm_le_of_bounded hb (hle u (m - 1))).trans_eq (by rw [hw]; ring)⟩

/-- Below the critical order the low-frequency part is the sum `∑_{k ≥ 0} P_{m - 1 - k} u`,
in the tempered distributions. -/
theorem hasSum_lowPass (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    HasSum (fun k : ℕ ↦ (u.block (m - 1 - k) : 𝓢'(E, F))) (u.lowPass m : 𝓢'(E, F)) := by
  obtain ⟨_, -, h⟩ := exists_hasSum_blockTop_and_norm_le F φ q hs
  simpa only [Function.comp_def, Lp.toTemperedDistributionCLM_apply, coe_blockTop] using
    (h u m).1.map (Lp.toTemperedDistributionCLM F volume ∞)
      (Lp.toTemperedDistributionCLM F volume ∞).continuous

variable (F φ q) in
/-- **Bernstein's bound for the low-frequency part.** For `s < n / p` there is `C` with
`‖∑_{j < m} Pⱼ u‖_∞ ≤ C 2^{m (n/p - s)} ‖u‖` for all `u ∈ \dot B^s_{p,q}` and `m ∈ ℤ`. -/
theorem exists_norm_lowPass_le (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HomogeneousBesovSpace F φ s p q) (m : ℤ),
      ‖u.lowPass m‖ ≤ C * 2 ^ ((Module.finrank ℝ E * p.toReal⁻¹ - s) * m) * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_hasSum_blockTop_and_norm_le F φ q hs
  exact ⟨C, hC, fun u m ↦ (h u m).2⟩

/-- **The low-frequency part is the Fourier truncation** `𝓕⁻ (φ (2^{-(m-1)} ·) 𝓕 u)` when the
distribution of `u` vanishes at low frequencies, as it does for the realisation of a class in
`\dot B^s_{p,q}`. -/
theorem coe_lowPass_of_mem_vanishingAtLowFrequencies (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    {u : HomogeneousBesovSpace F φ s p q} (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ)
    (m : ℤ) : (u.lowPass m : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (m - 1))⁻¹ • ξ) : ℂ)) u.toDistr := by
  have h := (hasSum_lowPass hs u m).tendsto_sum_Ioc_atBot (f := fun j ↦ (u.block j : 𝓢'(E, F)))
  have h' := (tendsto_const_nhds (x := fourierMultiplierCLM F
    (fun ξ ↦ (φ (((2 : ℝ) ^ (m - 1))⁻¹ • ξ) : ℂ)) u.toDistr)).sub
      ((mem_vanishingAtLowFrequencies_iff φ).1 hu)
  rw [sub_zero] at h'
  refine tendsto_nhds_unique h (h'.congr' ?_)
  filter_upwards [eventually_le_atBot (m - 1)] with a ha
  have hsum := congr($(sum_homogeneousLittlewoodPaleyBlock_Ioc (F := F) φ ha) u.toDistr)
  simp only [coe_block]
  simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply] using hsum.symm

/-- The low-frequency part is additive below the critical order. -/
theorem lowPass_add (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (u v : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    (u + v).lowPass m = u.lowPass m + v.lowPass m :=
  Lp.toTemperedDistribution_injective <| (hasSum_lowPass hs (u + v) m).unique <| by
    simpa only [block_add, Lp.toTemperedDistribution_add] using
      (hasSum_lowPass hs u m).add (hasSum_lowPass hs v m)

/-- The low-frequency part commutes with scalars below the critical order. -/
theorem lowPass_smul (hs : s < Module.finrank ℝ E * p.toReal⁻¹) (c : ℂ)
    (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    (c • u).lowPass m = c • u.lowPass m :=
  Lp.toTemperedDistribution_injective <| (hasSum_lowPass hs (c • u) m).unique <| by
    simpa only [block_smul, Lp.toTemperedDistribution_smul] using
      (hasSum_lowPass hs u m).const_smul c

end LowPass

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

/-- A series over `ℤ` supported on `j ≤ m` is a series over the distances `m - j ∈ ℕ`. -/
private theorem hasSum_indicator_of_hasSum_sub {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {a : M} {m : ℤ} {S : Set ℤ} (hS : ∀ j, j ∈ S ↔ j ≤ m)
    (h : HasSum (fun k : ℕ ↦ f (m - k)) a) : HasSum (S.indicator f) a := by
  have hinj : Function.Injective fun k : ℕ ↦ m - (k : ℤ) := fun a b hab ↦ by
    simp only at hab
    omega
  refine (hinj.hasSum_iff fun j hj ↦ Set.indicator_of_notMem (fun hjS ↦ hj ?_) f).1 ?_
  · have := (hS j).1 hjS
    exact ⟨(m - j).toNat, by simp only; omega⟩
  · refine h.congr_fun fun k ↦ ?_
    exact Set.indicator_of_mem ((hS _).2 (sub_le_self m k.cast_nonneg)) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem two_mul_inv_two : (Module.finrank ℝ E : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ =
    Module.finrank ℝ E / 2 := by
  norm_num [div_eq_mul_inv]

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
  obtain ⟨_, -, hlow⟩ := exists_hasSum_blockTop_and_norm_le ℂ φ 2 (s := s₁) (p := 2)
    (h₁.trans_eq two_mul_inv_two.symm)
  -- Multiply the series of the low-frequency part, which converges in `L^∞`, by `Pₗ v`.
  have hterm := ((hlow u (l - N)).1.map
    ((Lp.lpSMulₗ (p := ∞) (q := 2) (r := 2) (𝕜 := ℂ) (E := F) (μ := (volume : Measure E))
      ℂ).flip (v.block l))
    ((Lp.continuous_lpSMul.comp (continuous_id.prodMk continuous_const)).congr fun f ↦
      (Lp.lpSMulₗ_apply_apply ℂ f (v.block l)).symm)).map
    (Lp.toTemperedDistributionCLM F volume 2) (Lp.toTemperedDistributionCLM F volume 2).continuous
  simp only [Function.comp_def, LinearMap.flip_apply, Lp.lpSMulₗ_apply_apply,
    Lp.toTemperedDistributionCLM_apply] at hterm
  refine (hasSum_indicator_of_hasSum_sub (S := {j | j + N < l}) (m := l - N - 1)
    (f := fun j ↦ ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
    (fun j ↦ by simp only [Set.mem_ofPred_eq]; omega) (hterm.congr_fun fun k ↦ ?_)).congr_fun
    fun j ↦ rfl
  exact Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq (r := 1) (r' := 2)
    (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (coe_blockTop u _).symm) .rfl

/-- **The paraproduct with `v` at the lower frequency as a series over the higher frequency**:
`T_v u = ∑ⱼ Pⱼ u · (∑_{l < j - N} Pₗ v)`, in the tempered distributions. -/
theorem hasSum_paraproductRightL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    HasSum (fun j : ℤ ↦
      ((u.block j • v.lowPass (j - N) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)))
      (paraproductRightL hs h₁ h₂ h₀ N q u v).toDistr := by
  have h := hasSum_smulOnL hs h₁ h₂ h₀ {x | x.2 + N < x.1} q u v
  refine h.prod_fiberwise fun j ↦ ?_
  obtain ⟨_, -, hlow⟩ := exists_hasSum_blockTop_and_norm_le F φ 2 (s := s₂) (p := 2)
    (h₂.trans_eq two_mul_inv_two.symm)
  have hterm := ((hlow v (j - N)).1.map
    (Lp.lpSMulₗ (p := 2) (q := ∞) (r := 2) (𝕜 := ℂ) (E := F) (μ := (volume : Measure E))
      ℂ (u.block j))
    ((Lp.continuous_lpSMul.comp (continuous_const.prodMk continuous_id)).congr fun g ↦
      (Lp.lpSMulₗ_apply_apply ℂ (u.block j) g).symm)).map
    (Lp.toTemperedDistributionCLM F volume 2) (Lp.toTemperedDistributionCLM F volume 2).continuous
  simp only [Function.comp_def, Lp.lpSMulₗ_apply_apply, Lp.toTemperedDistributionCLM_apply] at hterm
  refine (hasSum_indicator_of_hasSum_sub (S := {l | l + N < j}) (m := j - N - 1)
    (f := fun l ↦ ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
    (fun l ↦ by simp only [Set.mem_ofPred_eq]; omega) (hterm.congr_fun fun k ↦ ?_)).congr_fun
    fun l ↦ rfl
  exact Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq (r := 1) (r' := 2) .rfl
    (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (coe_blockTop v _).symm)

/-- **The remainder as a series**: `R(u, v) = ∑_{|j - l| ≤ N} Pⱼ u · Pₗ v`, which converges
unconditionally in the tempered distributions. -/
theorem hasSum_resonantL (N : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    HasSum (fun x : {x : ℤ × ℤ | |x.1 - x.2| ≤ N} ↦
      ((u.block x.val.1 • v.block x.val.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
      (resonantL hs h₁ h₂ h₀ N q u v).toDistr :=
  hasSum_subtype_iff_indicator.2 (hasSum_smulOnL hs h₁ h₂ h₀ _ q u v)

end TauCeti.HomogeneousBesovSpace
