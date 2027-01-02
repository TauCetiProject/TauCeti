/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousReconstruction
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.DyadicPartition
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Lp
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Data.ENNReal.Finrank

/-!
# Realisation of homogeneous Besov spaces in `𝓢'_h`

The homogeneous Besov seminorm `‖·‖_{\dot B^s_{p,q}}` only sees `u` modulo spectrum at the origin.
Below the critical regularity, that is for `s < n / p`, or `s = n / p` and `q ≤ 1`, where `n` is the
dimension of `E`, the blocks `ψⱼ(D) u` of `u ∈ \dot B^s_{p,q}` sum unconditionally in `𝓢'`, for
every smooth homogeneous dyadic partition `ψ`
(`TemperedDistribution.MemHomogeneousBesov.exists_hasSum_fourierMultiplierCLM`). Their sum does not
depend on `ψ`: it is the unique representative of the class of `u` in the space `𝓢'_h` of tempered
distributions vanishing at low frequencies
(`TemperedDistribution.MemHomogeneousBesov.existsUnique_mem_vanishingAtLowFrequencies`). On the
bundled space this gives the **realisation**
`TauCeti.HomogeneousBesovSpace.realization : \dot B^s_{p,q} →ₗ[ℂ] 𝓢'(E, F)`, a linear map that
takes values in `𝓢'_h` and, for `1 ≤ q`, vanishes exactly on the null space of the seminorm.

The series converges because its low-frequency half does so in `L^∞`. By Bernstein's inequality
`\dot B^s_{p,q} ⊆ \dot B^{s - n/p}_{∞,q}`, so `‖ψⱼ(D) u‖_∞ = 2^{j (n/p - s)} bⱼ` with `b ∈ ℓ^q(ℤ)`.
This is summable over `j ≤ 0`: geometrically when `s < n / p`, since `b` is bounded, and by the
summability of `b` when `s = n / p` and `q ≤ 1`. The high-frequency half converges for every
tempered distribution.

For `1 ≤ p < ∞` on a nontrivial space, `Lᵖ ⊆ \dot B^0_{p,∞}` and every `Lᵖ` function lies in `𝓢'_h`,
so `f = ∑_{j ∈ ℤ} ψⱼ(D) f` for `f ∈ Lᵖ`
(`TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_ne_top`).

The space `𝓢'_h` is defined through a bump function `φ`, here the one from which the Besov space is
built. The realisation lies in the space `𝓢'_h` of every bump function
(`TauCeti.HomogeneousBesovSpace.realization_mem`), because the blocks `Pⱼ u` tend to `0` in `L^∞` as
`j → -∞`.

## Main declarations

* `TemperedDistribution.MemHomogeneousBesov.exists_hasSum_fourierMultiplierCLM`: below the critical
  regularity, the reconstruction modulo distributions with spectrum at the origin from the blocks of
  any smooth homogeneous dyadic partition, and
  `TemperedDistribution.MemHomogeneousBesov.hasSum_fourierMultiplierCLM`: the exact reconstruction
  of an element of `𝓢'_h`.
* `TemperedDistribution.MemHomogeneousBesov.existsUnique_mem_vanishingAtLowFrequencies`: the
  unique representative in `𝓢'_h` below the critical regularity.
* `TemperedDistribution.MemHomogeneousBesov.mem_vanishingAtLowFrequencies_of_bump`: for
  `s < n / p`, or `s = n / p` and `q < ∞`, an element of `\dot B^s_{p,q}` in the space `𝓢'_h` of one
  bump function lies in that of every other.
* `TauCeti.HomogeneousBesovSpace.realization`: the realisation as a linear map, with
  `realization_mem`, `isVanishingOn_fourier_toDistr_sub_realization`, `hasSum_realization`,
  `tendsto_sum_realization` and `realization_eq_zero_iff`.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_ne_top`: every `Lᵖ` function,
  `p < ∞`, is the sum of its blocks.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Definition 2.15
  and Theorem 2.25 of Section 2.3 (homogeneous Besov spaces as subspaces of `𝓢'_h`; here `𝓢'_h`
  is the weaker `𝓢'`-convergence variant, see `TemperedDistribution.vanishingAtLowFrequencies`).
-/

public section

open Filter MeasureTheory Topology
open FourierTransform Distribution
open scoped SchwartzMap ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace F]

/-- **The low-frequency blocks are summable in `L^∞`, below the critical regularity.** Let
`u ∈ \dot B^s_{p,q}` with `s < n / p`, or `s = n / p` and `q ≤ 1`. For every smooth homogeneous
dyadic partition `ψ`, the blocks `ψ₋ₖ(D) u`, `k ∈ ℕ`, are bounded functions with summable norms. -/
private theorem MemHomogeneousBesov.exists_fourierMultiplierCLM_eq_and_summable {ψ : ℤ → E → ℝ}
    (hψ : TauCeti.IsHomogeneousDyadicPartition ψ) {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹ ∨ (s = Module.finrank ℝ E * p.toReal⁻¹ ∧ q ≤ 1)) :
    ∃ g : ℕ → Lp F ∞ (volume : Measure E),
      (∀ k : ℕ, fourierMultiplierCLM F (fun ξ ↦ (ψ (-k) ξ : ℂ)) u = g k) ∧
        Summable fun k ↦ ‖g k‖ := by
  obtain ⟨b, hb, g, hg, hgb⟩ := hu.exists_fourierMultiplierCLM_eq_and_norm_eq hψ
  exact ⟨fun k ↦ g (-k), fun k ↦ hg (-k),
    (hb.summable_two_rpow_mul_neg hs).congr fun k ↦ (hgb (-k)).symm⟩

/-- **Reconstruction modulo spectrum at the origin, below the critical regularity.** Let
`u ∈ \dot B^s_{p,q}` with `s < n / p`, or `s = n / p` and `q ≤ 1`, where `n` is the dimension of `E`
and `1/∞ = 0`. For every smooth homogeneous dyadic partition `ψ`, not only for the one from which
the Besov space is built, the series `∑_{j ∈ ℤ} ψⱼ(D) u` converges unconditionally in the tempered
distributions. Its sum `v` lies in the space `𝓢'_h` of every bump function, and the Fourier
transform of `u - v` vanishes on `E \ {0}`: `u` is the sum of its blocks modulo a distribution with
spectrum at the origin. By `TemperedDistribution.eq_of_mem_vanishingAtLowFrequencies`, `v` does not
depend on `ψ`. -/
theorem MemHomogeneousBesov.exists_hasSum_fourierMultiplierCLM {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹ ∨ (s = Module.finrank ℝ E * p.toReal⁻¹ ∧ q ≤ 1))
    {ψ : ℤ → E → ℝ} (hψ : TauCeti.IsHomogeneousDyadicPartition ψ) :
    ∃ v : 𝓢'(E, F), HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) v ∧
      IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ ∧
        ∀ φ' : ContDiffBump (0 : E), v ∈ vanishingAtLowFrequencies F φ' :=
  have ⟨_, hg, hsum⟩ := hu.exists_fourierMultiplierCLM_eq_and_summable hψ hs
  hψ.exists_hasSum_fourierMultiplierCLM_of_summable hg hsum

/-- **Reconstruction in `𝓢'_h`, below the critical regularity.** Let `u ∈ \dot B^s_{p,q}` with
`s < n / p`, or `s = n / p` and `q ≤ 1`, where `n` is the dimension of `E` and `1/∞ = 0`. If `u`
lies in the space `𝓢'_h` of some bump function, then `u = ∑_{j ∈ ℤ} ψⱼ(D) u` unconditionally in the
tempered distributions, for every smooth homogeneous dyadic partition `ψ`. -/
theorem MemHomogeneousBesov.hasSum_fourierMultiplierCLM {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹ ∨ (s = Module.finrank ℝ E * p.toReal⁻¹ ∧ q ≤ 1))
    {φ' : ContDiffBump (0 : E)} (hu' : u ∈ vanishingAtLowFrequencies F φ')
    {ψ : ℤ → E → ℝ} (hψ : TauCeti.IsHomogeneousDyadicPartition ψ) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) u :=
  have ⟨_, hg, hsum⟩ := hu.exists_fourierMultiplierCLM_eq_and_summable hψ hs
  hψ.hasSum_fourierMultiplierCLM_of_summable hu' hg hsum

/-- **The realisation of a homogeneous Besov class.** Let `u ∈ \dot B^s_{p,q}` with `s < n / p`, or
`s = n / p` and `q ≤ 1`, where `n` is the dimension of `E` and `1/∞ = 0`. Then there is exactly one
`v` in the space `𝓢'_h` of `φ` such that `u - v` has spectrum at the origin. On the bundled space,
`TauCeti.HomogeneousBesovSpace.hasSum_realization` shows that `v` is the sum `∑_{j ∈ ℤ} ψⱼ(D) u` of
the blocks of `u` for any smooth homogeneous dyadic partition `ψ`, and
`TauCeti.HomogeneousBesovSpace.memHomogeneousBesov_realization` that `v` lies in
`\dot B^s_{p,q}`. -/
theorem MemHomogeneousBesov.existsUnique_mem_vanishingAtLowFrequencies {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹ ∨ (s = Module.finrank ℝ E * p.toReal⁻¹ ∧ q ≤ 1)) :
    ∃! v : 𝓢'(E, F), v ∈ vanishingAtLowFrequencies F φ ∧
      IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ := by
  obtain ⟨v, -, hv, hmem⟩ :=
    hu.exists_hasSum_fourierMultiplierCLM hs φ.isHomogeneousDyadicPartition_littlewoodPaley
  refine ⟨v, ⟨hmem φ, hv⟩, fun w ⟨hw, hw'⟩ ↦ ?_⟩
  refine eq_of_mem_vanishingAtLowFrequencies φ hw (hmem φ) ?_
  rw [← sub_sub_sub_cancel_left v w u, fourier_sub]
  exact hv.sub hw'

/-- **Independence of the bump function, up to the critical regularity.** Let `u ∈ \dot B^s_{p,q}`
with `s < n / p`, or `s = n / p` and `q < ∞`, where `n` is the dimension of `E` and `1/∞ = 0`. If
`u` lies in the space `𝓢'_h` of some bump function `φ₁`, then it lies in the space `𝓢'_h` of every
bump function `φ'`: the blocks of `u` tend to `0` in `L^∞` as `j → -∞`. -/
theorem MemHomogeneousBesov.mem_vanishingAtLowFrequencies_of_bump {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹ ∨ (s = Module.finrank ℝ E * p.toReal⁻¹ ∧ q ≠ ∞))
    {φ₁ : ContDiffBump (0 : E)} (hu' : u ∈ vanishingAtLowFrequencies F φ₁)
    (φ' : ContDiffBump (0 : E)) : u ∈ vanishingAtLowFrequencies F φ' := by
  obtain ⟨b, hb, g, hg, hgb⟩ :=
    hu.exists_fourierMultiplierCLM_eq_and_norm_eq φ₁.isHomogeneousDyadicPartition_littlewoodPaley
  exact mem_vanishingAtLowFrequencies_of_tendsto_block hu'
    (.of_forall fun j ↦ (homogeneousLittlewoodPaleyBlock_apply φ₁ j u).trans (hg j))
    (squeeze_zero_norm (fun j ↦ (hgb j).le) (hb.tendsto_two_rpow_mul_atBot hs)) φ'

end TemperedDistribution

namespace TauCeti.HomogeneousBesovSpace

open TemperedDistribution

variable (E) in
/-- The critical-regularity condition `s < n / p`, or `s = n / p` and `q ≤ 1`, where `n` is the
dimension of `E` and `1/∞ = 0`, under which `\dot B^s_{p,q}` is realised in `𝓢'_h`. -/
abbrev RealizationCondition (s : ℝ) (p q : ℝ≥0∞) : Prop :=
  s < Module.finrank ℝ E * p.toReal⁻¹ ∨ (s = Module.finrank ℝ E * p.toReal⁻¹ ∧ q ≤ 1)

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At `p = 2` and `q ≤ 1` the realisation condition is `s ≤ n / 2`. -/
theorem realizationCondition_two_of_le (hs : s ≤ (Module.finrank ℝ E : ℝ) / 2) (hq : q ≤ 1) :
    RealizationCondition E s 2 q :=
  hs.lt_or_eq.imp (fun h ↦ by simpa [div_eq_mul_inv] using h)
    fun h ↦ ⟨by simp [h, div_eq_mul_inv], hq⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The order `1` is below the critical order `n / 2` in dimension `n > 2`, so classes in
`\dot B^1_{2,2}` are realised in `𝓢'_h`. -/
theorem realizationCondition_one_two_two (hd : 2 < Module.finrank ℝ E) :
    RealizationCondition E 1 2 2 :=
  .inl (TauCeti.one_lt_finrank_mul_inv_toReal_two hd)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `r ∈ [0, ∞]` and `0 < a < ∞` the order `n / 2 - n / r - 1 / a`, the scaling-critical
regularity of a Strichartz pair `(a, r)`, is below `n / 2`, so the classes of
`\dot B^{n / 2 - n / r - 1 / a}_{2,q}` are realised in `𝓢'_h` for every `q`. -/
theorem realizationCondition_sub_sub_inv_two {r : ℝ≥0∞} {a : NNReal} (ha : a ≠ 0) :
    RealizationCondition E ((Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * (r⁻¹).toReal - (a : ℝ)⁻¹) 2 q := by
  have ha' : 0 < (a : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 ha)
  have h : 0 ≤ (Module.finrank ℝ E : ℝ) * (r⁻¹).toReal := by positivity
  refine .inl ?_
  rw [ENNReal.toReal_ofNat, ← div_eq_mul_inv]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `r ∈ [0, ∞]` the order `n / 2 - n / r` is at most `n / 2`, so the classes of
`\dot B^{n / 2 - n / r}_{2,1}` are realised in `𝓢'_h`. -/
theorem realizationCondition_sub_two_one {r : ℝ≥0∞} :
    RealizationCondition E ((Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * (r⁻¹).toReal) 2 1 :=
  realizationCondition_two_of_le (sub_le_self _ (by positivity)) le_rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- In positive dimension and for `0 < r < ∞` the order `n / 2 - n / r` is below `n / 2`, so the
classes of `\dot B^{n / 2 - n / r}_{2,q}` are realised in `𝓢'_h` for every `q`. -/
theorem realizationCondition_sub_two [Nontrivial E] {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞) :
    RealizationCondition E ((Module.finrank ℝ E : ℝ) / 2 -
      Module.finrank ℝ E * (r⁻¹).toReal) 2 q := by
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have h := mul_pos hn (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hr) (ENNReal.inv_ne_top.2 hr0))
  refine .inl ?_
  rw [ENNReal.toReal_ofNat, ← div_eq_mul_inv]
  linarith

/-- The representative in `𝓢'_h` of an element of `\dot B^s_{p,q}`, used to build
`TauCeti.HomogeneousBesovSpace.realization`. -/
private noncomputable def realizationFun (hs : RealizationCondition E s p q)
    (u : HomogeneousBesovSpace F φ s p q) : 𝓢'(E, F) :=
  ((memHomogeneousBesov_toDistr u).existsUnique_mem_vanishingAtLowFrequencies hs).exists.choose

private theorem realizationFun_spec (hs : RealizationCondition E s p q)
    (u : HomogeneousBesovSpace F φ s p q) :
    realizationFun hs u ∈ vanishingAtLowFrequencies F φ ∧
      IsVanishingOn (𝓕 (u.toDistr - realizationFun hs u) : 𝓢'(E, F)) {0}ᶜ :=
  ((memHomogeneousBesov_toDistr u).existsUnique_mem_vanishingAtLowFrequencies hs).exists.choose_spec

private theorem realizationFun_eq (hs : RealizationCondition E s p q)
    (u : HomogeneousBesovSpace F φ s p q) {v : 𝓢'(E, F)} (hv : v ∈ vanishingAtLowFrequencies F φ)
    (h : IsVanishingOn (𝓕 (u.toDistr - v) : 𝓢'(E, F)) {0}ᶜ) : realizationFun hs u = v :=
  ((memHomogeneousBesov_toDistr u).existsUnique_mem_vanishingAtLowFrequencies hs).unique
    (realizationFun_spec hs u) ⟨hv, h⟩

/-- **The realisation of `\dot B^s_{p,q}` in `𝓢'_h`.** For `s < n / p`, or `s = n / p` and `q ≤ 1`,
each element `u` has a unique representative in `𝓢'_h` modulo distributions with spectrum at the
origin, the sum `∑_{j ∈ ℤ} Pⱼ u` of its homogeneous blocks; this is a linear map. -/
noncomputable def realization (hs : RealizationCondition E s p q) :
    HomogeneousBesovSpace F φ s p q →ₗ[ℂ] 𝓢'(E, F) where
  toFun := realizationFun hs
  map_add' u v := by
    refine realizationFun_eq hs (u + v)
      (add_mem (realizationFun_spec hs u).1 (realizationFun_spec hs v).1) ?_
    rw [toDistr_add, add_sub_add_comm, FourierAdd.fourier_add]
    exact (realizationFun_spec hs u).2.add (realizationFun_spec hs v).2
  map_smul' c u := by
    refine realizationFun_eq hs (c • u)
      (Submodule.smul_mem _ c (realizationFun_spec hs u).1) ?_
    rw [toDistr_smul, RingHom.id_apply, ← smul_sub, fourier_smul]
    exact (realizationFun_spec hs u).2.smul c

variable (hs : RealizationCondition E s p q)

/-- The realisation differs from the distribution of `u` by a distribution with spectrum at the
origin. -/
theorem isVanishingOn_fourier_toDistr_sub_realization (u : HomogeneousBesovSpace F φ s p q) :
    IsVanishingOn (𝓕 (u.toDistr - realization hs u) : 𝓢'(E, F)) {0}ᶜ :=
  (realizationFun_spec hs u).2

/-- The realisation of `u` lies in `\dot B^s_{p,q}`. -/
theorem memHomogeneousBesov_realization (u : HomogeneousBesovSpace F φ s p q) :
    (realization hs u).MemHomogeneousBesov φ s p q :=
  (memHomogeneousBesov_toDistr u).of_isVanishingOn_fourier_sub
    (isVanishingOn_fourier_toDistr_sub_realization hs u)

/-- The realisation lies in the space `𝓢'_h` of every bump function `φ'`, not only of the bump
function `φ` from which the Besov space is built. -/
@[simp]
theorem realization_mem (u : HomogeneousBesovSpace F φ s p q) (φ' : ContDiffBump (0 : E)) :
    realization hs u ∈ vanishingAtLowFrequencies F φ' :=
  (memHomogeneousBesov_realization hs u).mem_vanishingAtLowFrequencies_of_bump
    (hs.imp_right (.imp_right fun hq ↦ ne_top_of_le_ne_top ENNReal.one_ne_top hq))
    (realizationFun_spec hs u).1 φ'

/-- The realisation of `u` is the only `v` in the space `𝓢'_h` of a bump function `φ'`, which
may be any one, such that `u - v` has spectrum at the origin. -/
theorem realization_eq_iff (u : HomogeneousBesovSpace F φ s p q) (v : 𝓢'(E, F))
    (φ' : ContDiffBump (0 : E)) :
    realization hs u = v ↔ v ∈ vanishingAtLowFrequencies F φ' ∧
      IsVanishingOn (𝓕 (u.toDistr - v) : 𝓢'(E, F)) {0}ᶜ :=
  ⟨fun h ↦ h ▸ ⟨realization_mem hs u φ', isVanishingOn_fourier_toDistr_sub_realization hs u⟩,
    fun h ↦ realizationFun_eq hs u
      (((memHomogeneousBesov_toDistr u).of_isVanishingOn_fourier_sub h.2)
        |>.mem_vanishingAtLowFrequencies_of_bump
          (hs.imp_right (.imp_right fun hq ↦ ne_top_of_le_ne_top ENNReal.one_ne_top hq)) h.1 φ)
      h.2⟩

/-- **The realisation is the sum of the blocks of any smooth homogeneous dyadic partition.** For
every such `ψ`, for instance the dilates `ψ (2^{-j} ·)` of `ψ = χ (2⁻¹ ·) - χ` for a smooth
compactly supported `χ` equal to `1` near the origin
(`TauCeti.isHomogeneousDyadicPartition_telescope`), the realisation of `u` is the sum
`∑_{j ∈ ℤ} ψⱼ(D) u`, unconditionally in the tempered distributions. -/
theorem hasSum_realization (u : HomogeneousBesovSpace F φ s p q) {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr) (realization hs u) := by
  obtain ⟨v, hv, huv, hmem⟩ :=
    (memHomogeneousBesov_toDistr u).exists_hasSum_fourierMultiplierCLM hs hψ
  rwa [(realization_eq_iff hs u v φ).2 ⟨hmem φ, huv⟩]

/-- The realisation of `u` is the limit of the two-sided partial sums `∑_{a < j ≤ b} Pⱼ u` of the
homogeneous Littlewood–Paley blocks of `u`. -/
theorem tendsto_sum_realization (u : HomogeneousBesovSpace F φ s p q) :
    Tendsto (fun ab : ℤ × ℤ ↦
      ∑ j ∈ Finset.Ioc ab.1 ab.2, homogeneousLittlewoodPaleyBlock F φ j u.toDistr)
        (atBot ×ˢ atTop) (𝓝 (realization hs u)) := by
  simpa only [homogeneousLittlewoodPaleyBlock_apply, Function.comp_def] using
    (hasSum_realization hs u φ.isHomogeneousDyadicPartition_littlewoodPaley).comp
      Finset.tendsto_Ioc_atBot_prod_atTop

/-- The realisation of an element of `𝓢'_h` is its distribution. -/
theorem realization_eq_toDistr (u : HomogeneousBesovSpace F φ s p q)
    {φ' : ContDiffBump (0 : E)} (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ') :
    realization hs u = u.toDistr :=
  (realization_eq_iff hs u _ φ').2 ⟨hu, fun ψ _ ↦ by simp⟩

/-- The realisation vanishes exactly on the null space of the homogeneous Besov seminorm, so it
descends to an injective map on `SeparationQuotient (HomogeneousBesovSpace F φ s p q)`. -/
theorem realization_eq_zero_iff [Fact (1 ≤ q)] (u : HomogeneousBesovSpace F φ s p q) :
    realization hs u = 0 ↔ ‖u‖ = 0 := by
  rw [realization_eq_iff (φ' := φ), norm_eq_zero_iff, sub_zero]
  exact and_iff_right (zero_mem _)

/-- Two elements have the same realisation exactly when they are inseparable, at seminorm
distance zero. -/
theorem realization_eq_realization_iff [Fact (1 ≤ q)] (u v : HomogeneousBesovSpace F φ s p q) :
    realization hs u = realization hs v ↔ Inseparable u v := by
  rw [← sub_eq_zero, ← map_sub, realization_eq_zero_iff, ← dist_eq_norm,
    Metric.inseparable_iff]

end TauCeti.HomogeneousBesovSpace

open TemperedDistribution in
/-- **Every `Lᵖ` function, `p < ∞`, is the sum of its blocks.** Let `ψ` be a smooth homogeneous
dyadic partition of a nontrivial space and `1 ≤ p < ∞`. Then `f = ∑_{j ∈ ℤ} ψⱼ(D) f`,
unconditionally in the tempered distributions, for every `f ∈ Lᵖ`. At `p = ∞` this fails for a
nonzero constant function, all of whose blocks vanish. -/
theorem TauCeti.IsHomogeneousDyadicPartition.hasSum_fourierMultiplierCLM_of_ne_top [CompleteSpace F]
    [Nontrivial E] {ψ : ℤ → E → ℝ} (hψ : IsHomogeneousDyadicPartition ψ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F))) f := by
  let φ : ContDiffBump (0 : E) := default
  -- `f` lies in `\dot B^0_{p,∞}`, and `0 < n / p`.
  obtain ⟨_, hC⟩ := HomogeneousBesovSpace.exists_toDistr_eq_toTemperedDistribution_and_norm_le F φ
  obtain ⟨v, hv, -⟩ := hC.2 f
  have hf : (f : 𝓢'(E, F)).MemHomogeneousBesov φ 0 p ∞ :=
    hv ▸ HomogeneousBesovSpace.memHomogeneousBesov_toDistr v
  refine hf.hasSum_fourierMultiplierCLM (.inl ?_) (φ' := φ) ?_ hψ
  · have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    exact mul_pos hn (inv_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp))
  · rw [← mem_vanishingAtLowFrequenciesLp, vanishingAtLowFrequenciesLp_eq_top φ hp]
    exact Submodule.mem_top
