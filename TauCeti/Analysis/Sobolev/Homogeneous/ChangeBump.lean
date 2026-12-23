/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Change of the bump function in the realised homogeneous Sobolev spaces

Let `\dot W^{s,p}` be the realised homogeneous Sobolev space
(`TauCeti.HomogeneousSobolevSpace F φ s p`) on a real inner product space `E` of dimension `n`,
where `s ∈ ℝ`, `1 ≤ p ≤ ∞` and `φ` is the bump function of the Littlewood–Paley blocks. An element
of `\dot W^{s,p}` for `φ` is one for another bump function `φ'`, with the same Riesz derivative and
the same norm, as soon as it and its Riesz derivative lie in the space `𝓢'_h` of `φ'`. This holds
in two cases.

* **Equal spaces `𝓢'_h`**, for all `s` and `p`
  (`TauCeti.HomogeneousSobolevSpace.bumpEquivOfEq`). This applies to `φ' = φ (2^k ·)`, `k ∈ ℤ`.
* **Low order, `p < ∞`.** If `s < n/p`, where `n/∞ = 0`, then the low-pass truncation `Sₐ u` of
  `u ∈ \dot W^{s,p}` is a bounded function, with `‖Sₐ u‖_∞ ≤ C 2^{a (n/p - s)} ‖u‖`: it is the sum
  of the blocks `Pⱼ u`, `j ≤ a`, which Bernstein's inequality bounds. So `Sₐ u → 0` uniformly as
  `a → -∞`, and `u` lies in the space `𝓢'_h` of every bump function. So does `|D|^s u`, as an `Lᵖ`
  function with `p < ∞`. Hence `\dot W^{s,p}` does not depend on the bump function
  (`TauCeti.HomogeneousSobolevSpace.bumpEquiv`).

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le`: the
  low-pass truncations are bounded, by `C 2^{a (n/p - s)} ‖u‖`, when `s < n/p`.
* `TauCeti.HomogeneousSobolevSpace.toDistr_mem_vanishingAtLowFrequencies_of_lt`: then `u` vanishes
  at low frequencies for every bump function.
* `TauCeti.HomogeneousSobolevSpace.changeBump`: an element of `\dot W^{s,p}` for `φ` as an element
  for `φ'`.
* `TauCeti.HomogeneousSobolevSpace.bumpEquiv` and
  `TauCeti.HomogeneousSobolevSpace.bumpEquivOfEq`: change of the bump function, as linear
  isometric equivalences.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2.
-/

public section

noncomputable section

open Filter Topology MeasureTheory FourierTransform Distribution Module
open scoped ENNReal SchwartzMap

namespace TauCeti

open TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace HomogeneousSobolevSpace

variable {φ φ' : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Low-pass truncations below the critical order -/

/-- Below the critical order the blocks of `u ∈ \dot W^{s,p}` are bounded functions with
`‖Pⱼ u‖_∞ ≤ C 2^{j (n/p - s)} ‖u‖`. -/
private theorem exists_homogeneousLittlewoodPaleyBlock_toDistr_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HomogeneousSobolevSpace F φ s p) (j : ℤ),
      ∃ w : Lp F ∞ (volume : Measure E),
        homogeneousLittlewoodPaleyBlock F φ j u.toDistr = w ∧
          ‖w‖ ≤ C * 2 ^ ((finrank ℝ E / p.toReal - s) * j) * ‖u‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ (-s)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (le_top : p ≤ ∞)
  refine ⟨C₂ * max C₁ 0, by positivity, fun u j ↦ ?_⟩
  obtain ⟨h, hh, hhn⟩ := hC₁ j u.rieszDeriv
  obtain ⟨w, hw, hwn⟩ := hC₂ j u.toDistr h ((homogeneousLittlewoodPaleyBlock_toDistr u j).trans hh)
  refine ⟨w, hw, hwn.trans ?_⟩
  calc _ ≤ C₂ * 2 ^ (finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) * j) *
        (max C₁ 0 * 2 ^ (-s * j) * ‖u‖) := by
        gcongr
        refine hhn.trans ?_
        rw [norm_rieszDeriv]
        gcongr
        exact le_max_left _ _
    _ = _ := by
        have : ((finrank ℝ E / p.toReal - s) * j : ℝ) =
            finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) * j + -s * j := by
          simp [div_eq_mul_inv]
          ring
        rw [this, Real.rpow_add two_pos]
        ring

/-- **Low-pass truncations below the critical order.** Let `s < n/p`, where `n` is the dimension
of `E` and `n/∞ = 0`. There is `C` such that for every `u ∈ \dot W^{s,p}` and every `a ∈ ℤ` the
low-pass truncation of `u` at frequency `2^a` is a bounded function, of `L^∞` norm at most
`C 2^{a (n/p - s)} ‖u‖`. In particular the truncations tend to `0` uniformly as `a → -∞`. -/
theorem exists_fourierMultiplierCLM_toDistr_eq_and_norm_le (φ : ContDiffBump (0 : E))
    (hs : s < finrank ℝ E / p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HomogeneousSobolevSpace F φ s p) (a : ℤ),
      ∃ w : Lp F ∞ (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u.toDistr = w ∧
          ‖w‖ ≤ C * 2 ^ ((finrank ℝ E / p.toReal - s) * a) * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_homogeneousLittlewoodPaleyBlock_toDistr_eq_and_norm_le (F := F) φ s p
  set θ : ℝ := finrank ℝ E / p.toReal - s
  have hθ : 0 < θ := sub_pos.2 hs
  have hr1 : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hθ)
  have hr0 : (0 : ℝ) ≤ 2 ^ (-θ) := by positivity
  refine ⟨C * (1 - 2 ^ (-θ))⁻¹, mul_nonneg hC0 (inv_nonneg.2 (sub_nonneg.2 hr1.le)),
    fun u a ↦ ?_⟩
  choose w hw hwn using hC u
  -- The blocks of index `a - m` decay geometrically in `m`.
  have hbound (m : ℕ) : ‖w (a - m)‖ ≤ C * 2 ^ (θ * a) * ‖u‖ * (2 ^ (-θ)) ^ m := by
    refine (hwn _).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    have : (θ * ((a - m : ℤ) : ℝ)) = θ * a + -θ * m := by push_cast; ring
    rw [this, Real.rpow_add two_pos]
    ring
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C * 2 ^ (θ * a) * ‖u‖)
  have hsum : Summable fun m : ℕ ↦ w (a - m) := .of_norm_bounded hgeom.summable hbound
  refine ⟨∑' m : ℕ, w (a - m), ?_, (tsum_of_norm_bounded hgeom hbound).trans_eq (by ring)⟩
  -- The partial sums telescope to `Sₐ u - S_{a - N} u`, and `S_{a - N} u → 0`.
  set S : ℤ → 𝓢'(E, F) := fun b ↦
    fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ b)⁻¹ • ξ) : ℂ)) u.toDistr
  have hblock (j : ℤ) : (w j : 𝓢'(E, F)) = S j - S (j - 1) := by
    have h := congr($(sum_homogeneousLittlewoodPaleyBlock_Ioc (F := F) φ
      (sub_one_lt j).le) u.toDistr)
    have hIoc : Finset.Ioc (j - 1) j = {j} := by ext i; simp; omega
    rwa [hIoc, Finset.sum_singleton, hw, sub_apply] at h
  have hpartial (N : ℕ) : ((∑ m ∈ Finset.range N, w (a - m) : Lp F ∞ (volume : Measure E)) :
      𝓢'(E, F)) = S a - S (a - N) := by
    rw [Lp.toTemperedDistribution_sum]
    have := Finset.sum_range_sub' (fun m : ℕ ↦ S (a - m)) N
    simpa [hblock, sub_sub] using this
  have hbot : Tendsto (fun N : ℕ ↦ a - (N : ℤ)) atTop atBot :=
    tendsto_atBot_add_const_left _ a (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h₁ : Tendsto (fun N : ℕ ↦ S a - S (a - N)) atTop (𝓝 (S a)) := by
    simpa using tendsto_const_nhds.sub (((mem_vanishingAtLowFrequencies_iff φ).1
      u.mem_vanishingAtLowFrequencies_toDistr).comp hbot)
  have h₂ := ((Lp.toTemperedDistributionCLM F (volume : Measure E) ∞).continuous.tendsto _).comp
    hsum.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique h₁ (h₂.congr fun N ↦ ?_)
  exact hpartial N

/-- **Below the critical order, `u` vanishes at low frequencies for every bump function.** If
`s < n/p`, where `n` is the dimension of `E` and `n/∞ = 0`, then every `u ∈ \dot W^{s,p}`, for the
bump function `φ`, lies in the space `𝓢'_h` of every bump function `φ'`. -/
theorem toDistr_mem_vanishingAtLowFrequencies_of_lt (hs : s < finrank ℝ E / p.toReal)
    (φ' : ContDiffBump (0 : E)) (u : HomogeneousSobolevSpace F φ s p) :
    u.toDistr ∈ vanishingAtLowFrequencies F φ' := by
  obtain ⟨C, -, hC⟩ := exists_fourierMultiplierCLM_toDistr_eq_and_norm_le (F := F) φ hs
  choose w hw hwn using hC u
  refine mem_vanishingAtLowFrequencies_of_tendsto_Lp hw (squeeze_zero_norm hwn ?_) φ'
  have h : Tendsto (fun a : ℤ ↦ (2 : ℝ) ^ ((finrank ℝ E / p.toReal - s) * a)) atBot (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (Tendsto.const_mul_atBot (sub_pos.2 hs)
        (tendsto_intCast_atBot_iff.2 tendsto_id))
  simpa using (h.const_mul C).mul_const ‖u‖

/-- **For `p < ∞`, the Riesz derivative vanishes at low frequencies for every bump function.** On a
nontrivial space this holds for every `Lᵖ` function. -/
theorem rieszDeriv_mem_vanishingAtLowFrequencies_of_ne_top (hp : p ≠ ∞)
    (φ' : ContDiffBump (0 : E)) (u : HomogeneousSobolevSpace F φ s p) :
    (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ' := by
  rcases subsingleton_or_nontrivial E
  · rw [vanishingAtLowFrequencies_eq_of_subsingleton φ' φ]
    exact u.mem_vanishingAtLowFrequencies_rieszDeriv
  · exact (mem_vanishingAtLowFrequencies_iff φ').2
      (tendsto_fourierMultiplierCLM_two_zpow_atBot φ' hp _)

/-! ### Change of the bump function -/

/-- An element `u` of `\dot W^{s,p}` for the bump function `φ`, as an element for the bump function
`φ'`, when `u` and `|D|^s u` vanish at low frequencies for `φ'`. The distribution and its Riesz
derivative are unchanged. -/
def changeBump (u : HomogeneousSobolevSpace F φ s p)
    (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ')
    (hu' : (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ') :
    HomogeneousSobolevSpace F φ' s p where
  toDistr := u.toDistr
  mem_vanishingAtLowFrequencies_toDistr := hu
  rieszDeriv := u.rieszDeriv
  mem_vanishingAtLowFrequencies_rieszDeriv := hu'
  homogeneousLittlewoodPaleyBlock_rieszDeriv i := by
    -- Both sides are the limit of `∑ⱼ P'ᵢ (|D|^s Pⱼ u) = ∑ⱼ |D|^s P'ᵢ (Pⱼ u)`.
    have h₁ := ((homogeneousLittlewoodPaleyBlock F φ' i).continuous.tendsto _).comp
      ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1
        u.mem_vanishingAtLowFrequencies_rieszDeriv)
    have h₂ := ((rieszDerivBlock F φ' s i).continuous.tendsto _).comp
      ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1
        u.mem_vanishingAtLowFrequencies_toDistr)
    refine tendsto_nhds_unique h₁ (h₂.congr fun ab ↦ ?_)
    simp only [Function.comp_apply, map_sum, u.homogeneousLittlewoodPaleyBlock_rieszDeriv,
      homogeneousLittlewoodPaleyBlock_rieszDerivBlock_eq]

@[simp]
theorem toDistr_changeBump (u : HomogeneousSobolevSpace F φ s p)
    (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ')
    (hu' : (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ') :
    (u.changeBump hu hu').toDistr = u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_changeBump (u : HomogeneousSobolevSpace F φ s p)
    (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ')
    (hu' : (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ') :
    (u.changeBump hu hu').rieszDeriv = u.rieszDeriv := (rfl)

/-- The change of bump function as a linear isometric equivalence, when the elements of each of the
two spaces, and their Riesz derivatives, vanish at low frequencies for the other bump function. -/
private def bumpEquivOfForall
    (h : ∀ u : HomogeneousSobolevSpace F φ s p, u.toDistr ∈ vanishingAtLowFrequencies F φ' ∧
      (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ')
    (h' : ∀ u : HomogeneousSobolevSpace F φ' s p, u.toDistr ∈ vanishingAtLowFrequencies F φ ∧
      (u.rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ) :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] HomogeneousSobolevSpace F φ' s p where
  toFun u := u.changeBump (h u).1 (h u).2
  invFun u := u.changeBump (h' u).1 (h' u).2
  map_add' u v := ext (by simp)
  map_smul' c u := ext (by simp)
  left_inv u := ext (by simp)
  right_inv u := ext (by simp)
  norm_map' u := by
    rw [← norm_rieszDeriv, ← norm_rieszDeriv]
    simp

variable (F s p) in
/-- **Change of bump function for equal spaces `𝓢'_h`.** If `φ` and `φ'` define the same space
`𝓢'_h`, then the spaces `\dot W^{s,p}` built from them consist of the same distributions, with the
same Riesz derivatives and norms. This applies to `φ' = φ (2^k ·)`, by
`TemperedDistribution.vanishingAtLowFrequencies_eq_of_two_zpow_smul`. -/
def bumpEquivOfEq (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ') :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] HomogeneousSobolevSpace F φ' s p :=
  bumpEquivOfForall
    (fun u ↦ ⟨h ▸ u.mem_vanishingAtLowFrequencies_toDistr,
      h ▸ u.mem_vanishingAtLowFrequencies_rieszDeriv⟩)
    fun u ↦ ⟨h ▸ u.mem_vanishingAtLowFrequencies_toDistr,
      h ▸ u.mem_vanishingAtLowFrequencies_rieszDeriv⟩

@[simp]
theorem toDistr_bumpEquivOfEq
    (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ')
    (u : HomogeneousSobolevSpace F φ s p) : (bumpEquivOfEq F s p h u).toDistr = u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_bumpEquivOfEq
    (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ')
    (u : HomogeneousSobolevSpace F φ s p) :
    (bumpEquivOfEq F s p h u).rieszDeriv = u.rieszDeriv := (rfl)

/-- The inverse of the change of bump function is the change of bump function in the other
direction. -/
@[simp]
theorem bumpEquivOfEq_symm
    (h : vanishingAtLowFrequencies F φ = vanishingAtLowFrequencies F φ') :
    (bumpEquivOfEq F s p h).symm = bumpEquivOfEq F s p h.symm :=
  LinearIsometryEquiv.ext fun u ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (ext (by simp))

variable (F φ φ') in
/-- **`\dot W^{s,p}` does not depend on the bump function, for `p < ∞` and `s < n/p`.** Here `n` is
the dimension of `E`. The spaces built from two bump functions `φ` and `φ'` consist of the same
distributions, with the same Riesz derivatives and norms. -/
def bumpEquiv (hp : p ≠ ∞) (hs : s < finrank ℝ E / p.toReal) :
    HomogeneousSobolevSpace F φ s p ≃ₗᵢ[ℂ] HomogeneousSobolevSpace F φ' s p :=
  bumpEquivOfForall
    (fun u ↦ ⟨u.toDistr_mem_vanishingAtLowFrequencies_of_lt hs φ',
      u.rieszDeriv_mem_vanishingAtLowFrequencies_of_ne_top hp φ'⟩)
    fun u ↦ ⟨u.toDistr_mem_vanishingAtLowFrequencies_of_lt hs φ,
      u.rieszDeriv_mem_vanishingAtLowFrequencies_of_ne_top hp φ⟩

@[simp]
theorem toDistr_bumpEquiv (hp : p ≠ ∞) (hs : s < finrank ℝ E / p.toReal)
    (u : HomogeneousSobolevSpace F φ s p) :
    (bumpEquiv F φ φ' hp hs u).toDistr = u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_bumpEquiv (hp : p ≠ ∞) (hs : s < finrank ℝ E / p.toReal)
    (u : HomogeneousSobolevSpace F φ s p) :
    (bumpEquiv F φ φ' hp hs u).rieszDeriv = u.rieszDeriv := (rfl)

/-- The inverse of the change of bump function is the change of bump function in the other
direction. -/
@[simp]
theorem bumpEquiv_symm (hp : p ≠ ∞) (hs : s < finrank ℝ E / p.toReal) :
    (bumpEquiv F φ φ' hp hs).symm = bumpEquiv F φ' φ hp hs :=
  LinearIsometryEquiv.ext fun u ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (ext (by simp))

end HomogeneousSobolevSpace

end TauCeti
