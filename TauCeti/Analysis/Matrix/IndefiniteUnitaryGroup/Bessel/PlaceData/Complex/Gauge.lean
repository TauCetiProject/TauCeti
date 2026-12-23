/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Complex.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Complex.CommonBound
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.HermitianPlace.SphereFibres
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The gauge at the complex place

Let `F` be the place datum at `ℂ` (`TauCeti.PlaceData.complex`) for the split form with middle block
`diag(1_κ, -1)` and the box of radius `ρ`. This file constructs a gauge for `F`
(`TauCeti.PlaceData.Gauge`) from a scale `L ≥ ρ` with `L ≥ r + 1`, where `r = 2 ϱ + #κ + 1` is the
rank of the form. A number has size `j` if its modulus is at most `L ^ j`, and the loss is `L ^ 2`.

The two estimates in the definition of a gauge are proved elsewhere: the mass of the spheres of `ℂ²`
is bounded by `TauCeti.HermitianPlace.exists_isDisintegration_complex_one`, and the common bounds
are those of `TauCeti.PlaceData.exists_isCommonBound_complex`. The latter need `3 ϱ + 9 ≤ #κ`, so
that the space of the free orthonormal vectors has room for the `3 (ϱ + 1)` equations used there.

## Main definitions

* `TauCeti.PlaceData.complexGauge`: the gauge.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealPlaceGauge.lean`, declarations `New.Floors.RealPlaceSizes.gauge`,
`New.Floors.RealPlaceSizes.smul_mem_closePairs`, `New.Floors.norm_toLp_sq_le` and
`New.Floors.norm_apply_le_one_of_sq_add_sq_lt_one`. There the sizes satisfy the numerical hypotheses
of one application; here only the two inequalities above are assumed.
-/

public section

open MeasureTheory Matrix Set WithLp
open scoped ENNReal NNReal Real Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The split form with middle block `diag(1, …, 1, -1)` over `ℂ`. -/
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))

/-! ### Entries of the split form and of close pairs -/

omit [Fintype κ] in
/-- The entries of the split form are `0`, `1` or `-1`. -/
private theorem norm_splitGram_apply_le_one (a b : BesselIndex ϱ κ) : ‖J a b‖ ≤ 1 := by
  rcases a with a | (a | ⟨⟩) | a <;> rcases b with b | (b | ⟨⟩) | b <;>
    simp [Matrix.one_apply, apply_ite norm] <;> split_ifs <;> simp

/-- The split form is its own inverse. -/
private theorem inv_splitGram_middleGram_one : J⁻¹ = J :=
  inv_eq_left_inv splitGram_middleGram_one_mul_self

/-- The entries of the vectors of a close pair have modulus at most `1`. -/
private theorem norm_apply_le_one_of_mem_euclideanClosePairs {ι : Type*} [Fintype ι]
    {p : (ι → ℂ) × (ι → ℂ)} (hp : p ∈ euclideanClosePairs ι ℂ) (i : ι) :
    ‖p.1 i‖ ≤ 1 ∧ ‖p.2 i‖ ≤ 1 := by
  rw [mem_euclideanClosePairs_iff] at hp
  have h₁ : ‖toLp 2 p.1‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 p.2‖]
  have h₂ : ‖toLp 2 p.2‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 p.1‖]
  exact ⟨(PiLp.norm_apply_le (toLp 2 p.1) i).trans h₁, (PiLp.norm_apply_le (toLp 2 p.2) i).trans h₂⟩

/-- Two vectors with entries of modulus at most `L ^ i` become a close pair when they are divided by
`L ^ (i + 2)`, as soon as `L` is at least the number of entries and at least `2`. -/
private theorem inv_pow_smul_mem_euclideanClosePairs {ι : Type*} [Fintype ι] {L : ℝ}
    (hL : (Fintype.card ι : ℝ) ≤ L) (hL2 : 2 ≤ L) {i : ℕ} {ω₁ ω₂ : ι → ℂ}
    (h₁ : ∀ k, ‖ω₁ k‖ ≤ L ^ i) (h₂ : ∀ k, ‖ω₂ k‖ ≤ L ^ i) :
    (((L : ℂ) ^ (i + 2))⁻¹ • ω₁, ((L : ℂ) ^ (i + 2))⁻¹ • ω₂) ∈ euclideanClosePairs ι ℂ := by
  have h_sq {ω : ι → ℂ} (hω : ∀ k, ‖ω k‖ ≤ L ^ i) :
      ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω)‖ ^ 2 ≤ L * (L ^ 2)⁻¹ ^ 2 := by
    calc ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω)‖ ^ 2
        = ∑ k, ‖(((L : ℂ) ^ (i + 2))⁻¹ • ω) k‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _k : ι, (L ^ 2)⁻¹ ^ 2 := by
          gcongr with k
          rw [Pi.smul_apply, norm_smul, norm_inv, norm_pow, Complex.norm_of_nonneg (by linarith)]
          calc (L ^ (i + 2))⁻¹ * ‖ω k‖ ≤ (L ^ (i + 2))⁻¹ * L ^ i := by gcongr; exact hω k
            _ = (L ^ 2)⁻¹ := by field_simp; ring
      _ = Fintype.card ι * (L ^ 2)⁻¹ ^ 2 := by simp
      _ ≤ L * (L ^ 2)⁻¹ ^ 2 := by gcongr
  rw [mem_euclideanClosePairs_iff]
  calc _ ≤ L * (L ^ 2)⁻¹ ^ 2 + L * (L ^ 2)⁻¹ ^ 2 := add_le_add (h_sq h₁) (h_sq h₂)
    _ = 2 / L ^ 3 := by field_simp; ring
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        calc (2 : ℝ) < 2 ^ 3 := by norm_num
          _ ≤ L ^ 3 := by gcongr

/-- The entries of the hyperbolic basis at `ℂ` have modulus at most `1`. -/
private theorem norm_complexHyperbolicBasis_basisMatrix_le_one (k₀ : κ) (a b) :
    ‖(complexHyperbolicBasis k₀).basisMatrix a b‖ ≤ 1 := by
  have h : ‖(1 + Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_two, div_le_one two_pos]
    exact (norm_add_le _ _).trans (by simp [one_add_one_eq_two])
  rw [complexHyperbolicBasis_basisMatrix]
  rcases b with _ | (b | b | b) | _
  · rcases a with a | _
    · by_cases ha : a = k₀ <;> simp_all
    · simpa using h
  · exact b.elim0
  · by_cases hb : a = .inl b.val <;> simp [hb]
  · exact b.elim0
  · rcases a with a | _
    · by_cases ha : a = k₀ <;> simp_all
    · simpa using h

/-! ### Volumes -/

/-- The disc of radius `L ^ j` has area at most `(L ^ 2) ^ (j + 1)` for `L ≥ 2`. -/
private theorem volume_setOf_norm_le_pow_le {L : ℝ≥0} (hL : 2 ≤ L) (j : ℕ) :
    volume {c : ℂ | ‖c‖ ≤ (L : ℝ) ^ j} ≤ ((L ^ 2 : ℝ≥0) : ℝ≥0∞) ^ (j + 1) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h_set : {c : ℂ | ‖c‖ ≤ (L : ℝ) ^ j} = Metric.closedBall 0 ((L : ℝ) ^ j) := by
    ext c
    simp
  rw [h_set, ← ofReal_measureReal measure_closedBall_lt_top.ne,
    Complex.volume_real_closedBall 0 (by positivity),
    ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  calc π * ((L : ℝ) ^ j) ^ 2 ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ j) ^ 2 := by
        gcongr
        nlinarith [Real.pi_le_four]
    _ = ((L : ℝ) ^ 2) ^ (j + 1) := by ring

/-- The bound `4 π² R²` for the mass that the spheres of `ℂ²` give to the vectors with entries of
modulus at most `R` is at most `(L ^ 2) ^ (2 (j + 1))` for `R = L ^ j` and `L ≥ 3`. -/
private theorem ofReal_sphere_mass_le {L : ℝ≥0} (hL : 3 ≤ L) (j : ℕ) :
    ENNReal.ofReal (4 * π ^ 2 * ((L : ℝ) ^ j) ^ 2) ≤ ((L ^ 2 : ℝ≥0) : ℝ≥0∞) ^ (2 * (j + 1)) := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h_one : 1 ≤ (L : ℝ) ^ j := one_le_pow₀ (by linarith)
  calc 4 * π ^ 2 * ((L : ℝ) ^ j) ^ 2 ≤ (L : ℝ) ^ 4 * ((L : ℝ) ^ j) ^ 4 := by
        gcongr
        · calc 4 * π ^ 2 ≤ 4 * 4 ^ 2 := by gcongr; exact Real.pi_le_four
            _ ≤ (3 : ℝ) ^ 4 := by norm_num
            _ ≤ (L : ℝ) ^ 4 := by gcongr
        · norm_num
    _ = ((L : ℝ) ^ 2) ^ (2 * (j + 1)) := by ring

/-! ### The gauge -/

/-- The size at `ℂ` of scale `L`: a number has size `j` if its modulus is at most `L ^ j`. -/
private noncomputable def complexSize (L : ℝ≥0)
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) : GramSize J :=
  have h_gram (a b : BesselIndex ϱ κ) : ‖J a b‖ ≤ (L : ℝ) :=
    (norm_splitGram_apply_le_one a b).trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hL)
  .ofNorm L hL h_gram (by rwa [inv_splitGram_middleGram_one])

private theorem ofSize_complexSize {L : ℝ≥0}
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) (j : ℕ) :
    (complexSize L hL).ofSize j = {c : ℂ | ‖c‖ ≤ (L : ℝ) ^ j} := by
  ext c
  exact GramSize.mem_ofNorm_ofSize

private theorem mem_vecsOfSize_complexSize {L : ℝ≥0}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} {j : ℕ} {ν : Type*} {v : ν → ℂ} :
    v ∈ (complexSize L hL).vecsOfSize j ↔ ∀ k, ‖v k‖ ≤ (L : ℝ) ^ j := by
  simp [GramSize.mem_vecsOfSize, ofSize_complexSize]

private theorem mem_matsOfSize_complexSize {L : ℝ≥0}
    {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} {j : ℕ} {ν ν' : Type*}
    {M : Matrix ν ν' ℂ} :
    M ∈ (complexSize L hL).matsOfSize j ↔ ∀ a b, ‖M a b‖ ≤ (L : ℝ) ^ j := by
  simp [GramSize.mem_matsOfSize, ofSize_complexSize]

namespace PlaceData

/-- **The gauge at `ℂ`** of scale `L`, for the place datum with box of radius `ρ ≤ L`. The scale is
at least the rank of the form plus one, and `3 ϱ + 9 ≤ #κ`. A number has size `j` if its modulus is
at most `L ^ j`, and the loss is `L ^ 2`. -/
noncomputable def complexGauge (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    [BorelSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {ρ : ℝ} (L : ℝ≥0) (hρ : ρ ≤ L)
    (hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L) (h_card : 3 * ϱ + 9 ≤ Fintype.card κ) :
    (complex ϱ k₀ μ ρ).Gauge :=
  have h_rank : 9 ≤ Fintype.card (BesselIndex ϱ κ) := by simp; omega
  have h10 : (10 : ℝ) ≤ L := by
    have : (9 : ℝ) ≤ Fintype.card (BesselIndex ϱ κ) := by exact_mod_cast h_rank
    linarith
  have h10' : (10 : ℝ≥0) ≤ L := by exact_mod_cast h10
  have h_ne : (L : ℂ) ≠ 0 := by
    have : (L : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have h_free : Fintype.card {i // i ≠ k₀} = Fintype.card κ - 1 := by simp
  { toGramSize := complexSize L hL
    isCompact_ofSize j := by
      have h_set : {c : ℂ | ‖c‖ ≤ (L : ℝ) ^ j} = Metric.closedBall 0 ((L : ℝ) ^ j) := by
        ext c
        simp
      rw [ofSize_complexSize, h_set]
      exact isCompact_closedBall _ _
    loss := L ^ 2
    two_le_loss := by
      calc (2 : ℝ≥0) ≤ 10 ^ 2 := by norm_num
        _ ≤ L ^ 2 := by gcongr
    pairs_le := Nat.zero_le _
    one_le_plancherelConst := by
      rw [HermitianPlace.complex_plancherelConst, ENNReal.one_le_ofReal]
      exact one_le_pow₀ (by linarith [Real.two_le_pi])
    level_mem_ofSize := by
      simp only [complex_level, Units.val_one]
      exact GramSize.one_mem _ _
    basisMatrix_mem_matsOfSize := by
      rw [mem_matsOfSize_complexSize, complex_toHyperbolicBasis, pow_one]
      exact fun a b ↦ (norm_complexHyperbolicBasis_basisMatrix_le_one k₀ a b).trans (by linarith)
    τ_mul_inv_δ_mem_ofSize := by
      have h_norm : ‖(2 : ℂ)⁻¹ * (Complex.I / 2)⁻¹‖ = 1 := by simp
      rw [ofSize_complexSize, mem_ofPred_eq, pow_one, Units.val_inv_eq_inv_val,
        HermitianPlace.complex_τ, HermitianPlace.coe_complex_δ, h_norm]
      linarith
    mem_matsOfSize_of_mem_box := fun x hx ↦ by
      rw [mem_matsOfSize_complexSize, pow_one]
      exact fun a b ↦ (norm_apply_le_l2_opNorm _ a b).trans
        (((mem_complex_box ϱ k₀ μ ρ).1 hx).trans hρ)
    fst_mem_vecsOfSize := fun p hp ↦ by
      rw [complex_closePairs] at hp
      rw [mem_vecsOfSize_complexSize, pow_one]
      exact fun k ↦ (norm_apply_le_one_of_mem_euclideanClosePairs hp k).1.trans (by linarith)
    inv_level_smul_sub_mem_vecsOfSize := fun p hp ↦ by
      rw [complex_closePairs] at hp
      rw [mem_vecsOfSize_complexSize, pow_one, complex_level, inv_one, Units.val_one, one_smul]
      intro k
      obtain ⟨h₁, h₂⟩ := norm_apply_le_one_of_mem_euclideanClosePairs hp k
      exact (norm_sub_le_of_le h₁ h₂).trans (by linarith)
    exists_unit_smul_mem_closePairs i _ := by
      refine ⟨(Units.mk0 ((L : ℂ) ^ (i + 2)) (pow_ne_zero _ h_ne))⁻¹, ?_, fun ω₁ h₁ ω₂ h₂ ↦ ?_⟩
      · simp [ofSize_complexSize]
      · rw [mem_vecsOfSize_complexSize] at h₁ h₂
        rw [complex_closePairs, Units.val_inv_eq_inv_val, Units.val_mk0]
        exact inv_pow_smul_mem_euclideanClosePairs (by linarith) (by linarith) h₁ h₂
    distribHaarChar_le j u hu := by
      rw [ofSize_complexSize, mem_ofPred_eq] at hu
      rw [distribHaarChar_complex_eq, ← NNReal.coe_le_coe]
      have h := pow_le_pow_left₀ (norm_nonneg _) hu 2
      simpa [← pow_mul, mul_comm] using h
    volume_ofSize_le j := by
      rw [ofSize_complexSize]
      exact volume_setOf_norm_le_pow_le ((by norm_num : (2 : ℝ≥0) ≤ 10).trans h10') j
    two_mul_hyperbolicBlockRank_le := by
      rw [h_free, hyperbolicBlockRank_eq]
      omega
    exists_blockKernel := by
      obtain ⟨l, h_finite, h_dis, h_mass⟩ :=
        HermitianPlace.exists_isDisintegration_complex_one (κ := Fin (hyperbolicBlockRank 0))
          (by simp [hyperbolicBlockRank_eq])
      refine ⟨l, h_finite, h_dis, fun β j ↦ ?_⟩
      have h_vecs : (complexSize L hL).vecsOfSize j =
          {y : Fin (hyperbolicBlockRank 0) → ℂ | ∀ i, ‖y i‖ ≤ (L : ℝ) ^ j} :=
        Set.ext fun _ ↦ mem_vecsOfSize_complexSize
      rw [h_vecs]
      refine (h_mass β ((L : ℝ) ^ j)).trans ?_
      refine (le_of_eq_of_le ?_ (ofReal_sphere_mass_le
        ((by norm_num : (3 : ℝ≥0) ≤ 10).trans h10') j)).trans_eq (by rw [hyperbolicBlockRank_eq])
      congr 1
      simp [hyperbolicBlockRank_eq]
      ring
    exists_isCommonBound g _ z _ v := by
      have h_le : Fintype.card (FreeIndex {i // i ≠ k₀} 0) ≤ Fintype.card (BesselIndex ϱ κ) := by
        rw [Fintype.card_fin, h_free]
        simp
        omega
      have h_dim : (Fintype.card (FreeIndex {i // i ≠ k₀} 0) : ℝ) ≤ L := by
        have h : (Fintype.card (FreeIndex {i // i ≠ k₀} 0) : ℝ) ≤
          Fintype.card (BesselIndex ϱ κ) := by exact_mod_cast h_le
        linarith
      refine (complex ϱ k₀ μ ρ).exists_isCommonBound_complex (complex_closePairs ϱ k₀ μ ρ) (by simp)
        (ofSize_complexSize hL) (by exact_mod_cast h_dim) (Nat.zero_le _) ?_ (by simp) g z v
      rw [Fintype.card_fin, h_free, hyperbolicBlockRank_eq]
      omega }

section

variable {k₀ : κ} [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
  {μ : Measure (unitaryGroup κ ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ρ : ℝ} {L : ℝ≥0} {hρ : ρ ≤ L}
  {hL : (Fintype.card (BesselIndex ϱ κ) : ℝ) + 1 ≤ L} {h_card : 3 * ϱ + 9 ≤ Fintype.card κ}

/-- A number has size `j` for the gauge at `ℂ` if its modulus is at most `L ^ j`. -/
@[simp]
theorem mem_complexGauge_ofSize {j : ℕ} {c : ℂ} :
    c ∈ (complexGauge k₀ μ L hρ hL h_card).ofSize j ↔ ‖c‖ ≤ (L : ℝ) ^ j := by
  -- the sizes of the gauge are those of `complexSize` by definition
  change c ∈ (complexSize L hL).ofSize j ↔ _
  simp [ofSize_complexSize]

/-- The loss of the gauge at `ℂ` is `L ^ 2`. -/
@[simp]
theorem complexGauge_loss : (complexGauge k₀ μ L hρ hL h_card).loss = L ^ 2 := (rfl)

end

end PlaceData

end TauCeti
