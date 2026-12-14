/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.RankinCohenTensorBrackets.Core

/-!
# Algebraic properties of Rankin–Cohen tensor brackets

This file proves covariance, growth endpoints, bilinearity, symmetry, and compatibility with
rectangular linear maps for the all-order bracket defined from ordinary normalized derivatives.
-/

@[expose] public noncomputable section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm TensorProduct Topology

namespace TauCeti.RankinCohen

variable {V W V' W' T : Type*}

/-- In particular, invariant scalar inputs have expansions in their own ordinary jets. -/
theorem slash_jet_eq_jetSlashExpansion (k r : ℕ) (hk : 0 < k) (γ : SL(2, ℤ))
    {F : ℍ → ℂ} (hF : MDiff F) (hslash : slash (k : ℤ) γ F = F) :
    slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F) = jetSlashExpansion k r γ F := by
  rw [slash_jet_eq_jetSlashExpansion_slash k r hk γ hF, hslash]

/-- The raw coefficient of the tensor `D^i F ⊗ D^j G` contributed by the `r`-th bracket summand
after both ordinary-derivative transformation formulas are expanded. -/
def rawAnomalyCoefficient (k l n i j r : ℕ) : ℂ :=
  coefficient k l n r * jetAnomalyCoefficient k r i *
    jetAnomalyCoefficient l (n - r) j

/-- After rectangularly completing both finite jet expansions, each pointwise product has the
raw anomaly coefficient and the common anomaly degree `n-i-j`. -/
theorem coefficient_mul_jetSlashExpansionTerm_mul (k l n i j r : ℕ)
    (hrn : r ≤ n) (γ : SL(2, ℤ)) (F G : ℍ → ℂ) (τ : ℍ) :
    coefficient k l n r * jetSlashExpansionTerm k r i γ F τ *
        jetSlashExpansionTerm l (n - r) j γ G τ =
      rawAnomalyCoefficient k l n i j r * slashAnomaly γ τ ^ (n - i - j) *
        jet i F τ * jet j G τ := by
  by_cases hir : i ≤ r
  · by_cases hjr : j ≤ n - r
    · rw [jetSlashExpansionTerm, jetSlashExpansionTerm]
      simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
        rawAnomalyCoefficient]
      rw [show n - i - j = (r - i) + (n - r - j) by omega, pow_add]
      ring
    · have hrj : n - r < j := Nat.lt_of_not_ge hjr
      rw [jetSlashExpansionTerm, jetSlashExpansionTerm,
        jetAnomalyCoefficient_eq_zero_of_lt l hrj, rawAnomalyCoefficient,
        jetAnomalyCoefficient_eq_zero_of_lt l hrj]
      simp
  · have hri : r < i := Nat.lt_of_not_ge hir
    rw [jetSlashExpansionTerm, jetAnomalyCoefficient_eq_zero_of_lt k hri,
      rawAnomalyCoefficient, jetAnomalyCoefficient_eq_zero_of_lt k hri]
    simp

/-- The factor independent of the bracket summation index after fixing the two surviving jet
orders.  The remaining index dependence is exactly `anomalyKernel (n-i-j) (r-i)`. -/
def commonAnomalyCoefficient (k l n i j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ i * ((k + n - 1).factorial : ℂ) * ((l + n - 1).factorial : ℂ)) /
    ((i.factorial : ℂ) * ((k + i - 1).factorial : ℂ) * (j.factorial : ℂ) *
      ((l + j - 1).factorial : ℂ) * ((n - i - j).factorial : ℂ))

/-- Factorisation of each supported raw anomaly term into an index-independent factor and the
universal alternating binomial kernel. -/
theorem rawAnomalyCoefficient_eq_common_mul_kernel (k l n i j r : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hrn : r ≤ n) (hir : i ≤ r) (hrj : j ≤ n - r) :
    rawAnomalyCoefficient k l n i j r =
      commonAnomalyCoefficient k l n i j * anomalyKernel (n - i - j) (r - i) := by
  have hij : i + j ≤ n := by omega
  have hknr : n - r ≤ k + n - 1 := by omega
  have hlr : r ≤ l + n - 1 := by omega
  have hsq : r - i ≤ n - i - j := by omega
  have hkcomp : k + n - 1 - (n - r) = k + r - 1 := by omega
  have hlcomp : l + n - 1 - r = l + n - r - 1 := by omega
  have hlcomp' : l + (n - r) - 1 = l + n - r - 1 := by omega
  have hscomp : n - i - j - (r - i) = n - r - j := by omega
  have hsign : (-1 : ℂ) ^ r = (-1 : ℂ) ^ i * (-1 : ℂ) ^ (r - i) := by
    calc
      (-1 : ℂ) ^ r = (-1 : ℂ) ^ (i + (r - i)) := by congr 1; omega
      _ = (-1 : ℂ) ^ i * (-1 : ℂ) ^ (r - i) := pow_add _ _ _
  rw [rawAnomalyCoefficient, coefficient,
    jetAnomalyCoefficient_eq_factorial_div k hk hir,
    jetAnomalyCoefficient_eq_factorial_div l hl hrj,
    cast_choose_eq_factorial_div hknr, cast_choose_eq_factorial_div hlr,
    commonAnomalyCoefficient, anomalyKernel,
    cast_choose_eq_factorial_div hsq, hkcomp, hlcomp, hlcomp', hscomp, hsign]
  field_simp [Nat.factorial_ne_zero]

theorem rawAnomalyCoefficient_eq_zero_of_lt_left (k l n j : ℕ) {i r : ℕ} (hri : r < i) :
    rawAnomalyCoefficient k l n i j r = 0 := by
  simp [rawAnomalyCoefficient, jetAnomalyCoefficient_eq_zero_of_lt k hri]

theorem rawAnomalyCoefficient_eq_zero_of_lt_right (k l n i : ℕ) {j r : ℕ}
    (hrj : n - r < j) : rawAnomalyCoefficient k l n i j r = 0 := by
  simp [rawAnomalyCoefficient, jetAnomalyCoefficient_eq_zero_of_lt l hrj]

/-- The full coefficient at fixed surviving jet orders `(i,j)`.  Its support lemmas above reduce
the sum to `i ≤ r ≤ n-j`; the alternating kernel then kills it whenever `i+j<n`. -/
def totalAnomalyCoefficient (k l n i j : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), rawAnomalyCoefficient k l n i j r

/-- On its exact support interval, the total raw coefficient is the common factorial factor times
the universal alternating kernel sum. -/
theorem totalAnomalyCoefficient_eq_common_mul_sum (k l n i j : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hij : i + j ≤ n) :
    totalAnomalyCoefficient k l n i j = commonAnomalyCoefficient k l n i j *
      ∑ q ∈ Finset.range (n - i - j + 1), anomalyKernel (n - i - j) q := by
  have hsplit₁ := Finset.sum_range_add
    (f := fun r ↦ rawAnomalyCoefficient k l n i j r) i (n + 1 - i)
  rw [show i + (n + 1 - i) = n + 1 by omega] at hsplit₁
  have hsplit₂ := Finset.sum_range_add
    (f := fun q ↦ rawAnomalyCoefficient k l n i j (i + q))
    (n - i - j + 1) j
  rw [show n - i - j + 1 + j = n + 1 - i by omega] at hsplit₂
  have hbefore :
      ∑ r ∈ Finset.range i, rawAnomalyCoefficient k l n i j r = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    exact rawAnomalyCoefficient_eq_zero_of_lt_left k l n j (Finset.mem_range.mp hr)
  have hafter :
      ∑ q ∈ Finset.range j,
        rawAnomalyCoefficient k l n i j (i + (n - i - j + 1 + q)) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    apply rawAnomalyCoefficient_eq_zero_of_lt_right
    have hqj : q < j := Finset.mem_range.mp hq
    omega
  rw [totalAnomalyCoefficient, hsplit₁, hbefore, zero_add, hsplit₂, hafter, add_zero]
  calc
    ∑ q ∈ Finset.range (n - i - j + 1),
        rawAnomalyCoefficient k l n i j (i + q) =
        ∑ q ∈ Finset.range (n - i - j + 1),
          commonAnomalyCoefficient k l n i j * anomalyKernel (n - i - j) q := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqle : q ≤ n - i - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [rawAnomalyCoefficient_eq_common_mul_kernel k l n i j (i + q) hk hl
        (by omega) (Nat.le_add_right i q) (by omega)]
      simp only [Nat.add_sub_cancel_left]
    _ = commonAnomalyCoefficient k l n i j *
        ∑ q ∈ Finset.range (n - i - j + 1), anomalyKernel (n - i - j) q := by
      rw [Finset.mul_sum]

/-- All positive-degree anomalous slash terms cancel in the all-order bracket. -/
theorem totalAnomalyCoefficient_eq_zero_of_lt_add (k l n i j : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hij : i + j < n) :
    totalAnomalyCoefficient k l n i j = 0 := by
  rw [totalAnomalyCoefficient_eq_common_mul_sum k l n i j hk hl hij.le,
    sum_anomalyKernel_of_pos (by omega), mul_zero]

theorem totalAnomalyCoefficient_eq_zero_of_lt_left (k l n j : ℕ) {i : ℕ} (hni : n < i) :
    totalAnomalyCoefficient k l n i j = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  apply rawAnomalyCoefficient_eq_zero_of_lt_left
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  omega

theorem totalAnomalyCoefficient_eq_zero_of_lt_right (k l n i : ℕ) {j : ℕ} (hnj : n < j) :
    totalAnomalyCoefficient k l n i j = 0 := by
  apply Finset.sum_eq_zero
  intro r _hr
  apply rawAnomalyCoefficient_eq_zero_of_lt_right
  omega

/-- No pair of surviving jet orders whose sum exceeds the bracket order has any supporting
summation index. -/
theorem totalAnomalyCoefficient_eq_zero_of_lt_sum (k l n i j : ℕ) (hij : n < i + j) :
    totalAnomalyCoefficient k l n i j = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hri : r < i
  · exact rawAnomalyCoefficient_eq_zero_of_lt_left k l n j hri
  · apply rawAnomalyCoefficient_eq_zero_of_lt_right
    omega

/-- On the unique non-anomalous diagonal `i+j=n`, the collected expansion coefficient is the
original Rankin–Cohen coefficient. -/
theorem totalAnomalyCoefficient_diagonal (k l n i : ℕ) (hi : i ≤ n) :
    totalAnomalyCoefficient k l n i (n - i) = coefficient k l n i := by
  classical
  rw [totalAnomalyCoefficient]
  calc
    ∑ r ∈ Finset.range (n + 1), rawAnomalyCoefficient k l n i (n - i) r =
        rawAnomalyCoefficient k l n i (n - i) i := by
      apply Finset.sum_eq_single i
      · intro r hr hri
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · exact rawAnomalyCoefficient_eq_zero_of_lt_left k l n (n - i) hlt
        · apply rawAnomalyCoefficient_eq_zero_of_lt_right
          omega
      · simp [hi]
    _ = coefficient k l n i := by simp [rawAnomalyCoefficient]

/-- Expanding both all-order jet transformations and commuting the three finite sums collects
exactly the `totalAnomalyCoefficient` at each pair of surviving jet orders. -/
theorem sum_expansions_eq_sum_totalAnomalyCoefficient (k l n : ℕ) (γ : SL(2, ℤ))
    (F G : ℍ → ℂ) (τ : ℍ) :
    ∑ r ∈ Finset.range (n + 1), coefficient k l n r *
        jetSlashExpansion k r γ F τ * jetSlashExpansion l (n - r) γ G τ =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        totalAnomalyCoefficient k l n i j * slashAnomaly γ τ ^ (n - i - j) *
          jet i F τ * jet j G τ := by
  calc
    ∑ r ∈ Finset.range (n + 1), coefficient k l n r *
        jetSlashExpansion k r γ F τ * jetSlashExpansion l (n - r) γ G τ =
        ∑ r ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            coefficient k l n r * jetSlashExpansionTerm k r i γ F τ *
              jetSlashExpansionTerm l (n - r) j γ G τ := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [jetSlashExpansion_eq_sum_range_of_le k hrn,
        jetSlashExpansion_eq_sum_range_of_le l (Nat.sub_le n r)]
      simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            coefficient k l n r * jetSlashExpansionTerm k r i γ F τ *
              jetSlashExpansionTerm l (n - r) j γ G τ := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ r ∈ Finset.range (n + 1),
            coefficient k l n r * jetSlashExpansionTerm k r i γ F τ *
              jetSlashExpansionTerm l (n - r) j γ G τ := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∑ r ∈ Finset.range (n + 1),
            rawAnomalyCoefficient k l n i j r * slashAnomaly γ τ ^ (n - i - j) *
              jet i F τ * jet j G τ := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      apply Finset.sum_congr rfl
      intro r hr
      exact coefficient_mul_jetSlashExpansionTerm_mul k l n i j r
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) γ F G τ
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        totalAnomalyCoefficient k l n i j * slashAnomaly γ τ ^ (n - i - j) *
          jet i F τ * jet j G τ := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      rw [totalAnomalyCoefficient, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

/-- The order-`n` Rankin–Cohen bracket, valued in the native tensor product `V ⊗[ℂ] W`. -/
def bracket [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (F : ℍ → V) (G : ℍ → W) : ℍ → V ⊗[ℂ] W :=
  fun τ ↦ ∑ r ∈ Finset.range (n + 1),
    coefficient k l n r • (jet r F τ ⊗ₜ[ℂ] jet (n - r) G τ)

@[simp]
theorem coefficient_zero (k l : ℕ) : coefficient k l 0 0 = 1 := by
  simp [coefficient]

/-- The zeroth bracket is the pointwise pure tensor. -/
@[simp]
theorem bracket_zero [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l : ℕ) (F : ℍ → V) (G : ℍ → W) :
    bracket k l 0 F G = fun τ ↦ F τ ⊗ₜ[ℂ] G τ := by
  funext τ
  simp [bracket]

/-- Exchanging the two inputs flips the native tensor factors and contributes the sign
`(-1) ^ n`. -/
theorem bracket_swap [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (F : ℍ → V) (G : ℍ → W) :
    bracket l k n G F = fun τ ↦
      (-1 : ℂ) ^ n • TensorProduct.comm ℂ V W (bracket k l n F G τ) := by
  funext τ
  rw [bracket, bracket]
  calc
    ∑ r ∈ Finset.range (n + 1),
        coefficient l k n r • (jet r G τ ⊗ₜ[ℂ] jet (n - r) F τ) =
        ∑ r ∈ Finset.range (n + 1),
          coefficient l k n (n - r) •
            (jet (n - r) G τ ⊗ₜ[ℂ] jet (n - (n - r)) F τ) := by
      simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect
        (fun r ↦ coefficient l k n r • (jet r G τ ⊗ₜ[ℂ] jet (n - r) F τ))
        (n + 1)).symm
    _ =
        ∑ r ∈ Finset.range (n + 1),
          coefficient l k n (n - r) • (jet (n - r) G τ ⊗ₜ[ℂ] jet r F τ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    _ = ∑ r ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ n * coefficient k l n r) •
          (jet (n - r) G τ ⊗ₜ[ℂ] jet r F τ) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [coefficient_swap k l n (n - r) (Nat.sub_le n r)]
      simp only [Nat.sub_sub_self hrn]
    _ = (-1 : ℂ) ^ n • TensorProduct.comm ℂ V W
        (∑ r ∈ Finset.range (n + 1),
          coefficient k l n r • (jet r F τ ⊗ₜ[ℂ] jet (n - r) G τ)) := by
      simp only [map_sum, map_smul, TensorProduct.comm_tmul, Finset.smul_sum, smul_smul]

/-- A scalar-valued view of the native tensor bracket.  This is used only by importing consumers;
the producer theorem itself remains tensor-valued. -/
def scalarBracket (k l n : ℕ) (F G : ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ TensorProduct.lid ℂ ℂ (bracket k l n F G τ)

/-- Pointwise, the scalar view is the same finite ordinary product sum; the native tensor
construction is not replaced by this consumer-facing formula. -/
theorem scalarBracket_apply (k l n : ℕ) (F G : ℍ → ℂ) (τ : ℍ) :
    scalarBracket k l n F G τ = ∑ r ∈ Finset.range (n + 1),
      coefficient k l n r * jet r F τ * jet (n - r) G τ := by
  simp [scalarBracket, bracket, mul_assoc]

/-- Each tensor-basis coordinate of the native bracket is the scalar bracket of the two
corresponding input coordinates. -/
theorem tensorProductBasis_coord_bracket
    {ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W) (i : ι) (j : κ)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) (τ : ℍ) :
    (b.tensorProduct c).coord (i, j) (bracket k l n F G τ) =
      scalarBracket k l n (fun z ↦ b.coord i (F z)) (fun z ↦ c.coord j (G z)) τ := by
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  rw [bracket, scalarBracket_apply]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _hr
  change coefficient k l n r •
      ((b.tensorProduct c).repr (jet r F τ ⊗ₜ[ℂ] jet (n - r) G τ) (i, j)) =
    coefficient k l n r * jet r (fun z ↦ b.coord i (F z)) τ *
      jet (n - r) (fun z ↦ c.coord j (G z)) τ
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  change coefficient k l n r •
      (c.coord j (jet (n - r) G τ) • b.coord i (jet r F τ)) =
    coefficient k l n r * jet r (fun z ↦ b.coord i (F z)) τ *
      jet (n - r) (fun z ↦ c.coord j (G z)) τ
  have hL := congrFun (jet_comp_continuousLinearMap L hF r) τ
  have hM := congrFun (jet_comp_continuousLinearMap M hG (n - r)) τ
  change jet r (fun z ↦ b.coord i (F z)) τ = b.coord i (jet r F τ) at hL
  change jet (n - r) (fun z ↦ c.coord j (G z)) τ = c.coord j (jet (n - r) G τ) at hM
  rw [hL, hM]
  simp
  ring

/-- Function-level form of `scalarBracket_apply`. -/
theorem scalarBracket_eq_sum (k l n : ℕ) (F G : ℍ → ℂ) :
    scalarBracket k l n F G = ∑ r ∈ Finset.range (n + 1),
      coefficient k l n r • (jet r F * jet (n - r) G) := by
  funext τ
  rw [scalarBracket_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]

/-- A scalar Rankin–Cohen bracket of two exponentially growing holomorphic functions again has
exponential growth.  The rate is obtained from the finitely many jet rates. -/
theorem scalarBracket_exists_isBigO_exp (k l n : ℕ) {F G : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) {CF CG : ℝ}
    (hCF : (fun τ ↦ ‖F τ‖) =O[atImInfty] fun τ ↦ Real.exp (CF * τ.im))
    (hCG : (fun τ ↦ ‖G τ‖) =O[atImInfty] fun τ ↦ Real.exp (CG * τ.im)) :
    ∃ C : ℝ, scalarBracket k l n F G =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  choose A hA using fun r ↦ jet_exists_isBigO_exp hF hCF r
  choose B hB using fun r ↦ jet_exists_isBigO_exp hG hCG r
  let C := ∑ r ∈ Finset.range (n + 1), max (A r + B (n - r)) 0
  have heq : scalarBracket k l n F G = ∑ r ∈ Finset.range (n + 1),
      coefficient k l n r • (jet r F * jet (n - r) G) := by
    funext τ
    rw [scalarBracket_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]
  refine ⟨C, heq ▸ IsBigO.sum fun r hr ↦ ?_⟩
  have hrC : A r + B (n - r) ≤ C := by
    apply (le_max_left (A r + B (n - r)) 0).trans
    exact Finset.single_le_sum (fun q _ ↦ le_max_right (A q + B (n - q)) 0) hr
  have hprod := (hA r).of_norm_left.mul (hB (n - r)).of_norm_left
  have hprod' : (jet r F * jet (n - r) G) =O[atImInfty]
      fun τ ↦ Real.exp ((A r + B (n - r)) * τ.im) :=
    hprod.congr_right fun τ ↦ by rw [← Real.exp_add, add_mul]
  exact (UpperHalfPlane.isBigO_exp_mul_im_of_le hrC hprod').const_smul_left
    (coefficient k l n r)

/-- Every coordinate in a tensor-product basis of the native bracket has exponential growth.
This is the norm-independent finite-dimensional formulation for the algebraic tensor product. -/
theorem tensorProductBasis_coord_bracket_exists_isBigO_exp
    {ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W) (i : ι) (j : κ)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) {CF CG : ℝ}
    (hCF : (fun τ ↦ ‖F τ‖) =O[atImInfty] fun τ ↦ Real.exp (CF * τ.im))
    (hCG : (fun τ ↦ ‖G τ‖) =O[atImInfty] fun τ ↦ Real.exp (CG * τ.im)) :
    ∃ C : ℝ, (fun τ ↦ (b.tensorProduct c).coord (i, j) (bracket k l n F G τ))
      =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  have hLF := (L.isBigO_comp F atImInfty).trans hCF.of_norm_left
  have hMG := (M.isBigO_comp G atImInfty).trans hCG.of_norm_left
  obtain ⟨C, hC⟩ := scalarBracket_exists_isBigO_exp k l n
    (L.comp_differentiableOn hF) (M.comp_differentiableOn hG)
    hLF.norm_left hMG.norm_left
  refine ⟨C, hC.congr_left fun τ ↦ ?_⟩
  exact (tensorProductBasis_coord_bracket b c i j k l n hF hG τ).symm

/-- Bounded holomorphic inputs have a bounded scalar Rankin–Cohen bracket. -/
theorem scalarBracket_isBoundedAtImInfty (k l n : ℕ) {F G : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hBF : IsBoundedAtImInfty F) (hBG : IsBoundedAtImInfty G) :
    IsBoundedAtImInfty (scalarBracket k l n F G) := by
  rw [scalarBracket_eq_sum]
  exact Submodule.sum_mem (Filter.boundedFilterSubmodule ℂ atImInfty) fun r _ ↦
    ((isBoundedAtImInfty_jet hF hBF r).mul
      (isBoundedAtImInfty_jet hG hBG (n - r))).smul (coefficient k l n r)

/-- If either bounded input vanishes at `i∞`, then its scalar Rankin–Cohen bracket vanishes
there. -/
theorem scalarBracket_isZeroAtImInfty (k l n : ℕ) {F G : ℍ → ℂ}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hBF : IsBoundedAtImInfty F) (hBG : IsBoundedAtImInfty G)
    (hzero : IsZeroAtImInfty F ∨ IsZeroAtImInfty G) :
    IsZeroAtImInfty (scalarBracket k l n F G) := by
  have hZF (r : ℕ) (h : IsZeroAtImInfty F) : IsZeroAtImInfty (jet r F) := by
    cases r with
    | zero => simpa only [jet_zero] using h
    | succ r => exact isZeroAtImInfty_jet_succ hF hBF r
  have hZG (r : ℕ) (h : IsZeroAtImInfty G) : IsZeroAtImInfty (jet r G) := by
    cases r with
    | zero => simpa only [jet_zero] using h
    | succ r => exact isZeroAtImInfty_jet_succ hG hBG r
  rw [scalarBracket_eq_sum]
  exact Submodule.sum_mem (Filter.zeroAtFilterSubmodule ℂ atImInfty) fun r _hr ↦ by
    rcases hzero with hzeroF | hzeroG
    · exact ((hZF r hzeroF).mul_boundedAtFilter
        (isBoundedAtImInfty_jet hG hBG (n - r))).smul (coefficient k l n r)
    · exact ((isBoundedAtImInfty_jet hF hBF r).mul_zeroAtFilter
        (hZG (n - r) hzeroG)).smul (coefficient k l n r)

/-- Bounded Banach-valued inputs give bounded coordinates of the native tensor bracket. -/
theorem tensorProductBasis_coord_bracket_isBoundedAtImInfty
    {ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W) (i : ι) (j : κ)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hBF : IsBoundedAtImInfty F) (hBG : IsBoundedAtImInfty G) :
    IsBoundedAtImInfty (fun τ ↦
      (b.tensorProduct c).coord (i, j) (bracket k l n F G τ)) := by
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  refine (scalarBracket_isBoundedAtImInfty k l n
    (L.comp_differentiableOn hF) (M.comp_differentiableOn hG)
    ((L.isBigO_comp F atImInfty).trans hBF)
    ((M.isBigO_comp G atImInfty).trans hBG)).congr_left fun τ ↦ ?_
  exact (tensorProductBasis_coord_bracket b c i j k l n hF hG τ).symm

/-- If either bounded Banach-valued input vanishes, every coordinate of the native tensor bracket
vanishes. -/
theorem tensorProductBasis_coord_bracket_isZeroAtImInfty
    {ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W) (i : ι) (j : κ)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet)
    (hBF : IsBoundedAtImInfty F) (hBG : IsBoundedAtImInfty G)
    (hzero : IsZeroAtImInfty F ∨ IsZeroAtImInfty G) :
    IsZeroAtImInfty (fun τ ↦
      (b.tensorProduct c).coord (i, j) (bracket k l n F G τ)) := by
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  have hzero' : IsZeroAtImInfty (fun τ ↦ L (F τ)) ∨
      IsZeroAtImInfty (fun τ ↦ M (G τ)) := by
    rcases hzero with hZF | hZG
    · exact Or.inl (by
        simpa [IsZeroAtImInfty, Filter.ZeroAtFilter, Function.comp_def] using
          L.continuous.continuousAt.tendsto.comp hZF)
    · exact Or.inr (by
        simpa [IsZeroAtImInfty, Filter.ZeroAtFilter, Function.comp_def] using
          M.continuous.continuousAt.tendsto.comp hZG)
  refine (scalarBracket_isZeroAtImInfty k l n
    (L.comp_differentiableOn hF) (M.comp_differentiableOn hG)
    ((L.isBigO_comp F atImInfty).trans hBF)
    ((M.isBigO_comp G atImInfty).trans hBG) hzero').congr fun τ ↦ ?_
  exact (tensorProductBasis_coord_bracket b c i j k l n hF hG τ).symm

/-- Before anomaly cancellation, slashing the scalar bracket is exactly the finite sum of the
products of the two slashed jets at their changing weights. -/
theorem slash_scalarBracket_eq_sum (k l n : ℕ) (γ : SL(2, ℤ)) (F G : ℍ → ℂ) :
    slash ((k + l + 2 * n : ℕ) : ℤ) γ (scalarBracket k l n F G) =
      ∑ r ∈ Finset.range (n + 1), coefficient k l n r •
        (slash ((k + 2 * r : ℕ) : ℤ) γ (jet r F) *
          slash ((l + 2 * (n - r) : ℕ) : ℤ) γ (jet (n - r) G)) := by
  rw [scalarBracket_eq_sum, slash_finset_sum_complex]
  apply Finset.sum_congr rfl
  intro r hr
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hweight : ((k + l + 2 * n : ℕ) : ℤ) =
      ((k + 2 * r : ℕ) : ℤ) + ((l + 2 * (n - r) : ℕ) : ℤ) := by
    push_cast
    omega
  rw [slash_smul_complex, hweight, slash_mul_complex]

/-- Substituting the proved all-order jet transformations reduces scalar covariance to the
finite anomaly-coefficient identity, with the two original slashes as base functions. -/
theorem slash_scalarBracket_eq_expansions_slash (k l n : ℕ) (hk : 0 < k) (hl : 0 < l)
    (γ : SL(2, ℤ)) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) :
    slash ((k + l + 2 * n : ℕ) : ℤ) γ (scalarBracket k l n F G) =
      ∑ r ∈ Finset.range (n + 1), coefficient k l n r •
        (jetSlashExpansion k r γ (slash (k : ℤ) γ F) *
          jetSlashExpansion l (n - r) γ (slash (l : ℤ) γ G)) := by
  rw [slash_scalarBracket_eq_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  rw [slash_jet_eq_jetSlashExpansion_slash k r hk γ hF,
    slash_jet_eq_jetSlashExpansion_slash l (n - r) hl γ hG]

/-- Invariant scalar inputs give expansions in their own jets. -/
theorem slash_scalarBracket_eq_expansions (k l n : ℕ) (hk : 0 < k) (hl : 0 < l)
    (γ : SL(2, ℤ)) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (hslashF : slash (k : ℤ) γ F = F) (hslashG : slash (l : ℤ) γ G = G) :
    slash ((k + l + 2 * n : ℕ) : ℤ) γ (scalarBracket k l n F G) =
      ∑ r ∈ Finset.range (n + 1), coefficient k l n r •
        (jetSlashExpansion k r γ F * jetSlashExpansion l (n - r) γ G) := by
  rw [slash_scalarBracket_eq_expansions_slash k l n hk hl γ hF hG, hslashF, hslashG]

/-- The collected double sum has support only on `i+j=n`, where it is the original scalar
Rankin–Cohen bracket. -/
theorem sum_totalAnomalyCoefficient_eq_scalarBracket_apply (k l n : ℕ)
    (hk : 0 < k) (hl : 0 < l) (γ : SL(2, ℤ)) (F G : ℍ → ℂ) (τ : ℍ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        totalAnomalyCoefficient k l n i j * slashAnomaly γ τ ^ (n - i - j) *
          jet i F τ * jet j G τ = scalarBracket k l n F G τ := by
  rw [scalarBracket_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    ∑ j ∈ Finset.range (n + 1),
        totalAnomalyCoefficient k l n i j * slashAnomaly γ τ ^ (n - i - j) *
          jet i F τ * jet j G τ =
        totalAnomalyCoefficient k l n i (n - i) *
          slashAnomaly γ τ ^ (n - i - (n - i)) * jet i F τ * jet (n - i) G τ := by
      apply Finset.sum_eq_single (n - i)
      · intro j _hj hji
        by_cases hjlt : j < n - i
        · rw [totalAnomalyCoefficient_eq_zero_of_lt_add k l n i j hk hl (by omega)]
          simp
        · rw [totalAnomalyCoefficient_eq_zero_of_lt_sum k l n i j (by omega)]
          simp
      · simp
    _ = coefficient k l n i * jet i F τ * jet (n - i) G τ := by
      rw [totalAnomalyCoefficient_diagonal k l n i hin]
      simp

/-- Scalar Rankin–Cohen covariance, proved from the all-order ordinary-derivative expansion and
the cancellation of every positive anomaly degree. -/
theorem slash_scalarBracket_eq_self (k l n : ℕ) (hk : 0 < k) (hl : 0 < l)
    (γ : SL(2, ℤ)) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (hslashF : slash (k : ℤ) γ F = F) (hslashG : slash (l : ℤ) γ G = G) :
    slash ((k + l + 2 * n : ℕ) : ℤ) γ (scalarBracket k l n F G) =
      scalarBracket k l n F G := by
  rw [slash_scalarBracket_eq_expansions k l n hk hl γ hF hG hslashF hslashG]
  funext τ
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        totalAnomalyCoefficient k l n i j * slashAnomaly γ τ ^ (n - i - j) *
          jet i F τ * jet j G τ := by
      simpa only [mul_assoc] using sum_expansions_eq_sum_totalAnomalyCoefficient k l n γ F G τ
    _ = scalarBracket k l n F G τ :=
      sum_totalAnomalyCoefficient_eq_scalarBracket_apply k l n hk hl γ F G τ

/-- Scalar all-order covariance is natural: the bracket of the two original slashes is exactly
the slash of the bracket. -/
theorem slash_scalarBracket_eq_bracket_slashes (k l n : ℕ) (hk : 0 < k) (hl : 0 < l)
    (γ : SL(2, ℤ)) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) :
    slash ((k + l + 2 * n : ℕ) : ℤ) γ (scalarBracket k l n F G) =
      scalarBracket k l n (slash (k : ℤ) γ F) (slash (l : ℤ) γ G) := by
  rw [slash_scalarBracket_eq_expansions_slash k l n hk hl γ hF hG]
  funext τ
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        totalAnomalyCoefficient k l n i j * slashAnomaly γ τ ^ (n - i - j) *
          jet i (slash (k : ℤ) γ F) τ * jet j (slash (l : ℤ) γ G) τ := by
      simpa only [mul_assoc] using sum_expansions_eq_sum_totalAnomalyCoefficient k l n γ
        (slash (k : ℤ) γ F) (slash (l : ℤ) γ G) τ
    _ = scalarBracket k l n (slash (k : ℤ) γ F) (slash (l : ℤ) γ G) τ :=
      sum_totalAnomalyCoefficient_eq_scalarBracket_apply k l n hk hl γ
        (slash (k : ℤ) γ F) (slash (l : ℤ) γ G) τ

/-- Native tensor-valued all-order covariance: slashing the bracket is the bracket of the two
slashed inputs. -/
theorem slash_bracket_eq_bracket_slashes
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (γ : SL(2, ℤ))
    {F : ℍ → V} {G : ℍ → W}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) :
    slash ((k + l + 2 * n : ℕ) : ℤ) γ (bracket k l n F G) =
      bracket k l n (slash (k : ℤ) γ F) (slash (l : ℤ) γ G) := by
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let d := b.tensorProduct c
  funext τ
  apply d.ext_elem
  intro q
  rcases q with ⟨i, j⟩
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  let T : (V ⊗[ℂ] W) →ₗ[ℂ] ℂ := d.coord (i, j)
  have hLF : MDiff (fun z ↦ L (F z)) := mdifferentiable_iff.mpr (L.comp_differentiableOn hF)
  have hMG : MDiff (fun z ↦ M (G z)) := mdifferentiable_iff.mpr (M.comp_differentiableOn hG)
  change T (slash ((k + l + 2 * n : ℕ) : ℤ) γ (bracket k l n F G) τ) =
    T (bracket k l n (slash (k : ℤ) γ F) (slash (l : ℤ) γ G) τ)
  calc
    T (slash ((k + l + 2 * n : ℕ) : ℤ) γ (bracket k l n F G) τ) =
        slash ((k + l + 2 * n : ℕ) : ℤ) γ
          (fun z ↦ T (bracket k l n F G z)) τ := by
      exact (congrFun (slash_comp_linearMap T _ γ (bracket k l n F G)) τ).symm
    _ = slash ((k + l + 2 * n : ℕ) : ℤ) γ
        (scalarBracket k l n (fun z ↦ L (F z)) (fun z ↦ M (G z))) τ := by
      congr 2
      funext z
      exact tensorProductBasis_coord_bracket b c i j k l n hF hG z
    _ = scalarBracket k l n
        (slash (k : ℤ) γ (fun z ↦ L (F z)))
        (slash (l : ℤ) γ (fun z ↦ M (G z))) τ := by
      exact congrFun (slash_scalarBracket_eq_bracket_slashes k l n hk hl γ hLF hMG) τ
    _ = scalarBracket k l n
        (fun z ↦ L (slash (k : ℤ) γ F z))
        (fun z ↦ M (slash (l : ℤ) γ G z)) τ := by
      rw [slash_comp_continuousLinearMap, slash_comp_continuousLinearMap]
    _ = T (bracket k l n (slash (k : ℤ) γ F) (slash (l : ℤ) γ G) τ) := by
      exact (tensorProductBasis_coord_bracket b c i j k l n
        (slash_differentiableOn k γ hF) (slash_differentiableOn l γ hG) τ).symm

@[simp]
theorem scalarBracket_zero (k l : ℕ) (F G : ℍ → ℂ) :
    scalarBracket k l 0 F G = F * G := by
  funext τ
  simp [scalarBracket]

/-- The first bracket has the expected ordinary-derivative formula. -/
theorem scalarBracket_one (k l : ℕ) (F G : ℍ → ℂ) :
    scalarBracket k l 1 F G = fun τ ↦
      (k : ℂ) * F τ * normalizedDeriv G τ - (l : ℂ) * normalizedDeriv F τ * G τ := by
  funext τ
  rw [scalarBracket_apply]
  norm_num [coefficient, jet, Finset.sum_range_succ]
  ring

/-- Every first self-bracket vanishes; in particular this supplies the `E₄,E₄` consumer
once the scalar Eisenstein series is instantiated. -/
theorem scalarBracket_one_self (k : ℕ) (F : ℍ → ℂ) :
    scalarBracket k k 1 F F = 0 := by
  rw [scalarBracket_one]
  funext τ
  simp
  ring

/-- The ordinary normalized derivative is additive on actual holomorphic Banach-valued
functions. -/
theorem normalizedDeriv_add [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F G : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) :
    normalizedDeriv (F + G) = normalizedDeriv F + normalizedDeriv G := by
  funext τ
  have hFτ : DifferentiableAt ℂ (F ∘ ofComplex) (τ : ℂ) :=
    (hF τ τ.im_pos).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hGτ : DifferentiableAt ℂ (G ∘ ofComplex) (τ : ℂ) :=
    (hG τ τ.im_pos).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  simp only [normalizedDeriv, Pi.add_apply]
  rw [show (F + G) ∘ ofComplex = (F ∘ ofComplex) + (G ∘ ofComplex) by rfl,
    fderiv_add hFτ hGτ]
  simp

/-- The ordinary normalized derivative commutes with constant complex scalar multiplication. -/
theorem normalizedDeriv_const_smul [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) :
    normalizedDeriv (c • F) = c • normalizedDeriv F := by
  let L : V →L[ℂ] V := c • ContinuousLinearMap.id ℂ V
  change normalizedDeriv (fun τ ↦ c • F τ) = fun τ ↦ c • normalizedDeriv F τ
  simpa [L] using normalizedDeriv_comp_continuousLinearMap L hF

/-- Every actual holomorphic ordinary jet is additive. -/
theorem jet_add [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F G : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) (r : ℕ) :
    jet r (F + G) = jet r F + jet r G := by
  induction r with
  | zero => simp
  | succ r ihr =>
      rw [show r + 1 = Nat.succ r by omega, jet_succ, jet_succ, jet_succ, ihr,
        normalizedDeriv_add (jet_differentiableOn hF r) (jet_differentiableOn hG r)]

/-- Every ordinary jet commutes with constant complex scalar multiplication. -/
theorem jet_const_smul [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (c : ℂ) {F : ℍ → V}
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) (r : ℕ) :
    jet r (c • F) = c • jet r F := by
  induction r with
  | zero => simp
  | succ r ihr =>
      rw [show r + 1 = Nat.succ r by omega, jet_succ, jet_succ, ihr,
        normalizedDeriv_const_smul c (jet_differentiableOn hF r)]

/-- Left additivity of the finite bracket sum, once ordinary jets commute with the given sum. -/
theorem bracket_add_left_of_jet_add [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (F₁ F₂ : ℍ → V) (G : ℍ → W)
    (hjet : ∀ r, jet r (F₁ + F₂) = jet r F₁ + jet r F₂) :
    bracket k l n (F₁ + F₂) G = bracket k l n F₁ G + bracket k l n F₂ G := by
  funext τ
  simp only [bracket, Pi.add_apply]
  simp_rw [congrFun (hjet _) τ, Pi.add_apply, TensorProduct.add_tmul, smul_add,
    Finset.sum_add_distrib]

/-- Right additivity of the finite bracket sum, once ordinary jets commute with the given sum. -/
theorem bracket_add_right_of_jet_add [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (F : ℍ → V) (G₁ G₂ : ℍ → W)
    (hjet : ∀ r, jet r (G₁ + G₂) = jet r G₁ + jet r G₂) :
    bracket k l n F (G₁ + G₂) = bracket k l n F G₁ + bracket k l n F G₂ := by
  funext τ
  simp only [bracket, Pi.add_apply]
  simp_rw [congrFun (hjet _) τ, Pi.add_apply, TensorProduct.tmul_add, smul_add,
    Finset.sum_add_distrib]

/-- Left scalar compatibility of the finite bracket sum, once ordinary jets commute with the
given scalar multiplication. -/
theorem bracket_smul_left_of_jet_smul [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (c : ℂ) (F : ℍ → V) (G : ℍ → W)
    (hjet : ∀ r, jet r (c • F) = c • jet r F) :
    bracket k l n (c • F) G = c • bracket k l n F G := by
  funext τ
  simp only [bracket, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  rw [congrFun (hjet r) τ]
  simp [TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- Right scalar compatibility of the finite bracket sum. -/
theorem bracket_smul_right_of_jet_smul [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (c : ℂ) (F : ℍ → V) (G : ℍ → W)
    (hjet : ∀ r, jet r (c • G) = c • jet r G) :
    bracket k l n F (c • G) = c • bracket k l n F G := by
  funext τ
  simp only [bracket, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  rw [congrFun (hjet (n - r)) τ]
  simp [TensorProduct.tmul_smul, smul_smul, mul_comm]

/-- Actual left additivity on holomorphic Banach-valued inputs. -/
theorem bracket_add_left [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (F₁ F₂ : ℍ → V) (G : ℍ → W)
    (hF₁ : DifferentiableOn ℂ (F₁ ∘ ofComplex) upperHalfPlaneSet)
    (hF₂ : DifferentiableOn ℂ (F₂ ∘ ofComplex) upperHalfPlaneSet) :
    bracket k l n (F₁ + F₂) G = bracket k l n F₁ G + bracket k l n F₂ G :=
  bracket_add_left_of_jet_add k l n F₁ F₂ G (jet_add hF₁ hF₂)

/-- Actual right additivity on holomorphic Banach-valued inputs. -/
theorem bracket_add_right [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (k l n : ℕ) (F : ℍ → V) (G₁ G₂ : ℍ → W)
    (hG₁ : DifferentiableOn ℂ (G₁ ∘ ofComplex) upperHalfPlaneSet)
    (hG₂ : DifferentiableOn ℂ (G₂ ∘ ofComplex) upperHalfPlaneSet) :
    bracket k l n F (G₁ + G₂) = bracket k l n F G₁ + bracket k l n F G₂ :=
  bracket_add_right_of_jet_add k l n F G₁ G₂ (jet_add hG₁ hG₂)

/-- Actual left scalar compatibility, with no supplied jet identity. -/
theorem bracket_smul_left [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k l n : ℕ) (c : ℂ) (F : ℍ → V) (G : ℍ → W)
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet) :
    bracket k l n (c • F) G = c • bracket k l n F G :=
  bracket_smul_left_of_jet_smul k l n c F G (jet_const_smul c hF)

/-- Actual right scalar compatibility, with no supplied jet identity. -/
theorem bracket_smul_right [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (k l n : ℕ) (c : ℂ) (F : ℍ → V) (G : ℍ → W)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) :
    bracket k l n F (c • G) = c • bracket k l n F G :=
  bracket_smul_right_of_jet_smul k l n c F G (jet_const_smul c hG)

/-- Apply arbitrary rectangular linear maps to every jet of the two inputs.  This formulation is
the algebraic core of compatibility with rectangular intertwiners; holomorphy later supplies the
two jet-commutation hypotheses. -/
theorem map_bracket_of_map_jet [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (A : V →ₗ[ℂ] V') (B : W →ₗ[ℂ] W') (k l n : ℕ) (F : ℍ → V) (G : ℍ → W)
    (hA : ∀ r, jet r (fun τ ↦ A (F τ)) = fun τ ↦ A (jet r F τ))
    (hB : ∀ r, jet r (fun τ ↦ B (G τ)) = fun τ ↦ B (jet r G τ)) :
    bracket k l n (fun τ ↦ A (F τ)) (fun τ ↦ B (G τ)) =
      fun τ ↦ TensorProduct.map A B (bracket k l n F G τ) := by
  funext τ
  simp only [bracket, map_sum, map_smul, TensorProduct.map_tmul]
  apply Finset.sum_congr rfl
  intro r _hr
  rw [congrFun (hA r) τ, congrFun (hB (n - r)) τ]

/-- Actual rectangular compatibility for continuous linear maps on holomorphic Banach-valued
inputs. -/
theorem map_bracket [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (A : V →L[ℂ] V') (B : W →L[ℂ] W') (k l n : ℕ) (F : ℍ → V) (G : ℍ → W)
    (hF : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet) :
    bracket k l n (fun τ ↦ A (F τ)) (fun τ ↦ B (G τ)) =
      fun τ ↦ TensorProduct.map A.toLinearMap B.toLinearMap (bracket k l n F G τ) := by
  exact map_bracket_of_map_jet A.toLinearMap B.toLinearMap k l n F G
    (jet_comp_continuousLinearMap A hF) (jet_comp_continuousLinearMap B hG)

/-- For two actual vector-valued forms, the native bracket transforms under the tensor-product
representation with weight `k+l+2n`. -/
theorem bracket_slash_eq_tprod
    {Γ : Subgroup SL(2, ℤ)}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hF : IsVectorValuedWeakForm Γ (k : ℤ) F ρ)
    (hG : IsVectorValuedWeakForm Γ (l : ℤ) G σ) (γ : Γ) :
    slash ((k + l + 2 * n : ℕ) : ℤ) γ (bracket k l n F G) =
      fun τ ↦ (ρ.tprod σ) γ (bracket k l n F G τ) := by
  have hk : 0 < k := by exact_mod_cast hF.weight_pos
  have hl : 0 < l := by exact_mod_cast hG.weight_pos
  rw [slash_bracket_eq_bracket_slashes k l n hk hl γ hF.differentiable hG.differentiable,
    hF.slash_eq γ, hG.slash_eq γ]
  let A : V →L[ℂ] V := LinearMap.toContinuousLinearMap (ρ γ)
  let B : W →L[ℂ] W := LinearMap.toContinuousLinearMap (σ γ)
  simpa [A, B, Representation.tprod_apply] using
    map_bracket A B k l n F G hF.differentiable hG.differentiable

end TauCeti.RankinCohen
