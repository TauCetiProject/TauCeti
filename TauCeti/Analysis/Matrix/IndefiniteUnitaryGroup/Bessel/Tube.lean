/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousBallVolume
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Haar

/-!
# Tubes along the group `U⁰` of the real group `G₁`

Let `G₁` be the unitary group of the split form of `diag(1_κ, -1)` over `ℂ`, with basis of size
`r = Fintype.card (BesselIndex ϱ κ)`, let `U⁰ = TauCeti.besselU0 ϱ (middleGram 1)` be its subgroup
of elements that are block unitriangular for the levels and fix the frame, with the Haar measure
`μ⁰ = TauCeti.besselU0Volume ϱ κ 1`, and let `B(ρ) = TauCeti.homogeneousBall ϱ κ 1 ρ` be the
homogeneous balls of `U⁰`. Norms are `ℓ²` operator norms of matrices.

For `T ≥ 2r` this file builds a **tube** of size `T` (`TauCeti.IsBesselTube`): a compact
`B ⊆ G₁` and a measurable `Ω ⊆ U⁰` with `0 < μ⁰(Ω) < ∞`, `‖y‖ ≤ T ^ 10` on `B`, `uy ∈ B` for
`u ∈ Ω` and `‖y‖ ≤ T`, and `μ⁰{u : uy ∈ B} ≤ 3 μ⁰(Ω)` for every `y ∈ G₁`.

The base is `Ω = B(ρ)` for `ρ = r² T²`, and `B = B(ρ) · {‖y‖ ≤ T}`. If `uy = sz` and `vy = s'z'`
with `s, s' ∈ B(ρ)` and `‖z‖, ‖z'‖ ≤ T`, then `v (s⁻¹u)⁻¹ = s' (z' z⁻¹)`, where `z' z⁻¹ ∈ U⁰` has
norm at most `T²` and so lies in `B(T²)`. Hence a right translate of the slice `{u : uy ∈ B}` lies
in `B(ρ + T²)`, and right invariance and `TauCeti.besselU0Volume_homogeneousBall_add_le` give
`μ⁰{u : uy ∈ B} ≤ μ⁰(B(ρ + T²)) ≤ 3 μ⁰(Ω)`.

## Main results

* `TauCeti.besselU0Volume_setOf_mul_mem_le`: `μ⁰{u : uy ∈ B(ρ) · {‖g‖ ≤ T}} ≤ μ⁰(B(ρ + T²))`.
* `TauCeti.exists_isBesselTube`: tubes of size `T` exist for `T ≥ 2r`.

## References

* The statements and proofs are adapted from the Lean project grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.mem_homogeneousBall_of_mul_mem_smul`, `New.RealPlace.IsTube` and
  `New.RealPlace.exists_tube`. There the norm bound on `B(ρ)` is `(1 + ρ)²` and tubes are built
  for `T ≥ 8r`; here `TauCeti.norm_le_of_mem_homogeneousBall` gives `r (1 + ρ)²`, which is enough
  for `T ^ 10` when `T ≥ 2r`.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
-/

public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Pointwise

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "G₁" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "U⁰" => besselU0 ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "⌜" g "⌝" =>
  ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

variable [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]

variable (ϱ κ) in
/-- `B ⊆ G₁` is a **tube of size `T`** along `U⁰` with base `Ω ⊆ U⁰`: `B` is compact, `Ω` is
measurable of positive finite measure `μ⁰(Ω)`, the elements of `B` have operator norm at most
`T ^ 10`, `B` contains `uy` for `u ∈ Ω` and `‖y‖ ≤ T`, and `μ⁰{u : uy ∈ B} ≤ 3 μ⁰(Ω)` for every
`y ∈ G₁`. -/
structure IsBesselTube (T : ℝ) (B : Set G₁) (Ω : Set U⁰) : Prop where
  /-- The tube is compact. -/
  isCompact : IsCompact B
  /-- The base is measurable. -/
  measurableSet : MeasurableSet Ω
  /-- The base has positive measure. -/
  measure_pos : 0 < besselU0Volume ϱ κ 1 Ω
  /-- The base has finite measure. -/
  measure_lt_top : besselU0Volume ϱ κ 1 Ω < ⊤
  /-- The elements of the tube have norm at most `T ^ 10`. -/
  norm_le : ∀ y ∈ B, ‖⌜y⌝‖ ≤ T ^ 10
  /-- The tube contains `u * y` for `u` in the base and `‖y‖ ≤ T`. -/
  mul_mem : ∀ u ∈ Ω, ∀ y : G₁, ‖⌜y⌝‖ ≤ T → (u : G₁) * y ∈ B
  /-- The `u ∈ U⁰` with `u * y ∈ B` have measure at most three times that of the base. -/
  measure_slice_le : ∀ y : G₁,
    besselU0Volume ϱ κ 1 {u : U⁰ | (u : G₁) * y ∈ B} ≤ 3 * besselU0Volume ϱ κ 1 Ω

/-- **Slices of `B(ρ) · {‖g‖ ≤ T}`.** For every `y ∈ G₁`, the `u ∈ U⁰` with `uy ∈ B(ρ) · {‖g‖ ≤ T}`
have measure at most `μ⁰(B(ρ + T²))`. -/
theorem besselU0Volume_setOf_mul_mem_le [BorelSpace U⁰] (ρ T : ℝ) (y : G₁) :
    besselU0Volume ϱ κ 1
        {u : U⁰ | (u : G₁) * y ∈ homogeneousBall ϱ κ 1 ρ * {g : G₁ | ‖⌜g⌝‖ ≤ T}} ≤
      besselU0Volume ϱ κ 1 (Subtype.val ⁻¹' homogeneousBall ϱ κ 1 (ρ + T ^ 2)) := by
  rcases (Set.eq_empty_or_nonempty {u : U⁰ | (u : G₁) * y ∈
    homogeneousBall ϱ κ 1 ρ * {g : G₁ | ‖⌜g⌝‖ ≤ T}}) with hS | ⟨u, s, hs, z, hz, huy⟩
  · simp [hS]
  simp only at huy
  -- if `uy = sz`, right translation by `(s⁻¹u)⁻¹` carries the set into `B(ρ + T²)`
  have hmat (a b : G₁) : ⌜a * b⌝ = ⌜a⌝ * ⌜b⌝ := by simp
  let g : U⁰ := ⟨s⁻¹ * u, mul_mem (inv_mem (mem_homogeneousBall.mp hs).1) u.property⟩
  have h1 : (u : G₁)⁻¹ * s = y * z⁻¹ :=
    eq_mul_inv_of_mul_eq (by rw [mul_assoc, huy, inv_mul_cancel_left])
  have hsub : {u : U⁰ | (u : G₁) * y ∈ homogeneousBall ϱ κ 1 ρ * {g : G₁ | ‖⌜g⌝‖ ≤ T}} ⊆
      (fun v ↦ v * g⁻¹) ⁻¹' (Subtype.val ⁻¹' homogeneousBall ϱ κ 1 (ρ + T ^ 2)) := by
    rintro v ⟨s', hs', z', hz', hvy⟩
    simp only at hvy
    have heq : ((v * g⁻¹ : U⁰) : G₁) = s' * (z' * z⁻¹) :=
      calc ((v * g⁻¹ : U⁰) : G₁) = v * ((u : G₁)⁻¹ * s) := by simp [g, _root_.mul_inv_rev]
        _ = s' * (z' * z⁻¹) := by rw [h1, ← mul_assoc, ← hvy, mul_assoc]
    have hw : z' * z⁻¹ ∈ U⁰ := by
      rw [show z' * z⁻¹ = s'⁻¹ * ((v * g⁻¹ : U⁰) : G₁) by rw [heq, inv_mul_cancel_left]]
      exact mul_mem (inv_mem (mem_homogeneousBall.mp hs').1) (v * g⁻¹).property
    have hn : ‖⌜z' * z⁻¹⌝‖ ≤ T ^ 2 := by
      rw [hmat, sq]
      refine (l2_opNorm_mul _ _).trans
        (mul_le_mul hz' ?_ (norm_nonneg _) ((norm_nonneg _).trans hz'))
      rwa [InvMemClass.coe_inv, norm_val_inv_of_mem_unitaryGroupOf
        splitGram_middleGram_one_mem_unitary z.property]
    simp only [Set.mem_preimage]
    rw [heq]
    exact homogeneousBall_mul_subset ρ (T ^ 2)
      (Set.mul_mem_mul hs' (mem_homogeneousBall_of_norm_le hw hn))
  calc _ ≤ besselU0Volume ϱ κ 1 ((fun v ↦ v * g⁻¹) ⁻¹'
        (Subtype.val ⁻¹' homogeneousBall ϱ κ 1 (ρ + T ^ 2))) := measure_mono hsub
    _ = _ := measure_preimage_mul_right _ _ _

/-- **Tubes exist.** For `T ≥ 2r`, where `r` is the size of the basis, there are a compact
`B ⊆ G₁` and a measurable `Ω ⊆ U⁰` forming a tube of size `T` (`TauCeti.IsBesselTube`). One can take
`Ω = B(r² T²)` and `B = Ω · {‖y‖ ≤ T}`. -/
theorem exists_isBesselTube [BorelSpace U⁰] {T : ℝ}
    (hT : 2 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ T) :
    ∃ (B : Set G₁) (Ω : Set U⁰), IsBesselTube ϱ κ T B Ω := by
  set r : ℝ := (Fintype.card (BesselIndex ϱ κ) : ℝ) with hr_def
  have hr : 1 ≤ r := by
    rw [hr_def, Nat.one_le_cast]
    exact Fintype.card_pos_iff.2 ⟨BesselIndex.z ϱ κ⟩
  have hT2 : 2 ≤ T := by linarith
  have hJ := isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (isUnit_one (M := ℂ)))
  set ρ : ℝ := r ^ 2 * T ^ 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  refine ⟨homogeneousBall ϱ κ 1 ρ * {y : G₁ | ‖⌜y⌝‖ ≤ T},
    Subtype.val ⁻¹' homogeneousBall ϱ κ 1 ρ,
    { isCompact := (isCompact_homogeneousBall ρ).mul (unitaryGroupOf.isCompact_setOf_norm_le hJ T)
      measurableSet :=
        ((isCompact_homogeneousBall ρ).isClosed.preimage continuous_subtypeVal).measurableSet
      measure_pos := besselU0Volume_homogeneousBall_pos one_ne_zero hρ
      measure_lt_top := besselU0Volume_homogeneousBall_lt_top one_ne_zero ρ
      norm_le := ?_
      mul_mem := fun u hu y hy ↦ Set.mul_mem_mul hu hy
      measure_slice_le := fun y ↦ ?_ }⟩
  · rintro _ ⟨u, hu, z, hz, rfl⟩
    have hrT : r ≤ T := by linarith
    have hρT : 1 + ρ ≤ T ^ 4 := by
      have h4 : r ^ 2 ≤ T ^ 2 / 4 := by nlinarith
      have : ρ ≤ T ^ 4 / 4 := by rw [hρ_def]; nlinarith [sq_nonneg T]
      nlinarith [pow_le_pow_left₀ (by norm_num) hT2 4]
    rw [Subgroup.coe_mul, Units.val_mul]
    calc ‖⌜u⌝ * ⌜z⌝‖ ≤ ‖⌜u⌝‖ * ‖⌜z⌝‖ := l2_opNorm_mul _ _
      _ ≤ r * (1 + ρ) ^ 2 * T :=
        mul_le_mul (norm_le_of_mem_homogeneousBall hu) hz (norm_nonneg _) (by positivity)
      _ ≤ T * (T ^ 4) ^ 2 * T := by gcongr
      _ = T ^ 10 := by ring
  · exact (besselU0Volume_setOf_mul_mem_le ρ T y).trans
      (besselU0Volume_homogeneousBall_add_le one_ne_zero _)

end TauCeti
