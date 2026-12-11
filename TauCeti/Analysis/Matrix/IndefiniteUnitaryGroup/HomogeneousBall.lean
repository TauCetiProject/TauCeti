/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousCoordinates
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Homogeneous balls in the group `U⁰` of the split form

Let `𝕜` be `ℝ` or `ℂ` (any `RCLike` field) and `U⁰ = TauCeti.besselU0 ϱ (middleGram N)` the group of
isometries of the split form of `diag(1_κ, -N)` that are block unitriangular for the levels and
fix the frame. An element `u ∈ U⁰` has the coordinates `ω = Matrix.besselOmega u` and
`μ = Matrix.besselMu u`, with entries `ω_{ib} = -u (x_i, e*_b)` and `μ_{ab} = -u (e_a, e*_b)`;
when `N ≠ 0` they give the whole column `u e*_b = e*_b - Σ_i ω_{ib} x_i - Σ_a μ_{ab} e_a`. With
the `ℓ²` operator norm on matrices, the **homogeneous ball** of radius `ρ` is

`B(ρ) = {u ∈ U⁰ : ‖ω‖ ≤ ρ, ‖μ‖ ≤ ρ²}`.

The composition law `ω(uv) = ω(u) + ω(v)`, `μ(uv) = μ(u) + μ(v) + ω(u)ᴴ ω(v)` gives
`B(ρ) B(ρ') ⊆ B(ρ + ρ')`, since `ρ² + ρ'² + ρρ' ≤ (ρ + ρ')²`, and `ω(u⁻¹) = -ω(u)`,
`μ(u⁻¹) = μ(u)ᴴ` give `B(ρ)⁻¹ = B(ρ)`.

## Main definitions

* `TauCeti.homogeneousBall ϱ κ N ρ`: the homogeneous ball `B(ρ)`.

## Main results

* `TauCeti.one_mem_homogeneousBall`, `TauCeti.homogeneousBall_mono`: `1 ∈ B(ρ)` for `ρ ≥ 0`, and
  `B(ρ) ⊆ B(ρ')` for `ρ ≤ ρ'`.
* `TauCeti.homogeneousBall_mul_subset`: `B(ρ) B(ρ') ⊆ B(ρ + ρ')`.
* `TauCeti.inv_homogeneousBall`: `B(ρ)⁻¹ = B(ρ)`.
* `TauCeti.norm_le_of_mem_homogeneousBall`, `TauCeti.isCompact_homogeneousBall`: for `𝕜 = ℂ`,
  `N = 1`, `‖u‖ ≤ r (1 + ρ)²` on `B(ρ)` (`r` the size of the basis), and `B(ρ)` is compact.
* `TauCeti.mem_homogeneousBall_of_norm_le`: an element of `U⁰` of norm at most `t` lies in `B(t)`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, declarations
  `New.RealPlace.besselHaar₀_homogeneousBall`, `New.RealPlace.norm_le_of_mem_homogeneousBall`,
  `New.RealPlace.mem_homogeneousBall_of_norm_le` and `New.RealPlace.isCompact_homogeneousBall`.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator Pointwise

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (ϱ : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] (N : 𝕜)

/-- The **homogeneous ball** `B(ρ)`: the elements `u` of the group `U⁰` of the split form of
`diag(1_κ, -N)` whose coordinates satisfy `‖ω(u)‖ ≤ ρ` and `‖μ(u)‖ ≤ ρ ^ 2`, for the `ℓ²`
operator norm. -/
def homogeneousBall (ρ : ℝ) : Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
  {u | u ∈ besselU0 ϱ (middleGram N) ∧
    ‖besselOmega ((u : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)‖
      ≤ ρ ∧
    ‖besselMu ((u : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)‖
      ≤ ρ ^ 2}

variable {ϱ κ N}

@[simp] theorem mem_homogeneousBall {ρ : ℝ}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))} :
    u ∈ homogeneousBall ϱ κ N ρ ↔ u ∈ besselU0 ϱ (middleGram N) ∧
      ‖besselOmega ((u : GL (BesselIndex ϱ κ) 𝕜) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)‖ ≤ ρ ∧
      ‖besselMu ((u : GL (BesselIndex ϱ κ) 𝕜) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)‖ ≤ ρ ^ 2 :=
  Iff.rfl

/-- The identity lies in every homogeneous ball of nonnegative radius. -/
theorem one_mem_homogeneousBall {ρ : ℝ} (hρ : 0 ≤ ρ) : 1 ∈ homogeneousBall ϱ κ N ρ :=
  ⟨one_mem _, by simpa using hρ, by simpa using sq_nonneg ρ⟩

/-- The homogeneous balls increase with the radius. -/
theorem homogeneousBall_mono : Monotone (homogeneousBall (𝕜 := 𝕜) ϱ κ N) := by
  intro ρ ρ' h u ⟨hu, hω, hμ⟩
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hω
  exact ⟨hu, hω.trans h, hμ.trans (pow_le_pow_left₀ hρ h 2)⟩

/-- **Homogeneous balls multiply**: `B(ρ) B(ρ') ⊆ B(ρ + ρ')`. -/
theorem homogeneousBall_mul_subset (ρ ρ' : ℝ) :
    homogeneousBall ϱ κ N ρ * homogeneousBall ϱ κ N ρ' ⊆ homogeneousBall ϱ κ N (ρ + ρ') := by
  rintro _ ⟨u, ⟨hu, hω, hμ⟩, v, ⟨hv, hω', hμ'⟩, rfl⟩
  have hv' := ((mem_besselU0 ϱ _).mp hv).2
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hω
  have hρ' : 0 ≤ ρ' := (norm_nonneg _).trans hω'
  refine ⟨mul_mem hu hv, ?_, ?_⟩
  · rw [besselOmega_mul (besselU0_le_besselU ϱ _ hu) hv']
    exact (norm_add_le _ _).trans (add_le_add hω hω')
  · rw [besselMu_mul hu hv']
    have hωω := (l2_opNorm_mul _ _).trans
      (mul_le_mul ((l2_opNorm_conjTranspose _).trans_le hω) hω' (norm_nonneg _) hρ)
    calc _ ≤ _ := norm_add₃_le
      _ ≤ ρ ^ 2 + ρ' ^ 2 + ρ * ρ' := add_le_add (add_le_add hμ hμ') hωω
      _ ≤ (ρ + ρ') ^ 2 := by linarith [mul_nonneg hρ hρ']

/-- The homogeneous balls are stable under inversion: `B(ρ)⁻¹ = B(ρ)`. -/
@[simp] theorem inv_homogeneousBall (ρ : ℝ) :
    (homogeneousBall ϱ κ N ρ)⁻¹ = homogeneousBall ϱ κ N ρ := by
  have key (u) (hu : u ∈ homogeneousBall ϱ κ N ρ) : u⁻¹ ∈ homogeneousBall ϱ κ N ρ := by
    obtain ⟨hu, hω, hμ⟩ := hu
    refine ⟨inv_mem hu, ?_, ?_⟩
    · rwa [InvMemClass.coe_inv, Matrix.coe_units_inv, besselOmega_inv hu, norm_neg]
    · rwa [InvMemClass.coe_inv, Matrix.coe_units_inv, besselMu_inv, l2_opNorm_conjTranspose]
  ext u
  exact ⟨fun h ↦ inv_inv u ▸ key _ h, key u⟩

section Complex

local notation "G₁" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "U⁰" => besselU0 ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "⌜" g "⌝" =>
  ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- On the homogeneous ball `B(ρ)` the operator norm is at most `r (1 + ρ)²`, where `r` is the size
of the basis. -/
theorem norm_le_of_mem_homogeneousBall {ρ : ℝ} {u : G₁} (hu : u ∈ homogeneousBall ϱ κ 1 ρ) :
    ‖⌜u⌝‖ ≤ Fintype.card (BesselIndex ϱ κ) * (1 + ρ) ^ 2 := by
  obtain ⟨hu, hω, hμ⟩ := mem_homogeneousBall.mp hu
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hω
  have hω' (i : κ) (a : Fin ϱ) : ‖⌜u⌝ (.inr (.inl (.inl i))) (.inr (.inr a))‖ ≤ (1 + ρ) ^ 2 := by
    have := norm_apply_le_l2_opNorm (besselOmega ⌜u⌝) i a
    rw [besselOmega_apply, norm_neg] at this
    nlinarith
  have hμ' (a b : Fin ϱ) : ‖⌜u⌝ (.inl a) (.inr (.inr b))‖ ≤ (1 + ρ) ^ 2 := by
    have := norm_apply_le_l2_opNorm (besselMu ⌜u⌝) a b
    rw [besselMu_apply, norm_neg] at this
    nlinarith
  have h1 : (1 : ℝ) ≤ (1 + ρ) ^ 2 := by nlinarith
  have h1' : (1 : ℝ) ≤ |1 + ρ| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h0 : (0 : ℝ) ≤ (1 + ρ) ^ 2 := by positivity
  -- every entry of the Eichler matrix of `(ω, μ)` is `0`, `1`, or an entry of `ω`, `ωᴴ`, `-ω`, `-μ`
  rw [← besselEichler_besselOmega_besselMu isRegular_one.left hu]
  refine l2_opNorm_le_card_mul_of_norm_apply_le fun i j ↦ ?_
  have hone (p : Prop) [Decidable p] : ‖if p then (1 : ℂ) else 0‖ ≤ (1 + ρ) ^ 2 := by
    split_ifs <;> simp [h0, h1]
  rcases i with a | (i | ⟨⟩) | a <;> rcases j with b | (j | ⟨⟩) | b <;>
    simp [besselEichler_def, Matrix.one_apply, h0, h1', hω', hμ', hone]

/-- An element of `U⁰` of operator norm at most `t` lies in the homogeneous ball `B(t)`. -/
theorem mem_homogeneousBall_of_norm_le {t : ℝ} {u : G₁} (hu : u ∈ U⁰) (hut : ‖⌜u⌝‖ ≤ t) :
    u ∈ homogeneousBall ϱ κ 1 t := by
  -- up to sign, `ω` and `μ` are submatrices of `u`, and `t ≤ t²` as `1 ≤ ‖u‖ ≤ t`
  have ht : 1 ≤ t := (one_le_norm_val_of_mem_unitaryGroupOf
    splitGram_middleGram_one_mem_unitary u.property).trans hut
  have hω : besselOmega ⌜u⌝ =
      -⌜u⌝.submatrix (fun i : κ ↦ (.inr (.inl (.inl i)) : BesselIndex ϱ κ))
        (fun b ↦ .inr (.inr b)) := by
    ext; simp
  have hμ : besselMu ⌜u⌝ = -⌜u⌝.submatrix (fun a : Fin ϱ ↦ (.inl a : BesselIndex ϱ κ))
      (fun b ↦ .inr (.inr b)) := by
    ext; simp
  refine mem_homogeneousBall.mpr ⟨hu, ?_, ?_⟩
  · rw [hω, norm_neg]
    exact (l2_opNorm_submatrix_le _ (fun _ _ h ↦ by simpa using h)
      (fun _ _ h ↦ by simpa using h)).trans hut
  · rw [hμ, norm_neg]
    exact ((l2_opNorm_submatrix_le _ (fun _ _ h ↦ by simpa using h)
      (fun _ _ h ↦ by simpa using h)).trans hut).trans (le_self_pow₀ ht two_ne_zero)

/-- The homogeneous balls of `U⁰ ⊆ G₁` are compact. -/
theorem isCompact_homogeneousBall (ρ : ℝ) : IsCompact (homogeneousBall ϱ κ (1 : ℂ) ρ) := by
  have hc : Continuous fun u : G₁ ↦ ⌜u⌝ := unitaryGroupOf.continuous_val
  have hω : Continuous fun M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ ↦ besselOmega M :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp only [besselOmega_apply]; fun_prop
  have hμ : Continuous fun M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ ↦ besselMu M :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp only [besselMu_apply]; fun_prop
  refine (unitaryGroupOf.isCompact_setOf_norm_le (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one))
    ((Fintype.card (BesselIndex ϱ κ) : ℝ) * (1 + ρ) ^ 2)).of_isClosed_subset ?_
    fun u hu ↦ norm_le_of_mem_homogeneousBall hu
  have h : homogeneousBall ϱ κ (1 : ℂ) ρ = (U⁰ : Set G₁) ∩
      ({u | ‖besselOmega ⌜u⌝‖ ≤ ρ} ∩ {u | ‖besselMu ⌜u⌝‖ ≤ ρ ^ 2}) := by
    ext u
    simp [mem_homogeneousBall]
  rw [h]
  exact (Matrix.isClosed_besselU0 _).inter ((isClosed_le (hω.comp hc).norm continuous_const).inter
    (isClosed_le (hμ.comp hc).norm continuous_const))

end Complex

end TauCeti
