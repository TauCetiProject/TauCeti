/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Pairing.Limit
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.ApproximateIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Dilate
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Integral
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Scalar
import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Pairing.Continuity
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Pairing.OneBMO
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Support

/-!
# The paraproduct with `Π1 = T1` and `Π*1 = 0`

Write `h_j x = |2 ^ (j n)| h (2 ^ j x)` for a function `h` on a real inner product space of
dimension `n`. Let `Φ`, `ψ`, `θ` be Schwartz functions with support in the unit ball, `∫ Φ = 1`,
`∫ θ = 0` and `Φ_{j+1} ⋆ f - Φ_j ⋆ f = θ_j ⋆ (ψ_j ⋆ f)`, and let `b_j x = ⟨T1, ψ_j (· - x)⟩`. The
paraproduct of `T1` is the bilinear form `Π f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`. This file proves
the two identities by which subtracting `Π` reduces the `T(1)` theorem to the case `T1 = T*1 = 0`:

* `TauCeti.HasOffDiagKernel.pairingOne_flip_eq_zero_of_hasSum`: `⟨Π*1, g⟩ = 0`.
* `TauCeti.HasOffDiagKernel.pairingOne_eq_pairingOne_of_hasSum`: `⟨Π1, g⟩ = ⟨T1, g⟩`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K L : V → V → ℂ}
  {C_K C_L : ℝ≥0} {δ δ' A A' r : ℝ} {Φ ψ θ η g : 𝓢(V, ℂ)} {b : ℤ → V → ℂ} {x₀ : V}

/-- **The adjoint of a paraproduct annihilates `1`.** Let `Φ` and `θ` have topological support in
`ball 0 1`, let `∫ θ = 0`, let `‖b j‖ ≤ A'` almost everywhere for all `j`, and write
`h_j x = |(2 ^ j) ^ dim V| h (2 ^ j x)`. Let the bilinear form `P` be
`P f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`, with convergent sums, and let it have the off-diagonal
kernel `L`, a standard kernel. Let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`, and let `η` have compact
support and be `1` on `ball x₀ (2 * r)`. Then the pairing of `P* 1` with `g` is zero. -/
theorem HasOffDiagKernel.pairingOne_flip_eq_zero_of_hasSum (hPL : HasOffDiagKernel P L volume)
    (hL : IsStandardKernel L (finrank ℝ V) C_L δ') (hΦs : tsupport Φ ⊆ ball 0 1)
    (hθs : tsupport θ ⊆ ball 0 1) (hθ : ∫ x, θ x = 0) (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A')
    (hP : ∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x) (P f g))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne P.flip (fun u v ↦ L v u) volume x₀ η g = 0 := by
  have h := (hPL.flip hL.continuousOn_uncurry).hasSum_pairingOne hL.swap hθs hΦs hb
    (fun f g ↦ by simpa only [mul_right_comm, LinearMap.flip_apply] using hP g f) hηc hη hg hg0
  simp only [hθ, zero_mul] at h
  exact h.unique hasSum_zero

/-- The partial sums of `⟨Π1, g⟩` telescope. -/
private theorem exists_sum_integral_mul_convolution_eq_sub (hBc : ∀ f, Continuous (B f))
    (hK : IsStandardKernel K (finrank ℝ V) C_K δ) (hΦs : tsupport Φ ⊆ ball 0 1)
    (hψs : tsupport ψ ⊆ ball 0 1) (hθs : tsupport θ ⊆ ball 0 1)
    (hrep : ∀ {c : ℝ} (hc : c ≠ 0) (f : 𝓢(V, ℂ)),
      convolution (lsmul ℂ ℂ)
          (|(2 * c) ^ finrank ℝ V| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • Φ.dilate hc) f =
      convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • θ.dilate hc)
        (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • ψ.dilate hc) f))
    (hbT : ∀ (j : ℤ) (x x₀ : V) (r : ℝ) (η : 𝓢(V, ℂ)), HasCompactSupport η →
      (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      tsupport ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) ⊆ ball x₀ r →
      b j x = pairingOne B K volume x₀ η ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x))
    {ρ : ℝ} (hg : tsupport g ⊆ ball 0 ρ) (J : ℕ) :
    ∃ χ : 𝓢(V, ℂ), HasCompactSupport χ ∧
      (∀ y ∈ ball (0 : V) (2 * (ρ + 1 + 2 * 2 ^ (J : ℤ))), χ y = 1) ∧
      ∑ j ∈ Finset.Ico (-J : ℤ) J, ∫ x, b j x * convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x =
      pairingOne B K volume 0 χ (convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (J : ℤ)) ^ finrank ℝ V| •
        Φ.dilate (zpow_ne_zero (J : ℤ) two_ne_zero)) g) -
      pairingOne B K volume 0 χ (convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (-J : ℤ)) ^ finrank ℝ V| •
        Φ.dilate (zpow_ne_zero (-J : ℤ) two_ne_zero)) g) := by
  have h2 (j : ℤ) : (0 : ℝ) < 2 ^ j := by positivity
  have hinv {j : ℤ} (hj : -J ≤ j) : ((2 : ℝ) ^ j)⁻¹ ≤ 2 ^ (J : ℤ) := by
    rw [← zpow_neg]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  obtain ⟨χ, u, hχc, hχ, hu⟩ := hK.exists_cutoff_clm_apply_eq_pairingOne hBc
    (volume.addHaar_closedBall_le_mul_ofReal_rpow (0 : V)) (ρ + 1 + 2 * 2 ^ (J : ℤ))
  refine ⟨χ, hχc, hχ, ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ → 𝓢(V, ℂ), ∀ j, S j = convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) g :=
    ⟨_, fun _ ↦ rfl⟩
  have huS {j : ℤ} (hj : -J ≤ j) : pairingOne B K volume 0 χ (S j) = u (S j) := by
    refine (hu _ ?_).symm
    rw [hS]
    exact (tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos hΦs hg
      (h2 j)).trans (closedBall_subset_ball (by linarith [hinv hj, h2 J]))
  have hd {c d : ℝ} (hc : c ≠ 0) (hcd : c = d) : |c ^ finrank ℝ V| • Φ.dilate hc =
      |d ^ finrank ℝ V| • Φ.dilate (hcd ▸ hc) := by subst hcd; rfl
  have h2j (j : ℤ) : 2 * (2 : ℝ) ^ j = 2 ^ (j + 1) := by
    rw [← zpow_one_add₀ two_ne_zero, add_comm]
  have hstep (j : ℤ) := hrep (zpow_ne_zero j (two_ne_zero (α := ℝ))) g
  simp only [hd _ (h2j _), ← hS] at hstep
  have hterm {j : ℤ} (hj : -J ≤ j) : ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x =
        u (S (j + 1)) - u (S j) := by
    rw [← map_sub, hstep, convolution_left_comm, ← ContinuousLinearMap.coe_coe u,
      LinearMap.apply_convolution_eq_integral_smul u.toLinearMap u.continuous]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    rw [mul_comm (b j x), smul_eq_mul]
    -- Only the points of the support of `θ_j ⋆ g` matter.
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hx ↦ ?_)
    have hx' := mem_closedBall_zero_iff.1 <|
      tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos hθs hg (h2 j)
        (subset_tsupport _ (Function.mem_support.2 hx))
    have hs := (tsupport_compSubConstCLM_abs_pow_finrank_smul_dilate_subset ℂ hψs (h2 j).ne'
      x).trans <| ball_subset_ball' (ε₂ := ρ + 1 + 2 * 2 ^ (J : ℤ)) (y := 0) (by
        rw [dist_zero_right, abs_of_pos (h2 j)]
        linarith [hinv hj])
    rw [ContinuousLinearMap.coe_coe, hu _ hs]
    exact hbT j x 0 _ χ hχc hχ hs
  rw [Finset.sum_congr rfl fun j hj ↦ hterm (Finset.mem_Ico.1 hj).1, ← hS, ← hS, huS (by omega),
    huS le_rfl]
  simpa only [neg_sub_neg] using Finset.sum_Ico_int_sub J fun j ↦ -u (S j)

/-- The low frequencies `Φ_t ⋆ g`, `t → 0`, do not contribute to `⟨T1, g⟩`, by the `BMO` condition
on `T1`. -/
private theorem exists_norm_pairingOne_convolution_le
    (hT : HasPairingOneBMO B K volume A)
    (hΦs : tsupport Φ ⊆ ball 0 1) {ρ : ℝ} (hρ : 0 < ρ) (hg : tsupport g ⊆ ball 0 ρ)
    (hg0 : ∫ x, g x = 0) :
    ∃ D : ℝ, ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → ∀ {χ : 𝓢(V, ℂ)}, HasCompactSupport χ →
      (∀ y ∈ ball (0 : V) (2 * (ρ + 1 + 2 * t⁻¹)), χ y = 1) →
      ‖pairingOne B K volume 0 χ (convolution (lsmul ℂ ℂ)
        (|t ^ finrank ℝ V| • Φ.dilate ht.ne') g)‖ ≤ D * t := by
  obtain ⟨C, hC0, hC⟩ :=
    Φ.exists_norm_schwartzMap_convolution_abs_pow_finrank_smul_dilate_le_mul_pow hg0
  refine ⟨|A| * √(volume.real (ball (0 : V) 1)) * ((ρ + 3) ^ finrank ℝ V * C),
    fun {t} ht ht1 {χ} hχc hχ ↦ ?_⟩
  have ht' : 0 < t⁻¹ := by positivity
  have hRt : (ρ + 1 + 2 * t⁻¹) * t ≤ ρ + 3 := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ ht.ne']
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ρ + 1) ht1]
  have hs : tsupport (convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • Φ.dilate ht.ne') g) ⊆
      ball 0 (ρ + 1 + 2 * t⁻¹) :=
    (tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos hΦs hg ht).trans
      (closedBall_subset_ball (by linarith))
  have hM (x : V) : ‖convolution (lsmul ℂ ℂ) (|t ^ finrank ℝ V| • Φ.dilate ht.ne') g x‖ ≤
      C * t ^ (finrank ℝ V + 1) :=
    (hC ht.ne' x).trans_eq (by rw [abs_of_pos ht])
  refine (hT.norm_pairingOne_le (by positivity) hχc hχ hs
    ((SchwartzMap.integral_convolution _ _ g).trans (by rw [hg0, map_zero])) hM).trans ?_
  calc _ = |A| * √(volume.real (ball (0 : V) 1)) *
        (((ρ + 1 + 2 * t⁻¹) * t) ^ finrank ℝ V * C) * t := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **The paraproduct of `T1` has the same `T1`.** Write `h_j x = |(2 ^ j) ^ dim V| h (2 ^ j x)`.
Let `Φ`, `ψ`, `θ` have topological support in `ball 0 1`, let `∫ Φ = 1`, and let
`Φ_{2 c} ⋆ f - Φ_c ⋆ f = θ_c ⋆ (ψ_c ⋆ f)` for `c ≠ 0`, where `h_c x = |c ^ dim V| h (c x)`. Let the
bilinear form `B` be continuous in the second variable and have the off-diagonal kernel `K`, a
standard kernel, and let `T1 ∈ BMO` with constant `A` (`TauCeti.HasPairingOneBMO`). Let `b_j x`, at
most `A'` in norm for almost all `x`, be the pairing of `T1` with `ψ_j (· - x)`. Let the bilinear
form `P` be `P f g = ∑' j, ∫ b_j (Φ_j ⋆ f) (θ_j ⋆ g)`, with convergent sums, and let it have the
off-diagonal kernel `L`, a standard kernel.

Let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`, and let `η` have compact support and be `1` on
`ball x₀ (2 * r)`. Then the pairings of `P 1` and of `T1` with `g` are equal. -/
theorem HasOffDiagKernel.pairingOne_eq_pairingOne_of_hasSum (hPL : HasOffDiagKernel P L volume)
    (hL : IsStandardKernel L (finrank ℝ V) C_L δ') (hBc : ∀ f, Continuous (B f))
    (hBK : HasOffDiagKernel B K volume) (hK : IsStandardKernel K (finrank ℝ V) C_K δ)
    (hT : HasPairingOneBMO B K volume A)
    (hΦs : tsupport Φ ⊆ ball 0 1) (hψs : tsupport ψ ⊆ ball 0 1) (hθs : tsupport θ ⊆ ball 0 1)
    (hΦ : ∫ x, Φ x = 1)
    (hrep : ∀ {c : ℝ} (hc : c ≠ 0) (f : 𝓢(V, ℂ)),
      convolution (lsmul ℂ ℂ)
          (|(2 * c) ^ finrank ℝ V| • Φ.dilate (mul_ne_zero two_ne_zero hc)) f -
        convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • Φ.dilate hc) f =
      convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • θ.dilate hc)
        (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • ψ.dilate hc) f))
    (hb : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ A')
    (hbT : ∀ (j : ℤ) (x x₀ : V) (r : ℝ) (η : 𝓢(V, ℂ)), HasCompactSupport η →
      (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      tsupport ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x) ⊆ ball x₀ r →
      b j x = pairingOne B K volume x₀ η ((|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x))
    (hP : ∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x * convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
        convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x) (P f g))
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne P L volume x₀ η g = pairingOne B K volume x₀ η g := by
  have hgc : HasCompactSupport g := .of_tsupport_subset_ball hg
  obtain ⟨ρ, hρ, hgρ⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 0
  have hsum := hPL.hasSum_pairingOne hL hΦs hθs hb hP hηc hη hg hg0
  simp only [hΦ, one_mul] at hsum
  have hlim : Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.Ico (-J : ℤ) J, ∫ x, b j x *
      convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ j) ^ finrank ℝ V| •
        θ.dilate (zpow_ne_zero j two_ne_zero)) g x) atTop (𝓝 (pairingOne P L volume x₀ η g)) :=
    hsum.comp Finset.tendsto_Ico_neg
  choose χ hχc hχ hsub using
    exists_sum_integral_mul_convolution_eq_sub hBc hK hΦs hψs hθs hrep hbT hgρ
  obtain ⟨D, hD⟩ := exists_norm_pairingOne_convolution_le hT hΦs hρ hgρ hg0
  obtain ⟨χ₁, u, hχ₁c, hχ₁, hu⟩ := hK.exists_cutoff_clm_apply_eq_pairingOne hBc
    (volume.addHaar_closedBall_le_mul_ofReal_rpow (0 : V)) (ρ + 2)
  have hpow : Tendsto (fun J : ℕ ↦ (2 : ℝ) ^ (J : ℤ)) atTop atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  -- The high frequencies: one functional and one cutoff serve all `J`.
  have hhigh := (u.continuous.tendsto g).comp (tendsto_convolution_dilate hΦ g
    (fun J : ℕ ↦ zpow_ne_zero (J : ℤ) two_ne_zero)
    (hpow.mono_right IsOrderBornology.atTop_le_cobounded))
  rw [hu g (hgρ.trans (ball_subset_ball (by linarith))),
    ← hBK.pairingOne_eq_pairingOne hK volume.addHaar_closedBall_le_mul_ofReal_rpow hηc hη hg
      hχ₁c hχ₁ (hgρ.trans (ball_subset_ball (by linarith))) hg0] at hhigh
  have hlow : Tendsto (fun J : ℕ ↦ pairingOne B K volume 0 (χ J) (convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ (-J : ℤ)) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero (-J : ℤ) two_ne_zero)) g))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun J ↦ hD (t := 2 ^ (-J : ℤ)) (by positivity)
      (zpow_le_one_of_nonpos₀ one_le_two (by omega)) (hχc J)
      (by simpa only [zpow_neg, inv_inv] using hχ J)) ?_
    simpa only [zpow_neg, mul_zero, Pi.inv_apply] using hpow.inv_tendsto_atTop.const_mul D
  refine tendsto_nhds_unique hlim (((hhigh.sub hlow).congr fun J ↦ ?_).trans_eq
    (by rw [sub_zero]))
  have h1 : ((2 : ℝ) ^ (J : ℤ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_zpow₀ one_le_two (by omega))
  have h2 : (0 : ℝ) < 2 ^ (J : ℤ) := by positivity
  have hs : tsupport (convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (J : ℤ)) ^ finrank ℝ V| •
      Φ.dilate (zpow_ne_zero (J : ℤ) two_ne_zero)) g) ⊆
      closedBall 0 (((2 : ℝ) ^ (J : ℤ))⁻¹ + ρ) := by
    simpa only [mul_one] using
      tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos hΦs hgρ h2
  have hs2 := hs.trans (closedBall_subset_ball (ε₂ := ρ + 2) (by linarith))
  rw [hsub J, Function.comp_apply, hu _ hs2]
  exact congrArg (· - _) (hBK.pairingOne_eq_pairingOne hK
    volume.addHaar_closedBall_le_mul_ofReal_rpow hχ₁c hχ₁ hs2 (hχc J) (hχ J)
    (hs.trans (closedBall_subset_ball (by linarith)))
    ((SchwartzMap.integral_convolution _ _ g).trans (by rw [hg0, map_zero])))

end TauCeti
