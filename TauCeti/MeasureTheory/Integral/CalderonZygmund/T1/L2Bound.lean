/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp.Continuity
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Cancellative
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.Exists
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The `T(1)` theorem

Let `B f g = ⟨T f, g⟩` be a separately continuous bilinear form on the Schwartz functions of a real
inner product space of finite dimension `n`, with an off-diagonal kernel that is a standard kernel.
This file proves the sufficiency part of the theorem of David and Journé: if `B` has the weak
boundedness property and `T1, T*1 ∈ BMO`, then `B` is bounded on `L²`. The condition `T1 ∈ BMO` with
constant `A` is `TauCeti.HasPairingOneBMO`: `‖⟨T1, g⟩‖ ≤ A * r ^ (n / 2) * ‖g‖₂` for all `g` of
integral zero with topological support in a ball of radius `r`. It says that the functional
`g ↦ ⟨T1, g⟩` is bounded by `A`, up to a constant that depends on `n`, on the `L²` atoms of the
Hardy space `H¹`.

The proof subtracts from `B` two dyadic paraproducts (`TauCeti.exists_paraproduct_pairingOne_eq`):
one with the symbol `T1`, and the transpose of one with the symbol `T*1`. The difference satisfies
the hypotheses of the case `T1 = T*1 = 0`
(`TauCeti.exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO_zero`).

The main result is `TauCeti.exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- In dimension `0` every weakly bounded form is bounded on `L²`. -/
private theorem exists_norm_apply_le_of_subsingleton [Subsingleton V] :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N : ℕ} {C_W : ℝ},
      HasWeakBoundedness B N C_W → ∀ f g : 𝓢(V, ℂ),
        ‖B f g‖ ≤ D * C_W * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain ⟨s, hs, hn⟩ : ∃ s : ℝ, 0 < s ∧ ∀ f : 𝓢(V, ℂ), (eLpNorm f 2).toReal = ‖f 0‖ * s := by
    refine ⟨(volume (Set.univ : Set V) ^ (1 / (2 : ENNReal).toReal)).toReal, ENNReal.toReal_pos
      (ENNReal.rpow_pos (isOpen_univ.measure_pos volume Set.univ_nonempty)
        (measure_ne_top _ _)).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)), fun f ↦ ?_⟩
    have h : ⇑f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    refine (congrArg (fun u : V → ℂ ↦ (eLpNorm u 2 volume).toReal) h).trans ?_
    rw [eLpNorm_const _ two_ne_zero (NeZero.ne _), ENNReal.toReal_mul, toReal_eNorm]
  -- Every function is a multiple of the constant `1`, a normalized bump.
  obtain ⟨e, he⟩ : ∃ e : 𝓢(V, ℂ), ∀ x, e x = 1 :=
    ⟨(⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : V)).cutoffAt 0 one_ne_zero, fun x ↦ by
      rw [Subsingleton.elim x 0, ContDiffBump.cutoffAt_self]⟩
  have hbump (N : ℕ) : IsNormalizedBump e N 0 1 := by
    refine ⟨one_pos, fun x _ ↦ by simp [Subsingleton.elim x 0], fun k _ x ↦ ?_⟩
    rw [one_zpow, funext he]
    obtain rfl | hk := eq_or_ne k 0
    · simp
    · simp [iteratedFDeriv_const_of_ne hk]
  have hf (f : 𝓢(V, ℂ)) : f = f 0 • e := by
    ext x
    rw [Subsingleton.elim x 0]
    simp [he]
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ) = (s * s)⁻¹ :=
    ⟨(s * s)⁻¹.toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  refine ⟨D, fun {B N C_W} hW f g ↦ ?_⟩
  have h := hW.norm_le 0 1 e e (hbump N) (hbump N)
  rw [one_pow, mul_one] at h
  have hB : ‖B f g‖ = ‖f 0‖ * ‖g 0‖ * ‖B e e‖ := by
    conv_lhs => rw [hf f, hf g]
    simp only [map_smul, LinearMap.smul_apply, norm_smul]
    ring
  rw [hB, hn, hn, hD]
  calc ‖f 0‖ * ‖g 0‖ * ‖B e e‖ ≤ ‖f 0‖ * ‖g 0‖ * C_W := by gcongr
    _ = _ := by field_simp

/-- If `P1 = T1` and `Q*1 = 0`, then `S1 = 0` for the form `S = B - P - Q.flip`. -/
private theorem pairingOne_sub_sub_flip_eq_zero {B P Q : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    {K L M : V → V → ℂ} {C_K C_L C_M : ℝ≥0} {δ δ₁ δ₂ r : ℝ} {x : V} {η g : 𝓢(V, ℂ)}
    (hK : IsStandardKernel K (finrank ℝ V) C_K δ) (hL : IsStandardKernel L (finrank ℝ V) C_L δ₁)
    (hM : IsStandardKernel M (finrank ℝ V) C_M δ₂) (hη : ∀ u ∈ ball x (2 * r), η u = 1)
    (hg : tsupport g ⊆ ball x r)
    (hP : pairingOne P L volume x η g = pairingOne B K volume x η g)
    (hQ : pairingOne Q.flip (fun u v ↦ M v u) volume x η g = 0) :
    pairingOne (B - P - Q.flip) (K - L - fun u v ↦ M v u) volume x η g = 0 := by
  have hi {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (h : IsStandardKernel K (finrank ℝ V) C δ) :
      Integrable (fun p : V × V ↦ (K p.1 p.2 - K x p.2) * (1 - η p.2) * g p.1)
        (volume.prod volume) :=
    h.integrable_pairingOne_tail (volume.addHaar_closedBall_le_mul_ofReal_rpow x) hη hg
  have h0 := lt_min hK.exponent_pos hL.exponent_pos
  have hKL := (hK.mono_exponent h0 (min_le_left _ _)).sub (hL.mono_exponent h0 (min_le_right _ _))
  rw [pairingOne_sub (hi hKL) (hi hM.swap), pairingOne_sub (hi hK) (hi hL), hP, hQ, sub_zero,
    sub_self (pairingOne B K volume x η g)]

/-- If `Q1 = T*1` and `P*1 = 0`, then `S*1 = 0` for the form `S = B - P - Q.flip`. -/
private theorem pairingOne_flip_sub_sub_flip_eq_zero {B P Q : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    {K L M : V → V → ℂ} {C_K C_L C_M : ℝ≥0} {δ δ₁ δ₂ r : ℝ} {x : V} {η g : 𝓢(V, ℂ)}
    (hK : IsStandardKernel K (finrank ℝ V) C_K δ) (hL : IsStandardKernel L (finrank ℝ V) C_L δ₁)
    (hM : IsStandardKernel M (finrank ℝ V) C_M δ₂) (hη : ∀ u ∈ ball x (2 * r), η u = 1)
    (hg : tsupport g ⊆ ball x r)
    (hQ : pairingOne Q M volume x η g = pairingOne B.flip (fun u v ↦ K v u) volume x η g)
    (hP : pairingOne P.flip (fun u v ↦ L v u) volume x η g = 0) :
    pairingOne (B - P - Q.flip).flip (fun u v ↦ (K - L - fun u v ↦ M v u) v u) volume x η g =
      0 := by
  have h : (B - P - Q.flip).flip = B.flip - Q - P.flip := LinearMap.ext₂ fun f g ↦ by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, sub_right_comm]
  have h' : (fun u v ↦ (K - L - fun u v ↦ M v u) v u) = (fun u v ↦ K v u) - M - fun u v ↦ L v u :=
    funext₂ fun u v ↦ by simp only [Pi.sub_apply, sub_right_comm]
  rw [h, h']
  exact pairingOne_sub_sub_flip_eq_zero hK.swap hM hL hη hg hQ hP

/-- The constants of the `T(1)` theorem. The form `S = B - P - Q.flip` has the kernel constant
`C_K + C * A + C * A'` and the weak boundedness constant `C_W + C * A * ω + C * A' * ω`, and `P` and
`Q` are bounded by `C * A` and `C * A'`. -/
private theorem mul_add_add_le_mul {D C ω C_K A A' : ℝ≥0} {C_W : ℝ} (hW : 0 ≤ C_W) :
    D * ((C_K + C * A + C * A' : ℝ≥0) + (C_W + C * A * ω + C * A' * ω)) + (C * A + C * A') ≤
      (D * (1 + C + C * ω) + C : ℝ≥0) * (C_K + C_W + A + A') := by
  have h : 0 ≤ (D * (C + C * ω) + C) * (C_K + C_W) + D * (A + A') := by positivity
  refine (le_add_of_nonneg_right h).trans_eq ?_
  push_cast
  ring

/-- **The `T(1)` theorem**, sufficiency. Let `V` be a real inner product space of dimension `n`.
There is `D`, depending on `V`, `δ` and `N`, with the following property. Let the bilinear form
`B f g = ⟨T f, g⟩` on Schwartz functions be continuous in each variable, have the off-diagonal
kernel `K`, a standard kernel with constant `C_K` and exponent `δ`, and be weakly bounded of order
`N` with constant `C_W`. Suppose that `T1 ∈ BMO` with constant `A` and `T*1 ∈ BMO` with constant
`A'` (`TauCeti.HasPairingOneBMO`). Then `‖B f g‖ ≤ D * (C_K + C_W + A + A') * ‖f‖₂ * ‖g‖₂` for all
Schwartz functions `f` and `g`. -/
theorem exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO (δ : ℝ) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K A A' : ℝ≥0} {C_W : ℝ},
      (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      HasPairingOneBMO B K volume A →
      HasPairingOneBMO B.flip (fun u v ↦ K v u) volume A' →
      ∀ f g : 𝓢(V, ℂ), ‖B f g‖ ≤
        D * (C_K + C_W + A + A') * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · obtain ⟨D, hD⟩ := exists_norm_apply_le_of_subsingleton (V := V)
    refine ⟨D, fun {B K C_K A A' C_W} _ _ _ _ hW _ _ f g ↦ (hD hW f g).trans ?_⟩
    gcongr
    linarith [C_K.coe_nonneg, A.coe_nonneg, A'.coe_nonneg]
  obtain ⟨D, hD⟩ :=
    exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO_zero (V := V) (min δ 1) N
  obtain ⟨C, hC⟩ := exists_paraproduct_pairingOne_eq (V := V)
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ≥0, (ω : ℝ) = volume.real (ball (0 : V) 1) :=
    ⟨_, Real.coe_toNNReal _ measureReal_nonneg⟩
  refine ⟨D * (1 + C + C * ω) + C, fun {B K C_K A A' C_W} hc₁ hc₂ hB hK hW hT hT' f g ↦ ?_⟩
  obtain ⟨P, L, hP, hPL, hL, hP1⟩ := hC hc₂ hB hK hT
  obtain ⟨Q, M, hQ, hQM, hM, hQ1⟩ := hC (B := B.flip)
    (fun g ↦ (hc₁ g).congr fun f ↦ (LinearMap.flip_apply B f g).symm)
    (hB.flip hK.continuousOn_uncurry) hK.swap hT'
  have hPc := continuous_apply_left_and_right_of_norm_apply_apply_le_mul_eLpNorm hP
  have hQc := continuous_apply_left_and_right_of_norm_apply_apply_le_mul_eLpNorm hQ
  have h0 : 0 < min δ 1 := lt_min hK.exponent_pos one_pos
  have hKL := (hK.mono_exponent h0 (min_le_left _ _)).sub (hL.mono_exponent h0 (min_le_right _ _))
  -- The form `S = B - P - Q.flip` satisfies `S1 = S*1 = 0`; its two constants are as follows.
  have hSK : IsStandardKernel (K - L - fun u v ↦ M v u) (finrank ℝ V) (C_K + C * A + C * A')
      (min δ 1) := hKL.sub (hM.swap.mono_exponent h0 (min_le_right _ _))
  have hSW : HasWeakBoundedness (B - P - Q.flip) N (C_W + C * A * ω + C * A' * ω) := by
    rw [hω]
    exact (hW.sub (.of_norm_le_mul_eLpNorm_two volume hP N)).sub
      (HasWeakBoundedness.of_norm_le_mul_eLpNorm_two volume hQ N).flip
  have hS := hD (B := B - P - Q.flip) (K := K - L - fun u v ↦ M v u)
    (fun g ↦ (((hc₁ g).sub (hPc.1 g)).sub (hQc.2 g)).congr fun f ↦ by
      simp only [LinearMap.sub_apply, LinearMap.flip_apply, Pi.sub_apply])
    (fun f ↦ (((hc₂ f).sub (hPc.2 f)).sub (hQc.1 f)).congr fun g ↦ by
      simp only [LinearMap.sub_apply, LinearMap.flip_apply, Pi.sub_apply])
    ((hB.sub hPL hK.continuousOn_uncurry hL.continuousOn_uncurry).sub
      (hQM.flip hM.continuousOn_uncurry) hKL.continuousOn_uncurry hM.swap.continuousOn_uncurry)
    hSK hSW (hasPairingOneBMO_zero_iff.2 fun hη hη1 hg hg0 ↦ pairingOne_sub_sub_flip_eq_zero
      hK hL hM hη1 hg (hP1 hη hη1 hg hg0).1 (hQ1 hη hη1 hg hg0).2)
    (hasPairingOneBMO_zero_iff.2 fun hη hη1 hg hg0 ↦ pairingOne_flip_sub_sub_flip_eq_zero
      hK hL hM hη1 hg (hQ1 hη hη1 hg hg0).1 (hP1 hη hη1 hg hg0).2) f g
  have hsplit : B f g = (B - P - Q.flip) f g + P f g + Q g f := by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply]; ring
  calc ‖B f g‖ ≤ ‖(B - P - Q.flip) f g‖ + ‖P f g‖ + ‖Q g f‖ :=
        (congrArg norm hsplit).trans_le norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add hS (hP f g)) (hQ g f)
    _ = (D * ((C_K + C * A + C * A' : ℝ≥0) + (C_W + C * A * ω + C * A' * ω)) +
        (C * A + C * A')) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by ring
    _ ≤ _ := by gcongr; exact mul_add_add_le_mul hW.nonneg

end TauCeti
