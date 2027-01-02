/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.SNumbers.Diagonal.OneTwo
import TauCeti.Analysis.Normed.Operator.SNumbers.Duality

/-!
# Pinkus's lower bound for the widths of the identity from `ℓ₁` to `ℓ∞`

Let `ι` be a finite index type with `N` elements, over `𝕜 = ℝ` or `ℂ`. For `n < N`, the
Kolmogorov and Gelfand numbers of the identity `id : ℓ₁^N → ℓ∞^N`, which agree by transpose
duality, are bounded below by

  `dₙ(id), cₙ(id) ≥ 1 / (1 + ((N - 1) n / (N - n))^(1/2))`.

The bound is `1` at `n = 0`, where both widths are the norm `1` of the identity. At `n = 1` and
`n = N - 1` it is `1 / 2` and `1 / N`, the values of `d₁` and `d_{N-1}` that Pinkus records.
It comes from the Gelfand numbers of the identity `id : ℓ₂^N → ℓ∞^N`, which are
`cₙ = ((N - n) / N)^(1/2)`: by transpose duality they are the Kolmogorov numbers of the identity
`ℓ₁^N → ℓ₂^N`, computed by Pinkus's formula for diagonal maps from `ℓ₁` to `ℓ₂`.

Every subspace `L` of `𝕜^N` of codimension at most `n` therefore contains a vector `x` with
`((N - n) / N)^(1/2) ‖x‖₂ ≤ ‖x‖∞`: the norm of the restriction of `id : ℓ₂^N → ℓ∞^N` to `L` is
attained in finite dimension. Separating a coordinate of largest modulus and applying the
Cauchy–Schwarz inequality to the other `N - 1` coordinates gives
`‖x‖₁ ≤ ‖x‖∞ + (N - 1)^(1/2) (‖x‖₂² - ‖x‖∞²)^(1/2)`, which turns the lower bound on `‖x‖∞ / ‖x‖₂`
into the stated lower bound on `‖x‖∞ / ‖x‖₁`, hence on the norm of the restriction of
`id : ℓ₁^N → ℓ∞^N` to `L`.

## Main results

* `TauCeti.gelfandNumber_matrixCLM_one_two_top`: `cₙ(id : ℓ₂^N → ℓ∞^N) = ((N - n) / N)^(1/2)`.
* `TauCeti.le_gelfandNumber_matrixCLM_one_one_top`: Pinkus's lower bound for
  `cₙ(id : ℓ₁^N → ℓ∞^N)`.
* `TauCeti.le_kolmogorovNumber_matrixCLM_one_one_top`: Pinkus's lower bound for
  `dₙ(id : ℓ₁^N → ℓ∞^N)`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Springer (1985), Chapter VI, Theorem 2.13 and
  its proof, pp. 212–213.
-/

public section

open Finset
open scoped ENNReal NNReal
open WithLp (toLp ofLp)

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The Gelfand numbers of the identity from `ℓ₂` to `ℓ∞` on an `N`-element index type are
`((N - n) / N)^(1/2)`; they vanish for `n ≥ N`, where the difference is truncated. -/
theorem gelfandNumber_matrixCLM_one_two_top (n : ℕ) :
    (matrixCLM 2 ∞ (1 : Matrix ι ι 𝕜)).gelfandNumber n =
      NNReal.sqrt ((Fintype.card ι - n) / Fintype.card ι) := by
  rw [gelfandNumber_matrixCLM_eq_kolmogorovNumber_transpose (p' := 2) (q' := 1),
    Matrix.transpose_one, kolmogorovNumber_matrixCLM_one_one_two]

omit [DecidableEq ι] in
/-- If `γ > 0` and `γ ‖x‖₂ ≤ ‖x‖∞`, then `‖x‖₁ ≤ (1 + ((N - 1) (γ⁻² - 1))^(1/2)) ‖x‖∞`: bound
`‖x‖₂² - ‖x‖∞²` by `(γ⁻² - 1) ‖x‖∞²` in `PiLp.norm_toLp_one_le_norm_add_sqrt`. -/
private lemma norm_toLp_one_le (x : ι → 𝕜) {γ : ℝ} (hγ : 0 < γ) (h : γ * ‖toLp 2 x‖ ≤ ‖x‖) :
    ‖toLp 1 x‖ ≤ (1 + √((Fintype.card ι - 1) * (γ⁻¹ ^ 2 - 1))) * ‖x‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim x 0]
  have hN : (0 : ℝ) ≤ Fintype.card ι - 1 := sub_nonneg.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have h2 : ‖toLp 2 x‖ ^ 2 ≤ γ⁻¹ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rwa [inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]
  calc ‖toLp 1 x‖ ≤ ‖x‖ + √((Fintype.card ι - 1) * (‖toLp 2 x‖ ^ 2 - ‖x‖ ^ 2)) :=
        PiLp.norm_toLp_one_le_norm_add_sqrt x
    _ ≤ ‖x‖ + √(‖x‖ ^ 2 * ((Fintype.card ι - 1) * (γ⁻¹ ^ 2 - 1))) := by
        gcongr ‖x‖ + √?_
        nlinarith [mul_le_mul_of_nonneg_left h2 hN]
    _ = (1 + √((Fintype.card ι - 1) * (γ⁻¹ ^ 2 - 1))) * ‖x‖ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        ring

omit [DecidableEq ι] in
/-- Every subspace of `ℓ₂^N` of codimension at most `n < N` contains a unit vector `y` with
`((N - n) / N)^(1/2) ≤ ‖y‖∞`: the norm of the restriction of `id : ℓ₂^N → ℓ∞^N` to the subspace
is at least `cₙ(id : ℓ₂^N → ℓ∞^N)`, and it is attained in finite dimension. -/
private lemma exists_mem_norm_eq_one_sqrt_le_norm_ofLp {n : ℕ} (hn : n < Fintype.card ι)
    (L : Submodule 𝕜 (PiLp 2 (fun _ : ι ↦ 𝕜)))
    (hL : Module.rank 𝕜 (PiLp 2 (fun _ : ι ↦ 𝕜) ⧸ L) ≤ n) :
    ∃ y ∈ L, ‖y‖ = 1 ∧ √((Fintype.card ι - n) / Fintype.card ι) ≤ ‖ofLp y‖ := by
  classical
  have hnN : (n : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hγ : 0 < √((Fintype.card ι - n) / Fintype.card ι) :=
    Real.sqrt_pos.2 (div_pos (sub_pos.2 hnN) ((Nat.cast_nonneg n).trans_lt hnN))
  set T := matrixCLM 2 ∞ (1 : Matrix ι ι 𝕜) ∘L L.subtypeL
  have hγT : √((Fintype.card ι - n) / Fintype.card ι) ≤ ‖T‖ := by
    have h := ContinuousLinearMap.le_gelfandNumber_iff.1
      (le_refl ((matrixCLM 2 ∞ (1 : Matrix ι ι 𝕜)).gelfandNumber n)) L
      (Submodule.isClosed_of_finiteDimensional L) hL
    rw [gelfandNumber_matrixCLM_one_two_top, ← NNReal.coe_le_coe] at h
    push_cast [NNReal.coe_sub (Nat.cast_le.2 hn.le)] at h
    exact h
  -- A restriction of positive norm lives on a nontrivial subspace.
  have : Nontrivial L := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hT : T = 0 := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hT, ContinuousLinearMap.opNorm_zero] at hγT
    exact hγT.not_gt hγ
  obtain ⟨y, hy1, hyT⟩ := T.exists_norm_eq_one_and_norm_apply_eq_opNorm
  have hTy : ‖T y‖ = ‖ofLp (y : PiLp 2 (fun _ : ι ↦ 𝕜))‖ := by simp [T, matrixCLM_apply]
  exact ⟨y, y.property, hy1, by rwa [← hyT, hTy] at hγT⟩

/-- **Pinkus's lower bound for the Gelfand numbers from `ℓ₁` to `ℓ∞`.** On an `N`-element index
type, over `ℝ` or `ℂ`, the Gelfand numbers of the identity `id : ℓ₁^N → ℓ∞^N` satisfy
`cₙ(id) ≥ 1 / (1 + ((N - 1) n / (N - n))^(1/2))` for `n < N`. -/
theorem le_gelfandNumber_matrixCLM_one_one_top {n : ℕ} (hn : n < Fintype.card ι) :
    (1 + NNReal.sqrt ((Fintype.card ι - 1) * n / (Fintype.card ι - n)))⁻¹ ≤
      (matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)).gelfandNumber n := by
  set N := Fintype.card ι
  have hnN : (n : ℝ) < N := by exact_mod_cast hn
  have hN : (0 : ℝ) < N := (Nat.cast_nonneg n).trans_lt hnN
  set γ : ℝ := √((N - n) / N)
  have hγ : 0 < γ := Real.sqrt_pos.2 (div_pos (sub_pos.2 hnN) hN)
  have hγ2 : γ⁻¹ ^ 2 - 1 = n / (N - n) := by
    rw [inv_pow, Real.sq_sqrt (div_pos (sub_pos.2 hnN) hN).le, inv_div]
    field_simp [(sub_pos.2 hnN).ne']
    ring
  refine ContinuousLinearMap.le_gelfandNumber_iff.2 fun L _ hL ↦ ?_
  -- Carry `L` to the same subspace of `ℓ₂^N`, of the same codimension, and take an extremal
  -- unit vector `y` there.
  let e : PiLp 1 (fun _ : ι ↦ 𝕜) ≃ₗ[𝕜] PiLp 2 (fun _ : ι ↦ 𝕜) :=
    (WithLp.linearEquiv 1 𝕜 (ι → 𝕜)).trans (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
  obtain ⟨y, hyL', hy1, hv⟩ := exists_mem_norm_eq_one_sqrt_le_norm_ofLp hn
    (L.map (e : PiLp 1 (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp 2 (fun _ : ι ↦ 𝕜)))
    (by rwa [← (Submodule.Quotient.equiv L _ e rfl).rank_eq])
  have hyL : e.symm y ∈ L := (Submodule.mem_map_equiv L).1 hyL'
  have hle := (matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜) ∘L L.subtypeL).le_opNorm ⟨e.symm y, hyL⟩
  set c := ‖matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜) ∘L L.subtypeL‖
  set v : ι → 𝕜 := ofLp y
  have hv2 : ‖toLp 2 v‖ = 1 := by simpa [v] using hy1
  have hle' : ‖v‖ ≤ c * ‖toLp 1 v‖ := by
    simpa [e, v, matrixCLM_apply] using hle
  have hone := norm_toLp_one_le v hγ (by rw [hv2, mul_one]; exact hv)
  rw [hγ2] at hone
  -- `‖v‖ ≤ c ‖v‖₁ ≤ c K ‖v‖` with `‖v‖ ≥ γ > 0` gives `1 ≤ c K`.
  have hK : 1 ≤ c * (1 + √((N - 1) * (n / (N - n)))) := by
    have hvpos : 0 < ‖v‖ := hγ.trans_le hv
    have := hle'.trans (mul_le_mul_of_nonneg_left hone (norm_nonneg _))
    rw [← mul_assoc] at this
    exact (le_mul_iff_one_le_left hvpos).1 this
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub (Nat.cast_le.2 hn.le),
    NNReal.coe_sub (Nat.one_le_cast.2 ((Nat.zero_le n).trans_lt hn)), mul_div_assoc]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).2 hK

/-- **Pinkus's lower bound for the Kolmogorov numbers from `ℓ₁` to `ℓ∞`.** On an `N`-element
index type, over `ℝ` or `ℂ`, the Kolmogorov numbers of the identity `id : ℓ₁^N → ℓ∞^N` satisfy
`dₙ(id) ≥ 1 / (1 + ((N - 1) n / (N - n))^(1/2))` for `n < N`. -/
theorem le_kolmogorovNumber_matrixCLM_one_one_top {n : ℕ} (hn : n < Fintype.card ι) :
    (1 + NNReal.sqrt ((Fintype.card ι - 1) * n / (Fintype.card ι - n)))⁻¹ ≤
      (matrixCLM 1 ∞ (1 : Matrix ι ι 𝕜)).kolmogorovNumber n := by
  rw [kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose (p' := ∞) (q' := 1),
    Matrix.transpose_one]
  exact le_gelfandNumber_matrixCLM_one_one_top hn

end TauCeti
