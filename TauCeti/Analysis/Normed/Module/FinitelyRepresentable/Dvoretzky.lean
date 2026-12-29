/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.LinearAlgebra.LinearIndependent.Sequence
import TauCeti.Probability.Distributions.Uniform.Sphere.AlmostEuclidean
import TauCeti.Probability.Distributions.Uniform.Sphere.JohnPosition

/-!
# Dvoretzky's theorem

Every real normed space `E` of large finite dimension has almost Euclidean subspaces: for every
finite-dimensional real inner product space `F` and every `ε > 0` there is an `N` such that, if
`dim E ≥ N`, some linear map `T : F → E` satisfies `(1 - ε) ‖x‖ ≤ ‖T x‖ ≤ (1 + ε) ‖x‖` for every
`x`. Nothing is assumed about the norm of `E`, and `N` depends only on `ε` and the dimension `k` of
`F`: it is enough that

`k ≤ ε² log (dim E) / (2 · 10¹⁰ log (3 / ε))`.

Consequently every inner product space, in particular `ℓ²`, is finitely representable in every
infinite-dimensional real normed space. Euclidean spaces are thus the local structure common to all
infinite-dimensional spaces, and a property inherited under finite representability that holds in
one of them holds in Hilbert space.

The proof is Milman's. Put the norm of `E`, of dimension `n`, in John's position. By the
Dvoretzky–Rogers lemma there is a Euclidean subspace `Y` of dimension `m = ⌊n / 2⌋` on which the
mean `θ` of the norm over the unit sphere is at least `√(log m / m) / 64`. By concentration of
measure on the sphere, a random `k`-dimensional subspace of `Y` carries `θ` times the Euclidean norm
up to a factor `1 ± ε` once `k` is at most a constant multiple, depending on `ε`, of
`m θ² ≥ log m / 4096`.

## Main results

* `TauCeti.exists_continuousLinearMap_of_finrank_le_log`: Dvoretzky's theorem with the logarithmic
  bound on the dimension of the almost Euclidean subspace.
* `TauCeti.dvoretzky_finite`: **Dvoretzky's theorem** for spaces of large finite dimension.
* `TauCeti.exists_nat_forall_exists_banachMazurDist_lt`: the same in terms of the Banach–Mazur
  distance.
* `TauCeti.dvoretzky`: every real inner product space is finitely representable in every
  infinite-dimensional real normed space.

## References

* A. Dvoretzky, *Some results on convex bodies and Banach spaces*, Proc. Internat. Sympos. Linear
  Spaces (Jerusalem, 1960), 123–160.
* V. D. Milman, *A new proof of the theorem of A. Dvoretzky on sections of convex bodies*, Funct.
  Anal. Appl. **5** (1971), 28–37.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Theorems 12.3.13 and 13.3.7.
-/

public section

open MeasureTheory Metric Module Real
open scoped NNReal

namespace TauCeti

open TauCeti.Probability

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dimension of a space in which the logarithmic bound allows a nonzero Euclidean subspace is
at least `4`. -/
private theorem four_le_of_one_le_div {n : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (h : 1 ≤ ε ^ 2 * log n / (2 * 10 ^ 10 * log (3 / ε))) : 4 ≤ n := by
  have hℓ := one_lt_log_of_three_le (le_div_self (by norm_num) hε₀ hε₁)
  rw [one_le_div (by positivity)] at h
  have hlog : 2 < log n := by
    have := mul_le_of_le_one_left (log_natCast_nonneg n) (pow_le_one₀ hε₀.le hε₁ : ε ^ 2 ≤ 1)
    linarith
  by_contra! hn
  have : log n ≤ log 4 := by
    rcases n.eq_zero_or_pos with rfl | hpos
    · simpa using log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    · exact log_le_log (mod_cast hpos) (mod_cast hn.le)
  linarith [log_four_le_two]

/-- The Dvoretzky–Rogers section of a norm in John's position on an `n`-dimensional space, as an
isometric embedding of `ℓ²ₘ` for `m = ⌊n / 2⌋`. -/
private theorem exists_linearIsometry_sqrt_log_div_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {S : W ≃L[ℝ] E}
    (hS : S.IsMaxVolumeEllipsoid) :
    ∃ m : ℕ, m = finrank ℝ W / 2 ∧ ∃ I : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] W,
      √(log m / m) / 64 ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ‖S (I u)‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  obtain ⟨v, hv, -, hθ⟩ := hS.exists_orthonormal_sqrt_log_div_le_integral_norm_apply
  exact ⟨_, rfl, hv.synthesisMapIsometry, by simpa using hθ⟩

/-- The random-subspace step on a Dvoretzky–Rogers section. If the norm `x ↦ ‖S x‖` on a real inner
product space `W` of dimension `n ≥ 4` is in John's position, then every real inner product space of
dimension at most `ε² log n / (2 · 10¹⁰ log (3 / ε))` embeds into `E` with distortion bounds
`1 ± ε`. -/
private theorem exists_continuousLinearMap_of_isMaxVolumeEllipsoid {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {S : W ≃L[ℝ] E}
    (hS : S.IsMaxVolumeEllipsoid) (hn : 4 ≤ finrank ℝ W) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hF : (finrank ℝ F : ℝ) ≤ ε ^ 2 * log (finrank ℝ W) / (2 * 10 ^ 10 * log (3 / ε))) :
    ∃ T : F →L[ℝ] E, ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  have hlog := log_natCast_le_three_mul_log_div_two hn
  obtain ⟨m, hmW, I, hθ⟩ := exists_linearIsometry_sqrt_log_div_le hS
  rw [← hmW] at hlog
  have hm : 2 ≤ m := by omega
  have hlogm : 0 < log m := log_pos (mod_cast hm)
  have hℓ := one_lt_log_of_three_le (le_div_self (by norm_num) hε₀ hε₁)
  -- The norm of `E` on the section, as a seminorm `p ≤ ‖·‖` on `ℓ²ₘ` with mean `θ` on the sphere.
  let J : EuclideanSpace ℝ (Fin m) →L[ℝ] E := (S : W →L[ℝ] E).comp I.toContinuousLinearMap
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin m)) := (normSeminorm ℝ E).comp J.toLinearMap
  have hp (u : EuclideanSpace ℝ (Fin m)) : p u = ‖S (I u)‖ := by simp [p, J]
  have hp₁ (u : EuclideanSpace ℝ (Fin m)) : p u ≤ (1 : ℝ≥0) * ‖u‖ := by
    simpa [hp] using (S : W →L[ℝ] E).le_of_opNorm_le hS.norm_le_one (I u)
  set θ := ∫ u, p (u : EuclideanSpace ℝ (Fin m)) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  replace hθ : √(log m / m) / 64 ≤ θ := by simpa [θ, hp] using hθ
  have hθ₀ : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  -- `log n ≤ 3 log m ≤ 3 · 64² m θ²`, so the dimension bound of the random-subspace step holds.
  have hmθ : log m ≤ 4096 * (m * θ ^ 2) := by
    have h := pow_le_pow_left₀ (by positivity) hθ 2
    rw [div_pow, sq_sqrt (by positivity), div_div, div_le_iff₀ (by positivity)] at h
    linarith
  obtain ⟨V, hV⟩ := p.exists_linearIsometry_abs_sub_integral_mul_norm_le (F := F) hp₁ hε₀.le hε₁ <|
    hF.trans <| by
      rw [finrank_euclideanSpace_fin, NNReal.coe_one, one_pow, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : log (finrank ℝ W) ≤ 2 * 10 ^ 4 * (m * θ ^ 2) := by
        have : 0 ≤ m * θ ^ 2 := by positivity
        linarith
      calc ε ^ 2 * log (finrank ℝ W) * (10 ^ 6 * log (3 / ε))
          ≤ ε ^ 2 * (2 * 10 ^ 4 * (m * θ ^ 2)) * (10 ^ 6 * log (3 / ε)) := by gcongr
        _ = m * θ ^ 2 * ε ^ 2 * (2 * 10 ^ 10 * log (3 / ε)) := by ring
  -- Rescale by `θ⁻¹`.
  refine ⟨θ⁻¹ • J.comp V.toContinuousLinearMap, fun x ↦ ?_⟩
  have hx := abs_le.1 (hV x)
  have hT : ‖(θ⁻¹ • J.comp V.toContinuousLinearMap) x‖ = θ⁻¹ * p (V x) := by
    simp [hp, J, norm_smul, abs_of_pos hθ₀]
  rw [hT, le_inv_mul_iff₀ hθ₀, inv_mul_le_iff₀ hθ₀]
  constructor <;> linarith

/-- **Dvoretzky's theorem**, with a logarithmic bound on the dimension. Let `E` be a real normed
space of finite dimension `n` and let `ε ≥ 0`. If `F` is a real inner product space of dimension
`k ≤ ε² log n / (2 · 10¹⁰ log (3 / ε))`, then some linear map `T : F → E` satisfies
`(1 - ε) ‖x‖ ≤ ‖T x‖ ≤ (1 + ε) ‖x‖` for every `x`. The content is in the range `0 < ε < 1`: for
`ε ≥ 1` the zero map satisfies the bounds, and for `ε = 0`, as for infinite-dimensional `E` (where
`finrank ℝ E = 0`), the hypothesis forces `k = 0`. -/
theorem exists_continuousLinearMap_of_finrank_le_log {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hF : (finrank ℝ F : ℝ) ≤ ε ^ 2 * log (finrank ℝ E) / (2 * 10 ^ 10 * log (3 / ε))) :
    ∃ T : F →L[ℝ] E, ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  rcases le_total 1 ε with hε₁ | hε₁
  · refine ⟨0, fun x ↦ ?_⟩
    rw [_root_.zero_apply, norm_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg x), by positivity⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hk | hk
  · have : Subsingleton F := finrank_zero_iff.1 hk
    exact ⟨0, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  have hk1 : (1 : ℝ) ≤ finrank ℝ F := mod_cast hk
  have hε : 0 < ε := hε₀.lt_of_ne fun h ↦ by
    rw [← h] at hF
    norm_num at hF
    linarith
  have hn : 4 ≤ finrank ℝ E := four_le_of_one_le_div hε hε₁ (hk1.trans hF)
  have : FiniteDimensional ℝ E := finite_of_finrank_pos (by omega)
  obtain ⟨S, hS⟩ := exists_isMaxVolumeEllipsoid (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (finrank ℝ E))) (F := E) (by simp)
  exact exists_continuousLinearMap_of_isMaxVolumeEllipsoid hS (by simpa) hε hε₁ (by simpa)

variable (F) in
/-- **Dvoretzky's theorem.** For every finite-dimensional real inner product space `F`, such as
`EuclideanSpace ℝ (Fin k)`, and every `ε > 0` there is an `N` such that every real normed space `E`
of finite dimension at least `N` admits a linear map `T : F → E` with
`(1 - ε) ‖x‖ ≤ ‖T x‖ ≤ (1 + ε) ‖x‖` for every `x`. -/
theorem dvoretzky_finite {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], N ≤ finrank ℝ E →
      ∃ T : F →L[ℝ] E, ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  -- Apply the logarithmic bound with `δ = min ε 1`, for `N ≥ exp (k · 2 · 10¹⁰ log (3 / δ) / δ²)`.
  set δ := min ε 1
  have hδ₀ : 0 < δ := lt_min hε one_pos
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hℓ := one_lt_log_of_three_le (le_div_self (by norm_num) hδ₀ hδ₁)
  refine ⟨⌈exp (finrank ℝ F * (2 * 10 ^ 10 * log (3 / δ)) / δ ^ 2)⌉₊, fun E _ _ hN ↦ ?_⟩
  have hlog := (le_log_iff_exp_le (Nat.cast_pos.2 <| (Nat.ceil_pos.2 (exp_pos _)).trans_le hN)).2
    (Nat.ceil_le.1 hN)
  rw [div_le_iff₀ (by positivity)] at hlog
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_of_finrank_le_log (F := F) (E := E) hδ₀.le <| by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨T, fun x ↦ ⟨le_trans ?_ (hT x).1, (hT x).2.trans ?_⟩⟩ <;> gcongr

variable (F) in
/-- **Dvoretzky's theorem** in terms of the Banach–Mazur distance: for every finite-dimensional real
inner product space `F` and every `ε > 0` there is an `N` such that every real normed space of
finite dimension at least `N` has a subspace isomorphic to `F` at Banach–Mazur distance less than
`1 + ε`. -/
theorem exists_nat_forall_exists_banachMazurDist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], N ≤ finrank ℝ E →
      ∃ G : Submodule ℝ E, Nonempty (F ≃L[ℝ] G) ∧ banachMazurDist ℝ F G < 1 + ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (ε + 2)
  rw [mul_comm] at hδε
  obtain ⟨N, hN⟩ := dvoretzky_finite F hδ
  refine ⟨N, fun E _ _ hE ↦ ?_⟩
  obtain ⟨T, hT⟩ := hN E hE
  obtain ⟨e, -⟩ := T.exists_equiv_range_norm_le (by nlinarith) (by positivity) hT
  exact ⟨_, ⟨e⟩, T.banachMazurDist_range_lt_one_add hδ.le hε hδε hT⟩

/-- **Dvoretzky's theorem** for infinite-dimensional spaces: every real inner product space, such as
`ℓ²`, is finitely representable in every infinite-dimensional real normed space `E`. Completeness of
`E` is not needed. -/
theorem dvoretzky (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hE : ¬FiniteDimensional ℝ E) : FinitelyRepresentable ℝ H E := by
  refine finitelyRepresentable_iff.2 fun S _ ε hε ↦ ?_
  obtain ⟨N, hN⟩ := dvoretzky_finite S hε
  -- Apply the finite-dimensional theorem to an `N`-dimensional subspace of `E`.
  obtain ⟨v, hv⟩ := exists_linearIndependent_nat_of_not_finite hE
  obtain ⟨T, hT⟩ := hN (Submodule.span ℝ (Set.range (v ∘ Fin.val (n := N))))
    (by simpa using (finrank_span_eq_card (hv.comp _ Fin.val_injective)).ge)
  exact ⟨(Submodule.subtypeL _).comp T, hT⟩

end TauCeti
