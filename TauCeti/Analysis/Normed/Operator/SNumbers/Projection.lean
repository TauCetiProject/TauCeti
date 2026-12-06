/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
import TauCeti.Analysis.Normed.Module.KadecSnobar

/-!
# Projection bounds for approximation numbers

Over `ℝ` or `ℂ`, the approximation numbers of an operator are bounded by `1 + √n` times
either its Gelfand numbers or its Kolmogorov numbers. These inequalities compare approximation
by finite-rank operators with restriction to subspaces of finite codimension and passage to
quotients by finite-dimensional subspaces. Neither ambient space needs to be complete.

The Gelfand bound uses a Garling–Gordon projection with prescribed kernel; the Kolmogorov bound
uses a Kadec–Snobar projection onto an admissible subspace of the target. The final theorem
combines the two estimates using the smaller of the two numbers.

## References

* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press (1987), §2.10.2.
* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. 51 (1974), Theorem 8.4.
* M. I. Kadec and M. G. Snobar, *Certain functionals on the Minkowski compactum*,
  Mat. Zametki 10 (1971), 453–457.
* D. J. H. Garling and Y. Gordon, *Relations between some constants associated with finite
  dimensional Banach spaces*, Israel J. Math. 9 (1971), 346–361.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

section Gelfand

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem singularValue_le_sqrt_mul_norm_comp_subtypeL (T : E →L[𝕜] F)
    {M : Submodule 𝕜 E} {n : ℕ} (hM : IsClosed (M : Set E))
    (hr : Module.rank 𝕜 (E ⧸ M) ≤ n) :
    (T.singularValue n : ℝ) ≤ (1 + √(n : ℝ)) * ‖T ∘L M.subtypeL‖ := by
  have := Module.finite_of_rank_le_nat hr
  have hs : √(Module.finrank 𝕜 (E ⧸ M) : ℝ) ≤ √(n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Module.finrank_le_of_rank_le hr)
  have hε (ε : ℝ) (hε : 0 < ε) :
      (T.singularValue n : ℝ) ≤ (1 + √(n : ℝ) + ε) * ‖T ∘L M.subtypeL‖ := by
    obtain ⟨P, hP, hker, hnorm⟩ :=
      M.exists_isIdempotentElem_ker_eq_norm_le_sqrt_finrank_add hM hε
    have hPr : P.rank ≤ n := by
      rw [LinearMap.rank, ← (LinearMap.quotKerEquivRange P.toLinearMap).rank_eq, hker]
      exact hr
    have hmem (x : E) : x - P x ∈ M := by
      rw [← hker, LinearMap.mem_ker]
      have hPP : P (P x) = P x := congrArg (fun f : E →L[𝕜] E ↦ f x) hP
      simp [hPP]
    have hsub : ‖T - T ∘L P‖ ≤ ‖T ∘L M.subtypeL‖ * (1 + ‖P‖) := by
      refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
      calc ‖(T - T ∘L P) x‖ = ‖(T ∘L M.subtypeL) ⟨x - P x, hmem x⟩‖ := by
            simp [map_sub]
        _ ≤ ‖T ∘L M.subtypeL‖ * ‖x - P x‖ := (T ∘L M.subtypeL).le_opNorm _
        _ ≤ ‖T ∘L M.subtypeL‖ * (‖x‖ + ‖P‖ * ‖x‖) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add le_rfl (P.le_opNorm x))
        _ = ‖T ∘L M.subtypeL‖ * (1 + ‖P‖) * ‖x‖ := by ring
    have happrox : (T.singularValue n : ℝ) ≤ ‖T - T ∘L P‖ :=
      NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub (T.rank_comp_le_of_rank_le hPr))
    exact happrox.trans (hsub.trans (by nlinarith [norm_nonneg (T ∘L M.subtypeL)]))
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ (1 + √(n : ℝ) + ε) * ‖T ∘L M.subtypeL‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + √(n : ℝ)) * ‖T ∘L M.subtypeL‖)) := by
    have hc : Continuous (fun ε : ℝ ↦ (1 + √(n : ℝ) + ε) * ‖T ∘L M.subtypeL‖) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hε)

/-- Approximation numbers are bounded by `1 + √n` times the Gelfand numbers, over `ℝ` or `ℂ`.
The source is normed and the target may be seminormed; neither needs to be complete. -/
theorem singularValue_le_sqrt_mul_gelfandNumber (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤ (1 + √(n : ℝ)) * T.gelfandNumber n := by
  suffices T.singularValue n ≤ (1 + NNReal.sqrt n) * T.gelfandNumber n by
    simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
      Real.coe_sqrt, NNReal.coe_natCast] using this
  rw [← div_le_iff₀' (by positivity : (0 : ℝ≥0) < 1 + NNReal.sqrt n),
    le_gelfandNumber_iff]
  intro M hM hr
  rw [div_le_iff₀' (by positivity : (0 : ℝ≥0) < 1 + NNReal.sqrt n)]
  simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_sqrt, NNReal.coe_natCast, coe_nnNorm] using
    singularValue_le_sqrt_mul_norm_comp_subtypeL T hM hr

end Gelfand

section Kolmogorov

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Approximation numbers are bounded by `1 + √n` times the Kolmogorov numbers, over `ℝ` or `ℂ`.
The target is normed and the source may be seminormed; neither needs to be complete. -/
theorem singularValue_le_sqrt_mul_kolmogorovNumber (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤ (1 + √(n : ℝ)) * T.kolmogorovNumber n := by
  suffices T.singularValue n ≤ (1 + NNReal.sqrt n) * T.kolmogorovNumber n by
    simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
      Real.coe_sqrt, NNReal.coe_natCast] using this
  rw [← div_le_iff₀' (by positivity : (0 : ℝ≥0) < 1 + NNReal.sqrt n),
    le_kolmogorovNumber_iff]
  intro V hV
  rw [div_le_iff₀' (by positivity : (0 : ℝ≥0) < 1 + NNReal.sqrt n)]
  have := Module.finite_of_rank_le_nat hV
  obtain ⟨P, hP, hnorm⟩ := V.exists_projection_norm_le_sqrt_finrank
  let Q := ContinuousLinearMap.id 𝕜 F - V.subtypeL ∘L P
  have hker : V ≤ Q.ker := by
    intro x hx
    have hPx := congrArg Subtype.val (hP ⟨x, hx⟩)
    simpa [Q] using sub_eq_zero.mpr hPx.symm
  have hQ : ‖Q‖ ≤ 1 + √(n : ℝ) := by
    have hs : √(Module.finrank 𝕜 V : ℝ) ≤ √(n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Module.finrank_le_of_rank_le hV)
    calc ‖Q‖ ≤ ‖ContinuousLinearMap.id 𝕜 F‖ + ‖V.subtypeL ∘L P‖ := norm_sub_le _ _
      _ ≤ 1 + ‖P‖ := add_le_add norm_id_le
          ((opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) V.norm_subtypeL_le))
      _ ≤ 1 + √(n : ℝ) := by linarith
  let R := V.subtypeL ∘L (P ∘L T)
  have hR : R.rank ≤ n := V.subtypeL.rank_comp_le_of_rank_le
    ((LinearMap.rank_le_range (P ∘L T).toLinearMap).trans hV)
  have hsub : ‖T - R‖ ≤ (1 + √(n : ℝ)) * ‖V.mkQL ∘L T‖ := by
    refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    calc ‖(T - R) x‖ = ‖Q (T x)‖ := by simp [R, Q]
      _ ≤ ‖Q‖ * ‖V.mkQL (T x)‖ := V.norm_apply_le_norm_mul_norm_quotientMk Q hker _
      _ ≤ (1 + √(n : ℝ)) * (‖V.mkQL ∘L T‖ * ‖x‖) := by
          gcongr
          exact (V.mkQL ∘L T).le_opNorm x
      _ = (1 + √(n : ℝ)) * ‖V.mkQL ∘L T‖ * ‖x‖ := by ring
  have happrox : (T.singularValue n : ℝ) ≤ ‖T - R‖ :=
    NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub hR)
  simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_sqrt, NNReal.coe_natCast, coe_nnNorm] using happrox.trans hsub

end Kolmogorov

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Approximation numbers are bounded by `1 + √n` times the smaller of the Gelfand and
Kolmogorov numbers, over `ℝ` or `ℂ`, without completeness assumptions. -/
theorem singularValue_le_sqrt_mul_min_gelfandNumber_kolmogorovNumber (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤
      (1 + √(n : ℝ)) * min (T.gelfandNumber n : ℝ) (T.kolmogorovNumber n : ℝ) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (T.singularValue_le_sqrt_mul_gelfandNumber n)
    (T.singularValue_le_sqrt_mul_kolmogorovNumber n)

end ContinuousLinearMap
