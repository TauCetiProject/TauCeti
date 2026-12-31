/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Edge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Kernel
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The soft-edge limit of the Hermite kernel

The Hermite kernel `Kₙ = TauCeti.Probability.hermiteKernel n`, the correlation kernel of the GUE
eigenvalues at the scale where the spectrum fills `[-2, 2]`, converges at the upper edge to the
Airy kernel, locally uniformly in `(σ, σ') ∈ ℝ²`:

`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ, σ')`,

and for every `s` the rescaled kernels are bounded by `C e^{-σ/2} e^{-σ'/2}` on `[s, ∞)²`,
uniformly in large `n`. Together with a Fredholm-determinant formula for the law of the largest
eigenvalue, these give the Tracy–Widom limit.

The proof writes the kernel as an integral along the diagonal
(`TauCeti.sum_dilatedHermiteFunction_mul_eq_integral_Ioi`); after the edge rescaling it is
`½ ∫₀^∞ (χₙ(σ + ζ) φₙ(σ' + ζ) + φₙ(σ + ζ) χₙ(σ' + ζ)) dζ` for the rescaled Hermite functions
`φₙ`, `χₙ` of indices `n` and `n - 1` at the centre `√(2n)`. Both converge to `Ai` with uniform
exponential bounds (`TauCeti.tendsto_edgeHermiteFunction_self`,
`TauCeti.tendsto_edgeHermiteFunction_pred`, `TauCeti.exists_abs_edgeHermiteFunction_le`). Both
limits hold jointly in `n` and the point, so dominated convergence, with one majorant for all
`(σ, σ')` near `(σ₀, σ₀')`, gives the joint limit `∫₀^∞ Ai(σ₀ + ζ) Ai(σ₀' + ζ) dζ = K_Ai(σ₀, σ₀')`;
since `K_Ai` is continuous, this joint limit is the locally uniform convergence.

## Main results

* `TauCeti.Probability.hermiteEnsembleFunction_two_add_rpow_mul`: the Hermite functions of the
  ensemble in the edge variable;
* `TauCeti.Probability.rpow_mul_hermiteKernel_edge_eq_integral`: the rescaled kernel as an integral
  along the diagonal;
* `TauCeti.Probability.tendsto_hermiteKernel_edge`: convergence to the Airy kernel, jointly in
  `n` and the points;
* `TauCeti.Probability.tendstoLocallyUniformly_hermiteKernel_edge`: locally uniform convergence
  to the Airy kernel;
* `TauCeti.Probability.exists_abs_hermiteKernel_edge_le`: the uniform exponential bound.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §3.7.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Probability

/-- **The Hermite functions of the ensemble in the edge variable**: at the point `2 + N^{-2/3} σ`
the `k`-th Hermite function of the ensemble of size `N` is `N^{1/6}` times the edge-rescaled Hermite
function. -/
theorem hermiteEnsembleFunction_two_add_rpow_mul (N k : ℕ) (σ : ℝ) :
    hermiteEnsembleFunction N k (2 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * σ) =
      (N : ℝ) ^ (1 / 6 : ℝ) * edgeHermiteFunction k N σ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [hermiteEnsembleFunction_def]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hb : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have h1 : (N : ℝ) ^ (1 / 6 : ℝ) * ((N : ℝ) ^ (1 / 6 : ℝ) * √((N : ℝ) ^ (2 / 3 : ℝ))⁻¹) = 1 := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le,
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    norm_num
  have h2 : ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ * (σ + (N : ℝ) ^ (2 / 3 : ℝ) * 2) =
      2 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * σ := by
    rw [Real.rpow_neg hN0.le]
    field_simp
    ring
  rw [edgeHermiteFunction_eq_mul_dilatedHermiteFunction, dilatedHermiteFunction_mul
    (inv_nonneg.2 hb.le), h2, hermiteEnsembleFunction_eq_dilatedHermiteFunction]
  linear_combination -(dilatedHermiteFunction √(N / 2) k (2 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * σ)) * h1

/-- **The rescaled kernel along the diagonal**:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3})` equals
`½ ∫₀^∞ (χ(σ + ζ) φ(σ' + ζ) + φ(σ + ζ) χ(σ' + ζ)) dζ` for the edge-rescaled Hermite functions `φ`
and `χ` of indices `n` and `n - 1`. -/
theorem rpow_mul_hermiteKernel_edge_eq_integral (n : ℕ) (σ σ' : ℝ) :
    (n : ℝ) ^ (-(2 / 3 : ℝ)) * hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ))) =
      2⁻¹ * ∫ ζ in Ioi (0 : ℝ),
        (edgeHermiteFunction (n - 1) n (σ + ζ) * edgeHermiteFunction n n (σ' + ζ) +
        edgeHermiteFunction n n (σ + ζ) * edgeHermiteFunction (n - 1) n (σ' + ζ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [edgeHermiteFunction_def]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  rw [Real.rpow_neg hn0.le, mul_comm σ, mul_comm σ', inv_mul_hermiteKernel_add_inv_mul n hb,
    sum_dilatedHermiteFunction_mul_eq_integral_Ioi (by positivity), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [edgeHermiteFunction_eq_mul_dilatedHermiteFunction, add_right_comm _ ζ,
    mul_mul_mul_comm ((n : ℝ) ^ ((1 : ℝ) / 6)), ← mul_add]
  rw [← sq, rpow_one_div_six_sq_eq, mul_assoc 2, inv_mul_cancel_left₀ two_ne_zero]

/-! ### The limit and the bound of the kernel -/

/-- The integrand of `rpow_mul_hermiteKernel_edge_eq_integral` is dominated by
`2 C² e^{-σ/2} e^{-σ'/2} e^{-ζ}`. -/
private theorem norm_edgeIntegrand_le {C s : ℝ} {n : ℕ}
    (h : ∀ t ≥ s, |edgeHermiteFunction n n t| ≤ C * Real.exp (-(t / 2)) ∧
      |edgeHermiteFunction (n - 1) n t| ≤ C * Real.exp (-(t / 2)))
    {σ σ' ζ : ℝ} (hσ : s ≤ σ) (hσ' : s ≤ σ') (hζ : 0 ≤ ζ) :
    ‖edgeHermiteFunction (n - 1) n (σ + ζ) * edgeHermiteFunction n n (σ' + ζ) +
        edgeHermiteFunction n n (σ + ζ) * edgeHermiteFunction (n - 1) n (σ' + ζ)‖ ≤
      2 * C ^ 2 * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) * Real.exp (-ζ) := by
  obtain ⟨h1, h2⟩ := h (σ + ζ) (by linarith)
  obtain ⟨h3, h4⟩ := h (σ' + ζ) (by linarith)
  have hC : 0 ≤ C := by
    by_contra hC
    have : C * Real.exp (-((σ + ζ) / 2)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hC) (Real.exp_pos _)
    linarith [abs_nonneg (edgeHermiteFunction n n (σ + ζ))]
  have he : Real.exp (-((σ + ζ) / 2)) * Real.exp (-((σ' + ζ) / 2)) =
      Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) * Real.exp (-ζ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs]
  calc |edgeHermiteFunction (n - 1) n (σ + ζ) * edgeHermiteFunction n n (σ' + ζ) +
        edgeHermiteFunction n n (σ + ζ) * edgeHermiteFunction (n - 1) n (σ' + ζ)|
      ≤ |edgeHermiteFunction (n - 1) n (σ + ζ)| * |edgeHermiteFunction n n (σ' + ζ)| +
          |edgeHermiteFunction n n (σ + ζ)| * |edgeHermiteFunction (n - 1) n (σ' + ζ)| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ C * Real.exp (-((σ + ζ) / 2)) * (C * Real.exp (-((σ' + ζ) / 2))) +
          C * Real.exp (-((σ + ζ) / 2)) * (C * Real.exp (-((σ' + ζ) / 2))) := by
        gcongr
    _ = 2 * C ^ 2 * (Real.exp (-((σ + ζ) / 2)) * Real.exp (-((σ' + ζ) / 2))) := by ring
    _ = _ := by rw [he]; ring

/-- The majorant `2 C² e^{-σ/2} e^{-σ'/2} e^{-ζ}` is integrable on `(0, ∞)`. -/
private theorem integrableOn_edgeMajorant (C σ σ' : ℝ) :
    IntegrableOn (fun ζ : ℝ => 2 * C ^ 2 * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) *
      Real.exp (-ζ)) (Ioi 0) := by
  have h : IntegrableOn (fun ζ : ℝ => Real.exp (-ζ)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  exact h.const_mul _

/-- The integrand of `rpow_mul_hermiteKernel_edge_eq_integral` converges jointly in the size and the
points. -/
private theorem tendsto_edgeIntegrand (σ₀ σ₀' ζ : ℝ) :
    Tendsto (fun p : ℕ × (ℝ × ℝ) =>
      edgeHermiteFunction (p.1 - 1) p.1 (p.2.1 + ζ) * edgeHermiteFunction p.1 p.1 (p.2.2 + ζ) +
        edgeHermiteFunction p.1 p.1 (p.2.1 + ζ) * edgeHermiteFunction (p.1 - 1) p.1 (p.2.2 + ζ))
      (atTop ×ˢ 𝓝 (σ₀, σ₀')) (𝓝 (Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ) +
        Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ))) := by
  have h₁ : Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1, p.2.1 + ζ)) (atTop ×ˢ 𝓝 (σ₀, σ₀'))
      (atTop ×ˢ 𝓝 (σ₀ + ζ)) :=
    tendsto_fst.prodMk (((continuous_fst.tendsto _).comp tendsto_snd).add_const ζ)
  have h₂ : Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1, p.2.2 + ζ)) (atTop ×ˢ 𝓝 (σ₀, σ₀'))
      (atTop ×ˢ 𝓝 (σ₀' + ζ)) :=
    tendsto_fst.prodMk (((continuous_snd.tendsto _).comp tendsto_snd).add_const ζ)
  have e₁ := (tendsto_edgeHermiteFunction_pred (σ₀ + ζ)).comp h₁
  have e₂ := (tendsto_edgeHermiteFunction_self (σ₀' + ζ)).comp h₂
  have e₃ := (tendsto_edgeHermiteFunction_self (σ₀ + ζ)).comp h₁
  have e₄ := (tendsto_edgeHermiteFunction_pred (σ₀' + ζ)).comp h₂
  simp only [Function.comp_def] at e₁ e₂ e₃ e₄
  exact (e₁.mul e₂).add (e₃.mul e₄)

/-! ### The edge limit of the Hermite kernel -/

/-- **The soft-edge limit of the Hermite kernel**, jointly in the size and the points:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ₀, σ₀')` as `n → ∞` and
`(σ, σ') → (σ₀, σ₀')`. -/
theorem tendsto_hermiteKernel_edge (σ₀ σ₀' : ℝ) :
    Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1 : ℝ) ^ (-(2 / 3 : ℝ)) *
      hermiteKernel p.1 (2 + p.2.1 * (p.1 : ℝ) ^ (-(2 / 3 : ℝ)))
        (2 + p.2.2 * (p.1 : ℝ) ^ (-(2 / 3 : ℝ))))
      (atTop ×ˢ 𝓝 (σ₀, σ₀')) (𝓝 (airyKernel σ₀ σ₀')) := by
  set s := min σ₀ σ₀' - 1
  obtain ⟨C, N, hC⟩ := exists_abs_edgeHermiteFunction_le s
  have hs : s < σ₀ ∧ s < σ₀' :=
    ⟨by linarith [min_le_left σ₀ σ₀'], by linarith [min_le_right σ₀ σ₀']⟩
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ₀, σ₀'), s ≤ q.1 ∧ s ≤ q.2 :=
    ((continuous_fst.tendsto _).eventually (le_mem_nhds hs.1)).and
      ((continuous_snd.tendsto _).eventually (le_mem_nhds hs.2))
  set F : ℕ × (ℝ × ℝ) → ℝ → ℝ := fun p ζ =>
    edgeHermiteFunction (p.1 - 1) p.1 (p.2.1 + ζ) * edgeHermiteFunction p.1 p.1 (p.2.2 + ζ) +
      edgeHermiteFunction p.1 p.1 (p.2.1 + ζ) * edgeHermiteFunction (p.1 - 1) p.1 (p.2.2 + ζ)
  have hmeas (p : ℕ × (ℝ × ℝ)) : AEStronglyMeasurable (F p) (volume.restrict (Ioi 0)) :=
    Continuous.aestronglyMeasurable
      ((((continuous_edgeHermiteFunction _ _).comp (continuous_const.add continuous_id)).mul
        ((continuous_edgeHermiteFunction _ _).comp (continuous_const.add continuous_id))).add
      (((continuous_edgeHermiteFunction _ _).comp (continuous_const.add continuous_id)).mul
        ((continuous_edgeHermiteFunction _ _).comp (continuous_const.add continuous_id))))
  have hbound : ∀ᶠ p in atTop ×ˢ 𝓝 (σ₀, σ₀'), ∀ᵐ ζ ∂volume.restrict (Ioi 0),
      ‖F p ζ‖ ≤ 2 * C ^ 2 * Real.exp (-(s / 2)) * Real.exp (-(s / 2)) * Real.exp (-ζ) := by
    filter_upwards [(eventually_ge_atTop N).prod_mk hnear] with p hp
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun ζ hζ => ?_)
    refine (norm_edgeIntegrand_le (hC p.1 hp.1) hp.2.1 hp.2.2 (le_of_lt hζ)).trans ?_
    gcongr
    exacts [hp.2.1, hp.2.2]
  have hH := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hmeas) hbound (integrableOn_edgeMajorant C s s)
    (ae_of_all _ (tendsto_edgeIntegrand σ₀ σ₀'))
  have hval : 2⁻¹ * ∫ ζ in Ioi (0 : ℝ), (Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ) +
      Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ)) = airyKernel σ₀ σ₀' := by
    simp_rw [← two_mul]
    rw [integral_const_mul, airyKernel_def]
    ring
  rw [← hval]
  exact (hH.const_mul 2⁻¹).congr fun p ↦
    (rpow_mul_hermiteKernel_edge_eq_integral p.1 p.2.1 p.2.2).symm

/-- **Locally uniform soft-edge limit of the Hermite kernel**:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ, σ')` uniformly on compact subsets of
`ℝ²`. -/
theorem tendstoLocallyUniformly_hermiteKernel_edge :
    TendstoLocallyUniformly (fun n : ℕ => Function.uncurry fun σ σ' : ℝ =>
      (n : ℝ) ^ (-(2 / 3 : ℝ)) *
        hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ))) (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ))))
      (Function.uncurry airyKernel) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ,
    isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      continuous_airyKernel.continuousOn]
  exact fun x _ => tendsto_hermiteKernel_edge x.1 x.2

/-- **Uniform exponential bound for the edge-rescaled Hermite kernel**: for every `s` there are
`C` and `N` with `|n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3})| ≤ C e^{-σ/2} e^{-σ'/2}` for all
`n ≥ N` and `σ, σ' ≥ s`. -/
theorem exists_abs_hermiteKernel_edge_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ σ σ' : ℝ, s ≤ σ → s ≤ σ' →
      |(n : ℝ) ^ (-(2 / 3 : ℝ)) *
        hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ))) (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ)))| ≤
        C * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) := by
  obtain ⟨C, N, hC⟩ := exists_abs_edgeHermiteFunction_le s
  refine ⟨C ^ 2, N + 1, fun n hn σ σ' hσ hσ' => ?_⟩
  rw [rpow_mul_hermiteKernel_edge_eq_integral n σ σ', abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (integrableOn_edgeMajorant C σ σ')
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun ζ hζ =>
      norm_edgeIntegrand_le (hC n (by omega)) hσ hσ' (le_of_lt hζ)))
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at h
  calc 2⁻¹ * ‖∫ ζ in Ioi (0 : ℝ), (edgeHermiteFunction (n - 1) n (σ + ζ) * edgeHermiteFunction n n
      (σ' + ζ) + edgeHermiteFunction n n (σ + ζ) * edgeHermiteFunction (n - 1) n (σ' + ζ))‖
      ≤ 2⁻¹ * (2 * C ^ 2 * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2))) := by gcongr
    _ = _ := by ring

end TauCeti.Probability
