/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
import TauCeti.Analysis.SpecialFunctions.Airy.Transform
import TauCeti.MeasureTheory.Function.L2Space.TailConvergence
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Edge.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Joint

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
(`TauCeti.Probability.rpow_mul_hermiteKernel_edge_eq_inner`); after the edge rescaling it is
`½ ∫₀^∞ (χₙ(σ + ζ) φₙ(σ' + ζ) + φₙ(σ + ζ) χₙ(σ' + ζ)) dζ` for the rescaled Hermite functions
`φₙ`, `χₙ` of indices `n` and `n - 1` at the centre `√(2n)`, a sum of inner products of translates
of these functions in `L²(0, ∞)`. Both functions converge to `Ai` with a common exponential tail
(`TauCeti.tendstoExpTail_edgeHermiteFunction_self`,
`TauCeti.tendstoExpTail_edgeHermiteFunction_pred`), so their translates converge in `L²(0, ∞)`
(`TauCeti.TendstoExpTail.tailTranslate`). This gives the exponential bound and, jointly in `n` and
`(σ, σ') → (σ₀, σ₀')`, the limit `∫₀^∞ Ai(σ₀ + ζ) Ai(σ₀' + ζ) dζ = K_Ai(σ₀, σ₀')`. Joint
convergence is locally uniform convergence.

## Main results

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
open scoped RealInnerProductSpace Topology

namespace TauCeti.Probability

/-- **The soft-edge limit of the Hermite kernel**, jointly in the size and the points:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ₀, σ₀')` as `n → ∞` and
`(σ, σ') → (σ₀, σ₀')`. -/
theorem tendsto_hermiteKernel_edge (σ₀ σ₀' : ℝ) :
    Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1 : ℝ) ^ (-(2 / 3 : ℝ)) *
      hermiteKernel p.1 (2 + p.2.1 * (p.1 : ℝ) ^ (-(2 / 3 : ℝ)))
        (2 + p.2.2 * (p.1 : ℝ) ^ (-(2 / 3 : ℝ))))
      (atTop ×ˢ 𝓝 (σ₀, σ₀')) (𝓝 (airyKernel σ₀ σ₀')) := by
  have hφ := tendstoExpTail_edgeHermiteFunction_self
  have hχ := tendstoExpTail_edgeHermiteFunction_pred
  have h := ((hχ.tendsto_inner_tailTranslate_tailTranslate one_half_pos one_half_pos hφ σ₀ σ₀').add
    (hφ.tendsto_inner_tailTranslate_tailTranslate one_half_pos one_half_pos hχ σ₀ σ₀')).div_const 2
  rw [← airyKernel_eq_inner_tailTranslate, add_self_div_two] at h
  simpa only [rpow_mul_hermiteKernel_edge_eq_inner] using h

/-- **Locally uniform soft-edge limit of the Hermite kernel**:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ, σ')` uniformly on compact subsets of
`ℝ²`. -/
theorem tendstoLocallyUniformly_hermiteKernel_edge :
    TendstoLocallyUniformly (fun n : ℕ => Function.uncurry fun σ σ' : ℝ =>
      (n : ℝ) ^ (-(2 / 3 : ℝ)) *
        hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ))) (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ))))
      (Function.uncurry airyKernel) atTop :=
  tendstoLocallyUniformly_of_forall_tendsto_prod_nhds fun x ↦ tendsto_hermiteKernel_edge x.1 x.2

/-- **Uniform exponential bound for the edge-rescaled Hermite kernel**: for every `s` there are
`C` and `N` with `|n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3})| ≤ C e^{-σ/2} e^{-σ'/2}` for all
`n ≥ N` and `σ, σ' ≥ s`. -/
theorem exists_abs_hermiteKernel_edge_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ σ σ' : ℝ, s ≤ σ → s ≤ σ' →
      |(n : ℝ) ^ (-(2 / 3 : ℝ)) *
        hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ))) (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ)))| ≤
        C * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) := by
  obtain ⟨C, hC⟩ := (tendstoExpTail_edgeHermiteFunction_self.tailTranslate one_half_pos
    ).exists_norm_le s
  obtain ⟨D, hD⟩ := (tendstoExpTail_edgeHermiteFunction_pred.tailTranslate one_half_pos
    ).exists_norm_le s
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hC.and hD)
  refine ⟨C * D, N, fun n hn σ σ' hσ hσ' ↦ ?_⟩
  obtain ⟨hφ, hχ⟩ := hN n hn
  simp only [one_div_mul_eq_div] at hφ hχ
  rw [rpow_mul_hermiteKernel_edge_eq_inner, abs_div, abs_two, div_le_iff₀ two_pos]
  have h {u v : ℝ → Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))} {A B : ℝ}
      (hu : ∀ t, s ≤ t → ‖u t‖ ≤ A * Real.exp (-(t / 2)))
      (hv : ∀ t, s ≤ t → ‖v t‖ ≤ B * Real.exp (-(t / 2))) :
      |⟪u σ, v σ'⟫| ≤ A * Real.exp (-(σ / 2)) * (B * Real.exp (-(σ' / 2))) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hu σ hσ) (hv σ' hσ') (norm_nonneg _) ((norm_nonneg _).trans (hu σ hσ)))
  refine (abs_add_le _ _).trans ((add_le_add (h hχ hφ) (h hφ hχ)).trans_eq ?_)
  ring

end TauCeti.Probability
