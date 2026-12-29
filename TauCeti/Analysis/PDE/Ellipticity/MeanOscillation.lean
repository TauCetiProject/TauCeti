/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Cutoff

/-!
# Extending an elliptic coefficient field from a ball with control of its mean oscillation

Let `a` be uniformly elliptic with constants `λ, Λ` on `B(x₀, 2 R)` and locally integrable as a
function with values in the operators on `ℝⁿ`. The field `ψ a + (1 - ψ) a_{B(x₀, 2 R)}`, for the
ramp `ψ` from `1` on `B(x₀, R)` to `0` off `B(x₀, 2 R)`, agrees with `a` on `B(x₀, R)`, is uniformly
elliptic with the same constants everywhere, since the uniformly elliptic operators form a closed
convex set, and has BMO seminorm at most `(2 + 20 · 8ⁿ) η(16 R)`, where `η` is the VMO modulus of
`a`. Thus coefficients elliptic only on a ball, and of small mean oscillation on small balls, can be
replaced near the ball by coefficients elliptic everywhere and of small mean oscillation at every
scale. Both the divergence-form and the non-divergence-form regularity theories for coefficients
of vanishing mean oscillation use this reduction.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball`: the extension.
-/

public section

namespace TauCeti

namespace PDE

open MeasureTheory Metric Module Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Extension of an elliptic coefficient field from a ball in BMO.** Let `a` be uniformly elliptic
with the constants `λ, Λ` on `B(x₀, 2 R)`, locally integrable as a function with values in the
operators on `ℝⁿ`, and let `η` be its VMO modulus. Then `a` agrees on `B(x₀, R)` with a locally
integrable coefficient field `a'`, uniformly elliptic with the constants `λ, Λ` everywhere, whose
BMO seminorm is at most `(2 + 20 · 8ⁿ) η(16 R)`. -/
theorem UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball {lam Lam R : ℝ}
    (hR : 0 < R) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hell : UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam)
    (hloc : LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a' x)) volume ∧
      UniformlyEllipticOn univ a' lam Lam ∧
      bmoSeminorm (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a' x)) volume ≤
        (2 + 20 * 8 ^ finrank ℝ (EuclideanSpace ℝ ι)) *
          vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ∧
      EqOn a' a (ball x₀ R) := by
  obtain ⟨β, hβloc, hβK, hbmo, hβb⟩ :=
    hloc.exists_forall_mem_and_bmoSeminorm_le_and_eqOn (E := EuclideanSpace ℝ ι)
      (F := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (μ := volume)
      (S := ellipticCLMSet lam Lam) (convex_ellipticCLMSet lam Lam)
      (isClosed_ellipticCLMSet lam Lam) hR fun x hx =>
        (toEuclideanCLM_mem_ellipticCLMSet_iff _).2 ((uniformlyEllipticOn_iff.1 hell).2.2 hx)
  have he : (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (β x))) = β :=
    funext fun x => StarAlgEquiv.apply_symm_apply _ _
  refine ⟨fun x => (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (β x), by rwa [he],
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hell.pos hell.le fun x _ => ?_, by rwa [he],
    fun x hx => ?_⟩
  · rw [StarAlgEquiv.apply_symm_apply]
    exact hβK x
  · simp only [hβb hx, StarAlgEquiv.symm_apply_apply]

end PDE

end TauCeti
