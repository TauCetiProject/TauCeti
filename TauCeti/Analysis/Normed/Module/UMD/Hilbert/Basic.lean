/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.LowerBound
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.Probability.Martingale.PaleyWalsh.Hilbert
import TauCeti.Probability.Martingale.PaleyWalsh.Subordination.Basic

/-!
# Hilbert-space UMD cube bounds

Every deterministic phase transform on a Hilbert-valued finite binary path preserves
the terminal L² seminorm under uniform probability on the finite Boolean cube. Thus the
optimal finite-test constant is at most one, and is exactly one on every inner product
space with nonzero seminorm. In particular the real-sign constant of a real or complex inner
product space is finite at exponent two (`TauCeti.UMD.beta_real_two_ne_top`). At every real
exponent `p > 1`, Hilbert-space differential subordination gives the upper bound
`max p (Real.conjExponent p) - 1`. These statements also hold without completeness. On a space
with nonzero seminorm the universal lower bound gives equality at every real exponent greater
than one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, p. 291.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Every real or complex inner product space admits cube bound one at exponent two. -/
@[simp]
theorem cubeBound_one_at_two : CubeBound 𝕜 E 2 1 := by
  rw [cubeBound_iff]
  intro n v c hc
  simpa only [one_smul, ENNReal.coe_one, one_mul] using
    (eLpNorm_paleyWalshCube_smul_two (0 : E) v n (c₀ := 1) (c := fun k _ ↦ c k)
      norm_one (fun k _ _ ↦ hc k)).le

/-- The optimal cube constant of a real or complex inner product space with nonzero
seminorm is one at exponent two. -/
@[simp]
theorem beta_two [NontrivialTopology E] : beta 𝕜 E 2 = 1 :=
  le_antisymm cubeBound_one_at_two.beta_le (one_le_beta two_ne_zero)

/-- A real or complex inner product space, viewed as a real space, has a finite real-sign cube
constant at exponent two. No completeness is assumed. -/
theorem beta_real_two_ne_top (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] : beta ℝ E 2 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (cubeBound_one_at_two (𝕜 := 𝕜)).real.beta_le

/-- Every real or complex inner product space admits the Hilbert subordination constant
as a cube bound at every real exponent `p > 1`, without a completeness assumption. -/
theorem cubeBound_hilbert {p : ℝ} (hp : 1 < p) :
    CubeBound 𝕜 E (.ofReal p) (max p (Real.conjExponent p) - 1).toNNReal := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  rw [cubeBound_iff]
  intro n v c hc
  simpa only [ENNReal.ofReal] using
    eLpNorm_paleyWalshCube_le_of_norm_le hp (x := (0 : E)) (y := (0 : E))
      (v := v) (w := fun k e ↦ c k • v k e) n le_rfl
      (fun k _ e ↦ by simp [norm_smul, hc k])

/-- Every real or complex inner product space admits a finite cube bound at every exponent
`1 < p < ∞`, without a completeness assumption. -/
theorem exists_cubeBound_hilbert {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, CubeBound 𝕜 E p C :=
  ⟨_, by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      cubeBound_hilbert (𝕜 := 𝕜) (E := E) (p := p.toReal)
        (by simpa using ENNReal.toReal_strict_mono hp_top hp)⟩

/-- The optimal real or complex Hilbert-space cube constant is at most
`max p (Real.conjExponent p) - 1` for every real `p > 1`. -/
theorem beta_hilbert_le {p : ℝ} (hp : 1 < p) :
    beta 𝕜 E (.ofReal p) ≤ .ofReal (max p (Real.conjExponent p) - 1) := by
  simpa only [ENNReal.ofReal] using (cubeBound_hilbert (𝕜 := 𝕜) (E := E) hp).beta_le

/-- The optimal cube constant of every nonzero real or complex inner product space is
exactly the larger conjugate exponent minus one. Completeness is unnecessary; for a
seminormed inner product space, the assumption is that its seminorm is nonzero. -/
@[simp]
theorem beta_hilbert [NontrivialTopology E] {p : ℝ} (hp : 1 < p) :
    beta 𝕜 E (.ofReal p) = .ofReal (max p (Real.conjExponent p) - 1) :=
  le_antisymm (beta_hilbert_le hp) (max_conjExponent_sub_one_le_beta hp)

end TauCeti.UMD
