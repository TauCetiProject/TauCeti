/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Divergence.Lifting
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Bogovskii.TestFunction

/-!
# The continuous Stokes inf-sup condition

On a bounded connected Lipschitz domain, the divergence maps velocities in H¹₀ onto
the mean-zero subspace of L². The bound on the full gradient is uniform in the datum,
as needed when transferring stability to a discrete pair through a Fortin operator.

The local solvers are the Bogovskii operators on the star-shaped patches supplied by
`Set.IsLipschitzDomain.exists_finite_cover_divergenceCLM`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer, 2021, Lemma 53.9, p. 409.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Lemmas III.3.1 and III.3.2.
-/

public section

open MeasureTheory TopologicalSpace TauCeti
open scoped Real

variable {d : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin d)

/-- **Continuous Stokes inf-sup condition in lifting form.** On a bounded preconnected
Lipschitz domain each mean-zero pressure is the divergence of a zero-boundary velocity
whose H¹ seminorm is at most the pressure's L² norm divided by a common positive constant.
The velocity is chosen separately for each pressure. -/
theorem Set.IsLipschitzDomain.exists_divergence_rightInverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens X}
    (hΩ : (Ω : Set X).IsLipschitzDomain E) (hb : Bornology.IsBounded (Ω : Set X))
    (hc : IsPreconnected (Ω : Set X)) :
    ∃ β > (0 : ℝ), ∀ q : Lp ℝ 2 (volume.restrict (Ω : Set X)),
      (∫ x in Ω, q x) = 0 → ∃ v : Fin d → W1p0 volume Ω 2,
        (fun x ↦ ∑ i, W1p.gradient (v i : W1p volume Ω 2) x i) =ᵐ[volume.restrict Ω] q ∧
        β * √(∑ i, ‖W1p.gradient (v i : W1p volume Ω 2)‖ ^ 2) ≤ ‖q‖ := by
  obtain ⟨n, V, hV, A, hA⟩ := hΩ.exists_finite_cover_divergenceCLM hb
  obtain ⟨C, hC, hsolve⟩ := hc.exists_divergenceL_eq_of_iUnion (p := 2) (μ := volume)
    hb.measure_lt_top.ne hV fun j q hq ↦ by
      have hj := (Set.subset_iUnion (fun i ↦ (V i : Set X)) j).trans hV.subset
      obtain ⟨B, hB⟩ := hA j
      obtain ⟨_, _, hlift⟩ := W1p0.exists_divergenceL_eq_of_divergenceCLM
        (p := 2) (μ := volume) (A := A) (by simp) (hb.subset hj).measure_lt_top.ne
        (fun φ hφ ↦ ⟨B φ, (hB φ).1.mpr hφ, (hB φ).2⟩)
      obtain ⟨v, hv, _⟩ := hlift q hq
      exact ⟨v, hv⟩
  refine ⟨(√(d : ℝ) * C + 1)⁻¹, by positivity, fun q hq ↦ ?_⟩
  obtain ⟨v, hv, hvb⟩ := hsolve q hq
  rw [W1p0.divergenceL_apply] at hv
  refine ⟨v, hv ▸ (W1p.coeFn_divergenceL _).symm, ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h := PiLp.norm_le_sqrt_card_mul_of_forall_norm_le
    (x := WithLp.toLp 2 (fun i ↦ W1p.gradient (v i : W1p volume Ω 2))) (c := C * ‖q‖)
    fun i ↦ (W1p.norm_gradient_le _).trans ((norm_le_pi_norm v i).trans hvb)
  rw [PiLp.norm_eq_of_L2, Fintype.card_fin, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
