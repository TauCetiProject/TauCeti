/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.PDE.HamiltonJacobi.SemiconcaveWeakSolution
public import TauCeti.Analysis.PDE.HopfLax.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Legendre.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Superlinear
import TauCeti.Analysis.PDE.HopfLax.Equation
import TauCeti.Analysis.PDE.HopfLax.Lipschitz
import TauCeti.Analysis.PDE.HopfLax.Semiconcave

/-!
# The Hopf–Lax formula gives a semiconcave weak solution

Let `H` be a convex superlinear Hamiltonian on a finite-dimensional real inner product space,
`L = H*` its real Legendre transform and `g` a Lipschitz datum. The Hopf–Lax value
`TauCeti.hopfLax L g t` at time `t = 0` is the constant `⨅ y, g y` (which defaults to `0` in `ℝ`
when `g` is unbounded below) rather than `g`, so the solution of the initial value problem is
`Function.update (hopfLax L g) 0 g`, the Hopf–Lax value at positive times and `g` at time `0`.

This function is Lipschitz on `[0, ∞) × E`, because `|hopfLax L g t x - g x| ≤ C t` for `t > 0`
(`LipschitzWith.lipschitzOnWith_uncurry_update_hopfLax`), and solves
`∂ₜu + H(∇ₓu) = 0` almost everywhere on `t > 0` (Evans, §3.3.2, Theorem 6). If `g` is
semiconcave with constant `C`, or `H` is `θ`-strongly convex with `θ > 0`, then `u t` is
semiconcave with constant `C`, or `(θ t)⁻¹` (Evans, §3.3.3, Lemmas 3 and 4). Either way, the
function is a semiconcave weak solution on every `[0, T]` (Evans, §3.3.3, Theorem 8, existence).

## Main statements

* `LipschitzWith.isSemiconcaveWeakSolution_update_hopfLax`: for a convex superlinear `H` it is a
  semiconcave weak solution as soon as its values at positive times have a semiconcavity bound
  `C (1 + t⁻¹)`.
* `StrongConcaveOn.isSemiconcaveWeakSolution_update_hopfLax`: existence for semiconcave data.
* `StrongConvexOn.isSemiconcaveWeakSolution_update_hopfLax`: existence for strongly convex
  Hamiltonians.

## Provenance

Adapted from `HamiltonJacobi.HopfLax.isWeakInitialSolution_value_of_initial_semiconcavity` and
`HamiltonJacobi.HopfLax.isWeakInitialSolution_value_of_strongConvex` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/HopfLax/WeakWellPosedness.lean`, Apache-2.0. Here the statements
are about `TauCeti.hopfLax` extended by the datum and assemble the Lipschitz, equation and
semiconcavity results already proved for it.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.2, Lemma 2 and Theorem 6, and §3.3.3(b), Theorem 8.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H g : E → ℝ} {K : ℝ≥0} {T : ℝ}

/-- **The Hopf–Lax function is a semiconcave weak solution once it is semiconcave.** Let `H` be a
convex superlinear Hamiltonian, `L = H*` and `g` a Lipschitz datum. If the Hopf–Lax values
`u t`, `0 < t ≤ T`, are semiconcave with constant `C (1 + t⁻¹)`, then the Hopf–Lax function
extended by `g` at time `0` is a semiconcave weak solution of `∂ₜu + H(∇ₓu) = 0` on `[0, T]`. -/
theorem _root_.LipschitzWith.isSemiconcaveWeakSolution_update_hopfLax (hg : LipschitzWith K g)
    (hH : ConvexOn ℝ univ H) (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) {C : ℝ}
    (hC : ∀ t ∈ Ioc 0 T,
      StrongConcaveOn univ (-(C * (1 + t⁻¹))) (hopfLax (legendreTransformToReal H) g t)) :
    IsSemiconcaveWeakSolution H g T (update (hopfLax (legendreTransformToReal H) g) 0 g) where
  exists_lipschitzOnWith := by
    have hHc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
    have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
    obtain ⟨M, hM⟩ := (continuous_legendreTransformToReal hfin).lowerSemicontinuous
      |>.exists_forall_mul_norm_sub_le_of_superlinear
        (hHc.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin) K
    exact ⟨_, (hg.lipschitzOnWith_uncurry_update_hopfLax hM
      (convexOn_legendreTransformToReal hfin)).mono (prod_mono Icc_subset_Ici_self subset_rfl)⟩
  initial := update_self ..
  ae_deriv_add_eq_zero := by
    -- Instance search sees the Haar property of `volume` on `ℝ × E` only as a product measure.
    filter_upwards [hg.ae_deriv_hopfLax_legendreTransformToReal_add_eq_zero
      (μ := (volume : Measure ℝ).prod volume) hH hHs] with q hq hqT
    -- Near a positive time the extension is the Hopf–Lax value.
    have hev : (fun s ↦ update (hopfLax (legendreTransformToReal H) g) 0 g s q.2) =ᶠ[𝓝 q.1]
        fun s ↦ hopfLax (legendreTransformToReal H) g s q.2 := by
      filter_upwards [isOpen_ne.mem_nhds hqT.1.ne'] with s hs
      rw [update_of_ne hs]
    rw [hev.deriv_eq, update_of_ne hqT.1.ne']
    exact hq hqT.1
  exists_strongConcaveOn := ⟨C, fun t ht ↦ by
    rw [update_of_ne ht.1.ne']
    exact hC t ht⟩

/-- **Existence for semiconcave data** (Evans, §3.3.3, Theorem 8). For a convex superlinear
Hamiltonian `H` and a Lipschitz datum `g` that is semiconcave with constant `C`, the Hopf–Lax
function for `L = H*`, extended by `g` at time `0`, is a semiconcave weak solution of
`∂ₜu + H(∇ₓu) = 0` on `[0, T]`. -/
theorem _root_.StrongConcaveOn.isSemiconcaveWeakSolution_update_hopfLax {C : ℝ}
    (hgc : StrongConcaveOn univ (-C) g) (hg : LipschitzWith K g) (hH : ConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) :
    IsSemiconcaveWeakSolution H g T (update (hopfLax (legendreTransformToReal H) g) 0 g) := by
  refine hg.isSemiconcaveWeakSolution_update_hopfLax hH hHs (C := max C 0) fun t ht ↦ ?_
  have h : StrongConcaveOn univ (-C) (hopfLax (legendreTransformToReal H) g t) :=
    strongConcaveOn_iff_uniformConcaveOn.2
      ((strongConcaveOn_iff_uniformConcaveOn.1 hgc).hopfLax_of_lipschitzWith hg)
  refine h.mono (neg_le_neg ((le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0)
    ?_)))
  have := inv_nonneg.2 ht.1.le
  linarith

/-- **Existence for strongly convex Hamiltonians** (Evans, §3.3.3, Theorem 8). For a `θ`-strongly
convex Hamiltonian `H` with `θ > 0` and every Lipschitz datum `g`, the Hopf–Lax function for
`L = H*`, extended by `g` at time `0`, is a semiconcave weak solution of `∂ₜu + H(∇ₓu) = 0` on
`[0, T]`. See `StrongConvexOn.strongConcaveOn_hopfLax_legendreTransformToReal` for the explicit
semiconcavity constant `(θ t)⁻¹` at positive times. -/
theorem _root_.StrongConvexOn.isSemiconcaveWeakSolution_update_hopfLax {θ : ℝ}
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) (hg : LipschitzWith K g) :
    IsSemiconcaveWeakSolution H g T (update (hopfLax (legendreTransformToReal H) g) 0 g) := by
  refine hg.isSemiconcaveWeakSolution_update_hopfLax (hH.strictConvexOn hθ).convexOn
    (hH.tendsto_div_norm_cocompact_atTop hθ) (C := θ⁻¹) fun t ht ↦
    (hH.strongConcaveOn_hopfLax_legendreTransformToReal hθ hg ht.1.le).mono ?_
  rw [mul_inv, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (inv_nonneg.2 hθ.le)

end TauCeti
