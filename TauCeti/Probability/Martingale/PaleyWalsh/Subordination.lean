/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Cube
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Probability.Martingale.Subordination.Simple
import TauCeti.Probability.Martingale.Basic
import Mathlib.Probability.HasLawExists

/-!
# Differential subordination on Hilbert-valued binary cubes

Pointwise domination of predictable amplitude norms and domination of the initial norm
give the terminal Lᵖ comparison with coefficient `max p (Real.conjExponent p) - 1`.
The two paths may take values in different real inner product spaces. Completeness is
unnecessary: their isometric embeddings into Hilbert completions preserve all cube norms.

The central input is
`MeasureTheory.Martingale.eLpNorm_le_of_finite_range_differential_subordination`, applied
after realizing the bits as an independent fair sequence. The uniform prefix law returns
the estimate to the finite cube. In particular this covers predictable scalar contractions,
including the initial term.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–353.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {H K : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SeminormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem eLpNorm_paleyWalshCube_le_of_norm_le_complete
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {p : ℝ} (hp : 1 < p) {x : H} {y : K}
    {v : (k : ℕ) → (Fin k → Bool) → H} {w : (k : ℕ) → (Fin k → Bool) → K}
    (n : ℕ) (hxy : ‖y‖ ≤ ‖x‖) (hvw : ∀ k < n, ∀ e, ‖w k e‖ ≤ ‖v k e‖) :
    eLpNorm (paleyWalshCube y w n) (.ofReal p) (uniformOn univ) ≤
      .ofReal (max p (Real.conjExponent p) - 1) *
        eLpNorm (paleyWalshCube x v n) (.ofReal p) (uniformOn univ) := by
  obtain ⟨Ω, m, μ, r, hr, hlaw, hind, _⟩ :=
    exists_iid ℕ (uniformOn (univ : Set Bool))
  have hfair (i : ℕ) (b : Bool) : μ (r i ⁻¹' {b}) = 2⁻¹ := by
    have h := (hlaw i).measure_eq (measurableSet_singleton b)
    rw [uniformOn_univ] at h
    simpa only [Set.preimage, Set.mem_singleton_iff] using h.trans (by simp)
  have hf := (martingale_paleyWalshProcess hr hind hfair x v).comp
    Int.natCast_strictMono.monotone
  have hg := (martingale_paleyWalshProcess hr hind hfair y w).comp
    Int.natCast_strictMono.monotone
  have hfr (j : ℕ) : (range (paleyWalshProcess r x v (j : ℤ))).Finite := by
    rw [paleyWalshProcess_eq_comp_bitPrefix]
    exact (Set.finite_range _).subset (Set.range_comp_subset_range _ _)
  have hgr (j : ℕ) : (range (paleyWalshProcess r y w (j : ℤ))).Finite := by
    rw [paleyWalshProcess_eq_comp_bitPrefix]
    exact (Set.finite_range _).subset (Set.range_comp_subset_range _ _)
  have hbound := hf.eLpNorm_le_of_finite_range_differential_subordination hg hp
    (n := n) (fun j _ ↦ hfr j) (fun j _ ↦ hgr j)
    (.of_forall fun ω ↦ by simpa [paleyWalshProcess_of_nonpos] using hxy)
    (fun j hj ↦ .of_forall fun ω ↦ by
      simp only [Nat.cast_add, Nat.cast_one, paleyWalshProcess_natCast_add_one]
      split <;> simpa using hvw j hj (bitPrefix r j ω))
  rwa [eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair,
    eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair] at hbound

/-- Domination of the initial norm and of every predictable amplitude through depth `n`
gives the Hilbert-space Lᵖ subordination bound on the uniform cube, for every `p > 1`.
The two real inner product spaces need not coincide or be complete. -/
theorem eLpNorm_paleyWalshCube_le_of_norm_le {p : ℝ} (hp : 1 < p) {x : H} {y : K}
    {v : (k : ℕ) → (Fin k → Bool) → H} {w : (k : ℕ) → (Fin k → Bool) → K}
    (n : ℕ) (hxy : ‖y‖ ≤ ‖x‖) (hvw : ∀ k < n, ∀ e, ‖w k e‖ ≤ ‖v k e‖) :
    eLpNorm (paleyWalshCube y w n) (.ofReal p) (uniformOn univ) ≤
      .ofReal (max p (Real.conjExponent p) - 1) *
        eLpNorm (paleyWalshCube x v n) (.ofReal p) (uniformOn univ) := by
  let T := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := H)
  let S := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := K)
  have h := eLpNorm_paleyWalshCube_le_of_norm_le_complete hp
    (x := T x) (y := S y) (v := fun k e ↦ T (v k e)) (w := fun k e ↦ S (w k e)) n
    (by simpa using hxy) (fun k hk e ↦ by simpa using hvw k hk e)
  convert h using 1
  · refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun e ↦ ?_)
    rw [← map_paleyWalshCube S, S.eNorm_map]
  · congr 1
    refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun e ↦ ?_)
    rw [← map_paleyWalshCube T, T.eNorm_map]

end TauCeti
