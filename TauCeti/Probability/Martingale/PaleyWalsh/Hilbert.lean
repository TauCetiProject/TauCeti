/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Cube
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Hilbert-valued Paley–Walsh paths in L²

The squared norms of a finite binary path satisfy a Pythagorean recursion: summing over
the last bit cancels the mixed inner product. Consequently, changing the initial value
and each predictable amplitude without changing their norms preserves the terminal L²
seminorm. In particular every deterministic unimodular transform is an L² isometry,
including a phase acting on the initial value. Completeness of the inner product space
is unnecessary, since the argument takes place on finite cubes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, especially the Hilbert-space case on p. 291.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

include 𝕜 in
/-- Summing the squared norms over a binary cube adds the last amplitude energy to
the preceding path energy, with a factor two for the last bit. -/
theorem sum_sq_nnNorm_paleyWalshCube_succ (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) :
    ∑ e, ‖paleyWalshCube x v (n + 1) e‖₊ ^ 2 =
      2 * ((∑ e, ‖paleyWalshCube x v n e‖₊ ^ 2) + ∑ e, ‖v n e‖₊ ^ 2) := by
  classical
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply, paleyWalshCube_succ,
    Fin.init_snoc, Fin.snoc_last, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simpa only [sub_eq_add_neg, add_comm] using
    parallelogram_law_with_nnNorm 𝕜 (paleyWalshCube x v n e) (v n e)

include 𝕜 in
/-- The L² seminorm on the uniform cube depends only on the norm of the initial value
and the pointwise norms of the predictable amplitudes through the terminal time.
The two paths may take values in different inner product spaces. -/
theorem eLpNorm_paleyWalshCube_two_eq_of_nnNorm_eq
    {x : E} {y : F} {v : (k : ℕ) → (Fin k → Bool) → E}
    {w : (k : ℕ) → (Fin k → Bool) → F} (n : ℕ) (hxy : ‖x‖₊ = ‖y‖₊)
    (hvw : ∀ k < n, ∀ e, ‖v k e‖₊ = ‖w k e‖₊) :
    eLpNorm (paleyWalshCube x v n) 2 (uniformOn Set.univ) =
      eLpNorm (paleyWalshCube y w n) 2 (uniformOn Set.univ) := by
  have hsum : ∑ e, ‖paleyWalshCube x v n e‖₊ ^ 2 =
      ∑ e, ‖paleyWalshCube y w n e‖₊ ^ 2 := by
    induction n with
    | zero => simp [hxy]
    | succ n ih =>
      rw [sum_sq_nnNorm_paleyWalshCube_succ (𝕜 := 𝕜),
        sum_sq_nnNorm_paleyWalshCube_succ (𝕜 := 𝕜), ih (fun k hk ↦ hvw k (by omega))]
      simp only [hvw n n.lt_succ_self]
  simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    .of_discrete, ENNReal.toReal_ofNat, ENNReal.rpow_two, uniformOn, ProbabilityTheory.cond,
    Measure.restrict_univ, lintegral_smul_measure, lintegral_count, tsum_fintype,
    eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  congr 2
  exact_mod_cast hsum

/-- Deterministic phase transforms of a finite Hilbert-valued binary path preserve its
terminal L² seminorm, including a separate phase on the initial value. -/
theorem eLpNorm_paleyWalshCube_smul_two (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) {c₀ : 𝕜} {c : ℕ → 𝕜}
    (hc₀ : ‖c₀‖ = 1) (hc : ∀ k < n, ‖c k‖ = 1) :
    eLpNorm (paleyWalshCube (c₀ • x) (fun k e ↦ c k • v k e) n) 2
        (uniformOn Set.univ) =
      eLpNorm (paleyWalshCube x v n) 2 (uniformOn Set.univ) := by
  apply eLpNorm_paleyWalshCube_two_eq_of_nnNorm_eq (𝕜 := 𝕜)
  · exact NNReal.eq <| by simp [norm_smul, hc₀]
  · intro k hk e
    exact NNReal.eq <| by simp [norm_smul, hc k hk]

end TauCeti
