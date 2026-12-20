/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Control.Stabilizability
public import TauCeti.LinearAlgebra.Matrix.Control.DiscreteTime
import TauCeti.LinearAlgebra.Matrix.Control.InfiniteHorizon
import TauCeti.LinearAlgebra.Matrix.Rank.UnitKernel

/-!
# Asymptotic controllability in discrete time

For a finite-dimensional real linear system with constant coefficients, the input driving
the state to zero asymptotically may depend on the initial state.
`Matrix.isSchurStabilizable_iff_forall_exists_tendsto` shows that such inputs exist for
all initial states exactly when a single feedback matrix makes the closed loop Schur stable.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Proposition 5.5.6 (1 and 4), p. 213. The proposition states
  the discrete-time equivalence and gives the proof for continuous time.
* M. L. J. Hautus, *Controllability and observability conditions of linear autonomous systems*,
  Indag. Math. **31** (1969), 443–448, for the eigenvalue test.
  The discrete-time stabilizability criterion is `Matrix.isSchurStabilizable_iff_rank`.
-/

public section

open Filter Topology TauCeti

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- A real pair `(A, B)` is Schur stabilizable if and only if from each initial state some
input sequence makes the state of `x(k+1) = A x(k) + B u(k)` tend to zero. -/
theorem isSchurStabilizable_iff_forall_exists_tendsto (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsSchurStabilizable A B ↔
      ∀ x₀ : n → ℝ, ∃ u : ℕ → m → ℝ,
        Tendsto (ltvState (fun _ => A) (fun _ => B) x₀ u) atTop (𝓝 0) := by
  constructor
  · intro h x₀
    obtain ⟨F, hF⟩ := (isSchurStabilizable_iff A B).mp h
    obtain ⟨u, hu⟩ := exists_forall_eq_mulVec_ltvState (fun _ => A) (fun _ => B) (fun _ => F) x₀
    refine ⟨u, ?_⟩
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (hF.isTopologicallyNilpotent.summable_norm_ltvState hu).tendsto_atTop_zero
  · intro h
    rw [isSchurStabilizable_iff_rank]
    intro μ hμ
    refine le_antisymm (rank_le_card_height _) (le_of_not_gt fun hr => ?_)
    obtain ⟨w, hA, hB, hw⟩ :=
      exists_vecMul_eq_zero_and_eq_zero_and_dotProduct_self_star_eq_one_of_rank_fromCols_lt_card
        _ _ hr
    rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at hA
    suffices w = 0 by simp only [this, zero_dotProduct, zero_ne_one] at hw
    -- The pairing with w evolves by multiplication by μ, so its modulus cannot decrease.
    let p (x : n → ℝ) := ‖w ⬝ᵥ (algebraMap ℝ ℂ ∘ x)‖
    have hp : Continuous p := by fun_prop
    funext i
    obtain ⟨u, hu⟩ := h (Pi.single i 1)
    have hm : Monotone (p ∘ ltvState (fun _ => A) (fun _ => B) (Pi.single i 1) u) := by
      refine monotone_nat_of_le_succ fun k => ?_
      simp only [Function.comp_apply, p]
      rw [RingHom.dotProduct_comp_ltvState_succ_of_vecMul_eq_smul _ hA.symm hB, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hμ
    -- At time zero the pairing is w i, and its limiting value is zero.
    have hs : algebraMap ℝ ℂ ∘ Pi.single i 1 = Pi.single i 1 := by
      simpa only [Function.comp_def, map_one] using
        (Pi.single_op (fun _ => algebraMap ℝ ℂ) (fun _ => map_zero _) i (1 : ℝ)).symm
    have hp0 : p 0 = 0 := by simp only [p, map_comp_zero, dotProduct_zero, norm_zero]
    have hi := hm.ge_of_tendsto ((hp.tendsto 0).comp hu) 0
    rw [Function.comp_apply, ltvState_zero, hp0] at hi
    simp only [p, hs, dotProduct_single_one] at hi
    exact norm_le_zero_iff.mp hi

end Matrix
