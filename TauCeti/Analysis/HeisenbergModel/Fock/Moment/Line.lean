/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Families of values on a line, from polynomial vectors to vectors with finite moments

Let `Λ j` be numbers attached to Fock vectors, indexed by `j : J`, each Lipschitz on the vectors
with finite moments for one moment `M_N`. If for every polynomial vector `v_P` the family
`(Λ j v_P)_j` is a multiple of one fixed family `ρ`, then so is `(Λ j x)_j` for every vector `x`
with finite moments, as `x` is a limit of polynomial vectors in all moments
(`TauCeti.Fock.exists_tendsto_moment`) and the line through `ρ` is closed.

## Main results

* `TauCeti.Fock.exists_eq_mul_of_forall_polyVector`

## Provenance

Ported from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
lsernau/grh-lean), file `src/New/Determinant/Exchange/OneSquare.lean`
(`New.Exchange.exists_eq_mul_of_forall_polyVector`).
-/

public section

open Filter Topology

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- Let numbers `Λ j v` be attached to Fock vectors `v`, each `Λ j` Lipschitz on the vectors with
finite moments for one moment `M_N`. If for every polynomial `P` the family `(Λ j v_P)_j` is a
multiple of a fixed family `ρ`, the same holds for every vector `x` with finite moments, with one
factor `κ` for all `j`. -/
theorem exists_eq_mul_of_forall_polyVector {J : Type*} {Λ : J → FockSpace ε → ℂ} {ρ : J → ℂ}
    (h_lipschitz : ∀ j, ∃ (N : ℕ) (D : ℝ), ∀ v w : FockSpace ε, HasFiniteMoments v →
      HasFiniteMoments w → ‖Λ j v - Λ j w‖ ≤ D * (moment N (v - w)).toReal)
    (h_poly : ∀ P : MvPolynomial ι ℂ, ∃ r : ℂ, ∀ j, Λ j (polyVector ε P) = r * ρ j)
    {x : FockSpace ε} (hx : HasFiniteMoments x) : ∃ κ : ℂ, ∀ j, Λ j x = κ * ρ j := by
  obtain ⟨P, hP⟩ := exists_tendsto_moment hx
  have h_tendsto (j : J) :
      Tendsto (fun m ↦ Λ j (polyVector ε (P m))) atTop (𝓝 (Λ j x)) := by
    obtain ⟨N, D, h_le⟩ := h_lipschitz j
    have h_error :
        Tendsto (fun m ↦ D * (moment N (x - polyVector ε (P m))).toReal) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hP N)).const_mul D
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun m ↦ ?_) h_error)
    rw [norm_sub_rev]
    exact h_le _ _ hx (hasFiniteMoments_polyVector _)
  have h_span (v : FockSpace ε) :
      (fun j ↦ Λ j v) ∈ Submodule.span ℂ {ρ} ↔ ∃ r : ℂ, ∀ j, Λ j v = r * ρ j := by
    simp [Submodule.mem_span_singleton, funext_iff, eq_comm]
  exact (h_span x).1 ((Submodule.isClosed_of_finiteDimensional _).isSeqClosed
    (fun m ↦ (h_span _).2 (h_poly (P m))) (tendsto_pi_nhds.2 h_tendsto))

end TauCeti.Fock
