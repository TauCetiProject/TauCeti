/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Projection.Approximation

/-!
# Convergence of Galerkin covariances

Let `J : V → H` be a bounded operator between Hilbert spaces; in the finite-element approximation
of the stochastic partial differential equation `(κ² - Δ)^{α/2} x = 𝒲` on a bounded domain, `V`
is the energy space of the Neumann problem, `H = L²`, `J` is the inclusion and `J J†` is the
resolvent `(κ² - Δ)⁻¹`. Replacing `V` by a finite-element space `U` inserts the orthogonal
projection `P_U`, and `(J P_U J†)^α` is the covariance operator of the Galerkin solution of
order `α`. If the spaces `U i` approximate every vector of `V`, these covariances converge
strongly, and hence weakly (Lindgren, Rue and Lindström 2011, Definitions 7–9, p. 450, and
Theorem 3, p. 451).

## Main results

* `TauCeti.tendsto_galerkinCovariance_apply`: `(J P_{U i} J†)^α g → (J J†)^α g` for all `g`
  and `α`.
* `TauCeti.tendsto_inner_galerkinCovariance`: `⟪f, (J P_{U i} J†)^α g⟫ → ⟪f, (J J†)^α g⟫` for all
  `f`, `g` and `α`.

## References

* F. Lindgren, H. Rue and J. Lindström, An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach, *J. R. Stat.
  Soc. Ser. B* 73 (2011), 423–498.

The proof follows `MSSS/Lattice/SPDE.lean` of https://github.com/bjbraams/lean-MSSS
(`tendsto_inner_galerkinCovariance`).
-/

public section

open Filter
open scoped Topology InnerProductSpace

namespace TauCeti

variable {𝕜 V H ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Strong convergence of Galerkin covariances**: for a bounded operator `J : V → H` between
Hilbert spaces and subspaces `U i` of `V` such that every vector is a limit of vectors of `U i`,
the operators `(J P_{U i} J†)^α` converge strongly to `(J J†)^α`. -/
theorem tendsto_galerkinCovariance_apply {l : Filter ι} (J : V →L[𝕜] H)
    (U : ι → Submodule 𝕜 V) [∀ i, (U i).HasOrthogonalProjection]
    (hU : ∀ v : V, ∃ w : ι → V, (∀ i, w i ∈ U i) ∧ Tendsto w l (𝓝 v)) (g : H) (α : ℕ) :
    Tendsto (fun i ↦ ((J.comp ((U i).starProjection.comp J.adjoint)) ^ α) g)
      l (𝓝 (((J.comp J.adjoint) ^ α) g)) := by
  induction α with
  | zero => simpa only [pow_zero] using tendsto_const_nhds
  | succ k hk =>
    simp only [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    refine (J.continuous.tendsto _).comp (Submodule.tendsto_starProjection_of_tendsto
      (Submodule.tendsto_starProjection_self_of_exists_tendsto (hU _)) ?_)
    exact (J.adjoint.continuous.tendsto _).comp hk

/-- **Weak convergence of Galerkin covariances**: for a bounded operator `J : V → H` between Hilbert
spaces and subspaces `U i` of `V` such that every vector is a limit of vectors of `U i`, the
operators `(J P_{U i} J†)^α` converge weakly to `(J J†)^α`. -/
theorem tendsto_inner_galerkinCovariance {l : Filter ι} (J : V →L[𝕜] H)
    (U : ι → Submodule 𝕜 V) [∀ i, (U i).HasOrthogonalProjection]
    (hU : ∀ v : V, ∃ w : ι → V, (∀ i, w i ∈ U i) ∧ Tendsto w l (𝓝 v)) (f g : H) (α : ℕ) :
    Tendsto (fun i ↦ ⟪f, ((J.comp ((U i).starProjection.comp J.adjoint)) ^ α) g⟫_𝕜)
      l (𝓝 ⟪f, ((J.comp J.adjoint) ^ α) g⟫_𝕜) :=
  tendsto_const_nhds.inner (tendsto_galerkinCovariance_apply J U hU g α)

end TauCeti
