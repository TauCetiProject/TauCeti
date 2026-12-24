/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Invariant submodules and generalized eigenvectors

Over a field, let `p` be a submodule mapped into itself by an endomorphism `f`. If a finite sum of
generalized eigenvectors of `f`, for pairwise distinct eigenvalues, lies in `p`, then each of them
lies in `p` (`Submodule.mem_of_sum_mem_maxGenEigenspace`). Indeed, the quotient map onto
`V ⧸ p` sends generalized eigenvectors of `f` to generalized eigenvectors of the endomorphism `f`
induces on the quotient, and generalized eigenspaces for distinct eigenvalues are independent
(`Module.End.independent_maxGenEigenspace`). No finiteness of the dimension is assumed, unlike
Mathlib's `Submodule.inf_iSup_genEigenspace`, so the statement applies to polynomial rings and
their ideals, on which a derivation acts with infinite-dimensional generalized eigenspaces.

## Main results

* `Submodule.mem_of_sum_mem_maxGenEigenspace`: an invariant submodule contains every component of
  a sum of generalized eigenvectors lying in it.
-/

public section

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **An invariant submodule contains the components of its sums of generalized eigenvectors.**
Let `p` be mapped into itself by an endomorphism `f` of a vector space. If a finite sum
`∑ μ ∈ s, x μ`, with each `x μ` a generalized eigenvector of `f` for the eigenvalue `μ`, lies in
`p`, then so does every `x μ`. -/
theorem mem_of_sum_mem_maxGenEigenspace {p : Submodule K V} {f : Module.End K V}
    (hp : ∀ x ∈ p, f x ∈ p) {s : Finset K} {x : K → V}
    (hx : ∀ μ ∈ s, x μ ∈ f.maxGenEigenspace μ) (hs : ∑ μ ∈ s, x μ ∈ p) {μ : K} (hμ : μ ∈ s) :
    x μ ∈ p := by
  have hle : p ≤ p.comap f := fun x hx ↦ hp x hx
  let g : Module.End K (V ⧸ p) := p.mapQ p f hle
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp g.independent_maxGenEigenspace s
    (fun μ ↦ p.mkQ (x μ)) (fun ν hν ↦ ?_) ?_ μ hμ
  · obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace ν (x ν)).mp (hx ν hν)
    have hle' : p ≤ p.comap (f - ν • 1) := fun y hy ↦ p.sub_mem (hp y hy) (p.smul_mem ν hy)
    have hg : g - ν • 1 = p.mapQ p (f - ν • 1) hle' := by
      ext y
      simp [g]
    refine (g.mem_maxGenEigenspace ν _).mpr ⟨k, ?_⟩
    rw [hg, ← mapQ_pow p hle' k, mkQ_apply, mapQ_apply, hk, Quotient.mk_zero]
  · rw [← map_sum, mkQ_apply, Quotient.mk_eq_zero]
    exact hs

end Submodule
