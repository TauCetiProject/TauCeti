/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# The min-max form of the Courant–Fischer theorem

Let `T` be a symmetric operator on a finite-dimensional inner product space of dimension `n`
over `𝕜 = ℝ` or `ℂ`, with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λₙ₋₁`
(`LinearMap.IsSymmetric.eigenvalues`). Besides the max-min formula
`λₖ = max_{dim V = k + 1} min_{x ∈ V, ‖x‖ = 1} re ⟪T x, x⟫`
(`LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner`), the eigenvalues satisfy the dual
min-max formula
`λₖ = min_{dim V = n - k} max_{x ∈ V, ‖x‖ = 1} re ⟪T x, x⟫`.
Its two directions are the max-min directions for `-T`, whose eigenvalues are those of `T`
negated in reverse order (`LinearMap.IsSymmetric.eigenvalues_neg`).

## Main results

* `LinearMap.IsSymmetric.eigenvalues_eq_iInf_iSup_re_inner`: the min-max formula.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 4.2.6.
* R. Bhatia, *Matrix Analysis*, Springer (1997), Corollary III.1.2.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} {T : E →ₗ[𝕜] E}

/-- **Courant–Fischer min-max equality.** The `k`-th (decreasingly sorted) eigenvalue of a
symmetric operator on a space of dimension `n` is the infimum, over the subspaces `V` of
dimension `n - k`, of the supremum of `re ⟪T x, x⟫` over the unit vectors of `V`
(Horn–Johnson, Theorem 4.2.6). -/
theorem eigenvalues_eq_iInf_iSup_re_inner (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (k : Fin n) :
    hT.eigenvalues hn k =
      ⨅ V : {V : Submodule 𝕜 E // finrank 𝕜 V = n - k},
        ⨆ x : {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1},
          RCLike.re ⟪T (x : E), (x : E)⟫_𝕜 := by
  have hdim : (k.rev : ℕ) + 1 = n - k := by rw [Fin.val_rev]; omega
  let Subspaces := {V : Submodule 𝕜 E // finrank 𝕜 V = n - k}
  let Unit (V : Subspaces) := {x : E // x ∈ (V : Submodule 𝕜 E) ∧ ‖x‖ = 1}
  let ray (x : E) := RCLike.re ⟪(-T) x, x⟫_𝕜
  -- The max–min witnesses for `-T` supply nonemptiness and the outer upper bound.
  have hw (V : Subspaces) : ∃ x : Unit V, ray x ≤ hT.neg.eigenvalues hn k.rev := by
    obtain ⟨x, hxV, hx, hle⟩ := hT.neg.exists_unit_vector_re_inner_le_eigenvalue hn k.rev V
      (V.property.trans hdim.symm)
    exact ⟨⟨x, hxV, hx⟩, hle⟩
  have hbdd (V : Subspaces) : BddBelow (Set.range fun x : Unit V ↦ ray x) := by
    refine ⟨hT.neg.eigenvalues hn ⟨n - 1, by have := k.isLt; omega⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [ray, x.property.2] using
      hT.neg.eigenvalues_last_mul_norm_sq_le_re_inner_apply_self hn k.pos (x : E)
  have houter : BddAbove (Set.range fun V : Subspaces ↦ ⨅ x : Unit V, ray x) := by
    refine ⟨hT.neg.eigenvalues hn k.rev, ?_⟩
    rintro _ ⟨V, rfl⟩
    obtain ⟨x, hx⟩ := hw V
    exact (ciInf_le (hbdd V) x).trans hx
  obtain ⟨V, hV, -⟩ := hT.neg.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k.rev
  have : Nonempty Subspaces := ⟨⟨V, hV.trans hdim⟩⟩
  have hinner (V : Subspaces) :
      -(⨅ x : Unit V, ray x) = ⨆ x : Unit V, RCLike.re ⟪T (x : E), (x : E)⟫_𝕜 := by
    have : Nonempty (Unit V) := ⟨(hw V).choose⟩
    have hneg : -(⨅ x : Unit V, ray x) = ⨆ x : Unit V, -ray x :=
      (OrderIso.neg ℝ).map_ciInf (hbdd V)
    simpa only [ray, LinearMap.neg_apply, inner_neg_left, map_neg, neg_neg] using hneg
  have h := congrArg (fun r : ℝ ↦ -r) (hT.neg.eigenvalues_eq_iSup_iInf_re_inner hn k.rev)
  rw [hdim] at h
  simp only [hT.eigenvalues_neg, Fin.rev_rev, neg_neg] at h
  have hneg : -(⨆ V : Subspaces, ⨅ x : Unit V, ray x) =
      ⨅ V : Subspaces, -(⨅ x : Unit V, ray x) := (OrderIso.neg ℝ).map_ciSup houter
  exact h.trans (hneg.trans (iInf_congr hinner))

end LinearMap.IsSymmetric
