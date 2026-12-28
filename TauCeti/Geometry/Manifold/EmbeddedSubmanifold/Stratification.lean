/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.TangentCondition

/-!
# Stratifications by embedded submanifolds

Let `P` be a condition on the subspaces of the tangent spaces of a manifold `M`. A family of
subsets of `M` is a **stratification by submanifolds** of `A`
(`TauCeti.IsSubmanifoldStratification`) when it covers `A`, its members, the strata, are embedded
submanifolds with tangent spaces satisfying `P`, and the closure of each stratum meets the other
strata only in strata of strictly smaller dimension. The strata are then pairwise disjoint
(`TauCeti.IsSubmanifoldStratification.pairwise_disjoint`).
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {P : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop} {A : Set M}

variable (I P) in
/-- A family `S` of subsets of `M` is a **stratification by submanifolds** of `A`, of dimensions
`dim i` and with tangent spaces satisfying `P`, when its members, the strata, cover `A`, each `S i`
is an embedded submanifold of dimension `dim i` with tangent spaces satisfying `P`, and the closure
of each stratum meets the other strata only in strata of strictly smaller dimension. The strata are
then pairwise disjoint (`TauCeti.IsSubmanifoldStratification.pairwise_disjoint`). -/
structure IsSubmanifoldStratification {ι : Type*} (S : ι → Set M) (dim : ι → ℕ) (A : Set M) :
    Prop where
  /-- The strata cover `A`. -/
  iUnion_eq : ⋃ i, S i = A
  /-- Each stratum is an embedded submanifold. -/
  isEmbeddedSubmanifoldWith (i : ι) : IsEmbeddedSubmanifoldWith I (dim i) P (S i)
  /-- The closure of a stratum meets the other strata only in smaller dimension. -/
  dim_lt {i j : ι} : i ≠ j → (closure (S i) ∩ S j).Nonempty → dim j < dim i

namespace IsSubmanifoldStratification

variable {ι : Type*} {S : ι → Set M} {dim : ι → ℕ}

/-- The strata are pairwise disjoint. -/
theorem pairwise_disjoint (h : IsSubmanifoldStratification I P S dim A) :
    Pairwise (Disjoint on S) := by
  intro i j hij
  rw [onFun, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  have hji := h.dim_lt hij (hne.mono (inter_subset_inter_left _ subset_closure))
  rw [inter_comm] at hne
  exact hji.asymm (h.dim_lt hij.symm (hne.mono (inter_subset_inter_left _ subset_closure)))

end IsSubmanifoldStratification

end TauCeti
