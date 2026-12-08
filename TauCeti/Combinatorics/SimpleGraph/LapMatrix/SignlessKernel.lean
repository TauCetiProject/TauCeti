/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless
import TauCeti.Combinatorics.SimpleGraph.BipartiteComponents
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The nullity of the signless Laplacian

The kernel of the signless Laplacian `Q = D + A` of a finite graph consists of the functions
whose values add to zero along every edge. Such a function vanishes on every connected component
that is not bipartite, and on a bipartite component it is determined by its value at one vertex.
Hence the nullity of `Q` is the number of bipartite connected components, isolated vertices
included.

## Main results

* `SimpleGraph.finrank_ker_signlessLapMatrix`: over a linearly and strictly ordered commutative
  ring, the kernel of the signless Laplacian is free of rank the number of bipartite connected
  components.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Proposition 1.3.9, p. 7.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010, Theorem 7.8.1
  and Corollary 7.8.2, p. 217.

The proof is adapted from `ASGT/GraphSpectra/SpectralTheory.lean`
(`finrank_ker_signlessLapMatrix`) in B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The nullity of the signless Laplacian.** Over a linearly and strictly ordered commutative
ring `R`, the rank of the kernel of the signless Laplacian `Q` of a finite graph is the number of
connected components that are bipartite, isolated vertices included. -/
theorem finrank_ker_signlessLapMatrix (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    Module.finrank R (LinearMap.ker (toLin' (G.signlessLapMatrix R))) =
      Nat.card {c : G.ConnectedComponent // (G.induce c.supp).IsBipartite} := by
  classical
  have hr (c : G.ConnectedComponent) : c.nonempty_supp.some ∈ c.supp := c.nonempty_supp.some_mem
  have hker (u : V → R) : u ∈ LinearMap.ker (toLin' (G.signlessLapMatrix R)) ↔
      ∀ ⦃x y⦄, G.Adj x y → u x + u y = 0 := by
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply, signlessLapMatrix_mulVec_eq_zero_iff]
  -- Evaluation at one vertex of every bipartite component is a linear equivalence.
  let F : LinearMap.ker (toLin' (G.signlessLapMatrix R)) →ₗ[R]
      ({c : G.ConnectedComponent // (G.induce c.supp).IsBipartite} → R) :=
    LinearMap.funLeft R R (fun c ↦ c.val.nonempty_supp.some) ∘ₗ Submodule.subtype _
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu0
    exact Subtype.ext (eq_zero_of_forall_adj_add_eq_zero_of_forall_isBipartite
      ((hker u).1 u.property) (fun c _ ↦ hr c) fun c hc ↦ congrFun hu0 ⟨c, hc⟩)
  have hF' : Function.Surjective F := by
    intro a
    obtain ⟨u, hu, hua⟩ := G.exists_forall_adj_add_eq_zero_and_forall_apply_eq
      (fun c _ ↦ hr c) fun c ↦ if h : (G.induce c.supp).IsBipartite then a ⟨c, h⟩ else 0
    exact ⟨⟨u, (hker u).2 hu⟩,
      funext fun c ↦ (hua c.val c.property).trans (dite_eq_left c.property)⟩
  rw [(LinearEquiv.ofBijective F ⟨hF, hF'⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end SimpleGraph
