/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# Sign-alternating functions and the bipartite components of a graph

A function `u` on the vertices of a graph is sign-alternating when `u x + u y = 0` along every
edge. With values in a linearly ordered additive group, such a function vanishes on every
connected component that is not bipartite, and on a bipartite component it is determined by its
value at one vertex, which may be prescribed. So evaluation at one vertex of every bipartite
component identifies the sign-alternating functions with the functions on the set of bipartite
components.

## Main results

* `SimpleGraph.exists_sign_forall_isBipartite_induce_supp`: a function which changes sign along
  every edge and is `±1` on every bipartite component.
* `SimpleGraph.eq_zero_of_forall_adj_add_eq_zero_of_forall_isBipartite`: a sign-alternating
  function which vanishes at one vertex of every bipartite component is zero.
* `SimpleGraph.exists_forall_adj_add_eq_zero_and_forall_apply_eq`: a sign-alternating function
  with prescribed values at one vertex of every bipartite component.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Proposition 1.3.9, p. 7.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010, Theorem 7.8.1,
  p. 217.

The argument is adapted from `ASGT/GraphSpectra/SpectralTheory.lean` in B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

namespace SimpleGraph

variable {V : Type*}


/-- **A sign function for the bipartite components.** Every graph carries a function `σ` with
values in a type with involutive negation, zero and one, where `-0 = 0`, which changes sign
along every edge and takes a value `±1` at every vertex whose connected component is bipartite. -/
theorem exists_sign_forall_isBipartite_induce_supp (G : SimpleGraph V) (R : Type*)
    [InvolutiveNeg R] [Zero R] [One R] (hneg0 : -(0 : R) = 0) :
    ∃ σ : V → R, (∀ ⦃v w⦄, G.Adj v w → σ v = -σ w) ∧
      ∀ v, (G.induce (G.connectedComponentMk v).supp).IsBipartite → σ v = 1 ∨ σ v = -1 := by
  classical
  choose ε hε hε1 using fun c : {c : G.ConnectedComponent // (G.induce c.supp).IsBipartite} ↦
    c.property.exists_sign (R := R)
  let σ : V → R := fun v ↦
    if h : (G.induce (G.connectedComponentMk v).supp).IsBipartite then
      ε ⟨_, h⟩ ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩ else 0
  have key (c : G.ConnectedComponent) (hc : (G.induce c.supp).IsBipartite) (v : V)
      (hv : v ∈ c.supp) : σ v = ε ⟨c, hc⟩ ⟨v, hv⟩ := by
    obtain rfl : G.connectedComponentMk v = c := (c.mem_supp_iff v).mp hv
    exact dite_eq_left hc
  refine ⟨σ, fun v w hvw ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hc : (G.induce (G.connectedComponentMk v).supp).IsBipartite
    · have hv := (ConnectedComponent.mem_supp_iff (G.connectedComponentMk v) v).mpr rfl
      rw [key _ hc v hv, key _ hc w ((ConnectedComponent.mem_supp_congr_adj _ hvw).mp hv)]
      exact hε ⟨_, hc⟩ (induce_adj.mpr hvw)
    · have hc' : ¬(G.induce (G.connectedComponentMk w).supp).IsBipartite := by
        rwa [← ConnectedComponent.connectedComponentMk_eq_of_adj hvw]
      simp only [σ, dite_eq_right hc, dite_eq_right hc', hneg0]
  · rw [key _ hv v ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)]
    exact hε1 ⟨_, hv⟩ _

/-- A function whose values add to zero along every edge and which vanishes at one vertex `r c`
of every bipartite connected component `c` is zero. -/
theorem eq_zero_of_forall_adj_add_eq_zero_of_forall_isBipartite {R : Type*} [AddCommMonoid R]
    [LinearOrder R] [IsOrderedAddMonoid R] {G : SimpleGraph V} {u : V → R}
    (hu : ∀ ⦃a b⦄, G.Adj a b → u a + u b = 0) {r : G.ConnectedComponent → V}
    (hr : ∀ c, (G.induce c.supp).IsBipartite → r c ∈ c.supp)
    (h0 : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsBipartite → u (r c) = 0) : u = 0 := by
  funext v
  by_contra hv
  have hb := (G.connectedComponentMk v).isBipartite_induce_supp_of_forall_adj_add_eq_zero hu
    ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hv
  have hrv := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp (hr _ hb))
  exact hv (hrv.eq_zero_of_forall_adj_add_eq_zero hu (h0 _ hb))

/-- For one vertex `r c` chosen in every bipartite connected component `c`, and prescribed values
`a c` in an additive group, some function whose values add to zero along every edge
takes the value `a c` at `r c` for every bipartite component `c`. -/
theorem exists_forall_adj_add_eq_zero_and_forall_apply_eq {R : Type*} [AddGroup R]
    (G : SimpleGraph V) {r : G.ConnectedComponent → V}
    (hr : ∀ c, (G.induce c.supp).IsBipartite → r c ∈ c.supp) (a : G.ConnectedComponent → R) :
    ∃ u : V → R, (∀ ⦃x y⦄, G.Adj x y → u x + u y = 0) ∧
      ∀ c : G.ConnectedComponent, (G.induce c.supp).IsBipartite → u (r c) = a c := by
  obtain ⟨σ, hσ, hσ1⟩ := G.exists_sign_forall_isBipartite_induce_supp ℤ neg_zero
  refine ⟨fun v ↦ (σ v * σ (r (G.connectedComponentMk v))) • a (G.connectedComponentMk v),
    fun x y hxy ↦ ?_, fun c hc ↦ ?_⟩
  · beta_reduce
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj hxy, hσ hxy, neg_mul, neg_zsmul,
      neg_add_cancel]
  · have hrc : G.connectedComponentMk (r c) = c := (c.mem_supp_iff _).mp (hr c hc)
    have h1 : σ (r c) * σ (r c) = 1 := by
      rcases hσ1 (r c) (by rw [hrc]; exact hc) with h | h <;> simp [h]
    simp only [hrc, h1, one_zsmul]

end SimpleGraph
