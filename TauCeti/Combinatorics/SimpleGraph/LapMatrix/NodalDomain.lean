/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Generalized
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Nodal domain theorems for graph Laplacians

This file proves three bounds on the number of nodal domains of an eigenvector of the Laplacian
of a finite simple graph: the strong and the weak nodal domain theorems of Davies, Gladwell,
Leydold and Stadler, and Fiedler's nodal domain theorem. The strong and the weak nodal domain
theorems are proved for every generalized Laplacian of the graph.

## The strong nodal domain theorem

Let `M` be a generalized Laplacian of a finite simple graph `G`
(`SimpleGraph.IsGeneralizedLaplacian`), for instance its Laplacian `L`, and let `ψ : V → ℝ` satisfy
`M ψ = θ ψ`. The *strong nodal domains* of `ψ` are the maximal connected vertex sets on which `ψ`
has one strict sign: the connected components of the subgraphs induced on `{ψ > 0}` and on
`{ψ < 0}`, and `SimpleGraph.strongNodalDomainCount` counts them. The strong nodal domain theorem
of Davies, Gladwell, Leydold and Stadler bounds their number by the number of eigenvalues of `M` at
most `θ`, counted with multiplicity (`SimpleGraph.IsGeneralizedLaplacian.strongNodalDomainCount_le`,
and `SimpleGraph.card_strongNodalDomains_le` for the Laplacian). Neither connectedness of `G` nor
`ψ ≠ 0` is needed.

The restrictions of `ψ` to the strong nodal domains have disjoint supports, so they span a space
of dimension the number of domains. A vector of that space is `a ψ` with `a` constant on each
domain and `0` where `ψ` vanishes. Adjacent vertices where `ψ` has the same strict sign lie in one
domain, so the form of `M` at `a ψ` is at most `θ` times its squared norm
(`SimpleGraph.IsGeneralizedLaplacian.mul_dotProduct_mulVec_mul_le`). By Courant–Fischer at least as
many eigenvalues are at most `θ` (`Matrix.IsHermitian.finrank_le_card_eigenvalues₀_le`).

## Fiedler's nodal domain theorem

Let `ψ : V → ℝ` satisfy `L ψ = θ ψ` for the Laplacian `L` of a finite simple graph `G` and a real
`θ > 0`, and let `t ≤ 0`. Fiedler's nodal domain theorem bounds the number of connected components
of the subgraph induced on `{v | t ≤ ψ v}` by the number of Laplacian eigenvalues below `θ`,
counted with multiplicity (`SimpleGraph.card_connectedComponent_induce_le`). If `θ` is the `k`-th
smallest eigenvalue, that number is at most `k - 1`. Neither connectedness of `G` nor `ψ ≠ 0` is
assumed, and the eigenvalue `θ` may be repeated.

For every component `C` of the induced subgraph there is a vector `f_C` supported on `C` whose
Laplacian form is less than `θ` times its squared norm.

* If no edge leaves `C`, then `C` is a component of `G` and its indicator vector has form `0`.
* Otherwise let `z` be `ψ - t` on `C` and `0` elsewhere. The equation `L ψ = θ ψ` and `t ≤ 0` give
  `(L z)(u) ≤ θ z(u)` at every vertex `u` of `C`, strictly at a vertex with a neighbour outside the
  set `{v | t ≤ ψ v}`. As `z ≥ 0`, the form of `z` is at most `θ` times its squared norm, and a
  small push of `z` at such a vertex makes the inequality strict.

No edge joins two distinct components, so the vectors `f_C` are orthogonal for both the Laplacian
form and the inner product. On their span the form is less than `θ` times the squared norm at every
nonzero vector, and by Courant–Fischer
(`Matrix.IsHermitian.finrank_le_card_eigenvalues₀_lt`) at least as many eigenvalues as there are
components are below `θ`.

## The weak nodal domain theorem

The *weak nodal domains* of `ψ` counted by `SimpleGraph.weakNodalDomainCount` are the connected
components of the subgraph induced on `{ψ ≥ 0}` that contain a vertex where `ψ` is positive, and
those of the subgraph induced on `{ψ ≤ 0}` that contain a vertex where `ψ` is negative (the
numbers `N^≥(ψ)` and `N^≤(ψ)` of Brouwer and Haemers). The weak nodal domain theorem of Davies,
Gladwell, Leydold and Stadler says that if `M ψ = θ ψ` for a generalized Laplacian `M` of `G`, then
`ψ` has at most `m + c` weak nodal domains, where `m` is the number of eigenvalues of `M` less than
`θ`, counted with multiplicity, and `c` is the number of connected components of `G`
(`SimpleGraph.IsGeneralizedLaplacian.weakNodalDomainCount_le`). The term `c` is needed: on two
disjoint copies of `K₂`, the vector `(1, -1, 1, -1)` is an eigenvector of the Laplacian for `2`
with four weak nodal domains, while only two eigenvalues are less than `2`. Neither `ψ ≠ 0` nor
connectedness is assumed.

The restrictions of `ψ` to its weak nodal domains span a space `W` whose dimension is their
number, and as for strong nodal domains the form of `M` is at most `θ` times the squared norm on
`W`. Hence the dimension of `W` is at most `m` plus the dimension of the eigenvectors for `θ` in
`W` (`Matrix.IsHermitian.finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace`). Let `a ψ`,
with `a` constant on each domain, be such an eigenvector. In the equality case of the Duval–Reiner
identity `a` agrees at the ends of every edge along which `ψ` changes sign
(`SimpleGraph.IsGeneralizedLaplacian.eq_of_adj_of_mul_neg`). At a vertex `z` where `ψ` vanishes,
the neighbours where `ψ` is positive lie in one domain in `{ψ ≥ 0}` and those where it is negative
lie in one domain in `{ψ ≤ 0}`; comparing the equations of `ψ` and of `a ψ` at `z`, and using that
the entries of `M` at edges are negative, shows that the two domains carry the same coefficient
when `z` has a neighbour where `ψ` is negative (Lemma 2 of Davies, Gladwell, Leydold and Stadler).
With a suitable choice of `a` where `ψ` vanishes, `a` is therefore constant along every edge, so
`a ψ` is a multiple of `ψ` on each connected component, and these vectors form a space of
dimension at most `c`.

A *weak nodal domain* in the sense of `SimpleGraph.IsWeakNodalDomain` is a vertex set that is
maximal among the sets inducing a connected subgraph on which `ψ x ψ y ≥ 0` for all `x` and `y`.
Two distinct weak nodal domains meet only at vertices where `ψ` vanishes. On a connected graph and
for `ψ ≠ 0` these sets are exactly the domains counted by `SimpleGraph.weakNodalDomainCount`
(`SimpleGraph.ncard_weakNodalDomains_eq_weakNodalDomainCount`), so for the Laplacian of a connected
graph `ψ` has at most `1 + m` of them (`SimpleGraph.ncard_weakNodalDomains_le`).

## References

* E. B. Davies, G. M. L. Gladwell, J. Leydold and P. F. Stadler, *Discrete nodal domain
  theorems*, Linear Algebra Appl. 336 (2001), 51–60, Definition 1, Theorem 2 and Lemmas 1 and 2,
  numbered as in the preprint of Davies, Leydold and Stadler,
  [arXiv:math/0009120v1](https://arxiv.org/abs/math/0009120v1).
* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Definitions 3.2.1 and 3.2.3, Proposition 3.2.4 and
  Theorem 3.3.5.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §5.3, Proposition 5.3.1,
  pp. 86–87.
* M. Fiedler, *A property of eigenvectors of nonnegative symmetric matrices and its application
  to graph theory*, Czechoslovak Math. J. 25 (1975), 619–633.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Theorem 24.5.1
  (stated for `t ≤ 0` and connected graphs, and proved there only for `t = 0`, by a block argument
  with Perron–Frobenius theory, which the strict inequality above replaces).
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The number of **strong nodal domains** of `f`: the connected components of the subgraphs
induced on `{x | 0 < f x}` and on `{x | f x < 0}`. These components are the maximal vertex sets
inducing a connected subgraph on which `f` has one strict sign. -/
noncomputable def strongNodalDomainCount (f : V → ℝ) : ℕ :=
  Nat.card (G.induce {x | 0 < f x}).ConnectedComponent +
    Nat.card (G.induce {x | f x < 0}).ConnectedComponent

theorem strongNodalDomainCount_def (f : V → ℝ) :
    G.strongNodalDomainCount f = Nat.card (G.induce {x | 0 < f x}).ConnectedComponent +
      Nat.card (G.induce {x | f x < 0}).ConnectedComponent :=
  (rfl)

/-- The zero function has no strong nodal domain. -/
@[simp]
theorem strongNodalDomainCount_zero : G.strongNodalDomainCount 0 = 0 := by
  have h (s : Set V) (hs : s = ∅) : Nat.card (G.induce s).ConnectedComponent = 0 := by
    subst hs
    simp
  rw [strongNodalDomainCount_def, h _ (by ext; simp), h _ (by ext; simp)]

/-- Negation exchanges the positive and the negative strong nodal domains. -/
@[simp]
theorem strongNodalDomainCount_neg (f : V → ℝ) :
    G.strongNodalDomainCount (-f) = G.strongNodalDomainCount f := by
  rw [strongNodalDomainCount_def, strongNodalDomainCount_def, add_comm,
    show {x | 0 < (-f) x} = {x | f x < 0} by ext; simp,
    show {x | (-f) x < 0} = {x | 0 < f x} by ext; simp]

/-- The strong nodal domains of `ψ`: the components of the subgraphs induced on `{ψ > 0}` and on
`{ψ < 0}`. -/
private abbrev StrongNodalDomain (ψ : V → ℝ) : Type _ :=
  (G.induce {v | 0 < ψ v}).ConnectedComponent ⊕ (G.induce {v | ψ v < 0}).ConnectedComponent

/-- The coefficient vector that is `α d` at the vertices `v` with `dom v = some d`, and `0` where
`dom v = none`. Here `dom` assigns nodal domains to vertices. -/
private noncomputable def domainCoeff {D : Type*} (dom : V → Option D) : (D → ℝ) →ₗ[ℝ] V → ℝ :=
  LinearMap.funLeft ℝ ℝ dom ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ some

/-- The coefficient at a vertex of the domain `d` is `α d`. -/
private theorem domainCoeff_of_eq_some {D : Type*} {dom : V → Option D} (α : D → ℝ) {v : V} {d : D}
    (h : dom v = some d) : domainCoeff dom α v = α d := by
  rw [domainCoeff, LinearMap.comp_apply, LinearMap.funLeft_apply, h,
    Function.ExtendByZero.linearMap_apply, (Option.some_injective D).extend_apply]

/-- Vertices of the same domain carry the same coefficient. -/
private theorem domainCoeff_congr {D : Type*} {dom : V → Option D} (α : D → ℝ) {x y : V}
    (h : dom x = dom y) : domainCoeff dom α x = domainCoeff dom α y := by
  rw [domainCoeff, LinearMap.comp_apply, LinearMap.funLeft_apply, LinearMap.funLeft_apply, h]

/-- The span of the restrictions of `ψ` to the domains assigned by `dom`, as the image of the
coefficients of the domains. -/
private noncomputable def domainSpan {D : Type*} (dom : V → Option D) (ψ : V → ℝ) :
    (D → ℝ) →ₗ[ℝ] V → ℝ :=
  LinearMap.mulRight ℝ ψ ∘ₗ domainCoeff dom

private theorem domainSpan_apply {D : Type*} (dom : V → Option D) (ψ : V → ℝ) (α : D → ℝ) :
    domainSpan dom ψ α = domainCoeff dom α * ψ := by
  rw [domainSpan, LinearMap.comp_apply, LinearMap.mulRight_apply]

/-- If every domain contains a vertex where `ψ` does not vanish, then the coefficients are
determined by the vector they span. -/
private theorem domainSpan_injective {D : Type*} {dom : V → Option D} {ψ : V → ℝ}
    (hdom : ∀ d, ∃ v, ψ v ≠ 0 ∧ dom v = some d) : Function.Injective (domainSpan dom ψ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro α hα
  ext d
  obtain ⟨v, hv, hd⟩ := hdom d
  have h := congrFun hα v
  rw [domainSpan_apply, Pi.mul_apply, domainCoeff_of_eq_some α hd, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_right hv

/-- The strong nodal domain of a vertex, if `ψ` does not vanish there. -/
private noncomputable def strongDomainOf (ψ : V → ℝ) (v : V) : Option (G.StrongNodalDomain ψ) :=
  if h : 0 < ψ v then some (.inl ((G.induce _).connectedComponentMk ⟨v, h⟩))
  else if h' : ψ v < 0 then some (.inr ((G.induce _).connectedComponentMk ⟨v, h'⟩))
  else none

private theorem strongDomainOf_of_pos {ψ : V → ℝ} {v : V} (h : 0 < ψ v) :
    G.strongDomainOf ψ v = some (.inl ((G.induce _).connectedComponentMk ⟨v, h⟩)) :=
  dite_eq_left h

private theorem strongDomainOf_of_neg {ψ : V → ℝ} {v : V} (h : ψ v < 0) :
    G.strongDomainOf ψ v = some (.inr ((G.induce _).connectedComponentMk ⟨v, h⟩)) :=
  (dite_eq_right h.not_gt).trans (dite_eq_left h)

/-- Adjacent vertices at which `ψ` has the same strict sign lie in one strong nodal domain. -/
private theorem strongDomainOf_eq_of_adj {ψ : V → ℝ} {x y : V} (hxy : G.Adj x y)
    (hψ : 0 < ψ x * ψ y) : G.strongDomainOf ψ x = G.strongDomainOf ψ y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hψ with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hc : (G.induce {v | 0 < ψ v}).connectedComponentMk ⟨x, hx⟩ =
        (G.induce _).connectedComponentMk ⟨y, hy⟩ :=
      ConnectedComponent.eq.mpr (induce_adj.mpr hxy).reachable
    rw [strongDomainOf_of_pos G hx, strongDomainOf_of_pos G hy, hc]
  · have hc : (G.induce {v | ψ v < 0}).connectedComponentMk ⟨x, hx⟩ =
        (G.induce _).connectedComponentMk ⟨y, hy⟩ :=
      ConnectedComponent.eq.mpr (induce_adj.mpr hxy).reachable
    rw [strongDomainOf_of_neg G hx, strongDomainOf_of_neg G hy, hc]

/-- Every strong nodal domain contains a vertex where `ψ` does not vanish. -/
private theorem exists_strongDomainOf_eq_some (ψ : V → ℝ) (d : G.StrongNodalDomain ψ) :
    ∃ v, ψ v ≠ 0 ∧ G.strongDomainOf ψ v = some d := by
  rcases d with c | c <;> obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep
  · exact ⟨v, ne_of_gt hv, strongDomainOf_of_pos G hv⟩
  · exact ⟨v, ne_of_lt hv, strongDomainOf_of_neg G hv⟩

section Spectral

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
variable {G} in
/-- **The strong nodal domain theorem for generalized Laplacians** (Davies, Gladwell, Leydold and
Stadler). If `M ψ = θ ψ` for a generalized Laplacian `M` of `G`, then the number of strong nodal
domains of `ψ`, the connected components of the subgraphs induced on `{ψ > 0}` and on `{ψ < 0}`,
is at most the number of eigenvalues of `M` at most `θ`, counted with multiplicity. -/
theorem IsGeneralizedLaplacian.strongNodalDomainCount_le {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) {θ : ℝ} {ψ : V → ℝ} (hψ : M *ᵥ ψ = θ • ψ) :
    G.strongNodalDomainCount ψ ≤ #{i | hM.isHermitian.eigenvalues i ≤ θ} := by
  -- The span of the restrictions of `ψ` to its strong nodal domains has dimension their number,
  -- and the form of `M` is at most `θ` times the squared norm on it.
  have h := hM.isHermitian.finrank_le_card_eigenvalues₀_le
    (W := LinearMap.range (domainSpan (G.strongDomainOf ψ) ψ)) (θ := θ) ?_
  · rw [strongNodalDomainCount_def]
    rwa [LinearMap.finrank_range_of_inj (domainSpan_injective (G.exists_strongDomainOf_eq_some ψ)),
      Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_sum,
      ← hM.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· ≤ θ), Fintype.card_subtype] at h
  · rintro _ ⟨α, rfl⟩
    simpa only [star_trivial, RCLike.re_to_real, domainSpan_apply] using
      hM.mul_dotProduct_mulVec_mul_le hψ fun _ _ hxy hp ↦
        domainCoeff_congr α (G.strongDomainOf_eq_of_adj hxy hp)

/-- **The strong nodal domain theorem** (Davies, Gladwell, Leydold and Stadler). If `L ψ = θ ψ`
for the Laplacian `L` of `G`, then the number of strong nodal domains of `ψ`, the connected
components of the subgraphs induced on `{ψ > 0}` and on `{ψ < 0}`, is at most the number of
Laplacian eigenvalues at most `θ`, counted with multiplicity. -/
theorem card_strongNodalDomains_le {ψ : V → ℝ} {θ : ℝ} (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) :
    Nat.card (G.induce {v | 0 < ψ v}).ConnectedComponent +
        Nat.card (G.induce {v | ψ v < 0}).ConnectedComponent ≤
      #{i | G.lapEigenvalues i ≤ θ} := by
  have h := G.isGeneralizedLaplacian_lapMatrix.strongNodalDomainCount_le hψ
  rwa [strongNodalDomainCount_def, ← Fintype.card_subtype,
    IsHermitian.card_eigenvalues_eq_card_eigenvalues₀ _ (· ≤ θ), ← lapEigenvalues_def] at h

section Fiedler

variable {G}

/-- Vectors supported on two distinct components of the subgraph induced on `s` are orthogonal
for the Laplacian form shifted by any multiple of the identity. -/
private theorem dotProduct_mulVec_eq_zero_of_ne {s : Set V}
    {c d : (G.induce s).ConnectedComponent} (hcd : c ≠ d) {f g : V → ℝ}
    (hf : ∀ v, f v ≠ 0 → v ∈ Subtype.val '' c.supp)
    (hg : ∀ v, g v ≠ 0 → v ∈ Subtype.val '' d.supp) (θ : ℝ) :
    f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ g = 0 := by
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hfv : f v = 0
  · rw [hfv, zero_mul]
  have hv := hf v hfv
  -- `g` vanishes at `v` and at every neighbour of `v`, which lie in `s` only inside `c`.
  have hgv : g v = 0 := by_contra fun h ↦
    hcd (ConnectedComponent.eq_of_mem_image_val_supp hv (hg v h))
  have hgw : ∀ w ∈ G.neighborFinset v, g w = 0 := fun w hw ↦ by_contra fun h ↦
    hcd (ConnectedComponent.eq_of_mem_image_val_supp
      (ConnectedComponent.mem_image_val_supp_of_adj hv ((mem_neighborFinset _ _ _).mp hw)
        (Subtype.coe_image_subset _ _ (hg w h))) (hg w h))
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, lapMatrix_mulVec_apply', Pi.smul_apply,
    Finset.sum_eq_zero fun w hw ↦ by rw [hgv, hgw w hw, sub_zero], hgv, smul_zero, sub_zero,
    mul_zero]

variable {ψ : V → ℝ} {θ t : ℝ}

/-- A component of `{v | t ≤ ψ v}` with no edge leaving it carries the indicator vector, whose
Laplacian form vanishes. -/
private theorem exists_dotProduct_mulVec_neg_of_forall_le
    (hθ : 0 < θ) (c : (G.induce {v | t ≤ ψ v}).ConnectedComponent)
    (hc : ∀ u ∈ Subtype.val '' c.supp, ∀ w, G.Adj u w → t ≤ ψ w) :
    ∃ f : V → ℝ, (∀ v, f v ≠ 0 → v ∈ Subtype.val '' c.supp) ∧
      f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ f < 0 := by
  classical
  let f : V → ℝ := (Subtype.val '' c.supp).indicator 1
  have hf₁ : ∀ v ∈ Subtype.val '' c.supp, f v = 1 := fun v hv ↦ Set.indicator_of_mem hv _
  have hf₀ : ∀ v ∉ Subtype.val '' c.supp, f v = 0 := fun v hv ↦ Set.indicator_of_notMem hv _
  refine ⟨f, fun v hv ↦ by_contra fun h ↦ hv (hf₀ v h), ?_⟩
  -- Every neighbour of a vertex of `c` lies in `c`, so the Laplacian of `f` vanishes on `c`.
  have hL : ∀ v ∈ Subtype.val '' c.supp, (G.lapMatrix ℝ *ᵥ f) v = 0 := fun v hv ↦ by
    rw [lapMatrix_mulVec_apply']
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw' := (mem_neighborFinset _ _ _).mp hw
    rw [hf₁ v hv, hf₁ w (ConnectedComponent.mem_image_val_supp_of_adj hv hw' (hc v hv w hw')),
      sub_self]
  have hfL : f ⬝ᵥ G.lapMatrix ℝ *ᵥ f = 0 := Finset.sum_eq_zero fun v _ ↦ by
    by_cases hv : v ∈ Subtype.val '' c.supp
    · rw [hL v hv, mul_zero]
    · rw [hf₀ v hv, zero_mul]
  obtain ⟨⟨v₀, hv₀⟩, hc₀⟩ := c.nonempty_supp
  have hv₀c : v₀ ∈ Subtype.val '' c.supp := ⟨_, hc₀, rfl⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hfL]
  have hff : 0 < f ⬝ᵥ f := Finset.sum_pos' (fun v _ ↦ mul_self_nonneg (f v))
    ⟨v₀, mem_univ _, by rw [hf₁ v₀ hv₀c, mul_one]; exact one_pos⟩
  linarith [mul_pos hθ hff]

/-- Let `z` be `ψ - t` on a component `c` of `{v | t ≤ ψ v}` and `0` elsewhere. At a vertex of `c`,
`(L - θ) z` is `θ t` plus the sum of `ψ x - t - z x` over the neighbours `x`. -/
private theorem mulVec_apply_eq_of_mem_image_val_supp (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ)
    {c : (G.induce {v | t ≤ ψ v}).ConnectedComponent} {z : V → ℝ}
    (hz₁ : ∀ v ∈ Subtype.val '' c.supp, z v = ψ v - t) {v : V} (hv : v ∈ Subtype.val '' c.supp) :
    ((G.lapMatrix ℝ - θ • 1) *ᵥ z) v = θ * t + ∑ x ∈ G.neighborFinset v, (ψ x - t - z x) := by
  have hψv := congrFun hψ v
  rw [lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hψv
  have hsplit : ∑ x ∈ G.neighborFinset v, (z v - z x) =
      ∑ x ∈ G.neighborFinset v, (ψ v - ψ x) + ∑ x ∈ G.neighborFinset v, (ψ x - t - z x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [hz₁ v hv]; ring
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    lapMatrix_mulVec_apply']
  rw [hsplit, hψv, hz₁ v hv]
  ring

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- With `z` as in `mulVec_apply_eq_of_mem_image_val_supp`, each term `ψ x - t - z x` at a
neighbour `x` of a vertex of `c` is `0` if `x` lies in `{v | t ≤ ψ v}`, hence in `c`, and is
negative otherwise. -/
private theorem sub_sub_nonpos_of_mem_image_val_supp
    {c : (G.induce {v | t ≤ ψ v}).ConnectedComponent} {z : V → ℝ}
    (hz₁ : ∀ v ∈ Subtype.val '' c.supp, z v = ψ v - t)
    (hz₀ : ∀ v ∉ Subtype.val '' c.supp, z v = 0) {v x : V}
    (hv : v ∈ Subtype.val '' c.supp) (hx : G.Adj v x) : ψ x - t - z x ≤ 0 := by
  by_cases hxt : t ≤ ψ x
  · rw [hz₁ x (ConnectedComponent.mem_image_val_supp_of_adj hv hx hxt), sub_self]
  · rw [hz₀ x fun h ↦ hxt (Subtype.coe_image_subset _ _ h)]
    linarith

/-- A component of `{v | t ≤ ψ v}` from which an edge leaves carries a vector whose shifted
Laplacian form is negative: `ψ - t` on the component, pushed slightly at the end of such an
edge. -/
private theorem exists_dotProduct_mulVec_neg_of_exists_lt
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) (hθ : 0 ≤ θ) (ht : t ≤ 0)
    (c : (G.induce {v | t ≤ ψ v}).ConnectedComponent)
    {u w : V} (hu : u ∈ Subtype.val '' c.supp) (huw : G.Adj u w) (hw : ψ w < t) :
    ∃ f : V → ℝ, (∀ v, f v ≠ 0 → v ∈ Subtype.val '' c.supp) ∧
      f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ f < 0 := by
  classical
  set M := G.lapMatrix ℝ - θ • 1
  let z : V → ℝ := (Subtype.val '' c.supp).indicator fun v ↦ ψ v - t
  have hz₁ : ∀ v ∈ Subtype.val '' c.supp, z v = ψ v - t := fun v hv ↦ Set.indicator_of_mem hv _
  have hz₀ : ∀ v ∉ Subtype.val '' c.supp, z v = 0 := fun v hv ↦ Set.indicator_of_notMem hv _
  -- `M z ≤ 0` on `c`, strictly at `u`, as `θ t ≤ 0` and the term at `w` is negative.
  have hθt : θ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ ht
  have hle : ∀ v ∈ Subtype.val '' c.supp, (M *ᵥ z) v ≤ 0 := fun v hv ↦ by
    rw [mulVec_apply_eq_of_mem_image_val_supp hψ hz₁ hv]
    linarith [Finset.sum_nonpos fun x hx ↦
      sub_sub_nonpos_of_mem_image_val_supp hz₁ hz₀ hv ((mem_neighborFinset _ _ _).mp hx)]
  have hlt : (M *ᵥ z) u < 0 := by
    rw [mulVec_apply_eq_of_mem_image_val_supp hψ hz₁ hu]
    have : ψ w - t - z w < 0 := by
      rw [hz₀ w fun h ↦ (not_le.mpr hw) (Subtype.coe_image_subset _ _ h)]
      linarith
    linarith [Finset.sum_neg' (fun x hx ↦
      sub_sub_nonpos_of_mem_image_val_supp hz₁ hz₀ hu ((mem_neighborFinset _ _ _).mp hx))
      ⟨w, (mem_neighborFinset _ _ _).mpr huw, this⟩]
  -- The form of `z` is nonpositive, as `z ≥ 0` and `M z ≤ 0` on the support of `z`.
  have hzz : z ⬝ᵥ M *ᵥ z ≤ 0 := Finset.sum_nonpos fun v _ ↦ by
    by_cases hv : v ∈ Subtype.val '' c.supp
    · rw [hz₁ v hv]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Subtype.coe_image_subset _ _ hv))
        (hle v hv)
    · rw [hz₀ v hv, zero_mul]
  -- Push `z` by a small `ε` at `u`, which keeps the support inside `c`.
  have hM : M.IsSymm := (isSymm_lapMatrix ℝ G).sub (isSymm_one.smul θ)
  obtain ⟨ε, -, hε⟩ := hM.exists_pos_dotProduct_mulVec_add_single_neg hzz hlt
  refine ⟨z + ε • Pi.single u 1, fun v hv ↦ by_contra fun h ↦ hv ?_, hε⟩
  rw [Pi.add_apply, hz₀ v h, Pi.smul_apply, Pi.single_eq_of_ne (by rintro rfl; exact h hu),
    smul_zero, add_zero]

/-- Every component of `{v | t ≤ ψ v}` carries a vector supported on it whose Laplacian form is
less than `θ` times its squared norm. -/
private theorem exists_dotProduct_mulVec_neg
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) (hθ : 0 < θ) (ht : t ≤ 0)
    (c : (G.induce {v | t ≤ ψ v}).ConnectedComponent) :
    ∃ f : V → ℝ, (∀ v, f v ≠ 0 → v ∈ Subtype.val '' c.supp) ∧
      f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ f < 0 := by
  by_cases h : ∃ u ∈ Subtype.val '' c.supp, ∃ w, G.Adj u w ∧ ψ w < t
  · obtain ⟨u, hu, w, huw, hw⟩ := h
    exact exists_dotProduct_mulVec_neg_of_exists_lt hψ hθ.le ht c hu huw hw
  · simp only [not_exists, not_and, not_lt] at h
    exact exists_dotProduct_mulVec_neg_of_forall_le hθ c h

/-- **Fiedler's nodal domain theorem.** If `L ψ = θ ψ` for the Laplacian `L` of `G`, with
`θ > 0`, and `t ≤ 0`, then the subgraph induced on `{v | t ≤ ψ v}` has at most as many connected
components as there are Laplacian eigenvalues below `θ`, counted with multiplicity. -/
theorem card_connectedComponent_induce_le (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) (hθ : 0 < θ)
    (ht : t ≤ 0) :
    Nat.card (G.induce {v | t ≤ ψ v}).ConnectedComponent ≤ #{i | G.lapEigenvalues i < θ} := by
  set C := (G.induce {v | t ≤ ψ v}).ConnectedComponent
  have := Fintype.ofFinite C
  choose f hf hneg using exists_dotProduct_mulVec_neg hψ hθ ht
  let F : (C → ℝ) →ₗ[ℝ] V → ℝ := Fintype.linearCombination ℝ f
  -- The vectors `f c` are orthogonal for the form of `L - θ • 1`, which is diagonal at `F a`.
  have hdiag (a : C → ℝ) : F a ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ F a =
      ∑ c, a c ^ 2 * (f c ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ f c) := by
    simp only [F, Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, sum_dotProduct,
      dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single c (fun d _ hdc ↦ by
      rw [dotProduct_mulVec_eq_zero_of_ne hdc (hf d) (hf c), mul_zero])
      (by simp)]
    ring
  have hneg' (a : C → ℝ) (ha : a ≠ 0) : F a ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ F a < 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp ha
    rw [hdiag]
    exact Finset.sum_neg' (fun d _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg d).le)
      ⟨c, mem_univ _, mul_neg_of_pos_of_neg (sq_pos_iff.mpr hc) (hneg c)⟩
  have hinj : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun a ha ↦
    by_contra fun h ↦ (hneg' a h).ne (by rw [ha, zero_dotProduct])
  have h := (G.isHermitian_lapMatrix ℝ).finrank_le_card_eigenvalues₀_lt (W := LinearMap.range F)
    (θ := θ) (by
      rintro _ ⟨a, rfl⟩ hx
      have := hneg' a (by rintro rfl; exact hx (map_zero F))
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_neg] at this
      simpa using this)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card] at h
  rwa [Nat.card_eq_fintype_card, lapEigenvalues_def]

end Fiedler

end Spectral

section Weak

/-- **A weak nodal domain of `ψ`** (Davies, Gladwell, Leydold and Stadler, Definition 1): a set of
vertices maximal among those that induce a connected subgraph and on which `ψ` takes no two
values of opposite strict signs. Unlike a strong nodal domain, a weak nodal domain may contain
vertices where `ψ` vanishes, and two distinct weak nodal domains may meet at such vertices. -/
def IsWeakNodalDomain (ψ : V → ℝ) (D : Set V) : Prop :=
  Maximal (fun D : Set V => (G.induce D).Connected ∧ ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ψ x * ψ y) D

variable {G} {ψ : V → ℝ} {D D' E : Set V}

/-- A weak nodal domain induces a connected subgraph. -/
theorem IsWeakNodalDomain.connected (hD : G.IsWeakNodalDomain ψ D) : (G.induce D).Connected :=
  hD.1.1

/-- On a weak nodal domain, `ψ` takes no two values of opposite strict signs. -/
theorem IsWeakNodalDomain.mul_nonneg_of_mem (hD : G.IsWeakNodalDomain ψ D) {x y : V}
    (hx : x ∈ D) (hy : y ∈ D) : 0 ≤ ψ x * ψ y :=
  hD.1.2 x hx y hy

/-- **Maximality of a weak nodal domain**: a connected, sign-consistent set containing a weak
nodal domain is that domain. -/
theorem IsWeakNodalDomain.eq_of_subset (hD : G.IsWeakNodalDomain ψ D)
    (hEconn : (G.induce E).Connected) (hEsign : ∀ x ∈ E, ∀ y ∈ E, 0 ≤ ψ x * ψ y)
    (hsub : D ⊆ E) : E = D :=
  Set.Subset.antisymm (hD.2 ⟨hEconn, hEsign⟩ hsub) hsub

/-- **Characterization of weak nodal domains**: `D` is a weak nodal domain of `ψ` if and only
if it induces a connected subgraph, `ψ` takes no two values of opposite strict signs on it,
and it is maximal with these two properties. -/
theorem isWeakNodalDomain_iff :
    G.IsWeakNodalDomain ψ D ↔
      (G.induce D).Connected ∧ (∀ x ∈ D, ∀ y ∈ D, 0 ≤ ψ x * ψ y) ∧
        ∀ E : Set V, (G.induce E).Connected → (∀ x ∈ E, ∀ y ∈ E, 0 ≤ ψ x * ψ y) →
          D ⊆ E → E ⊆ D := by
  constructor
  · intro hD
    exact ⟨hD.connected, fun x hx y hy => hD.mul_nonneg_of_mem hx hy,
      fun E hEconn hEsign hsub => (hD.eq_of_subset hEconn hEsign hsub).le⟩
  · rintro ⟨hconn, hsign, hmax⟩
    refine ⟨⟨hconn, hsign⟩, ?_⟩
    intro E hE hsub
    exact hmax E hE.1 hE.2 hsub

/-- A weak nodal domain `D` contains every vertex set `T` that meets it and induces a connected
subgraph, provided `ψ` does not change sign on `D ∪ T`. -/
theorem IsWeakNodalDomain.subset_of_connected (hD : G.IsWeakNodalDomain ψ D) {T : Set V}
    (hT : (G.induce T).Connected) (hDT : (D ∩ T).Nonempty)
    (hψ : ∀ x ∈ D ∪ T, ∀ y ∈ D ∪ T, 0 ≤ ψ x * ψ y) : T ⊆ D :=
  (Set.union_subset_iff.mp (hD.2 ⟨induce_union_connected hD.connected.preconnected
    hT.preconnected hDT, hψ⟩ Set.subset_union_left)).2

/-- A neighbour `w` of a vertex of a weak nodal domain `D` lies in `D` if `ψ w` has the sign of
`ψ` on `D`. -/
theorem IsWeakNodalDomain.mem_of_adj (hD : G.IsWeakNodalDomain ψ D) {u w : V} (hu : u ∈ D)
    (huw : G.Adj u w) (hw : ∀ x ∈ D, 0 ≤ ψ x * ψ w) : w ∈ D := by
  refine hD.subset_of_connected (T := {u, w}) (induce_pair_connected_of_adj huw)
    ⟨u, hu, Set.mem_insert _ _⟩ ?_ (Set.mem_insert_of_mem _ rfl)
  -- Every vertex of `D ∪ {u, w}` lies in `D` or is `w`.
  have h : ∀ x ∈ D ∪ {u, w}, x ∈ D ∨ x = w := by
    rintro x (hx | rfl | rfl)
    exacts [.inl hx, .inl hu, .inr rfl]
  intro x hx y hy
  rcases h x hx with hxD | rfl <;> rcases h y hy with hyD | rfl
  · exact hD.mul_nonneg_of_mem hxD hyD
  · exact hw x hxD
  · exact mul_comm (ψ y) (ψ x) ▸ hw y hyD
  · exact mul_self_nonneg _

/-- Two weak nodal domains that share a vertex where `ψ` does not vanish are equal. -/
theorem IsWeakNodalDomain.eq_of_mem (hD : G.IsWeakNodalDomain ψ D)
    (hD' : G.IsWeakNodalDomain ψ D') {x : V} (hx : x ∈ D) (hx' : x ∈ D') (hψx : ψ x ≠ 0) :
    D = D' := by
  -- `ψ` has the sign of `ψ x` on both domains, so it does not change sign on their union.
  have h : ∀ y ∈ D ∪ D', ∀ z ∈ D ∪ D', 0 ≤ ψ y * ψ z := by
    have hsgn : ∀ y ∈ D ∪ D', 0 ≤ ψ y * ψ x := by
      rintro y (hy | hy)
      exacts [hD.mul_nonneg_of_mem hy hx, hD'.mul_nonneg_of_mem hy hx']
    exact fun y hy z hz ↦ TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (hsgn y hy)
      (mul_comm (ψ z) (ψ x) ▸ hsgn z hz) hψx
  exact (hD'.subset_of_connected hD.connected ⟨x, hx', hx⟩ (Set.union_comm D D' ▸ h)).antisymm
    (hD.subset_of_connected hD'.connected ⟨x, hx, hx'⟩ h)

/-- If two distinct weak nodal domains `D` and `D'` meet, then `ψ` has opposite signs on them:
`ψ x ψ w ≤ 0` for `x ∈ D'` and `w ∈ D`. -/
theorem IsWeakNodalDomain.mul_nonpos_of_ne (hD : G.IsWeakNodalDomain ψ D)
    (hD' : G.IsWeakNodalDomain ψ D') (hDD' : D ≠ D') {z w : V} (hzD : z ∈ D) (hzD' : z ∈ D')
    (hwD : w ∈ D) {x : V} (hx : x ∈ D') : ψ x * ψ w ≤ 0 := by
  by_contra! hxw
  have hw : ψ w ≠ 0 := right_ne_zero_of_mul hxw.ne'
  -- Otherwise `ψ` has the sign of `ψ w` on `D ∪ D'`, so `x ∈ D` and the domains share `x`.
  have hsgn : ∀ y ∈ D ∪ D', 0 ≤ ψ y * ψ w := by
    rintro y (hy | hy)
    · exact hD.mul_nonneg_of_mem hy hwD
    · exact TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (hD'.mul_nonneg_of_mem hy hx) hxw.le
        (left_ne_zero_of_mul hxw.ne')
  have hxD : x ∈ D := hD.subset_of_connected hD'.connected ⟨z, hzD, hzD'⟩
    (fun y hy y' hy' ↦ TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (hsgn y hy)
      (mul_comm (ψ y') (ψ w) ▸ hsgn y' hy') hw) hx
  exact hDD' (hD.eq_of_mem hD' hxD hx (left_ne_zero_of_mul hxw.ne'))

/-- Every vertex set that induces a connected subgraph and on which `ψ` does not change sign lies
in a weak nodal domain of `ψ`. -/
theorem exists_isWeakNodalDomain_superset {S : Set V} (hS : (G.induce S).Connected)
    (hψ : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ψ x * ψ y) : ∃ D, G.IsWeakNodalDomain ψ D ∧ S ⊆ D := by
  -- By Zorn's lemma: the union of a nonempty chain of such sets is again one.
  refine (zorn_subset_nonempty
    {T : Set V | (G.induce T).Connected ∧ ∀ x ∈ T, ∀ y ∈ T, 0 ≤ ψ x * ψ y}
    (fun c hc hchain hne ↦ ?_) S ⟨hS, hψ⟩).imp fun D ⟨hSD, hD⟩ ↦ ⟨hD, hSD⟩
  refine ⟨⋃₀ c, ⟨induce_sUnion_connected_of_pairwise_not_disjoint hne (fun hs ht ↦ ?_)
    fun hs ↦ (hc hs).1, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  · rcases hchain.total hs ht with h | h
    · rw [Set.inter_eq_left.mpr h]
      exact Set.nonempty_coe_sort.mp (hc hs).1.nonempty
    · rw [Set.inter_eq_right.mpr h]
      exact Set.nonempty_coe_sort.mp (hc ht).1.nonempty
  · rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩
    rcases hchain.total hs ht with h | h
    · exact (hc ht).2 x (h hxs) y hyt
    · exact (hc hs).2 x hxs y (h hyt)

variable (G ψ) in
/-- Every vertex lies in a weak nodal domain of `ψ`. -/
theorem exists_isWeakNodalDomain_mem (v : V) : ∃ D, G.IsWeakNodalDomain ψ D ∧ v ∈ D :=
  let ⟨D, hD, hvD⟩ := exists_isWeakNodalDomain_superset (G := G) (ψ := ψ) (S := {v})
    (by rw [induce_singleton_eq_top]; exact connected_top)
    (by rintro x rfl y rfl; exact mul_self_nonneg _)
  ⟨D, hD, hvD rfl⟩

/-- On a connected graph, every weak nodal domain of a nonzero function contains a vertex where the
function does not vanish. -/
theorem IsWeakNodalDomain.exists_ne_zero (hD : G.IsWeakNodalDomain ψ D) (hG : G.Connected)
    (hψ : ψ ≠ 0) : ∃ x ∈ D, ψ x ≠ 0 := by
  by_contra! h
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hψ
  obtain ⟨⟨u, hu⟩⟩ := hD.connected.nonempty
  -- A walk from `D` to `v` leaves `D` along an edge, whose far end would also lie in `D`.
  obtain ⟨d, -, hd₁, hd₂⟩ := (hG.preconnected u v).some.exists_boundary_dart D hu
    fun hvD ↦ hv (h v hvD)
  exact hd₂ (hD.mem_of_adj hd₁ d.adj fun x hx ↦ by rw [h x hx, zero_mul])

/-- On a connected graph, the zero function has the whole vertex set as its only weak nodal
domain. -/
theorem IsWeakNodalDomain.eq_univ_of_eq_zero (hD : G.IsWeakNodalDomain ψ D) (hG : G.Connected)
    (hψ : ψ = 0) : D = Set.univ := by
  obtain ⟨⟨u, hu⟩⟩ := hD.connected.nonempty
  refine Set.eq_univ_of_univ_subset (hD.subset_of_connected
    ((induceUnivIso G).connected_iff.mpr hG) ⟨u, hu, trivial⟩ fun x _ y _ ↦ ?_)
  simp [hψ]

/-! ### Counting weak nodal domains -/

variable (G) in
/-- The number of **weak nodal domains** of `f`: the connected components of the subgraph induced
on `{x | 0 ≤ f x}` that contain a vertex where `f` is positive, together with the connected
components of the subgraph induced on `{x | f x ≤ 0}` that contain a vertex where `f` is negative.
On a connected graph and for `f ≠ 0` these are the weak nodal domains of `f`
(`SimpleGraph.ncard_weakNodalDomains_eq_weakNodalDomainCount`). -/
noncomputable def weakNodalDomainCount (f : V → ℝ) : ℕ :=
  {c : (G.induce {x | 0 ≤ f x}).ConnectedComponent | ∃ v ∈ c.supp, 0 < f v}.ncard +
    {c : (G.induce {x | f x ≤ 0}).ConnectedComponent | ∃ v ∈ c.supp, f v < 0}.ncard

variable (G) in
theorem weakNodalDomainCount_def (f : V → ℝ) :
    G.weakNodalDomainCount f =
      {c : (G.induce {x | 0 ≤ f x}).ConnectedComponent | ∃ v ∈ c.supp, 0 < f v}.ncard +
        {c : (G.induce {x | f x ≤ 0}).ConnectedComponent | ∃ v ∈ c.supp, f v < 0}.ncard :=
  (rfl)

variable (G) in
/-- The zero function has no weak nodal domain. -/
@[simp]
theorem weakNodalDomainCount_zero : G.weakNodalDomainCount 0 = 0 := by
  simp [weakNodalDomainCount_def]

variable (G) in
/-- Negation exchanges the weak nodal domains in `{f ≥ 0}` and those in `{f ≤ 0}`. -/
@[simp]
theorem weakNodalDomainCount_neg (f : V → ℝ) :
    G.weakNodalDomainCount (-f) = G.weakNodalDomainCount f := by
  rw [weakNodalDomainCount_def, weakNodalDomainCount_def, add_comm,
    show {x | 0 ≤ (-f) x} = {x | f x ≤ 0} by ext; simp,
    show {x | (-f) x ≤ 0} = {x | 0 ≤ f x} by ext; simp]
  simp only [Pi.neg_apply, neg_pos, neg_lt_zero]

variable (G ψ) in
/-- The weak nodal domains counted by `weakNodalDomainCount`. -/
private abbrev WeakDomain : Type _ :=
  ↥{c : (G.induce {x | 0 ≤ ψ x}).ConnectedComponent | ∃ v ∈ c.supp, 0 < ψ v} ⊕
    ↥{c : (G.induce {x | ψ x ≤ 0}).ConnectedComponent | ∃ v ∈ c.supp, ψ v < 0}

private theorem natCard_weakDomain [Finite V] :
    Nat.card (G.WeakDomain ψ) = G.weakNodalDomainCount ψ := by
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, weakNodalDomainCount_def]

variable (G ψ) in
/-- The weak nodal domain of a vertex where `ψ` does not vanish: its component in `{ψ ≥ 0}` if
`ψ` is positive there, and its component in `{ψ ≤ 0}` otherwise. -/
private noncomputable def weakDomainOfNe (v : V) (hv : ψ v ≠ 0) : G.WeakDomain ψ :=
  if h : 0 < ψ v then
    .inl ⟨(G.induce _).connectedComponentMk ⟨v, h.le⟩, ⟨v, h.le⟩, rfl, h⟩
  else
    .inr ⟨(G.induce _).connectedComponentMk ⟨v, not_lt.mp h⟩, ⟨v, not_lt.mp h⟩, rfl,
      (not_lt.mp h).lt_of_ne hv⟩

/-- Every weak nodal domain is the weak nodal domain of one of its vertices. -/
private theorem exists_weakDomainOfNe_eq (d : G.WeakDomain ψ) :
    ∃ v, ∃ hv : ψ v ≠ 0, G.weakDomainOfNe ψ v hv = d := by
  rcases d with ⟨c, ⟨v, hv⟩, rfl, h⟩ | ⟨c, ⟨v, hv⟩, rfl, h⟩
  · exact ⟨v, h.ne', by simp [weakDomainOfNe, h]⟩
  · exact ⟨v, h.ne, by simp [weakDomainOfNe, h.not_gt]⟩

/-- A weak nodal domain of `ψ` through `x` lies in the set `s` of the vertices where `ψ` has the
sign of `ψ x`. -/
private theorem IsWeakNodalDomain.subset_of_forall_mem_iff {s : Set V} {x : V}
    (hs : ∀ y, y ∈ s ↔ 0 ≤ ψ y * ψ x) (hD : G.IsWeakNodalDomain ψ D) (hx : x ∈ D) : D ⊆ s :=
  fun y hy ↦ (hs y).mpr (hD.mul_nonneg_of_mem hy hx)

/-- Let `s` be the set of vertices where `ψ` has the sign of `ψ x`, for `x` in a weak nodal domain
`D` of `ψ` with `ψ x ≠ 0`. Then the component of `x` in the subgraph induced on `s` lies in `D`. -/
private theorem IsWeakNodalDomain.image_val_supp_subset {s : Set V} {x : V} (hψx : ψ x ≠ 0)
    (hs : ∀ y, y ∈ s ↔ 0 ≤ ψ y * ψ x) (hD : G.IsWeakNodalDomain ψ D) (hx : x ∈ D)
    (hxs : x ∈ s) :
    Subtype.val '' ((G.induce s).connectedComponentMk ⟨x, hxs⟩).supp ⊆ D := by
  set c := (G.induce s).connectedComponentMk ⟨x, hxs⟩
  have hsign : ∀ y ∈ D ∪ Subtype.val '' c.supp, 0 ≤ ψ y * ψ x := by
    rintro y (hy | ⟨y, -, rfl⟩)
    exacts [hD.mul_nonneg_of_mem hy hx, (hs y).mp y.property]
  exact hD.subset_of_connected
    (((Embedding.induce s).isoInduceImage c.supp).connected_iff.mp c.connected_toSimpleGraph)
    ⟨x, hx, ⟨x, hxs⟩, rfl, rfl⟩ fun y hy z hz ↦
      TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (hsign y hy)
        (mul_comm (ψ z) (ψ x) ▸ hsign z hz) hψx

/-- Two vertices of a weak nodal domain where `ψ` does not vanish have the same weak nodal domain
in the sense of `weakNodalDomainCount`. -/
private theorem IsWeakNodalDomain.weakDomainOfNe_eq (hD : G.IsWeakNodalDomain ψ D) {x y : V}
    (hx : x ∈ D) (hy : y ∈ D) (hψx : ψ x ≠ 0) (hψy : ψ y ≠ 0) :
    G.weakDomainOfNe ψ x hψx = G.weakDomainOfNe ψ y hψy := by
  have hxy : 0 < ψ x * ψ y := (hD.mul_nonneg_of_mem hx hy).lt_of_ne (mul_ne_zero hψx hψy).symm
  -- `D` lies in the set `s` where `ψ` has the sign of `ψ x`, so `x` and `y` are joined in `s`.
  have hreach {s : Set V} (hs : ∀ z, z ∈ s ↔ 0 ≤ ψ z * ψ x) (hxs : x ∈ s) (hys : y ∈ s) :
      (G.induce s).connectedComponentMk ⟨x, hxs⟩ = (G.induce s).connectedComponentMk ⟨y, hys⟩ :=
    ConnectedComponent.eq.mpr ((hD.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
      (G.induceHomOfLE (hD.subset_of_forall_mem_iff hs hx)).toHom)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hxy with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
  · simp only [weakDomainOfNe, hx', hy', ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq]
    exact hreach (fun z ↦ (mul_nonneg_iff_of_pos_right hx').symm) _ _
  · simp only [weakDomainOfNe, hx'.not_gt, hy'.not_gt, ↓reduceDIte, Sum.inr.injEq,
      Subtype.mk.injEq]
    exact hreach (fun z ↦ by
      rw [Set.mem_ofPred_eq, ← neg_nonneg, ← mul_nonneg_iff_of_pos_right (neg_pos.mpr hx'),
        neg_mul_neg]) _ _

/-- Two weak nodal domains with vertices where `ψ` does not vanish and which have the same weak
nodal domain in the sense of `weakNodalDomainCount` are equal. -/
private theorem IsWeakNodalDomain.eq_of_weakDomainOfNe_eq (hD : G.IsWeakNodalDomain ψ D)
    (hD' : G.IsWeakNodalDomain ψ D') {x y : V} (hx : x ∈ D) (hy : y ∈ D') (hψx : ψ x ≠ 0)
    (hψy : ψ y ≠ 0) (h : G.weakDomainOfNe ψ x hψx = G.weakDomainOfNe ψ y hψy) : D = D' := by
  -- `y` lies in the component of `x` in the set where `ψ` has the sign of `ψ x`, hence in `D`.
  suffices hyD : y ∈ D from hD.eq_of_mem hD' hyD hy hψy
  rcases hψx.lt_or_gt with hx' | hx'
  · have hy' : ψ y < 0 := by
      by_contra hy'
      simp [weakDomainOfNe, hx'.not_gt, hψy.lt_or_gt.resolve_left hy'] at h
    simp only [weakDomainOfNe, hx'.not_gt, hy'.not_gt, ↓reduceDIte, Sum.inr.injEq,
      Subtype.mk.injEq] at h
    exact hD.image_val_supp_subset hψx (fun z ↦ by
      rw [Set.mem_ofPred_eq, ← neg_nonneg, ← mul_nonneg_iff_of_pos_right (neg_pos.mpr hx'),
        neg_mul_neg]) hx hx'.le ⟨⟨y, hy'.le⟩, h.symm, rfl⟩
  · have hy' : 0 < ψ y := by
      by_contra hy'
      simp [weakDomainOfNe, hx', hy'] at h
    simp only [weakDomainOfNe, hx', hy', ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at h
    exact hD.image_val_supp_subset hψx (fun z ↦ (mul_nonneg_iff_of_pos_right hx').symm) hx hx'.le
      ⟨⟨y, hy'.le⟩, h.symm, rfl⟩

/-- On a connected graph and for `ψ ≠ 0`, the weak nodal domains of `ψ` are the components of the
subgraph induced on `{ψ ≥ 0}` that contain a vertex where `ψ` is positive, and those of the
subgraph induced on `{ψ ≤ 0}` that contain a vertex where `ψ` is negative; so
`weakNodalDomainCount` counts them. -/
theorem ncard_weakNodalDomains_eq_weakNodalDomainCount [Finite V] (hG : G.Connected)
    (hψ : ψ ≠ 0) : {D | G.IsWeakNodalDomain ψ D}.ncard = G.weakNodalDomainCount ψ := by
  choose x hxD hx using fun D : {D | G.IsWeakNodalDomain ψ D} ↦ D.property.exists_ne_zero hG hψ
  rw [← natCard_weakDomain, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun D ↦ G.weakDomainOfNe ψ (x D) (hx D))
    ⟨fun D D' h ↦ Subtype.ext
      (D.property.eq_of_weakDomainOfNe_eq D'.property (hxD D) (hxD D') _ _ h), fun d ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_weakDomainOfNe_eq d
  obtain ⟨D, hD, hvD⟩ := G.exists_isWeakNodalDomain_mem ψ v
  exact ⟨⟨D, hD⟩, hD.weakDomainOfNe_eq (hxD ⟨D, hD⟩) hvD _ _⟩

/-! ### The weak nodal domain theorem -/

open Classical in
variable (G ψ) in
/-- The weak nodal domain given by a component `c` of the subgraph induced on `{ψ ≥ 0}`, if `c`
contains a vertex where `ψ` is positive. -/
private noncomputable def posDomain (c : (G.induce {x | 0 ≤ ψ x}).ConnectedComponent) :
    Option (G.WeakDomain ψ) :=
  if hc : ∃ v ∈ c.supp, 0 < ψ v then some (.inl ⟨c, hc⟩) else none

variable (G ψ) in
/-- The weak nodal domain assigned to a vertex `v`: the component of `v` in `{ψ ≤ 0}` if `ψ v < 0`,
and otherwise `posDomain` of the component of `v` in `{ψ ≥ 0}`. Where `ψ` vanishes, any choice
would give the same vectors `a ψ`; this one makes `a` constant along the edges in the equality
case. -/
private noncomputable def weakDomainOf (v : V) : Option (G.WeakDomain ψ) :=
  if h : ψ v < 0 then
    some (.inr ⟨(G.induce _).connectedComponentMk ⟨v, h.le⟩, ⟨v, h.le⟩, rfl, h⟩)
  else G.posDomain ψ ((G.induce {x | 0 ≤ ψ x}).connectedComponentMk ⟨v, not_lt.mp h⟩)

private theorem weakDomainOf_of_neg {v : V} (h : ψ v < 0) :
    G.weakDomainOf ψ v =
      some (.inr ⟨(G.induce _).connectedComponentMk ⟨v, h.le⟩, ⟨v, h.le⟩, rfl, h⟩) :=
  dite_eq_left h

private theorem weakDomainOf_of_nonneg {v : V} (h : 0 ≤ ψ v) :
    G.weakDomainOf ψ v =
      G.posDomain ψ ((G.induce {x | 0 ≤ ψ x}).connectedComponentMk ⟨v, h⟩) :=
  dite_eq_right h.not_gt

/-- Where `ψ` does not vanish, `weakDomainOf` is the weak nodal domain of the vertex. -/
private theorem weakDomainOf_of_ne {v : V} (h : ψ v ≠ 0) :
    G.weakDomainOf ψ v = some (G.weakDomainOfNe ψ v h) := by
  rcases h.lt_or_gt with h | h
  · rw [weakDomainOf_of_neg h, weakDomainOfNe, dite_eq_right h.not_gt]
  · rw [weakDomainOf_of_nonneg h.le, weakDomainOfNe, dite_eq_left h, posDomain,
      dite_eq_left ⟨⟨v, h.le⟩, rfl, h⟩]

/-- Every weak nodal domain contains a vertex where `ψ` does not vanish. -/
private theorem exists_weakDomainOf_eq_some (d : G.WeakDomain ψ) :
    ∃ v, ψ v ≠ 0 ∧ G.weakDomainOf ψ v = some d := by
  obtain ⟨v, hv, rfl⟩ := exists_weakDomainOfNe_eq d
  exact ⟨v, hv, weakDomainOf_of_ne hv⟩

/-- Adjacent vertices where `ψ` is nonnegative are assigned the same weak nodal domain. -/
private theorem weakDomainOf_eq_of_adj_of_nonneg {x y : V} (hxy : G.Adj x y) (hx : 0 ≤ ψ x)
    (hy : 0 ≤ ψ y) : G.weakDomainOf ψ x = G.weakDomainOf ψ y := by
  have hc : (G.induce {x | 0 ≤ ψ x}).connectedComponentMk ⟨x, hx⟩ =
      (G.induce _).connectedComponentMk ⟨y, hy⟩ :=
    ConnectedComponent.eq.mpr (induce_adj.mpr hxy).reachable
  rw [weakDomainOf_of_nonneg hx, weakDomainOf_of_nonneg hy, hc]

/-- Vertices where `ψ` is negative that are joined inside `{ψ ≤ 0}` are assigned the same weak
nodal domain. -/
private theorem weakDomainOf_eq_of_reachable_of_neg {x y : V} (hx : ψ x < 0) (hy : ψ y < 0)
    (hxy : (G.induce {x | ψ x ≤ 0}).Reachable ⟨x, hx.le⟩ ⟨y, hy.le⟩) :
    G.weakDomainOf ψ x = G.weakDomainOf ψ y := by
  rw [weakDomainOf_of_neg hx, weakDomainOf_of_neg hy]
  congr 3
  exact ConnectedComponent.eq.mpr hxy

/-- Adjacent vertices where `ψ` has the same strict sign are assigned the same weak nodal
domain. -/
private theorem weakDomainOf_eq_of_adj_of_mul_pos {x y : V} (hxy : G.Adj x y)
    (h : 0 < ψ x * ψ y) : G.weakDomainOf ψ x = G.weakDomainOf ψ y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact weakDomainOf_eq_of_adj_of_nonneg hxy hx.le hy.le
  · exact weakDomainOf_eq_of_reachable_of_neg hx hy (induce_adj.mpr hxy).reachable

variable {M : Matrix V V ℝ} {θ : ℝ}

/-- Let `ψ` vanish at `z`, and let `x` be a neighbour of `z` where `ψ` is negative. A vertex `u`
with `M z u ≠ 0` and `ψ u ≠ 0`, for a generalized Laplacian `M`, is a neighbour of `z`, so it
carries the coefficient of `z` if `ψ u > 0` and that of `x` if `ψ u < 0`. -/
private theorem mul_domainCoeff_mul_eq (hM : G.IsGeneralizedLaplacian M)
    (α : G.WeakDomain ψ → ℝ) {z x : V} (hz : ψ z = 0) (hx : ψ x < 0) (hzx : G.Adj z x) (u : V) :
    M z u * (domainCoeff (G.weakDomainOf ψ) α u * ψ u) =
      domainCoeff (G.weakDomainOf ψ) α z * (M z u * ψ⁺ u) -
        domainCoeff (G.weakDomainOf ψ) α x * (M z u * ψ⁻ u) := by
  have hadj (hu : ψ u ≠ 0) (hMu : M z u ≠ 0) : G.Adj z u := by
    by_contra h
    exact hMu (hM.eq_zero_of_not_adj (fun hzu ↦ hu (hzu ▸ hz)) h)
  by_cases hMu : M z u = 0
  · simp [hMu]
  rw [Pi.posPart_apply, Pi.negPart_apply]
  rcases lt_trichotomy (ψ u) 0 with hu | hu | hu
  · -- Both `u` and `x` are joined to `z` inside `{ψ ≤ 0}`.
    have hzu : (G.induce {x | ψ x ≤ 0}).Adj ⟨z, hz.le⟩ ⟨u, hu.le⟩ :=
      induce_adj.mpr (hadj hu.ne hMu)
    have hzx' : (G.induce {x | ψ x ≤ 0}).Adj ⟨z, hz.le⟩ ⟨x, hx.le⟩ := induce_adj.mpr hzx
    rw [domainCoeff_congr α (weakDomainOf_eq_of_reachable_of_neg hu hx
      (hzu.reachable.symm.trans hzx'.reachable)), posPart_of_nonpos hu.le, negPart_of_nonpos hu.le]
    ring
  · simp [hu]
  · rw [domainCoeff_congr α (weakDomainOf_eq_of_adj_of_nonneg (hadj hu.ne' hMu) hz.ge hu.le),
      posPart_of_nonneg hu.le, negPart_of_nonneg hu.le]
    ring

/-- **Lemma 2 of Davies, Gladwell, Leydold and Stadler, for generalized Laplacians.** Let `a ψ`,
with `a` the coefficients of the weak nodal domains, be an eigenvector for `θ` of a generalized
Laplacian `M` like `ψ`. At a vertex `z` where `ψ` vanishes with a neighbour `x` where `ψ` is
negative, the coefficients agree. -/
private theorem domainCoeff_eq_of_adj_of_eq_zero [Fintype V] (hM : G.IsGeneralizedLaplacian M)
    (hψ : M *ᵥ ψ = θ • ψ) {α : G.WeakDomain ψ → ℝ}
    (hα : M *ᵥ domainSpan (G.weakDomainOf ψ) ψ α = θ • domainSpan (G.weakDomainOf ψ) ψ α)
    {z x : V} (hz : ψ z = 0) (hx : ψ x < 0) (hzx : G.Adj z x) :
    domainCoeff (G.weakDomainOf ψ) α z = domainCoeff (G.weakDomainOf ψ) α x := by
  set a := domainCoeff (G.weakDomainOf ψ) α
  -- Both `ψ` and `a ψ` vanish at `z`, so their images under `M` vanish at `z`.
  have h₁ : (M *ᵥ ψ⁺) z - (M *ᵥ ψ⁻) z = 0 := by
    rw [← Pi.sub_apply, ← mulVec_sub, posPart_sub_negPart, hψ, Pi.smul_apply, hz, smul_zero]
  have h₂ : a z * (M *ᵥ ψ⁺) z - a x * (M *ᵥ ψ⁻) z = 0 := by
    have h : (M *ᵥ (a * ψ)) z = 0 := by
      rw [← domainSpan_apply, hα, domainSpan_apply, Pi.smul_apply, Pi.mul_apply, hz, mul_zero,
        smul_zero]
    rw [← h]
    simp only [mulVec, dotProduct, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ ↦ (mul_domainCoeff_mul_eq hM α hz hx hzx u).symm
  -- The neighbours where `ψ` is negative, `x` among them, contribute a negative sum.
  have hneg : (M *ᵥ ψ⁻) z < 0 := by
    simp only [mulVec, dotProduct]
    refine sum_neg' (fun u _ ↦ ?_) ⟨x, mem_univ x, ?_⟩
    · rcases eq_or_ne z u with rfl | hu
      · simp [hz]
      · exact mul_nonpos_of_nonpos_of_nonneg (hM.apply_nonpos_of_ne hu) (negPart_nonneg ψ u)
    · exact mul_neg_of_neg_of_pos (hM.neg_of_adj hzx) (negPart_pos hx)
  have h : (a z - a x) * (M *ᵥ ψ⁻) z = 0 := by linear_combination h₂ - a z * h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hneg.ne)

/-- If `a ψ`, with `a` the coefficients of the weak nodal domains, is an eigenvector for `θ` of a
generalized Laplacian `M` like `ψ`, then `a` is constant along the edges of `G`. -/
private theorem domainCoeff_eq_of_adj [Fintype V] (hM : G.IsGeneralizedLaplacian M)
    (hψ : M *ᵥ ψ = θ • ψ) {α : G.WeakDomain ψ → ℝ}
    (hα : M *ᵥ domainSpan (G.weakDomainOf ψ) ψ α = θ • domainSpan (G.weakDomainOf ψ) ψ α)
    {x y : V} (hxy : G.Adj x y) :
    domainCoeff (G.weakDomainOf ψ) α x = domainCoeff (G.weakDomainOf ψ) α y := by
  set a := domainCoeff (G.weakDomainOf ψ) α
  have hform : (a * ψ) ⬝ᵥ (M *ᵥ (a * ψ)) = θ * ((a * ψ) ⬝ᵥ (a * ψ)) := by
    rw [← domainSpan_apply, hα, dotProduct_smul, smul_eq_mul]
  have hsame {x y : V} (hxy : G.Adj x y) (h : 0 < ψ x * ψ y) : a x = a y :=
    domainCoeff_congr α (weakDomainOf_eq_of_adj_of_mul_pos hxy h)
  have hmixed {x y : V} (hxy : G.Adj x y) (h : ψ x * ψ y < 0) : a x = a y :=
    hM.eq_of_adj_of_mul_neg hψ (fun _ _ ↦ hsame) hform hxy h
  rcases lt_or_ge (ψ x) 0 with hx | hx <;> rcases lt_or_ge (ψ y) 0 with hy | hy
  · exact hsame hxy (mul_pos_of_neg_of_neg hx hy)
  · rcases hy.eq_or_lt with hy | hy
    · exact (domainCoeff_eq_of_adj_of_eq_zero hM hψ hα hy.symm hx hxy.symm).symm
    · exact hmixed hxy (mul_neg_of_neg_of_pos hx hy)
  · rcases hx.eq_or_lt with hx | hx
    · exact domainCoeff_eq_of_adj_of_eq_zero hM hψ hα hx.symm hy hxy
    · exact hmixed hxy (mul_neg_of_pos_of_neg hx hy)
  · exact domainCoeff_congr α (weakDomainOf_eq_of_adj_of_nonneg hxy hx hy)

variable (G ψ) in
/-- The multiples of `ψ` by functions constant on the connected components of `G`. -/
private noncomputable def componentSpan : (G.ConnectedComponent → ℝ) →ₗ[ℝ] V → ℝ :=
  LinearMap.mulRight ℝ ψ ∘ₗ LinearMap.funLeft ℝ ℝ G.connectedComponentMk

private theorem componentSpan_apply (β : G.ConnectedComponent → ℝ) :
    G.componentSpan ψ β = (β ∘ G.connectedComponentMk) * ψ := by
  ext v
  rw [componentSpan, LinearMap.comp_apply, LinearMap.mulRight_apply, Pi.mul_apply, Pi.mul_apply,
    LinearMap.funLeft_apply, Function.comp_apply]

/-- If `a ψ`, with `a` the coefficients of the weak nodal domains, is an eigenvector for `θ` of a
generalized Laplacian `M` like `ψ`, then it is a multiple of `ψ` on each connected component. -/
private theorem domainSpan_mem_range_componentSpan [Fintype V]
    (hM : G.IsGeneralizedLaplacian M) (hψ : M *ᵥ ψ = θ • ψ) {α : G.WeakDomain ψ → ℝ}
    (hα : M *ᵥ domainSpan (G.weakDomainOf ψ) ψ α = θ • domainSpan (G.weakDomainOf ψ) ψ α) :
    domainSpan (G.weakDomainOf ψ) ψ α ∈ LinearMap.range (G.componentSpan ψ) := by
  -- The coefficients are constant along edges, so they descend to the connected components.
  refine ⟨ConnectedComponent.lift (domainCoeff (G.weakDomainOf ψ) α) fun _ _ p _ ↦
    Reachable.apply_eq_apply (fun _ _ ↦ domainCoeff_eq_of_adj hM hψ hα) p.reachable, ?_⟩
  ext v
  rw [componentSpan_apply, domainSpan_apply, Pi.mul_apply, Pi.mul_apply, Function.comp_apply,
    ConnectedComponent.lift_mk]

/-- **The weak nodal domain theorem for generalized Laplacians** (Davies, Gladwell, Leydold and
Stadler). If `M ψ = θ ψ` for a generalized Laplacian `M` of `G`, then the number of weak nodal
domains of `ψ` is at most the number of eigenvalues of `M` less than `θ`, counted with
multiplicity, plus the number of connected components of `G`. -/
theorem IsGeneralizedLaplacian.weakNodalDomainCount_le [Fintype V] [DecidableEq V]
    (hM : G.IsGeneralizedLaplacian M) (hψ : M *ᵥ ψ = θ • ψ) :
    G.weakNodalDomainCount ψ ≤
      #{i | hM.isHermitian.eigenvalues i < θ} + Nat.card G.ConnectedComponent := by
  classical
  have := Fintype.ofFinite (G.WeakDomain ψ)
  -- The span `W` of the restrictions of `ψ` to the weak nodal domains has the dimension of their
  -- number, and the form of `M` is at most `θ` times the squared norm on it.
  set W := LinearMap.range (domainSpan (G.weakDomainOf ψ) ψ)
  have h := hM.isHermitian.finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace
    (W := W) (θ := θ) (by
      rintro _ ⟨α, rfl⟩
      simpa only [star_trivial, RCLike.re_to_real, domainSpan_apply] using
        hM.mul_dotProduct_mulVec_mul_le hψ fun _ _ hxy hp ↦
          domainCoeff_congr α (weakDomainOf_eq_of_adj_of_mul_pos hxy hp))
  -- The eigenvectors for `θ` in `W` are multiples of `ψ` on each component of `G`.
  have hker : W ⊓ Module.End.eigenspace (toLin' M) (θ : ℝ) ≤
      LinearMap.range (G.componentSpan ψ) := by
    rintro _ ⟨⟨α, rfl⟩, hα⟩
    have hα := Module.End.mem_eigenspace_iff.mp hα
    rw [toLin'_apply', mulVecLin_apply] at hα
    exact domainSpan_mem_range_componentSpan hM hψ (by simpa using hα)
  have hc := (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le _)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hc
  rw [LinearMap.finrank_range_of_inj (domainSpan_injective exists_weakDomainOf_eq_some),
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, natCard_weakDomain,
    ← hM.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· < θ), Fintype.card_subtype] at h
  simp only [RCLike.ofReal_real_eq_id, id] at h
  omega

/-- **The weak nodal domain theorem** (Davies, Gladwell, Leydold and Stadler). If `L ψ = θ ψ`
for the Laplacian `L` of a connected graph `G`, then `ψ` has at most `1 + m` weak nodal domains,
where `m` is the number of Laplacian eigenvalues less than `θ`, counted with multiplicity. -/
theorem ncard_weakNodalDomains_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.Connected) (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) :
    {D | G.IsWeakNodalDomain ψ D}.ncard ≤ 1 + #{i | G.lapEigenvalues i < θ} := by
  by_cases hψ0 : ψ = 0
  · have h : {D | G.IsWeakNodalDomain ψ D}.ncard ≤ 1 := (Set.ncard_le_one).mpr fun D hD D' hD' ↦
      (hD.eq_univ_of_eq_zero hG hψ0).trans (hD'.eq_univ_of_eq_zero hG hψ0).symm
    omega
  have h := G.isGeneralizedLaplacian_lapMatrix.weakNodalDomainCount_le hψ
  rwa [← ncard_weakNodalDomains_eq_weakNodalDomainCount hG hψ0,
    card_connectedComponent_eq_one_iff.mpr hG, ← Fintype.card_subtype,
    IsHermitian.card_eigenvalues_eq_card_eigenvalues₀ _ (· < θ), ← lapEigenvalues_def,
    add_comm] at h

end Weak

end SimpleGraph
