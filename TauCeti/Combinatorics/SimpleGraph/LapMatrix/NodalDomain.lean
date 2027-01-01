/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Generalized
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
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

A *weak nodal domain* of `ψ` is a vertex set that is maximal among the sets inducing a connected
subgraph on which `ψ x ψ y ≥ 0` for all `x` and `y` (`SimpleGraph.IsWeakNodalDomain`). Two distinct
weak nodal domains meet only at vertices where `ψ` vanishes. `SimpleGraph.weakNodalDomainCount`
counts the components of the subgraph induced on `{ψ ≥ 0}` that contain a vertex where `ψ` is
positive and the components of the subgraph induced on `{ψ ≤ 0}` that contain a vertex where `ψ` is
negative. On a finite graph these are the weak nodal domains of `ψ` that contain a vertex where `ψ`
does not vanish (`SimpleGraph.weakNodalDomainCount_eq_ncard`), and if the graph is connected and
`ψ ≠ 0` they are all the weak nodal domains
(`SimpleGraph.weakNodalDomainCount_eq_ncard_of_connected`).

The weak nodal domain theorem of Davies, Gladwell, Leydold and Stadler says that if `M ψ = θ ψ` for
a generalized Laplacian `M` of `G`, then this count is at most `m + c`, where `m` is the number of
eigenvalues of `M` less than `θ`, counted with multiplicity, and `c` is the number of connected
components of `G` (`SimpleGraph.IsGeneralizedLaplacian.weakNodalDomainCount_le`). Neither
connectedness of `G` nor `ψ ≠ 0` is needed. For the Laplacian of a connected graph it bounds the
number of weak nodal domains by `1 + m` (`SimpleGraph.ncard_weakNodalDomains_le`). The term `c`
cannot be replaced by `1` in general: on two disjoint copies of `K₂`, the vector
`(1, -1, 1, -1)` is an eigenvector of the Laplacian for `2` with four weak nodal domains, while only
two eigenvalues are less than `2`.

The restrictions of `ψ` to its weak nodal domains span a space `W` whose dimension is at least the
count, and as for strong nodal domains the form of `M` is at most `θ` times the squared norm on `W`.
Hence the dimension of `W` is at most `m` plus the dimension of the eigenvectors for `θ` in `W`
(`Matrix.IsHermitian.finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace`). An eigenvector
for `θ` in `W` is a product `a ψ`. At each vertex `x`, choose a weak nodal domain containing `x`
and let `a x` be its coefficient, even when `ψ x = 0`. Since the form at `a ψ` equals `θ ‖a ψ‖²`,
`a` agrees at the ends of every edge along which `ψ` does not vanish
(`SimpleGraph.IsGeneralizedLaplacian.eq_of_adj_of_dotProduct_mulVec_mul_eq`). Two distinct weak
nodal domains that meet share a zero vertex `z` with a neighbour where `ψ` does not vanish.
Comparing the eigenvector equations for `ψ` and `a ψ` at this `z` shows that the two domains
carry the same coefficient (Lemma 2 of Davies, Gladwell, Leydold and Stadler). So `a` is constant
on every connected component of `G`, and the eigenvectors for `θ` in `W` form a space of dimension
at most `c`.

## References

* E. B. Davies, G. M. L. Gladwell, J. Leydold and P. F. Stadler, *Discrete nodal domain
  theorems*, Linear Algebra Appl. 336 (2001), 51–60, Definition 1, Theorem 2 and Lemmas 1 and 2,
  numbered as in the preprint of Davies, Leydold and Stadler,
  [arXiv:math/0009120v1](https://arxiv.org/abs/math/0009120v1).
* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Definitions 3.2.1 and 3.2.3 and Theorem 3.3.5.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §5.3
  (the count of weak nodal domains, and the bound for graphs that need not be connected).
* M. Fiedler, *A property of eigenvectors of nonnegative symmetric matrices and its application
  to graph theory*, Czechoslovak Math. J. 25 (1975), 619–633.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Theorem 24.5.1
  (stated for `t ≤ 0` and connected graphs, and proved there only for `t = 0`, by a block argument
  with Perron–Frobenius theory, which the strict inequality above replaces).
* The definition of `SimpleGraph.weakNodalDomainCount` also appears in B. Braams, `lean-ASGT`,
  `ASGT/LaplacianSpectra/NodalDomains.lean` (<https://github.com/bjbraams/lean-ASGT>).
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

/-- For finite graphs, the number of **weak nodal domains** of `f` is the sum of the counts of
the connected components of the subgraph induced on `{x | 0 ≤ f x}` that contain
a vertex where `f` is positive, and those of the subgraph induced on
`{x | f x ≤ 0}` that contain a vertex where `f` is negative. Components on which `f` vanishes are
not counted. In general, `Nat.card` counts the two families separately, so an infinite family
contributes zero regardless of the size of the other family. -/
noncomputable def weakNodalDomainCount (f : V → ℝ) : ℕ :=
  Nat.card {c : (G.induce {x | 0 ≤ f x}).ConnectedComponent //
      ∃ x : {x | 0 ≤ f x}, (G.induce {x | 0 ≤ f x}).connectedComponentMk x = c ∧ 0 < f x} +
    Nat.card {c : (G.induce {x | f x ≤ 0}).ConnectedComponent //
      ∃ x : {x | f x ≤ 0}, (G.induce {x | f x ≤ 0}).connectedComponentMk x = c ∧ f x < 0}

theorem weakNodalDomainCount_def (f : V → ℝ) :
    G.weakNodalDomainCount f =
      Nat.card {c : (G.induce {x | 0 ≤ f x}).ConnectedComponent //
        ∃ x : {x | 0 ≤ f x}, (G.induce {x | 0 ≤ f x}).connectedComponentMk x = c ∧ 0 < f x} +
      Nat.card {c : (G.induce {x | f x ≤ 0}).ConnectedComponent //
        ∃ x : {x | f x ≤ 0}, (G.induce {x | f x ≤ 0}).connectedComponentMk x = c ∧ f x < 0} :=
  (rfl)

/-- For the zero function the count is `0`: no component contains a vertex where it is nonzero. -/
@[simp]
theorem weakNodalDomainCount_zero : G.weakNodalDomainCount 0 = 0 := by
  simp [weakNodalDomainCount_def]

/-- Negation exchanges the positive and the negative weak nodal domains. -/
@[simp]
theorem weakNodalDomainCount_neg (f : V → ℝ) :
    G.weakNodalDomainCount (-f) = G.weakNodalDomainCount f := by
  rw [weakNodalDomainCount_def, weakNodalDomainCount_def, add_comm,
    show {x | 0 ≤ (-f) x} = {x | f x ≤ 0} by ext; simp,
    show {x | (-f) x ≤ 0} = {x | 0 ≤ f x} by ext; simp]
  simp only [Pi.neg_apply, Left.neg_pos_iff, Left.neg_neg_iff]

/-- The strong nodal domains of `ψ`: the components of the subgraphs induced on `{ψ > 0}` and on
`{ψ < 0}`. -/
private abbrev StrongNodalDomain (ψ : V → ℝ) : Type _ :=
  (G.induce {v | 0 < ψ v}).ConnectedComponent ⊕ (G.induce {v | ψ v < 0}).ConnectedComponent

/-- The coefficient vector that is `α d` on the strong nodal domain `d` and `0` where `ψ`
vanishes. -/
private noncomputable def domainCoeff (ψ : V → ℝ) (α : G.StrongNodalDomain ψ → ℝ) (v : V) : ℝ :=
  if h : 0 < ψ v then α (.inl ((G.induce _).connectedComponentMk ⟨v, h⟩))
  else if h' : ψ v < 0 then α (.inr ((G.induce _).connectedComponentMk ⟨v, h'⟩))
  else 0

/-- Where `ψ` is positive, the coefficient is that of the positive domain of the vertex. -/
private theorem domainCoeff_of_pos {ψ : V → ℝ} (α : G.StrongNodalDomain ψ → ℝ) {v : V}
    (h : 0 < ψ v) :
    G.domainCoeff ψ α v = α (.inl ((G.induce _).connectedComponentMk ⟨v, h⟩)) :=
  dite_eq_left h

/-- Where `ψ` is negative, the coefficient is that of the negative domain of the vertex. -/
private theorem domainCoeff_of_neg {ψ : V → ℝ} (α : G.StrongNodalDomain ψ → ℝ) {v : V}
    (h : ψ v < 0) :
    G.domainCoeff ψ α v = α (.inr ((G.induce _).connectedComponentMk ⟨v, h⟩)) :=
  (dite_eq_right h.not_gt).trans (dite_eq_left h)

/-- The span of the restrictions of `ψ` to its strong nodal domains, as the image of the
coefficients of the domains. -/
private noncomputable def domainSpan (ψ : V → ℝ) : (G.StrongNodalDomain ψ → ℝ) →ₗ[ℝ] V → ℝ where
  toFun α := G.domainCoeff ψ α * ψ
  map_add' α β := by
    ext v
    simp only [domainCoeff, Pi.add_apply, Pi.mul_apply]
    split_ifs <;> ring
  map_smul' c α := by
    ext v
    simp only [domainCoeff, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private theorem domainSpan_apply (ψ : V → ℝ) (α : G.StrongNodalDomain ψ → ℝ) :
    G.domainSpan ψ α = G.domainCoeff ψ α * ψ := (rfl)

/-- Adjacent vertices at which `ψ` has the same strict sign lie in one strong nodal domain, so
every coefficient vector takes the same value at them. -/
private theorem domainCoeff_eq_of_adj {ψ : V → ℝ} (α : G.StrongNodalDomain ψ → ℝ) {x y : V}
    (hxy : G.Adj x y) (hψ : 0 < ψ x * ψ y) : G.domainCoeff ψ α x = G.domainCoeff ψ α y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hψ with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hc : (G.induce {v | 0 < ψ v}).connectedComponentMk ⟨x, hx⟩ =
        (G.induce _).connectedComponentMk ⟨y, hy⟩ :=
      ConnectedComponent.eq.mpr (induce_adj.mpr hxy).reachable
    rw [domainCoeff_of_pos G α hx, domainCoeff_of_pos G α hy, hc]
  · have hc : (G.induce {v | ψ v < 0}).connectedComponentMk ⟨x, hx⟩ =
        (G.induce _).connectedComponentMk ⟨y, hy⟩ :=
      ConnectedComponent.eq.mpr (induce_adj.mpr hxy).reachable
    rw [domainCoeff_of_neg G α hx, domainCoeff_of_neg G α hy, hc]

/-- A strong nodal domain contains a vertex where `ψ` does not vanish, so the coefficients are
determined by the vector they span. -/
private theorem domainSpan_injective (ψ : V → ℝ) : Function.Injective (G.domainSpan ψ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro α hα
  ext d
  have h (v : V) : G.domainCoeff ψ α v * ψ v = 0 := by
    simpa only [domainSpan_apply, Pi.mul_apply, Pi.zero_apply] using congrFun hα v
  rcases d with c | c
  · obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep
    have hv : 0 < ψ v := hv
    have h := h v
    rw [domainCoeff_of_pos G α hv] at h
    exact (mul_eq_zero.mp h).resolve_right hv.ne'
  · obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep
    have hv : ψ v < 0 := hv
    have h := h v
    rw [domainCoeff_of_neg G α hv] at h
    exact (mul_eq_zero.mp h).resolve_right hv.ne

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
    (W := LinearMap.range (G.domainSpan ψ)) (θ := θ) ?_
  · rw [strongNodalDomainCount_def]
    rwa [LinearMap.finrank_range_of_inj (G.domainSpan_injective ψ),
      Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_sum,
      ← hM.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· ≤ θ), Fintype.card_subtype] at h
  · rintro _ ⟨α, rfl⟩
    simpa only [star_trivial, RCLike.re_to_real, domainSpan_apply] using
      hM.mul_dotProduct_mulVec_mul_le hψ fun _ _ hxy hp ↦ G.domainCoeff_eq_of_adj α hxy hp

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

/-- A function and its negative have the same weak nodal domains. -/
@[simp]
theorem isWeakNodalDomain_neg : G.IsWeakNodalDomain (-ψ) D ↔ G.IsWeakNodalDomain ψ D := by
  simp only [IsWeakNodalDomain, Pi.neg_apply, neg_mul_neg]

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

/-- If two distinct weak nodal domains of a function meet, then each contains a vertex where the
function does not vanish. -/
theorem IsWeakNodalDomain.exists_ne_zero_of_ne (hD : G.IsWeakNodalDomain ψ D)
    (hD' : G.IsWeakNodalDomain ψ D') (hDD' : D ≠ D') (h : (D ∩ D').Nonempty) :
    ∃ x ∈ D, ψ x ≠ 0 := by
  by_contra! hD0
  -- Otherwise `ψ` does not change sign on `D ∪ D'`, so each of the two sets contains the other.
  have hsgn : ∀ x ∈ D ∪ D', ∀ y ∈ D ∪ D', 0 ≤ ψ x * ψ y := by
    rintro x (hx | hx) y (hy | hy)
    · rw [hD0 x hx, zero_mul]
    · rw [hD0 x hx, zero_mul]
    · rw [hD0 y hy, mul_zero]
    · exact hD'.mul_nonneg_of_mem hx hy
  exact hDD' ((hD'.subset_of_connected hD.connected (Set.inter_comm D D' ▸ h)
    (Set.union_comm D D' ▸ hsgn)).antisymm (hD.subset_of_connected hD'.connected h hsgn))

/-- If two distinct weak nodal domains `D` and `D'` meet, then some vertex of `D ∩ D'` has a
neighbour in `D` where `ψ` does not vanish. -/
private theorem IsWeakNodalDomain.exists_adj_ne_zero_of_ne (hD : G.IsWeakNodalDomain ψ D)
    (hD' : G.IsWeakNodalDomain ψ D') (hDD' : D ≠ D') (h : (D ∩ D').Nonempty) :
    ∃ z ∈ D ∩ D', ∃ w ∈ D, G.Adj z w ∧ ψ w ≠ 0 := by
  obtain ⟨v, hvD, hvD'⟩ := h
  -- `ψ` vanishes at `v`. A walk in `D` from `v` to a vertex `p` with `ψ p ≠ 0` leaves the vertices
  -- of `D'` where `ψ` vanishes along an edge `zw`; if `ψ w` were `0`, then `w` would lie in `D'`.
  have hv : ψ v = 0 := by_contra fun h ↦ hDD' (hD.eq_of_mem hD' hvD hvD' h)
  obtain ⟨p, hpD, hp⟩ := hD.exists_ne_zero_of_ne hD' hDD' ⟨v, hvD, hvD'⟩
  obtain ⟨d, -, ⟨-, hzD'⟩, hd₂⟩ := (hD.connected.preconnected ⟨v, hvD⟩ ⟨p, hpD⟩).some
    |>.exists_boundary_dart {x | ψ x = 0 ∧ x.val ∈ D'} ⟨hv, hvD'⟩ fun h ↦ hp h.1
  have hzw : G.Adj d.fst d.snd := induce_adj.mp d.adj
  exact ⟨d.fst, ⟨d.fst.property, hzD'⟩, d.snd, d.snd.property, hzw, fun hw ↦
    hd₂ ⟨hw, hD'.mem_of_adj hzD' hzw fun x _ ↦ by rw [hw, mul_zero]⟩⟩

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

/-- The weak nodal domains of `ψ` that contain a vertex where `ψ` is positive are the components of
the subgraph induced on `{x | 0 ≤ ψ x}` that contain such a vertex. -/
theorem isWeakNodalDomain_and_exists_pos_iff :
    (G.IsWeakNodalDomain ψ D ∧ ∃ x ∈ D, 0 < ψ x) ↔
      G.IsFlap {x | ψ x < 0} D ∧ ∃ x ∈ D, 0 < ψ x := by
  refine and_congr_left fun ⟨x, hx, hψx⟩ ↦ ?_
  -- On a set containing `x`, not changing sign means being nonnegative.
  have h {T : Set V} (hT : x ∈ T) :
      (∀ y ∈ T, ∀ z ∈ T, 0 ≤ ψ y * ψ z) ↔ Disjoint {x | ψ x < 0} T := by
    simp only [Set.disjoint_right, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h y hy ↦ nonneg_of_mul_nonneg_left (h y hy x hT) hψx,
      fun h y hy z hz ↦ mul_nonneg (h hy) (h hz)⟩
  rw [isFlap_iff_maximal, IsWeakNodalDomain]
  constructor
  · rintro ⟨⟨hconn, hsgn⟩, hmax⟩
    exact ⟨⟨(h hx).mp hsgn, hconn⟩, fun T ⟨hT, hTconn⟩ hDT ↦
      hmax ⟨hTconn, (h (hDT hx)).mpr hT⟩ hDT⟩
  · rintro ⟨⟨hsgn, hconn⟩, hmax⟩
    exact ⟨⟨hconn, (h hx).mpr hsgn⟩, fun T ⟨hTconn, hT⟩ hDT ↦
      hmax ⟨(h (hDT hx)).mp hT, hTconn⟩ hDT⟩

/-- The weak nodal domains of `ψ` that contain a vertex where `ψ` is positive are counted by the
first summand of `weakNodalDomainCount`. -/
private theorem natCard_eq_ncard_isWeakNodalDomain_pos (ψ : V → ℝ) :
    Nat.card {c : (G.induce {x | 0 ≤ ψ x}).ConnectedComponent //
      ∃ x : {x | 0 ≤ ψ x}, (G.induce {x | 0 ≤ ψ x}).connectedComponentMk x = c ∧ 0 < ψ x} =
      {D | G.IsWeakNodalDomain ψ D ∧ ∃ x ∈ D, 0 < ψ x}.ncard := by
  simp only [isWeakNodalDomain_and_exists_pos_iff]
  rw [← natCard_connectedComponent_exists_eq_ncard_isFlap,
    show {x | ψ x < 0}ᶜ = {x | 0 ≤ ψ x} by ext; simp]

variable (G ψ) in
/-- **The count of weak nodal domains.** On a finite graph, `G.weakNodalDomainCount ψ` is the number
of weak nodal domains of `ψ` that contain a vertex where `ψ` does not vanish. -/
theorem weakNodalDomainCount_eq_ncard [Finite V] :
    G.weakNodalDomainCount ψ = {D | G.IsWeakNodalDomain ψ D ∧ ∃ x ∈ D, ψ x ≠ 0}.ncard := by
  have hneg := natCard_eq_ncard_isWeakNodalDomain_pos (G := G) (-ψ)
  simp only [isWeakNodalDomain_neg] at hneg
  rw [show {x | 0 ≤ (-ψ) x} = {x | ψ x ≤ 0} by ext; simp] at hneg
  simp only [Pi.neg_apply, Left.neg_pos_iff] at hneg
  rw [weakNodalDomainCount_def, natCard_eq_ncard_isWeakNodalDomain_pos, hneg,
    ← Set.ncard_union_eq]
  · congr 1
    ext D
    simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left, ← exists_or, ne_iff_lt_or_gt,
      or_comm]
  · rw [Set.disjoint_left]
    rintro D ⟨hD, x, hx, hψx⟩ ⟨-, y, hy, hψy⟩
    exact (mul_neg_of_pos_of_neg hψx hψy).not_ge (hD.mul_nonneg_of_mem hx hy)

/-- On a finite connected graph, `G.weakNodalDomainCount ψ` is the number of weak nodal domains of a
nonzero `ψ`. -/
theorem weakNodalDomainCount_eq_ncard_of_connected [Finite V] (hG : G.Connected) (hψ : ψ ≠ 0) :
    G.weakNodalDomainCount ψ = {D | G.IsWeakNodalDomain ψ D}.ncard := by
  rw [weakNodalDomainCount_eq_ncard]
  congr 1
  ext D
  exact and_iff_left_of_imp fun hD ↦ hD.exists_ne_zero hG hψ

variable (G ψ) in
/-- The weak nodal domains of `ψ`. -/
private abbrev WeakNodalDomain : Type _ := {D : Set V | G.IsWeakNodalDomain ψ D}

variable (G ψ) in
/-- A choice of a weak nodal domain containing a vertex. -/
private noncomputable def weakDomainOf (v : V) : G.WeakNodalDomain ψ :=
  ⟨_, (G.exists_isWeakNodalDomain_mem ψ v).choose_spec.1⟩

private theorem mem_weakDomainOf (v : V) : v ∈ (G.weakDomainOf ψ v : Set V) :=
  (G.exists_isWeakNodalDomain_mem ψ v).choose_spec.2

/-- A vertex where `ψ` does not vanish lies in only one weak nodal domain. -/
private theorem weakDomainOf_eq {D : G.WeakNodalDomain ψ} {v : V} (hv : v ∈ (D : Set V))
    (hψv : ψ v ≠ 0) : G.weakDomainOf ψ v = D :=
  Subtype.ext ((G.weakDomainOf ψ v).property.eq_of_mem D.property (mem_weakDomainOf v) hv hψv)

/-- Adjacent vertices where `ψ` has the same strict sign lie in one weak nodal domain. -/
private theorem weakDomainOf_eq_of_adj {x y : V} (hxy : G.Adj x y) (hψ : 0 < ψ x * ψ y) :
    G.weakDomainOf ψ x = G.weakDomainOf ψ y := by
  have hy := (G.weakDomainOf ψ x).property.mem_of_adj (mem_weakDomainOf x) hxy fun z hz ↦
    TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg
      ((G.weakDomainOf ψ x).property.mul_nonneg_of_mem hz (mem_weakDomainOf x)) hψ.le
      (left_ne_zero_of_mul hψ.ne')
  exact (weakDomainOf_eq hy (right_ne_zero_of_mul hψ.ne')).symm

variable (G ψ) in
/-- The span of the restrictions of `ψ` to its weak nodal domains, as the image of the
coefficients of the domains: the vector `a ψ`, where `a` is the coefficient of the chosen weak
nodal domain of each vertex. Where `ψ` does not vanish, the choice is forced. -/
private noncomputable def weakDomainSpan : (G.WeakNodalDomain ψ → ℝ) →ₗ[ℝ] V → ℝ :=
  LinearMap.mulRight ℝ ψ ∘ₗ LinearMap.funLeft ℝ ℝ (G.weakDomainOf ψ)

private theorem weakDomainSpan_apply (α : G.WeakNodalDomain ψ → ℝ) :
    G.weakDomainSpan ψ α = (α ∘ G.weakDomainOf ψ) * ψ := (rfl)

/-- The span of the restrictions of `ψ` to its weak nodal domains has at least the dimension
`G.weakNodalDomainCount ψ`: a weak nodal domain containing a vertex where `ψ` does not vanish has a
coefficient that is determined by the vector. -/
private theorem weakNodalDomainCount_le_finrank [Finite V] :
    G.weakNodalDomainCount ψ ≤ Module.finrank ℝ (LinearMap.range (G.weakDomainSpan ψ)) := by
  let ι := {D | G.IsWeakNodalDomain ψ D ∧ ∃ x ∈ D, ψ x ≠ 0}
  have := Fintype.ofFinite ι
  let e : ι → G.WeakNodalDomain ψ := fun D ↦ ⟨D, D.property.1⟩
  have he : Function.Injective e := fun D D' h ↦
    Subtype.ext (congrArg (fun E : G.WeakNodalDomain ψ ↦ (E : Set V)) h)
  let T := G.weakDomainSpan ψ ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ e
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro α hα
    ext D
    obtain ⟨x, hx, hψx⟩ := D.property.2
    have h := congrFun hα x
    simp only [T, LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply,
      weakDomainSpan_apply, Pi.mul_apply, Function.comp_apply,
      weakDomainOf_eq (D := e D) hx hψx, he.extend_apply, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hψx
  calc G.weakNodalDomainCount ψ = Module.finrank ℝ (LinearMap.range T) := by
        rw [LinearMap.finrank_range_of_inj hT, Module.finrank_fintype_fun_eq_card,
          weakNodalDomainCount_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    _ ≤ _ := Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

variable [Fintype V] {M : Matrix V V ℝ} {θ : ℝ}

/-- **Lemma 2 of Davies, Gladwell, Leydold and Stadler.** If `a ψ`, with `a` the coefficients of the
weak nodal domains of `ψ`, is an eigenvector for `θ` like `ψ`, then two weak nodal domains that meet
carry the same coefficient. -/
private theorem eq_of_mem_of_mem (hM : G.IsGeneralizedLaplacian M) (hψ : M *ᵥ ψ = θ • ψ)
    {α : G.WeakNodalDomain ψ → ℝ}
    (hα : M *ᵥ G.weakDomainSpan ψ α = θ • G.weakDomainSpan ψ α)
    {D D' : G.WeakNodalDomain ψ} {v : V} (hvD : v ∈ (D : Set V)) (hvD' : v ∈ (D' : Set V)) :
    α D = α D' := by
  rcases eq_or_ne D D' with rfl | hne
  · rfl
  have hDD' := Subtype.coe_injective.ne hne
  obtain ⟨z, ⟨hzD, hzD'⟩, w, hwD, hzw, hw⟩ :=
    D.property.exists_adj_ne_zero_of_ne D'.property hDD' ⟨v, hvD, hvD'⟩
  have hz : ψ z = 0 := by_contra fun h ↦ hDD' (D.property.eq_of_mem D'.property hzD hzD' h)
  have hD' : ∀ x ∈ (D' : Set V), ψ x * ψ w ≤ 0 := fun _ hx ↦
    D.property.mul_nonpos_of_ne D'.property hDD' hzD hzD' hwD hx
  -- Each neighbour `u` of `z` with `ψ u ≠ 0` lies in `D` or in `D'`, by the sign of `ψ u`.
  have hterm (u : V) : M z u * ((α ∘ G.weakDomainOf ψ) u * ψ u) =
      α D' * (M z u * ψ u) + (α D - α D') * (if 0 < ψ u * ψ w then M z u * ψ u else 0) := by
    by_cases hzu : G.Adj z u
    · rcases lt_trichotomy (ψ u * ψ w) 0 with h | h | h
      · have huD' := D'.property.mem_of_adj hzD' hzu fun x hx ↦
          TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (b := -ψ w) (by linarith [hD' x hx])
            (by linarith) (neg_ne_zero.mpr hw)
        simp only [Function.comp_apply, weakDomainOf_eq huD' (left_ne_zero_of_mul h.ne),
          h.not_gt, ↓reduceIte, mul_zero, add_zero]
        ring
      · simp [(mul_eq_zero.mp h).resolve_right hw]
      · have huD := D.property.mem_of_adj hzD hzu fun x hx ↦
          TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (D.property.mul_nonneg_of_mem hx hwD)
            (mul_comm (ψ u) (ψ w) ▸ h.le) hw
        simp only [Function.comp_apply, weakDomainOf_eq huD (left_ne_zero_of_mul h.ne'), h,
          ↓reduceIte]
        ring
    · by_cases hzu' : z = u
      · simp [← hzu', hz]
      · simp [hM.eq_zero_of_not_adj hzu' hzu]
  -- Both `M ψ` and `M (a ψ)` vanish at `z`, like `ψ` and `a ψ`.
  have hψz : ∑ u, M z u * ψ u = 0 := by
    simpa [mulVec, dotProduct, hz] using congrFun hψ z
  have hsum : ∑ u, M z u * ((α ∘ G.weakDomainOf ψ) u * ψ u) = 0 := by
    simpa [weakDomainSpan_apply, mulVec, dotProduct, hz] using congrFun hα z
  rw [sum_congr rfl fun u _ ↦ hterm u, sum_add_distrib, ← mul_sum, hψz, mul_zero, zero_add,
    ← mul_sum] at hsum
  -- The neighbours where `ψ` has the sign of `ψ w`, `w` among them, contribute a nonzero sum.
  have hneg : (∑ u, if 0 < ψ u * ψ w then M z u * ψ u else 0) * ψ w < 0 := by
    rw [sum_mul]
    refine sum_neg' (fun u _ ↦ ?_) ⟨w, mem_univ w, ?_⟩
    · split_ifs with h
      · rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg
          (hM.apply_nonpos_of_ne fun hzu ↦ by simp [← hzu, hz] at h) h.le
      · rw [zero_mul]
    · rw [ite_eq_left (mul_self_pos.mpr hw), mul_assoc]
      exact mul_neg_of_neg_of_pos (hM.neg_of_adj hzw) (mul_self_pos.mpr hw)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right (left_ne_zero_of_mul hneg.ne))

/-- If `a ψ`, with `a` the coefficients of the weak nodal domains of `ψ`, is an eigenvector for `θ`
like `ψ`, then `a` takes equal values at adjacent vertices. -/
private theorem comp_weakDomainOf_eq_of_adj (hM : G.IsGeneralizedLaplacian M)
    (hψ : M *ᵥ ψ = θ • ψ) {α : G.WeakNodalDomain ψ → ℝ}
    (hα : M *ᵥ G.weakDomainSpan ψ α = θ • G.weakDomainSpan ψ α) ⦃x y : V⦄ (hxy : G.Adj x y) :
    (α ∘ G.weakDomainOf ψ) x = (α ∘ G.weakDomainOf ψ) y := by
  -- If one end, say `x`, has `ψ x = 0`, then `x` also lies in the weak nodal domain chosen for `y`.
  by_cases hx : ψ x = 0
  · exact eq_of_mem_of_mem hM hψ hα (mem_weakDomainOf x)
      ((G.weakDomainOf ψ y).property.mem_of_adj (mem_weakDomainOf y) hxy.symm fun z _ ↦ by
        rw [hx, mul_zero])
  by_cases hy : ψ y = 0
  · exact eq_of_mem_of_mem hM hψ hα
      ((G.weakDomainOf ψ x).property.mem_of_adj (mem_weakDomainOf x) hxy fun z _ ↦ by
        rw [hy, mul_zero]) (mem_weakDomainOf y)
  refine hM.eq_of_adj_of_dotProduct_mulVec_mul_eq hψ (fun x y hxy hp ↦ ?_) hxy ?_ hx hy
  · simp only [Function.comp_apply, weakDomainOf_eq_of_adj hxy hp]
  · rw [← weakDomainSpan_apply, hα, dotProduct_smul, smul_eq_mul]

/-- The eigenvectors for `θ` in the span of the restrictions of an eigenvector `ψ` for `θ` to its
weak nodal domains form a space of dimension at most the number of connected components. -/
private theorem finrank_range_weakDomainSpan_inf_eigenspace_le [DecidableEq V]
    (hM : G.IsGeneralizedLaplacian M) (hψ : M *ᵥ ψ = θ • ψ) :
    Module.finrank ℝ ↥(LinearMap.range (G.weakDomainSpan ψ) ⊓
      Module.End.eigenspace (toLin' M) θ) ≤ Nat.card G.ConnectedComponent := by
  have := Fintype.ofFinite G.ConnectedComponent
  -- These eigenvectors are the products `b ψ` with `b` constant on every connected component.
  let S : (G.ConnectedComponent → ℝ) →ₗ[ℝ] V → ℝ :=
    LinearMap.mulRight ℝ ψ ∘ₗ LinearMap.funLeft ℝ ℝ G.connectedComponentMk
  have hS : LinearMap.range (G.weakDomainSpan ψ) ⊓ Module.End.eigenspace (toLin' M) θ ≤
      LinearMap.range S := by
    rintro _ ⟨⟨α, rfl⟩, hα⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply] at hα
    let b := (ConnectedComponent.funEquiv G ℝ).symm
      ⟨α ∘ G.weakDomainOf ψ, comp_weakDomainOf_eq_of_adj hM hψ hα⟩
    refine ⟨b, funext fun v ↦ ?_⟩
    simp only [S, b, weakDomainSpan_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      Pi.mul_apply, LinearMap.funLeft_apply, ConnectedComponent.funEquiv_symm_apply_mk]
  calc _ ≤ Module.finrank ℝ (LinearMap.range S) := Submodule.finrank_mono hS
    _ ≤ Module.finrank ℝ (G.ConnectedComponent → ℝ) := LinearMap.finrank_range_le S
    _ = _ := by rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

variable [DecidableEq V]

/-- **The weak nodal domain theorem for generalized Laplacians** (Davies, Gladwell, Leydold and
Stadler). If `M ψ = θ ψ` for a generalized Laplacian `M` of `G`, then the number of weak nodal
domains of `ψ` that contain a vertex where `ψ` does not vanish is at most the number of eigenvalues
of `M` less than `θ`, counted with multiplicity, plus the number of connected components of `G`. -/
theorem IsGeneralizedLaplacian.weakNodalDomainCount_le (hM : G.IsGeneralizedLaplacian M)
    (hψ : M *ᵥ ψ = θ • ψ) :
    G.weakNodalDomainCount ψ ≤
      #{i | hM.isHermitian.eigenvalues i < θ} + Nat.card G.ConnectedComponent := by
  -- On the span of the restrictions of `ψ` to its weak nodal domains the form of `M` is at most
  -- `θ` times the squared norm.
  have h := hM.isHermitian.finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace
    (W := LinearMap.range (G.weakDomainSpan ψ)) (θ := θ) (by
      rintro _ ⟨α, rfl⟩
      simpa only [star_trivial, RCLike.re_to_real, weakDomainSpan_apply] using
        hM.mul_dotProduct_mulVec_mul_le hψ fun _ _ hxy hp ↦ by
          simp only [Function.comp_apply, weakDomainOf_eq_of_adj hxy hp])
  rw [← hM.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· < θ), Fintype.card_subtype] at h
  exact weakNodalDomainCount_le_finrank.trans
    (h.trans (Nat.add_le_add_left (finrank_range_weakDomainSpan_inf_eigenspace_le hM hψ) _))

/-- **The weak nodal domain theorem** (Davies, Gladwell, Leydold and Stadler). If `L ψ = θ ψ`
for the Laplacian `L` of a connected graph `G`, then `ψ` has at most `1 + m` weak nodal domains,
where `m` is the number of Laplacian eigenvalues less than `θ`, counted with multiplicity. -/
theorem ncard_weakNodalDomains_le [DecidableRel G.Adj] (hG : G.Connected)
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) :
    {D | G.IsWeakNodalDomain ψ D}.ncard ≤ 1 + #{i | G.lapEigenvalues i < θ} := by
  by_cases hψ0 : ψ = 0
  · have h : {D | G.IsWeakNodalDomain ψ D}.ncard ≤ 1 := (Set.ncard_le_one).mpr fun D hD D' hD' ↦
      (hD.eq_univ_of_eq_zero hG hψ0).trans (hD'.eq_univ_of_eq_zero hG hψ0).symm
    omega
  have h := G.isGeneralizedLaplacian_lapMatrix.weakNodalDomainCount_le hψ
  have := hG.preconnected.subsingleton_connectedComponent
  have := hG.nonempty
  rwa [weakNodalDomainCount_eq_ncard_of_connected hG hψ0, Nat.card_unique, add_comm,
    ← Fintype.card_subtype, IsHermitian.card_eigenvalues_eq_card_eigenvalues₀ _ (· < θ),
    ← lapEigenvalues_def] at h

end Weak

end SimpleGraph
