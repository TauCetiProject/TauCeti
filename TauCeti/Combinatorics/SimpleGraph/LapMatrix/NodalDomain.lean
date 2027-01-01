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
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Nodal domain theorems for graph Laplacians

This file proves three bounds on the number of nodal domains of an eigenvector of the Laplacian
of a finite simple graph: the strong and the weak nodal domain theorems of Davies, Gladwell,
Leydold and Stadler, and Fiedler's nodal domain theorem. The strong nodal domain theorem is proved
for every generalized Laplacian of the graph.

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
subgraph on which `ψ x ψ y ≥ 0` for all `x` and `y` (`SimpleGraph.IsWeakNodalDomain`). Two
distinct weak nodal domains meet only at vertices where `ψ` vanishes, and on a connected graph
every weak nodal domain of a nonzero `ψ` contains a vertex where `ψ` does not vanish. The weak
nodal domain theorem
of Davies, Gladwell, Leydold and Stadler says that if `L ψ = θ ψ` on a connected graph, then `ψ`
has at most `1 + m` weak nodal domains, where `m` is the number of Laplacian eigenvalues less than
`θ`, counted with multiplicity (`SimpleGraph.ncard_weakNodalDomains_le`). Connectedness is needed:
on two disjoint copies of `K₂`, the vector `(1, -1, 1, -1)` is an eigenvector for `2` with four weak
nodal domains, while only two eigenvalues are less than `2`.

For `ψ ≠ 0` the restrictions of `ψ` to its weak nodal domains span a space `W` whose dimension is
their number, and as for strong nodal domains the Laplacian form is at most `θ` times the squared
norm on `W`. Hence the dimension of `W` is at most `m` plus the dimension of the eigenvectors for
`θ` in `W` (`Matrix.IsHermitian.finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace`). For
`a` constant on each domain, the Laplacian form at `a ψ` is `θ ‖a ψ‖²` plus the remainder
`∑_{xy ∈ E} (a_x - a_y)² ψ_x ψ_y` (`SimpleGraph.mul_dotProduct_mulVec_lapMatrix_mul`). An
eigenvector `a ψ` for `θ` in `W` makes this remainder vanish, so `a` agrees at the ends of every
edge along which `ψ` changes sign. At a vertex `z` where `ψ` vanishes, the neighbours where `ψ` is
positive lie in one domain and those where it is negative lie in another, and comparing the
equations of `ψ` and of `a ψ` at `z` shows that the two domains carry the same coefficient
(Lemma 2 of Davies, Gladwell, Leydold and Stadler). On a connected graph `a` is therefore
constant, the eigenvectors for `θ` in `W` are the multiples of `ψ`, and the dimension of `W` is at
most `1 + m`.

## References

* E. B. Davies, G. M. L. Gladwell, J. Leydold and P. F. Stadler, *Discrete nodal domain
  theorems*, Linear Algebra Appl. 336 (2001), 51–60, Definition 1, Theorem 2 and Lemmas 1 and 2,
  numbered as in the preprint of Davies, Leydold and Stadler,
  [arXiv:math/0009120v1](https://arxiv.org/abs/math/0009120v1).
* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Definition 3.2.1 and Theorem 3.3.5.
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

omit [DecidableEq V] in
variable {G} in
/-- If `a` takes equal values at adjacent vertices where `ψ` has the same strict sign, then every
term `(a_x - a_y)² ψ_x ψ_y` of the remainder is nonpositive. -/
private theorem lift_sq_mul_nonpos {ψ a : V → ℝ}
    (ha : ∀ ⦃x y⦄, G.Adj x y → 0 < ψ x * ψ y → a x = a y) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    Sym2.lift ⟨fun x y ↦ (a x - a y) ^ 2 * (ψ x * ψ y), fun _ _ ↦ by dsimp only; ring⟩ e ≤ 0 := by
  induction e using Sym2.ind with | _ x y =>
  simp only [Sym2.lift_mk]
  by_cases hp : 0 < ψ x * ψ y
  · simp [ha (G.mem_edgeFinset.mp he) hp]
  · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hp)

variable {G} in
/-- Let `L ψ = θ ψ`, and let `a` take equal values at adjacent vertices where `ψ` has the same
strict sign. If the Laplacian form at `a ψ` equals `θ` times its squared norm, then every term of
the remainder vanishes, so `a` also takes equal values at adjacent vertices where `ψ` changes
sign. -/
private theorem eq_of_adj_of_mul_neg {ψ a : V → ℝ} {θ : ℝ} (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ)
    (ha : ∀ ⦃x y⦄, G.Adj x y → 0 < ψ x * ψ y → a x = a y)
    (heq : (a * ψ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (a * ψ)) = θ * ((a * ψ) ⬝ᵥ (a * ψ))) {x y : V}
    (hxy : G.Adj x y) (hψxy : ψ x * ψ y < 0) : a x = a y := by
  rw [mul_dotProduct_mulVec_lapMatrix_mul_of_lapMatrix_mulVec_eq_smul hψ, add_eq_left] at heq
  have h := (sum_eq_zero_iff_of_nonpos fun e he ↦ lift_sq_mul_nonpos ha he).mp heq s(x, y)
    (G.mem_edgeFinset.mpr hxy)
  simp only [Sym2.lift_mk, mul_eq_zero, hψxy.ne, or_false, pow_eq_zero_iff two_ne_zero,
    sub_eq_zero] at h
  exact h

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

/-- On a connected graph, the coefficients of the weak nodal domains of a nonzero `ψ` are
determined by the vector they span. -/
private theorem weakDomainSpan_injective (hG : G.Connected) (hψ : ψ ≠ 0) :
    Function.Injective (G.weakDomainSpan ψ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro α hα
  ext D
  obtain ⟨x, hx, hψx⟩ := D.property.exists_ne_zero hG hψ
  have h := congrFun hα x
  rw [weakDomainSpan_apply, Pi.mul_apply, Function.comp_apply, weakDomainOf_eq hx hψx,
    Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_right hψx

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {θ : ℝ}

/-- On the span of the restrictions of an eigenvector `ψ` for `θ` to its weak nodal domains, the
Laplacian form is at most `θ` times the squared norm. -/
private theorem dotProduct_mulVec_lapMatrix_weakDomainSpan_le (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ)
    (α : G.WeakNodalDomain ψ → ℝ) :
    G.weakDomainSpan ψ α ⬝ᵥ (G.lapMatrix ℝ *ᵥ G.weakDomainSpan ψ α) ≤
      θ * (G.weakDomainSpan ψ α ⬝ᵥ G.weakDomainSpan ψ α) := by
  rw [weakDomainSpan_apply]
  exact G.isGeneralizedLaplacian_lapMatrix.mul_dotProduct_mulVec_mul_le hψ fun _ _ hxy hp ↦ by
    simp only [Function.comp_apply, weakDomainOf_eq_of_adj hxy hp]

/-- **Lemma 2 of Davies, Gladwell, Leydold and Stadler, at a vertex.** Let `a ψ`, with `a` the
coefficients of the weak nodal domains, be an eigenvector for `θ` like `ψ`, and let `z`, with
`ψ z = 0`, lie in two distinct weak nodal domains `D` and `D'`. If `z` has a neighbour `w` in `D`
with `ψ w ≠ 0`, then `D` and `D'` carry the same coefficient. -/
private theorem eq_of_mem_of_adj (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) {α : G.WeakNodalDomain ψ → ℝ}
    (hα : G.lapMatrix ℝ *ᵥ G.weakDomainSpan ψ α = θ • G.weakDomainSpan ψ α)
    {D D' : G.WeakNodalDomain ψ} (hDD' : D ≠ D') {z w : V} (hzD : z ∈ (D : Set V))
    (hzD' : z ∈ (D' : Set V)) (hz : ψ z = 0) (hwD : w ∈ (D : Set V)) (hzw : G.Adj z w)
    (hw : ψ w ≠ 0) : α D = α D' := by
  have hD' : ∀ x ∈ (D' : Set V), ψ x * ψ w ≤ 0 := fun _ hx ↦
    D.property.mul_nonpos_of_ne D'.property (Subtype.coe_injective.ne hDD') hzD hzD' hwD hx
  -- Each neighbour `u` of `z` with `ψ u ≠ 0` lies in `D` or in `D'`, by the sign of `ψ u`.
  have hterm : ∀ u ∈ G.neighborFinset z, (α ∘ G.weakDomainOf ψ) u * ψ u =
      α D' * ψ u + (α D - α D') * (if 0 < ψ u * ψ w then ψ u else 0) := fun u hu ↦ by
    have hzu := (G.mem_neighborFinset z u).mp hu
    rcases lt_trichotomy (ψ u * ψ w) 0 with h | h | h
    · have huD' := D'.property.mem_of_adj hzD' hzu fun x hx ↦
        TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (b := -ψ w) (by linarith [hD' x hx])
          (by linarith) (neg_ne_zero.mpr hw)
      simp only [Function.comp_apply, weakDomainOf_eq huD' (left_ne_zero_of_mul h.ne),
        h.not_gt, ↓reduceIte, mul_zero, add_zero]
    · simp [(mul_eq_zero.mp h).resolve_right hw]
    · have huD := D.property.mem_of_adj hzD hzu fun x hx ↦
        TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg (D.property.mul_nonneg_of_mem hx hwD)
          (mul_comm (ψ u) (ψ w) ▸ h.le) hw
      simp only [Function.comp_apply, weakDomainOf_eq huD (left_ne_zero_of_mul h.ne'), h,
        ↓reduceIte]
      ring
  -- Both `ψ` and `a ψ` vanish at `z`, so they sum to `0` over its neighbours.
  have hsum := sum_neighborFinset_eq_zero_of_lapMatrix_mulVec_eq_smul hα (z := z)
    (by rw [weakDomainSpan_apply, Pi.mul_apply, hz, mul_zero])
  simp only [weakDomainSpan_apply, Pi.mul_apply] at hsum
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum,
    sum_neighborFinset_eq_zero_of_lapMatrix_mulVec_eq_smul hψ hz, mul_zero, zero_add,
    ← mul_sum] at hsum
  -- The neighbours where `ψ` has the sign of `ψ w`, `w` among them, contribute a nonzero sum.
  have hpos : 0 < (∑ u ∈ G.neighborFinset z, if 0 < ψ u * ψ w then ψ u else 0) * ψ w := by
    rw [sum_mul]
    refine sum_pos' (fun u _ ↦ ?_) ⟨w, (G.mem_neighborFinset z w).mpr hzw, ?_⟩
    · split_ifs with h
      exacts [h.le, (zero_mul _).ge]
    · simp only [mul_self_pos.mpr hw, ↓reduceIte]
  linarith [(mul_eq_zero.mp hsum).resolve_right fun h ↦ by simp [h] at hpos]

/-- **Lemma 2 of Davies, Gladwell, Leydold and Stadler.** On a connected graph, if `a ψ`, with
`a` the coefficients of the weak nodal domains of a nonzero `ψ`, is an eigenvector for `θ` like
`ψ`, then two weak nodal domains that meet carry the same coefficient. -/
private theorem eq_of_mem_of_mem (hG : G.Connected) (hψ0 : ψ ≠ 0)
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) {α : G.WeakNodalDomain ψ → ℝ}
    (hα : G.lapMatrix ℝ *ᵥ G.weakDomainSpan ψ α = θ • G.weakDomainSpan ψ α)
    {D D' : G.WeakNodalDomain ψ} {v : V} (hvD : v ∈ (D : Set V)) (hvD' : v ∈ (D' : Set V)) :
    α D = α D' := by
  by_cases hDD' : D = D'
  · rw [hDD']
  have hv : ψ v = 0 := by_contra fun h ↦
    hDD' (Subtype.ext (D.property.eq_of_mem D'.property hvD hvD' h))
  -- A walk in `D` from `v` to a vertex `p` with `ψ p ≠ 0` leaves the vertices of `D ∩ D'` where
  -- `ψ` vanishes along an edge `zw`; then `ψ w ≠ 0`, as otherwise `w` would lie in `D'`.
  obtain ⟨p, hpD, hp⟩ := D.property.exists_ne_zero hG hψ0
  obtain ⟨d, -, ⟨hz, hzD'⟩, hd₂⟩ := (D.property.connected.preconnected ⟨v, hvD⟩ ⟨p, hpD⟩).some
    |>.exists_boundary_dart {x | ψ x = 0 ∧ x.val ∈ (D' : Set V)} ⟨hv, hvD'⟩ fun h ↦ hp h.1
  have hzw : G.Adj d.fst d.snd := induce_adj.mp d.adj
  refine eq_of_mem_of_adj hψ hα hDD' d.fst.property hzD' hz d.snd.property hzw fun hw ↦ hd₂ ⟨hw, ?_⟩
  exact D'.property.mem_of_adj hzD' hzw fun x _ ↦ by rw [hw, mul_zero]

/-- On a connected graph, if `a ψ`, with `a` the coefficients of the weak nodal domains of a
nonzero `ψ`, is an eigenvector for `θ` like `ψ`, then `a` is constant, so `a ψ` is a multiple
of `ψ`. -/
private theorem weakDomainSpan_mem_span (hG : G.Connected) (hψ0 : ψ ≠ 0)
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) {α : G.WeakNodalDomain ψ → ℝ}
    (hα : G.lapMatrix ℝ *ᵥ G.weakDomainSpan ψ α = θ • G.weakDomainSpan ψ α) :
    G.weakDomainSpan ψ α ∈ Submodule.span ℝ {ψ} := by
  set a := α ∘ G.weakDomainOf ψ
  have ha : ∀ ⦃x y⦄, G.Adj x y → 0 < ψ x * ψ y → a x = a y := fun x y hxy hp ↦ by
    simp only [a, Function.comp_apply, weakDomainOf_eq_of_adj hxy hp]
  have hform : (a * ψ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (a * ψ)) = θ * ((a * ψ) ⬝ᵥ (a * ψ)) := by
    rw [← weakDomainSpan_apply, hα, dotProduct_smul, smul_eq_mul]
  -- `a` is constant along every edge `xy`: by `ha` or by the vanishing of the remainder when
  -- `ψ x ψ y ≠ 0`, and by `eq_of_mem_of_mem` when one end, say `x`, has `ψ x = 0`, since then
  -- `x` also lies in the weak nodal domain chosen for `y`.
  have hedge : ∀ ⦃x y⦄, G.Adj x y → a x = a y := fun x y hxy ↦ by
    rcases lt_trichotomy (ψ x * ψ y) 0 with h | h | h
    · exact eq_of_adj_of_mul_neg hψ ha hform hxy h
    · rcases mul_eq_zero.mp h with hx | hy
      · exact eq_of_mem_of_mem hG hψ0 hψ hα (mem_weakDomainOf x)
          ((G.weakDomainOf ψ y).property.mem_of_adj (mem_weakDomainOf y) hxy.symm fun z _ ↦ by
            rw [hx, mul_zero])
      · exact eq_of_mem_of_mem hG hψ0 hψ hα
          ((G.weakDomainOf ψ x).property.mem_of_adj (mem_weakDomainOf x) hxy fun z _ ↦ by
            rw [hy, mul_zero]) (mem_weakDomainOf y)
    · exact ha hxy h
  obtain ⟨v₀⟩ := hG.nonempty
  refine Submodule.mem_span_singleton.mpr ⟨a v₀, funext fun v ↦ ?_⟩
  rw [weakDomainSpan_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    ← Reachable.apply_eq_apply hedge (hG.preconnected v v₀)]

/-- **The weak nodal domain theorem** (Davies, Gladwell, Leydold and Stadler). If `L ψ = θ ψ`
for the Laplacian `L` of a connected graph `G`, then `ψ` has at most `1 + m` weak nodal domains,
where `m` is the number of Laplacian eigenvalues less than `θ`, counted with multiplicity. -/
theorem ncard_weakNodalDomains_le (hG : G.Connected) (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) :
    {D | G.IsWeakNodalDomain ψ D}.ncard ≤ 1 + #{i | G.lapEigenvalues i < θ} := by
  by_cases hψ0 : ψ = 0
  · have h : {D | G.IsWeakNodalDomain ψ D}.ncard ≤ 1 := (Set.ncard_le_one).mpr fun D hD D' hD' ↦
      (hD.eq_univ_of_eq_zero hG hψ0).trans (hD'.eq_univ_of_eq_zero hG hψ0).symm
    omega
  have := Fintype.ofFinite (G.WeakNodalDomain ψ)
  -- The span `W` of the restrictions of `ψ` to the weak nodal domains has the dimension of their
  -- number; the form is at most `θ` on it, and its eigenvectors for `θ` are multiples of `ψ`.
  set W := LinearMap.range (G.weakDomainSpan ψ)
  have h := (G.isHermitian_lapMatrix ℝ).finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace
    (W := W) (θ := θ) (by
      rintro _ ⟨α, rfl⟩
      simpa only [star_trivial, RCLike.re_to_real] using
        dotProduct_mulVec_lapMatrix_weakDomainSpan_le hψ α)
  have hker : W ⊓ Module.End.eigenspace (toLin' (G.lapMatrix ℝ)) (θ : ℝ) ≤
      Submodule.span ℝ {ψ} := by
    rintro _ ⟨⟨α, rfl⟩, hα⟩
    have hα := Module.End.mem_eigenspace_iff.mp hα
    rw [toLin'_apply', mulVecLin_apply] at hα
    exact weakDomainSpan_mem_span hG hψ0 hψ (by simpa using hα)
  have hspan := (Submodule.finrank_mono hker).trans_eq (finrank_span_singleton hψ0)
  rw [LinearMap.finrank_range_of_inj (weakDomainSpan_injective hG hψ0),
    Module.finrank_fintype_fun_eq_card, ← lapEigenvalues_def] at h
  simp only [RCLike.ofReal_real_eq_id, id] at h
  have hcard : {D | G.IsWeakNodalDomain ψ D}.ncard = Fintype.card (G.WeakNodalDomain ψ) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  omega

end Weak

end SimpleGraph
