/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Nodal domain theorems for graph Laplacians

This file proves two bounds on the number of nodal domains of an eigenvector of the Laplacian
of a finite simple graph: the strong nodal domain theorem of Davies, Leydold and Stadler, and
Fiedler's nodal domain theorem. It also defines the *weak* nodal domains of Davies, Leydold
and Stadler (`SimpleGraph.IsWeakNodalDomain`): the maximal connected vertex sets on which a
vector takes no two values of opposite strict signs, with their characteristic API
(`SimpleGraph.isWeakNodalDomain_iff`).

## The strong nodal domain theorem

Let `ψ : V → ℝ` be an eigenvector of the Laplacian `L` of a finite simple graph `G`, so
`L ψ = θ ψ`. Its *strong nodal domains* are the maximal connected vertex sets on which `ψ` has one
strict sign: the connected components of the subgraphs induced on `{ψ > 0}` and on `{ψ < 0}`.
The strong nodal domain theorem of Davies, Leydold and Stadler bounds their number by the number
of Laplacian eigenvalues at most `θ`, counted with multiplicity
(`SimpleGraph.card_strongNodalDomains_le`). Neither connectedness of `G` nor `ψ ≠ 0` is needed.

The restrictions of `ψ` to the strong nodal domains have disjoint supports, so they span a space
of dimension the number of domains. A vector of that space is `a ψ` with `a` constant on each
domain and `0` where `ψ` vanishes, and its Laplacian form is `θ ‖a ψ‖²` plus the remainder
`∑_{xy ∈ E} (a_x - a_y)² ψ_x ψ_y` (`SimpleGraph.mul_dotProduct_mulVec_lapMatrix_mul`). Adjacent
vertices where `ψ` has the same strict sign lie in one domain, so every nonzero term of the
remainder has `ψ_x ψ_y < 0` and the remainder is nonpositive. The form is therefore at most `θ`
times the squared norm on the whole space, and by Courant–Fischer at least as many eigenvalues are
at most `θ` (`Matrix.IsHermitian.finrank_le_card_eigenvalues₀_le`).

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

## References

* E. B. Davies, J. Leydold and P. F. Stadler, *Discrete nodal domain theorems*, Linear Algebra
  Appl. 336 (2001), 51–60, Definition 1, Theorem 2 (the strong and weak parts), Lemma 1 and §4.
* M. Fiedler, *A property of eigenvectors of nonnegative symmetric matrices and its application
  to graph theory*, Czechoslovak Math. J. 25 (1975), 619–633.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Theorem 24.5.1
  (the case `t ≤ 0` for connected graphs, proved there by a block argument with
  Perron–Frobenius theory, which the strict inequality above replaces).
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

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

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- On the span of the restrictions of an eigenvector `ψ` for `θ` to its strong nodal domains,
the Laplacian form is at most `θ` times the squared norm. -/
private theorem dotProduct_mulVec_lapMatrix_domainSpan_le {ψ : V → ℝ} {θ : ℝ}
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) (α : G.StrongNodalDomain ψ → ℝ) :
    G.domainSpan ψ α ⬝ᵥ (G.lapMatrix ℝ *ᵥ G.domainSpan ψ α) ≤
      θ * (G.domainSpan ψ α ⬝ᵥ G.domainSpan ψ α) := by
  rw [domainSpan_apply]
  set a := G.domainCoeff ψ α
  -- The remainder of the form at `a ψ` is nonpositive: an edge between vertices where `ψ` has
  -- the same strict sign lies in one domain, where `a` is constant.
  have hR : ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ (a x - a y) ^ 2 * (ψ x * ψ y),
      fun _ _ ↦ by dsimp only; ring⟩ e ≤ 0 := by
    refine sum_nonpos fun e he ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk]
    by_cases hp : 0 < ψ x * ψ y
    · have hxy : a x = a y := G.domainCoeff_eq_of_adj α (G.mem_edgeFinset.mp he) hp
      simp [hxy]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hp)
  have hθ : (a * a * ψ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ ψ) = θ * ((a * ψ) ⬝ᵥ (a * ψ)) := by
    rw [hψ, dotProduct_smul, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun v _ ↦ by simp only [Pi.mul_apply]; ring
  rw [mul_dotProduct_mulVec_lapMatrix_mul, hθ]
  linarith

/-- **The strong nodal domain theorem** (Davies, Leydold and Stadler). If `L ψ = θ ψ` for the
Laplacian `L` of `G`, then the number of strong nodal domains of `ψ`, the connected components of
the subgraphs induced on `{ψ > 0}` and on `{ψ < 0}`, is at most the number of Laplacian
eigenvalues at most `θ`, counted with multiplicity. -/
theorem card_strongNodalDomains_le {ψ : V → ℝ} {θ : ℝ} (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) :
    Nat.card (G.induce {v | 0 < ψ v}).ConnectedComponent +
        Nat.card (G.induce {v | ψ v < 0}).ConnectedComponent ≤
      #{i | G.lapEigenvalues i ≤ θ} := by
  classical
  have h := (G.isHermitian_lapMatrix ℝ).finrank_le_card_eigenvalues₀_le
    (W := LinearMap.range (G.domainSpan ψ)) (θ := θ) ?_
  · rwa [LinearMap.finrank_range_of_inj (G.domainSpan_injective ψ),
      Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_sum,
      ← lapEigenvalues_def] at h
  · rintro _ ⟨α, rfl⟩
    simpa only [star_trivial, RCLike.re_to_real] using
      G.dotProduct_mulVec_lapMatrix_domainSpan_le hψ α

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

/-- **Fiedler's nodal domain theorem. It also defines the *weak* nodal domains of Davies, Leydold
and Stadler (`SimpleGraph.IsWeakNodalDomain`): the maximal connected vertex sets on which a
vector takes no two values of opposite strict signs, with their characteristic API
(`SimpleGraph.isWeakNodalDomain_iff`).** If `L ψ = θ ψ` for the Laplacian `L` of `G`, with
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

section WeakNodalDomain

variable {ψ : V → ℝ} {D E : Set V}

/-- **A weak nodal domain of `ψ`** (Davies, Leydold and Stadler, Definition 1): a set of
vertices maximal among those that induce a connected subgraph and on which `ψ` takes no two
values of opposite strict signs. Unlike a strong nodal domain, a weak nodal domain may contain
vertices where `ψ` vanishes, and two weak nodal domains may meet at such vertices. -/
def IsWeakNodalDomain (ψ : V → ℝ) (D : Set V) : Prop :=
  Maximal (fun D : Set V => (G.induce D).Connected ∧ ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ψ x * ψ y) D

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

end WeakNodalDomain

end SimpleGraph
