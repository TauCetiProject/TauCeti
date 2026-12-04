/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm

/-!
# The strong nodal domain theorem for graph Laplacians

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

## References

* E. B. Davies, J. Leydold and P. F. Stadler, *Discrete nodal domain theorems*, Linear Algebra
  Appl. 336 (2001), 51–60, Theorem 2 (the strong part) and Lemma 1.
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

end SimpleGraph
