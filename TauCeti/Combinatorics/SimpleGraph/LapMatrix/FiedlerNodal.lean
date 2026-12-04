/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Fiedler's nodal domain theorem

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

* M. Fiedler, *A property of eigenvectors of nonnegative symmetric matrices and its application
  to graph theory*, Czechoslovak Math. J. 25 (1975), 619–633.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Theorem 24.5.1
  (the case `t ≤ 0` for connected graphs, proved there by a block argument with
  Perron–Frobenius theory, which the strict inequality above replaces).
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices of `G` that lie in the component `c` of the subgraph induced on `s`. -/
private def compVerts {s : Set V} (c : (G.induce s).ConnectedComponent) : Set V :=
  Subtype.val '' c.supp

private theorem mem_compVerts_iff {s : Set V} {c : (G.induce s).ConnectedComponent} {v : V} :
    v ∈ compVerts c ↔ ∃ h : v ∈ s, (G.induce s).connectedComponentMk ⟨v, h⟩ = c := by
  simp [compVerts, ConnectedComponent.mem_supp_iff]

private theorem mem_of_mem_compVerts {s : Set V} {c : (G.induce s).ConnectedComponent} {v : V}
    (hv : v ∈ compVerts c) : v ∈ s :=
  (mem_compVerts_iff.mp hv).1

/-- A neighbour in `s` of a vertex of a component of the subgraph induced on `s` lies in the same
component. -/
private theorem mem_compVerts_of_adj {s : Set V} {c : (G.induce s).ConnectedComponent} {u v : V}
    (hu : u ∈ compVerts c) (huv : G.Adj u v) (hv : v ∈ s) : v ∈ compVerts c := by
  obtain ⟨hus, rfl⟩ := mem_compVerts_iff.mp hu
  exact mem_compVerts_iff.mpr ⟨hv, ConnectedComponent.eq.mpr
    (Adj.reachable (G := G.induce s) (u := ⟨v, hv⟩) (v := ⟨u, hus⟩) huv.symm)⟩

private theorem eq_of_mem_compVerts {s : Set V} {c d : (G.induce s).ConnectedComponent} {v : V}
    (hc : v ∈ compVerts c) (hd : v ∈ compVerts d) : c = d := by
  obtain ⟨_, rfl⟩ := mem_compVerts_iff.mp hc
  obtain ⟨_, rfl⟩ := mem_compVerts_iff.mp hd
  rfl

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Vectors supported on two distinct components of the subgraph induced on `s` are orthogonal
for the Laplacian form shifted by any multiple of the identity. -/
private theorem dotProduct_mulVec_eq_zero_of_ne {s : Set V}
    {c d : (G.induce s).ConnectedComponent} (hcd : c ≠ d) {f g : V → ℝ}
    (hf : ∀ v, f v ≠ 0 → v ∈ compVerts c) (hg : ∀ v, g v ≠ 0 → v ∈ compVerts d) (θ : ℝ) :
    f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ g = 0 := by
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hfv : f v = 0
  · rw [hfv, zero_mul]
  have hv := hf v hfv
  -- `g` vanishes at `v` and at every neighbour of `v`, which lie in `s` only inside `c`.
  have hgv : g v = 0 := by_contra fun h ↦ hcd (eq_of_mem_compVerts hv (hg v h))
  have hgw : ∀ w ∈ G.neighborFinset v, g w = 0 := fun w hw ↦ by_contra fun h ↦
    hcd (eq_of_mem_compVerts (mem_compVerts_of_adj hv ((mem_neighborFinset _ _ _).mp hw)
      (mem_of_mem_compVerts (hg w h))) (hg w h))
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, lapMatrix_mulVec_apply', Pi.smul_apply,
    Finset.sum_eq_zero fun w hw ↦ by rw [hgv, hgw w hw, sub_zero], hgv, smul_zero, sub_zero,
    mul_zero]

variable {ψ : V → ℝ} {θ t : ℝ}

/-- A component of `{v | t ≤ ψ v}` with no edge leaving it carries the indicator vector, whose
Laplacian form vanishes. -/
private theorem exists_dotProduct_mulVec_neg_of_forall_le
    (hθ : 0 < θ) (c : (G.induce {v | t ≤ ψ v}).ConnectedComponent)
    (hc : ∀ u ∈ compVerts c, ∀ w, G.Adj u w → t ≤ ψ w) :
    ∃ f : V → ℝ, (∀ v, f v ≠ 0 → v ∈ compVerts c) ∧
      f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ f < 0 := by
  classical
  let f : V → ℝ := (compVerts c).indicator 1
  have hf₁ : ∀ v ∈ compVerts c, f v = 1 := fun v hv ↦ Set.indicator_of_mem hv _
  have hf₀ : ∀ v ∉ compVerts c, f v = 0 := fun v hv ↦ Set.indicator_of_notMem hv _
  refine ⟨f, fun v hv ↦ by_contra fun h ↦ hv (hf₀ v h), ?_⟩
  -- Every neighbour of a vertex of `c` lies in `c`, so the Laplacian of `f` vanishes on `c`.
  have hL : ∀ v ∈ compVerts c, (G.lapMatrix ℝ *ᵥ f) v = 0 := fun v hv ↦ by
    rw [lapMatrix_mulVec_apply']
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw' := (mem_neighborFinset _ _ _).mp hw
    rw [hf₁ v hv, hf₁ w (mem_compVerts_of_adj hv hw' (hc v hv w hw')), sub_self]
  have hfL : f ⬝ᵥ G.lapMatrix ℝ *ᵥ f = 0 := Finset.sum_eq_zero fun v _ ↦ by
    by_cases hv : v ∈ compVerts c
    · rw [hL v hv, mul_zero]
    · rw [hf₀ v hv, zero_mul]
  obtain ⟨⟨v₀, hv₀⟩, hc₀⟩ := c.nonempty_supp
  have hv₀c : v₀ ∈ compVerts c := ⟨_, hc₀, rfl⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hfL]
  have hff : 0 < f ⬝ᵥ f := Finset.sum_pos' (fun v _ ↦ mul_self_nonneg (f v))
    ⟨v₀, mem_univ _, by rw [hf₁ v₀ hv₀c, mul_one]; exact one_pos⟩
  linarith [mul_pos hθ hff]

/-- Let `z` be `ψ - t` on a component `c` of `{v | t ≤ ψ v}` and `0` elsewhere. At a vertex of `c`,
`(L - θ) z` is `θ t` plus the sum of `ψ x - t - z x` over the neighbours `x`. -/
private theorem mulVec_apply_eq_of_mem_compVerts (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ)
    {c : (G.induce {v | t ≤ ψ v}).ConnectedComponent} {z : V → ℝ}
    (hz₁ : ∀ v ∈ compVerts c, z v = ψ v - t) {v : V} (hv : v ∈ compVerts c) :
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
/-- With `z` as in `mulVec_apply_eq_of_mem_compVerts`, each term `ψ x - t - z x` at a neighbour
`x` of a vertex of `c` is `0` if `x` lies in `{v | t ≤ ψ v}`, hence in `c`, and is negative
otherwise. -/
private theorem sub_sub_nonpos_of_mem_compVerts
    {c : (G.induce {v | t ≤ ψ v}).ConnectedComponent} {z : V → ℝ}
    (hz₁ : ∀ v ∈ compVerts c, z v = ψ v - t) (hz₀ : ∀ v ∉ compVerts c, z v = 0) {v x : V}
    (hv : v ∈ compVerts c) (hx : G.Adj v x) : ψ x - t - z x ≤ 0 := by
  by_cases hxt : t ≤ ψ x
  · rw [hz₁ x (mem_compVerts_of_adj hv hx hxt), sub_self]
  · rw [hz₀ x fun h ↦ hxt (mem_of_mem_compVerts h)]
    linarith

/-- A component of `{v | t ≤ ψ v}` from which an edge leaves carries a vector whose shifted
Laplacian form is negative: `ψ - t` on the component, pushed slightly at the end of such an
edge. -/
private theorem exists_dotProduct_mulVec_neg_of_exists_lt
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) (hθ : 0 ≤ θ) (ht : t ≤ 0)
    (c : (G.induce {v | t ≤ ψ v}).ConnectedComponent)
    {u w : V} (hu : u ∈ compVerts c) (huw : G.Adj u w) (hw : ψ w < t) :
    ∃ f : V → ℝ, (∀ v, f v ≠ 0 → v ∈ compVerts c) ∧
      f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ f < 0 := by
  classical
  set M := G.lapMatrix ℝ - θ • 1
  let z : V → ℝ := (compVerts c).indicator fun v ↦ ψ v - t
  have hz₁ : ∀ v ∈ compVerts c, z v = ψ v - t := fun v hv ↦ Set.indicator_of_mem hv _
  have hz₀ : ∀ v ∉ compVerts c, z v = 0 := fun v hv ↦ Set.indicator_of_notMem hv _
  -- `M z ≤ 0` on `c`, strictly at `u`, as `θ t ≤ 0` and the term at `w` is negative.
  have hθt : θ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ ht
  have hle : ∀ v ∈ compVerts c, (M *ᵥ z) v ≤ 0 := fun v hv ↦ by
    rw [mulVec_apply_eq_of_mem_compVerts hψ hz₁ hv]
    linarith [Finset.sum_nonpos fun x hx ↦
      sub_sub_nonpos_of_mem_compVerts hz₁ hz₀ hv ((mem_neighborFinset _ _ _).mp hx)]
  have hlt : (M *ᵥ z) u < 0 := by
    rw [mulVec_apply_eq_of_mem_compVerts hψ hz₁ hu]
    have : ψ w - t - z w < 0 := by
      rw [hz₀ w fun h ↦ (not_le.mpr hw) (mem_of_mem_compVerts h)]
      linarith
    linarith [Finset.sum_neg' (fun x hx ↦
      sub_sub_nonpos_of_mem_compVerts hz₁ hz₀ hu ((mem_neighborFinset _ _ _).mp hx))
      ⟨w, (mem_neighborFinset _ _ _).mpr huw, this⟩]
  -- The form of `z` is nonpositive, as `z ≥ 0` and `M z ≤ 0` on the support of `z`.
  have hzz : z ⬝ᵥ M *ᵥ z ≤ 0 := Finset.sum_nonpos fun v _ ↦ by
    by_cases hv : v ∈ compVerts c
    · rw [hz₁ v hv]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (mem_of_mem_compVerts hv)) (hle v hv)
    · rw [hz₀ v hv, zero_mul]
  -- Push `z` by `ε` at `u`: the form changes by `2 ε (M z)(u) + ε² b`, negative for small `ε`.
  have hform (ε : ℝ) : (z + ε • Pi.single u 1) ⬝ᵥ M *ᵥ (z + ε • Pi.single u 1) =
      z ⬝ᵥ M *ᵥ z + 2 * ε * (M *ᵥ z) u + ε ^ 2 * (Pi.single u 1 ⬝ᵥ M *ᵥ Pi.single u 1) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have hM : M.IsSymm := (isSymm_lapMatrix ℝ G).sub (isSymm_one.smul θ)
    rw [hM.dotProduct_mulVec_comm (x := z) (y := Pi.single u 1), single_one_dotProduct u (M *ᵥ z)]
    ring
  set r := (M *ᵥ z) u
  set b := Pi.single u (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single u 1
  set ε := -r / (|b| + 1)
  have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
  have hεb : ε * |b| ≤ -r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg b, neg_pos.mpr hlt]
  refine ⟨z + ε • Pi.single u 1, fun v hv ↦ by_contra fun h ↦ hv ?_, ?_⟩
  · rw [Pi.add_apply, hz₀ v h, Pi.smul_apply, Pi.single_eq_of_ne (by rintro rfl; exact h hu),
      smul_zero, add_zero]
  · rw [hform]
    have : ε ^ 2 * b ≤ ε * (-r) := by
      calc ε ^ 2 * b ≤ ε ^ 2 * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg ε)
        _ = ε * (ε * |b|) := by ring
        _ ≤ ε * (-r) := mul_le_mul_of_nonneg_left hεb hε.le
    nlinarith

/-- Every component of `{v | t ≤ ψ v}` carries a vector supported on it whose Laplacian form is
less than `θ` times its squared norm. -/
private theorem exists_dotProduct_mulVec_neg
    (hψ : G.lapMatrix ℝ *ᵥ ψ = θ • ψ) (hθ : 0 < θ) (ht : t ≤ 0)
    (c : (G.induce {v | t ≤ ψ v}).ConnectedComponent) :
    ∃ f : V → ℝ, (∀ v, f v ≠ 0 → v ∈ compVerts c) ∧
      f ⬝ᵥ (G.lapMatrix ℝ - θ • 1) *ᵥ f < 0 := by
  by_cases h : ∃ u ∈ compVerts c, ∃ w, G.Adj u w ∧ ψ w < t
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
      ⟨c, mem_univ _, mul_neg_of_pos_of_neg (pow_pos (abs_pos.mpr hc) 2 |>.trans_eq
        (sq_abs _)) (hneg c)⟩
  have hinj : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun a ha ↦
    by_contra fun h ↦ (hneg' a h).ne (by rw [ha, zero_dotProduct])
  have h := (G.isHermitian_lapMatrix ℝ).finrank_le_card_eigenvalues₀_lt (W := LinearMap.range F)
    (c := θ) (by
      rintro _ ⟨a, rfl⟩ hx
      have := hneg' a (by rintro rfl; exact hx (map_zero F))
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_neg] at this
      simpa using this)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card] at h
  rwa [Nat.card_eq_fintype_card, lapEigenvalues_def]

end SimpleGraph
