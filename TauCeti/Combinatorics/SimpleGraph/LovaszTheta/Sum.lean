/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms

/-!
# The Lovász theta function of a disjoint union

The Lovász theta function is additive for the disjoint union of finite simple graphs:
`ϑ(G ⊕g H) = ϑ(G) + ϑ(H)`.

Both inequalities come from the orthonormal representation form of `ϑ`. Write `t = ϑ(G)` and
`t' = ϑ(H)`. For the upper bound, optimal representations `u` of `G` and `w` of `H`, with handles
`c` and `d`, are placed in the two summands of an orthogonal direct sum, and the handle
`(√(t / (t + t')) c, √(t' / (t + t')) d)` certifies the bound `t + t'`. For the lower bound, take
an optimal representation of `G ⊕g H` with handle `c`. Vertices on different sides are not
adjacent, so the two sides span orthogonal subspaces. The projections `c₁` and `c₂` of `c` onto
these subspaces, after normalization, certify the bounds `ϑ(G) ≤ ϑ(G ⊕g H) ‖c₁‖²` and
`ϑ(H) ≤ ϑ(G ⊕g H) ‖c₂‖²`, and `‖c₁‖² + ‖c₂‖² ≤ 1`.

## Main statements

* `SimpleGraph.lovaszTheta_sum`: `ϑ(G ⊕g H) = ϑ(G) + ϑ(H)`.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §18, (18.2), p. 19,
  where the result is proved for weighted graphs by means of orthogonal labellings.
-/

public section

open scoped InnerProductSpace

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The upper bound `ϑ(G ⊕g H) ≤ ϑ(G) + ϑ(H)`. -/
private theorem lovaszTheta_sum_le (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).lovaszTheta ≤ G.lovaszTheta + H.lovaszTheta := by
  rcases isEmpty_or_nonempty (V ⊕ W) with hVW | hVW
  · simpa using add_nonneg G.lovaszTheta_nonneg H.lovaszTheta_nonneg
  obtain ⟨N, u, c, hc, hu, huG, hcu⟩ := G.exists_orthonormalRepresentation_lovaszTheta
  obtain ⟨M, w, d, hd, hw, hwH, hdw⟩ := H.exists_orthonormalRepresentation_lovaszTheta
  have ht := G.lovaszTheta_nonneg
  have ht' := H.lovaszTheta_nonneg
  set t := G.lovaszTheta
  set t' := H.lovaszTheta
  have hT : 0 < t + t' := by
    obtain ⟨v | v⟩ := hVW
    · exact add_pos_of_pos_of_nonneg (ht.lt_of_ne fun h ↦ by simpa [← h] using hcu v) ht'
    · exact add_pos_of_nonneg_of_pos ht (ht'.lt_of_ne fun h ↦ by simpa [← h] using hdw v)
  refine (G ⊕g H).lovaszTheta_le_of_orthonormalRepresentation
    (u := Sum.elim (fun v ↦ WithLp.toLp 2 (u v, 0)) fun v ↦ WithLp.toLp 2 (0, w v))
    (c := WithLp.toLp 2 (√(t / (t + t')) • c, √(t' / (t + t')) • d)) ?_ ?_ ?_ ?_
  · rintro (v | v) <;> simp [hu, hw]
  · -- Pairs within a side are orthogonal by assumption, pairs across the sides by construction.
    rintro (i | i) (j | j) hij hadj
    · simpa using huG i j (by simpa using hij) (by simpa using hadj)
    · simp
    · simp
    · simpa using hwH i j (by simpa using hij) (by simpa using hadj)
  · refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, hc, hd, mul_one, Real.norm_eq_abs,
      sq_abs]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  · rintro (v | v)
    · simp only [Sum.elim_inl, WithLp.prod_inner_apply, inner_zero_right, add_zero,
        real_inner_smul_left, mul_pow]
      rw [Real.sq_sqrt (by positivity), ← mul_assoc, mul_div_cancel₀ _ hT.ne', hcu]
    · simp only [Sum.elim_inr, WithLp.prod_inner_apply, inner_zero_right, zero_add,
        real_inner_smul_left, mul_pow]
      rw [Real.sq_sqrt (by positivity), ← mul_assoc, mul_div_cancel₀ _ hT.ne', hdw]

/-- If the vectors `u i` of an orthonormal representation of `G` lie in a subspace `K` and the
vector `c` satisfies `t * ⟪c, u i⟫ ^ 2 = 1` for every vertex `i`, then `ϑ(G)` is at most `t` times
the squared norm of the projection of `c` onto `K`. -/
private theorem lovaszTheta_le_mul_norm_starProjection_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : SimpleGraph V) {u : V → E} {c : E} {t : ℝ} (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (ht : 0 ≤ t) (huK : ∀ i, u i ∈ K) (hu : ∀ i, ‖u i‖ = 1)
    (huG : ∀ i j, i ≠ j → ¬G.Adj i j → ⟪u i, u j⟫_ℝ = 0) (hc : ∀ i, t * ⟪c, u i⟫_ℝ ^ 2 = 1) :
    G.lovaszTheta ≤ t * ‖K.starProjection c‖ ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨i₀⟩⟩
  · simpa using by positivity
  have hinner (i : V) : ⟪K.starProjection c, u i⟫_ℝ = ⟪c, u i⟫_ℝ := by
    rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 (huK i)]
  have hne : ‖K.starProjection c‖ ≠ 0 := fun h ↦ by
    have := hc i₀
    rw [← hinner, norm_eq_zero.1 h] at this
    simp at this
  have : Nonempty V := ⟨i₀⟩
  refine G.lovaszTheta_le_of_orthonormalRepresentation (fun i ↦ (hu i).le) huG
    (c := ‖K.starProjection c‖⁻¹ • K.starProjection c)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]) fun i ↦ le_of_eq ?_
  rw [real_inner_smul_left, hinner, ← hc i]
  field_simp

/-- The lower bound `ϑ(G) + ϑ(H) ≤ ϑ(G ⊕g H)`. -/
private theorem lovaszTheta_add_le_lovaszTheta_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    G.lovaszTheta + H.lovaszTheta ≤ (G ⊕g H).lovaszTheta := by
  obtain ⟨N, u, c, hc, hu, huGH, hcu⟩ := (G ⊕g H).exists_orthonormalRepresentation_lovaszTheta
  have ht := (G ⊕g H).lovaszTheta_nonneg
  -- The subspace spanned by the vectors of `G`; those of `H` lie in its orthogonal complement.
  let K := Submodule.span ℝ (Set.range (u ∘ Sum.inl))
  have hK : K ⟂ Submodule.span ℝ (Set.range (u ∘ Sum.inr)) := Submodule.isOrtho_span.2 <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact huGH _ _ (by simp) (by simp)
  have hG := G.lovaszTheta_le_mul_norm_starProjection_sq K ht (u := u ∘ Sum.inl)
    (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) (fun i ↦ hu _)
    (fun i j hij hadj ↦ huGH _ _ (by simpa using hij) (by simpa using hadj)) fun i ↦ hcu _
  have hH := H.lovaszTheta_le_mul_norm_starProjection_sq Kᗮ ht (u := u ∘ Sum.inr)
    (fun j ↦ hK.ge (Submodule.subset_span ⟨j, rfl⟩))
    (fun i ↦ hu _)
    (fun i j hij hadj ↦ huGH _ _ (by simpa using hij) (by simpa using hadj)) fun i ↦ hcu _
  calc G.lovaszTheta + H.lovaszTheta
      ≤ (G ⊕g H).lovaszTheta * (‖K.starProjection c‖ ^ 2 + ‖Kᗮ.starProjection c‖ ^ 2) := by
        rw [mul_add]
        exact add_le_add hG hH
    _ = (G ⊕g H).lovaszTheta := by
        rw [← K.norm_sq_eq_add_norm_sq_starProjection c, hc, one_pow, mul_one]

/-- **The Lovász theta function is additive.** The Lovász theta function of the disjoint union is
the sum of the theta functions: `ϑ(G ⊕g H) = ϑ(G) + ϑ(H)`. -/
@[simp]
theorem lovaszTheta_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).lovaszTheta = G.lovaszTheta + H.lovaszTheta :=
  (lovaszTheta_sum_le G H).antisymm (lovaszTheta_add_le_lovaszTheta_sum G H)

end SimpleGraph
