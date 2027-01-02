/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
import TauCeti.Data.Fin.SuccAbove

/-!
# The cyclic relations

The cyclic operator `τ_n : [n] ⟶ [n]` of the paracyclic category `Λ_∞` and of Connes' cyclic
category `Λ` satisfies the following relations with the coface maps `d_i = δ i` and the
codegeneracy maps `s_i = σ i` of the simplex category, written with `≫` for composition in
diagrammatic order:

* `d_{j+1} ≫ τ_{n+1} = τ_n ≫ d_j` for `0 ≤ j ≤ n` (`δ_succ_comp_τ`), and
  `d_0 ≫ τ_{n+1} = d_{n+1}` (`δ_zero_comp_τ`, in `TauCeti.AlgebraicTopology.CyclicCategory.Basic`);
* `s_{j+1} ≫ τ_n = τ_{n+1} ≫ s_j` for `0 ≤ j < n` (`σ_succ_comp_τ`);
* `s_0 ≫ τ_n = τ_{n+1} ≫ τ_{n+1} ≫ s_n` (`σ_zero_comp_τ`).

In the model of `Λ_∞` by monotone maps `f : ℤ → ℤ` with `f (x + (m + 1)) = f x + (n + 1)`,
`τ_n` is `x ↦ x - 1`, so each relation is checked on `0, …, m`, the value at `-1` being read off
from the value at `m` by periodicity. The relations in `Λ` are their images under the quotient
functor `Λ_∞ ⥤ Λ`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565-591, §1.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ParacyclicCategory

/-- The coface map `δ i` sends `r` to `r` if `r < i` and to `r + 1` otherwise. -/
private lemma coe_δ_toOrderHom {n : ℕ} (i : Fin (n + 2)) (r : Fin (n + 1)) :
    (((SimplexCategory.δ i).toOrderHom r : ℕ) : ℤ) = if (r : ℕ) < i then (r : ℤ) else r + 1 := by
  simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.val_succAbove]
  split_ifs <;> push_cast <;> rfl

/-- The codegeneracy map `σ i` sends `r` to `r - 1` if `i < r` and to `r` otherwise. -/
private lemma coe_σ_toOrderHom {n : ℕ} (i : Fin (n + 1)) (r : Fin (n + 2)) :
    (((SimplexCategory.σ i).toOrderHom r : ℕ) : ℤ) = if (i : ℕ) < r then (r : ℤ) - 1 else r := by
  simp only [SimplexCategory.σ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
    Fin.predAboveOrderHom_coe, Fin.val_predAbove]
  split_ifs <;> omega

/-- On `0, …, n`, the coface map `δ i` skips `i`. -/
lemma fromSimplex_map_δ_apply_natCast {n : ℕ} (i : Fin (n + 2)) {r : ℕ} (hr : r ≤ n) :
    fromSimplex.map (SimplexCategory.δ i) (r : ℤ) = if r < (i : ℕ) then (r : ℤ) else r + 1 := by
  have h := fromSimplex_map_apply (SimplexCategory.δ i) (⟨r, by omega⟩ : Fin (n + 1))
  rw [coe_δ_toOrderHom] at h
  exact h

/-- On `0, …, n + 1`, the codegeneracy map `σ i` takes the value `i` at `i` and `i + 1`. -/
lemma fromSimplex_map_σ_apply_natCast {n : ℕ} (i : Fin (n + 1)) {r : ℕ} (hr : r ≤ n + 1) :
    fromSimplex.map (SimplexCategory.σ i) (r : ℤ) = if (i : ℕ) < r then (r : ℤ) - 1 else r := by
  have h := fromSimplex_map_apply (SimplexCategory.σ i) (⟨r, by omega⟩ : Fin (n + 2))
  rw [coe_σ_toOrderHom] at h
  exact h

/-- `δ i` fixes `-1` for `i ≤ n`, as it sends `n` to `n + 1`. -/
lemma fromSimplex_map_δ_apply_neg_one {n : ℕ} (i : Fin (n + 2)) (hi : (i : ℕ) ≤ n) :
    fromSimplex.map (SimplexCategory.δ i) (-1) = -1 := by
  conv_lhs => rw [show (-1 : ℤ) = ((Fin.last n : ℕ) : ℤ) +
    (-1) * ((((SimplexCategory.mk n).len : ℕ) : ℤ) + 1) by simp]
  rw [fromSimplex_map_apply_add_mul, coe_δ_toOrderHom]
  simp only [Fin.val_last]
  split_ifs <;> push_cast <;> omega

/-- `σ i` sends `-1` to `-1`, as it sends `n + 1` to `n`. -/
lemma fromSimplex_map_σ_apply_neg_one {n : ℕ} (i : Fin (n + 1)) :
    fromSimplex.map (SimplexCategory.σ i) (-1) = -1 := by
  conv_lhs => rw [show (-1 : ℤ) = ((Fin.last (n + 1) : ℕ) : ℤ) +
    (-1) * ((((SimplexCategory.mk (n + 1)).len : ℕ) : ℤ) + 1) by simp]
  rw [fromSimplex_map_apply_add_mul, coe_σ_toOrderHom]
  simp only [Fin.val_last]
  have := i.isLt
  split_ifs
  push_cast
  omega

/-- The coface map `δ i`, for `i ≤ n`, at the integer before `r ∈ {0, …, n + 1}`. -/
lemma fromSimplex_map_δ_apply_natCast_sub_one {n : ℕ} (i : Fin (n + 2)) (hi : (i : ℕ) ≤ n) {r : ℕ}
    (hr : r ≤ n + 1) :
    fromSimplex.map (SimplexCategory.δ i) ((r : ℤ) - 1) =
      if r ≤ (i : ℕ) then (r : ℤ) - 1 else r := by
  rcases r with _ | r
  · simpa using fromSimplex_map_δ_apply_neg_one i hi
  · rw [Nat.cast_succ, add_sub_cancel_right, fromSimplex_map_δ_apply_natCast i (by omega)]
    simp only [Nat.succ_le_iff]

/-- The codegeneracy map `σ i` at the integer before `r ∈ {0, …, n + 2}`. -/
lemma fromSimplex_map_σ_apply_natCast_sub_one {n : ℕ} (i : Fin (n + 1)) {r : ℕ} (hr : r ≤ n + 2) :
    fromSimplex.map (SimplexCategory.σ i) ((r : ℤ) - 1) =
      if (i : ℕ) + 1 < r then (r : ℤ) - 2 else r - 1 := by
  rcases r with _ | r
  · simpa using fromSimplex_map_σ_apply_neg_one i
  · rw [Nat.cast_succ, add_sub_cancel_right, fromSimplex_map_σ_apply_natCast i (by omega)]
    split_ifs <;> omega

/-- `σ_n` sends `-2` to `-1`, as it sends `n` to `n`. -/
private lemma σ_last_apply_neg_two (n : ℕ) :
    fromSimplex.map (SimplexCategory.σ (Fin.last n)) (-2) = -1 := by
  conv_lhs => rw [show (-2 : ℤ) = (((⟨n, by omega⟩ : Fin (n + 2)) : ℕ) : ℤ) +
    (-1) * ((((SimplexCategory.mk (n + 1)).len : ℕ) : ℤ) + 1) by simp; ring]
  rw [fromSimplex_map_apply_add_mul, coe_σ_toOrderHom]
  simp only [Fin.val_last]
  split_ifs <;> omega

/-- **`d_{j+1} ≫ τ_{n+1} = τ_n ≫ d_j`.** -/
@[reassoc]
lemma δ_succ_comp_τ (n : ℕ) (j : Fin (n + 1)) :
    fromSimplex.map (SimplexCategory.δ j.succ) ≫ τ (n + 1) =
      τ n ≫ fromSimplex.map (SimplexCategory.δ j.castSucc) := by
  refine hom_ext_of_le fun r hr ↦ ?_
  simp only [fromSimplex_obj_len] at hr
  -- Unfold the composites with `τ` to `x ↦ x - 1` after or before `fromSimplex.map`. A plain
  -- `rw [comp_apply, τ_apply]` cannot match them, because `fromSimplex.obj ⦋n⦌` is `mk n` only
  -- up to unfolding `fromSimplex`.
  change fromSimplex.map _ (r : ℤ) - 1 = fromSimplex.map _ ((r : ℤ) - 1)
  rw [fromSimplex_map_δ_apply_natCast _ hr,
    fromSimplex_map_δ_apply_natCast_sub_one _ (Nat.le_of_lt_succ j.isLt) (by omega)]
  simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- **`s_{j+1} ≫ τ_n = τ_{n+1} ≫ s_j`.** -/
@[reassoc]
lemma σ_succ_comp_τ (n : ℕ) (j : Fin n) :
    fromSimplex.map (SimplexCategory.σ j.succ) ≫ τ n =
      τ (n + 1) ≫ fromSimplex.map (SimplexCategory.σ j.castSucc) := by
  refine hom_ext_of_le fun r hr ↦ ?_
  simp only [fromSimplex_obj_len] at hr
  -- Unfold the composites with `τ` to `x ↦ x - 1` after or before `fromSimplex.map`. A plain
  -- `rw [comp_apply, τ_apply]` cannot match them, because `fromSimplex.obj ⦋n⦌` is `mk n` only
  -- up to unfolding `fromSimplex`.
  change fromSimplex.map _ (r : ℤ) - 1 = fromSimplex.map _ ((r : ℤ) - 1)
  rw [fromSimplex_map_σ_apply_natCast _ hr, fromSimplex_map_σ_apply_natCast_sub_one _ (by omega)]
  simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- **`s_0 ≫ τ_n = τ_{n+1} ≫ τ_{n+1} ≫ s_n`.** -/
@[reassoc]
lemma σ_zero_comp_τ (n : ℕ) :
    fromSimplex.map (SimplexCategory.σ (0 : Fin (n + 1))) ≫ τ n =
      τ (n + 1) ≫ τ (n + 1) ≫ fromSimplex.map (SimplexCategory.σ (Fin.last n)) := by
  refine hom_ext_of_le fun r hr ↦ ?_
  simp only [fromSimplex_obj_len] at hr
  -- Unfold the composites with `τ` to `x ↦ x - 1` after or before `fromSimplex.map`. A plain
  -- `rw [comp_apply, τ_apply]` cannot match them, because `fromSimplex.obj ⦋n⦌` is `mk n` only
  -- up to unfolding `fromSimplex`.
  change fromSimplex.map _ (r : ℤ) - 1 = fromSimplex.map _ ((r : ℤ) - 1 - 1)
  rw [fromSimplex_map_σ_apply_natCast _ hr]
  rcases r with _ | _ | r
  · rw [show ((0 : ℕ) : ℤ) - 1 - 1 = -2 by simp, σ_last_apply_neg_two]
    simp
  · rw [show ((0 + 1 : ℕ) : ℤ) - 1 - 1 = -1 by simp, fromSimplex_map_σ_apply_neg_one]
    simp
  · rw [show ((r + 1 + 1 : ℕ) : ℤ) - 1 - 1 = (r : ℤ) by push_cast; ring,
      fromSimplex_map_σ_apply_natCast _ (by omega)]
    simp only [Fin.val_zero, Fin.val_last]
    split_ifs <;> push_cast <;> omega

end ParacyclicCategory

namespace CyclicCategory

open ParacyclicCategory in
/-- **`d_{j+1} ≫ τ_{n+1} = τ_n ≫ d_j`** in Connes' cyclic category. -/
@[reassoc]
lemma δ_succ_comp_τ (n : ℕ) (j : Fin (n + 1)) :
    fromSimplex.map (SimplexCategory.δ j.succ) ≫ τ (n + 1) =
      τ n ≫ fromSimplex.map (SimplexCategory.δ j.castSucc) :=
  -- `fromSimplex` and `τ` are the images under `toCyclic` of their paracyclic versions. `simp`
  -- cannot rewrite with `Functor.map_comp` here, as the objects agree only up to unfolding.
  (toCyclic.map_comp _ _).symm.trans
    ((congrArg toCyclic.map (ParacyclicCategory.δ_succ_comp_τ n j)).trans (toCyclic.map_comp _ _))

open ParacyclicCategory in
/-- **`s_{j+1} ≫ τ_n = τ_{n+1} ≫ s_j`** in Connes' cyclic category. -/
@[reassoc]
lemma σ_succ_comp_τ (n : ℕ) (j : Fin n) :
    fromSimplex.map (SimplexCategory.σ j.succ) ≫ τ n =
      τ (n + 1) ≫ fromSimplex.map (SimplexCategory.σ j.castSucc) :=
  -- `fromSimplex` and `τ` are the images under `toCyclic` of their paracyclic versions. `simp`
  -- cannot rewrite with `Functor.map_comp` here, as the objects agree only up to unfolding.
  (toCyclic.map_comp _ _).symm.trans
    ((congrArg toCyclic.map (ParacyclicCategory.σ_succ_comp_τ n j)).trans (toCyclic.map_comp _ _))

open ParacyclicCategory in
/-- **`s_0 ≫ τ_n = τ_{n+1} ≫ τ_{n+1} ≫ s_n`** in Connes' cyclic category. -/
@[reassoc]
lemma σ_zero_comp_τ (n : ℕ) :
    fromSimplex.map (SimplexCategory.σ (0 : Fin (n + 1))) ≫ τ n =
      τ (n + 1) ≫ τ (n + 1) ≫ fromSimplex.map (SimplexCategory.σ (Fin.last n)) :=
  -- `fromSimplex` and `τ` are the images under `toCyclic` of their paracyclic versions. `simp`
  -- cannot rewrite with `Functor.map_comp` here, as the objects agree only up to unfolding.
  (toCyclic.map_comp _ _).symm.trans
    ((congrArg toCyclic.map (ParacyclicCategory.σ_zero_comp_τ n)).trans
      ((toCyclic.map_comp _ _).trans
        (congrArg (toCyclic.map (ParacyclicCategory.τ (n + 1)) ≫ ·) (toCyclic.map_comp _ _))))

end CyclicCategory

end TauCeti
