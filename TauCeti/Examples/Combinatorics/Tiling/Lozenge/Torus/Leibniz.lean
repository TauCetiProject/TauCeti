/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Leibniz
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Boltzmann

/-!
# Checks: the sign of a torus tiling

* `n₁ = n₂ = 1`: the tiling `M₁` by lozenges of type 1 (height change `(1, 0)`) has sign `(−1)^b`
  in `det K_{ab}`, the tiling `M₂` by lozenges of type 2 (height change `(0, 1)`) has sign
  `(−1)^a`, and the all-type-3 tiling `M₃` has sign `+1`, matching the three summands
  `(−1)^b w₁`, `(−1)^a w₂`, `w₃` of the single entry of `K_{ab}`. On the `1 × 1` torus the
  permutation of a tiling is the identity, so its sign is the twist sign of its lozenge.
* `n₁ = n₂ = 2`: the floor tiling `floorTiling`, of height change `(1, 1)`, picks direction `1`
  at `W(0, 0)` and `W(1, 1)` and direction `0` at `W(1, 0)` and `W(0, 1)`. Its permutation is the
  `4`-cycle `(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)`, with one type-2 lozenge on the vertical
  seam and one type-1 lozenge on the horizontal seam, so its sign is `−(−1)^{a + b}`
  (`torusTilingSign_floorTiling`), which is `(−1)^{h₁h₂ + (n₂+1+b)h₁ + (n₁+1+a)h₂}` at
  `h = (1, 1)`, and `−1` for `a = b = 0`.
* `n₁ = n₂ = 2`, `a = b = 0`: the signs of the nine torus tilings sum to `det K₀₀ = −3`
  (`sum_torusTilingSign_two_two_zero_zero`), by the Leibniz expansion at unit weights; so six of
  them have sign `−1` (`ncard_setOf_torusTilingSign_two_two_zero_zero_eq_neg_one_eq_six`), and so,
  every sign being `±1`, the other three have sign `+1`.
-/

public section

namespace TauCeti.Examples.LozengeTorusSignChecks

open TauCeti

/-- On the `1 × 1` torus the sign of the tiling `M_{k+1}` by lozenges of a single type is the
twist sign of its lozenge. -/
theorem torusTilingSign_one_one (a b : Fin 2) (k : Fin 3) :
    torusTilingSign 1 1 a b (edgesOfDir k) = torusTwist a b (0 : Fin 1 × Fin 1) k := by
  have h : Function.Bijective fun u : Fin 1 × Fin 1 =>
      torusColumn u (torusChoice 1 1 (edgesOfDir k) u) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  rw [torusTilingSign_of_bijective a b h, Subsingleton.elim (Equiv.ofBijective _ h) 1]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  rw [Fintype.prod_subsingleton _ 0, torusChoice_edgesOfDir]

/-- **The type-1 tiling of the `1 × 1` torus has sign `(−1)^b`.** -/
example (a b : Fin 2) : torusTilingSign 1 1 a b (edgesOfDir 0) = (-1) ^ (b : ℕ) := by
  rw [torusTilingSign_one_one, torusTwist_def]
  simp

/-- **The type-2 tiling of the `1 × 1` torus has sign `(−1)^a`.** -/
example (a b : Fin 2) : torusTilingSign 1 1 a b (edgesOfDir 1) = (-1) ^ (a : ℕ) := by
  rw [torusTilingSign_one_one, torusTwist_def]
  simp

/-- **The type-3 tiling of the `1 × 1` torus has sign `+1`.** -/
example (a b : Fin 2) : torusTilingSign 1 1 a b (edgesOfDir 2) = 1 :=
  torusTilingSign_edgesOfDir_two a b

/-! ### The `2 × 2` torus -/

/-- The direction choice of the floor tiling of the `2 × 2` torus: direction `1` at `W(0, 0)` and
`W(1, 1)`, direction `0` at `W(1, 0)` and `W(0, 1)`. -/
def floorChoice (u : Fin 2 × Fin 2) : Fin 3 :=
  if u.1 = u.2 then 1 else 0

/-- The floor tiling of the `2 × 2` torus, of height change `(1, 1)`: the tiling of the floor
height `⌊(2x + 2y)/4⌋` (`floorTiling_eq_tilingOfHeight_floorHeight`). -/
def floorTiling : Set TriEdge :=
  choiceEdges 2 2 floorChoice

open Fin.CommRing in
/-- `floorTiling` is the tiling of the floor height `⌊(2x + 2y)/4⌋` of `(a, b) = (1, 1)`. -/
theorem floorTiling_eq_tilingOfHeight_floorHeight :
    floorTiling = tilingOfHeight (floorHeight 2 2 1 1) := by
  have h2 (m : ℤ) : ((2 * m : ℤ) : Fin 2) = 0 :=
    (CharP.intCast_eq_zero_iff (Fin 2) 2 _).2 (dvd_mul_right 2 m)
  ext ⟨⟨x, y⟩, k⟩
  obtain ⟨p, rfl | rfl⟩ := Int.even_or_odd' x <;> obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' y <;>
    fin_cases k <;>
    simp [floorTiling, mem_choiceEdges, floorHeight_def, floorChoice, torusIndex_def, h2,
      show (-1 : Fin 2) = 1 by decide] <;> omega

/-- The height change of the floor tiling is `(1, 1)`. -/
example : heightChange 2 2 floorTiling = (1, 1) := by
  rw [floorTiling_eq_tilingOfHeight_floorHeight]
  exact (isTorusTiling_tilingOfHeight_floorHeight (by norm_num) (by norm_num) (by norm_num)).2

/-- The permutation of the floor tiling is the `4`-cycle
`(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)`. -/
private theorem torusColumn_floorChoice_eq (u : Fin 2 × Fin 2) :
    torusColumn u (floorChoice u) =
      (Equiv.swap (0, 0) (1, 0) * Equiv.swap (1, 0) (1, 1) * Equiv.swap (1, 1) (0, 1) :
        Equiv.Perm (Fin 2 × Fin 2)) u := by
  obtain ⟨u₁, u₂⟩ := u
  fin_cases u₁ <;> fin_cases u₂ <;> simp +decide [floorChoice, Equiv.swap_apply_def]

/-- The floor tiling is a tiling of the `2 × 2` torus. -/
theorem isTorusTiling_floorTiling : IsTorusTiling 2 2 floorTiling :=
  floorTiling_eq_tilingOfHeight_floorHeight ▸
    (isTorusTiling_tilingOfHeight_floorHeight (by norm_num) (by norm_num) (by norm_num)).1

/-- **The sign of the floor tiling** of the `2 × 2` torus is `−(−1)^{a + b}`: a `4`-cycle, one
type-2 lozenge on the vertical seam and one type-1 lozenge on the horizontal seam. -/
theorem torusTilingSign_floorTiling (a b : Fin 2) :
    torusTilingSign 2 2 a b floorTiling = -((-1) ^ ((a : ℕ) + b)) := by
  have h : Function.Bijective fun u : Fin 2 × Fin 2 =>
      torusColumn u (torusChoice 2 2 floorTiling u) :=
    isTorusTiling_floorTiling.bijective_torusColumn_torusChoice
  have hσ : Equiv.ofBijective _ h =
      Equiv.swap (0, 0) (1, 0) * Equiv.swap (1, 0) (1, 1) * Equiv.swap (1, 1) (0, 1) :=
    Equiv.ext fun u => by simp [floorTiling, torusColumn_floorChoice_eq]
  rw [torusTilingSign_of_bijective a b h, hσ]
  simp only [floorTiling, torusChoice_choiceEdges, Fintype.prod_prod_type, Fin.prod_univ_two,
    map_mul, Equiv.Perm.sign_swap', floorChoice, torusTwist_def]
  simp [pow_add]
  ring

/-- The sign of the floor tiling agrees with `(−1)^{h₁h₂ + (n₂+1+b)h₁ + (n₁+1+a)h₂}` at
`n = (2, 2)`, `h = (1, 1)`. -/
example (a b : Fin 2) :
    torusTilingSign 2 2 a b floorTiling =
      (-1) ^ (1 * 1 + (2 + 1 + (b : ℕ)) * 1 + (2 + 1 + (a : ℕ)) * 1) := by
  rw [torusTilingSign_floorTiling]
  ring

/-- For `a = b = 0` the floor tiling has sign `−1`. -/
example : torusTilingSign 2 2 0 0 floorTiling = -1 := by
  simp [torusTilingSign_floorTiling]

open Classical in
/-- **The signs of the nine tilings of the `2 × 2` torus sum to `det K₀₀ = −3`.** -/
theorem sum_torusTilingSign_two_two_zero_zero :
    ∑ M ∈ (finite_setOf_isTorusTiling (n₁ := 2) (n₂ := 2) (by norm_num) (by norm_num)).toFinset,
      torusTilingSign 2 2 0 0 M = -3 := by
  rw [← TorusKasteleynChecks.det_twistedKasteleyn_two_two_zero_zero,
    det_twistedKasteleyn_eq_sum_of_periodic (fun _ _ _ => rfl)]
  simp

open Classical in
/-- **Six of the nine tilings of the `2 × 2` torus have sign `−1` in `det K₀₀`** (so, every sign
being `±1`, the other three have sign `+1`). -/
theorem ncard_setOf_torusTilingSign_two_two_zero_zero_eq_neg_one_eq_six :
    {M | IsTorusTiling 2 2 M ∧ torusTilingSign 2 2 0 0 M = -1}.ncard = 6 := by
  set T := (finite_setOf_isTorusTiling (n₁ := 2) (n₂ := 2) (by norm_num) (by norm_num)).toFinset
  set p : Set TriEdge → Prop := fun M => torusTilingSign 2 2 0 0 M = -1
  have hT : T.card = 9 := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_setOf_isTorusTiling (by norm_num) (by norm_num)),
      TorusBoltzmannChecks.ncard_setOf_isTorusTiling_two_two]
  have hsum : ∑ M ∈ T, (if p M then (-1 : ℝ) else 1) = -3 := by
    rw [← sum_torusTilingSign_two_two_zero_zero]
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with h
    · exact h.symm
    · exact ((torusTilingSign_eq_one_or_neg_one 0 0
        ((Set.Finite.mem_toFinset _).1 hM)).resolve_right h).symm
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hcard : ((T.filter p).card : ℝ) + (T.filter (¬ p ·)).card = 9 := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not p).trans hT
  have h6 : (T.filter p).card = 6 := by
    have : ((T.filter p).card : ℝ) = 6 := by linarith
    exact_mod_cast this
  rw [← h6, ← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [T, p]

end TauCeti.Examples.LozengeTorusSignChecks
