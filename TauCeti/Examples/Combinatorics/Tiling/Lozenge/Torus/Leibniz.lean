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
  them have sign `−1` and three have sign `+1` (`ncard_setOf_torusTilingSign_two_two_eq_neg_one`).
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

/-- The floor tiling of the `2 × 2` torus, of height change `(1, 1)`. -/
def floorTiling : Set TriEdge :=
  choiceEdges 2 2 floorChoice

/-- The permutation of the floor tiling is the `4`-cycle
`(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)`. -/
private theorem torusColumn_floorChoice_eq (u : Fin 2 × Fin 2) :
    torusColumn u (floorChoice u) =
      (Equiv.swap (0, 0) (1, 0) * Equiv.swap (1, 0) (1, 1) * Equiv.swap (1, 1) (0, 1) :
        Equiv.Perm (Fin 2 × Fin 2)) u := by
  obtain ⟨u₁, u₂⟩ := u
  fin_cases u₁ <;> fin_cases u₂ <;> simp +decide [floorChoice, Equiv.swap_apply_def]

theorem isTorusTiling_floorTiling : IsTorusTiling 2 2 floorTiling := by
  refine (isTorusTiling_choiceEdges_iff floorChoice).2 ?_
  simp only [torusColumn_floorChoice_eq]
  exact Equiv.bijective _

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
/-- **Six of the nine tilings of the `2 × 2` torus have sign `−1` in `det K₀₀`**, and the other
three have sign `+1`. -/
theorem ncard_setOf_torusTilingSign_two_two_eq_neg_one :
    {M | IsTorusTiling 2 2 M ∧ torusTilingSign 2 2 0 0 M = -1}.ncard = 6 := by
  set T := (finite_setOf_isTorusTiling (n₁ := 2) (n₂ := 2) (by norm_num) (by norm_num)).toFinset
  set p : Set TriEdge → Prop := fun M => torusTilingSign 2 2 0 0 M = -1
  have hT : T.card = 9 := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_setOf_isTorusTiling (by norm_num) (by norm_num)),
      TorusBoltzmannChecks.ncard_setOf_isTorusTiling_two_two]
  have hN : ∑ M ∈ T.filter p, torusTilingSign 2 2 0 0 M = -((T.filter p).card : ℝ) := by
    rw [Finset.sum_congr rfl fun M hM => (Finset.mem_filter.1 hM).2]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    rfl
  have hP : ∑ M ∈ T.filter (¬ p ·), torusTilingSign 2 2 0 0 M = ((T.filter (¬ p ·)).card : ℝ) := by
    rw [Finset.sum_congr rfl fun M hM => ((torusTilingSign_eq_one_or_neg_one 0 0
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hM).1)).resolve_right
        (Finset.mem_filter.1 hM).2)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hsum := sum_torusTilingSign_two_two_zero_zero
  rw [← Finset.sum_filter_add_sum_filter_not T p, hN, hP] at hsum
  have hcard := Finset.card_filter_add_card_filter_not (s := T) p
  have h6 : (T.filter p).card = 6 := by
    have : ((T.filter p).card : ℝ) = 6 := by
      have : ((T.filter p).card : ℝ) + (T.filter (¬ p ·)).card = 9 := by
        exact_mod_cast hcard.trans hT
      linarith
    exact_mod_cast this
  rw [← h6, ← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [T, p]

end TauCeti.Examples.LozengeTorusSignChecks
