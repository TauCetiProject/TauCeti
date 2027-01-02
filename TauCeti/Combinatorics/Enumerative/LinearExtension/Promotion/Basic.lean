/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PromotionWord
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Tau

/-!
# Promotion and evacuation of linear extensions

Let `P` be a poset with `n` elements, and let `τ_i` exchange the elements in the positions `i` and
`i + 1` of a linear extension of `P` when they are incomparable, and do nothing otherwise
(`TauCeti.LinExt.tau`). This file defines three permutations of the linear extensions of `P` as
words in the `τ_i`, whose letters are applied from left to right:

* promotion `∂` is the word `τ_0 τ_1 ⋯ τ_(n-2)`, so `∂ = τ_(n-2) ∘ ⋯ ∘ τ_1 ∘ τ_0`;
* evacuation `ε` is the word `(τ_0 ⋯ τ_(n-2)) (τ_0 ⋯ τ_(n-3)) ⋯ (τ_0 τ_1) (τ_0)`;
* dual evacuation `ε*` is the word `(τ_(n-2) ⋯ τ_0) (τ_(n-2) ⋯ τ_1) ⋯ (τ_(n-2))`.

Schützenberger's theorem holds for them: `ε` and `ε*` are involutions, `∂ⁿ = ε* ∘ ε` and
`∂ ∘ ε ∘ ∂ = ε`; also `∂ ∘ ε* ∘ ∂ = ε*`. In `∂ⁿ = ε* ∘ ε` evacuation is applied first; the two
factors do not commute in general.

The three operators commute with order isomorphisms. Reversing words carries linear extensions of
`P` to linear extensions of `Pᵒᵈ` (`TauCeti.LinExt.dualEquiv`); it exchanges `ε` and `ε*`, and it
exchanges `∂` and `∂⁻¹`.

As for the `τ_i`, everything is stated for a preorder `P`.

## Main definitions

* `TauCeti.LinExt.promotion P n`, `TauCeti.LinExt.evacuation P n`,
  `TauCeti.LinExt.dualEvacuation P n`: the operators `∂`, `ε` and `ε*`, as permutations of
  `TauCeti.LinExt P n`.

## Main results

* `TauCeti.LinExt.evacuation_mul_self`, `TauCeti.LinExt.dualEvacuation_mul_self`,
  `TauCeti.LinExt.promotion_pow_eq_dualEvacuation_mul_evacuation`,
  `TauCeti.LinExt.promotion_mul_evacuation_mul_promotion`: Schützenberger's theorem.
* `TauCeti.LinExt.promotion_mul_dualEvacuation_mul_promotion`: the relation `∂ ∘ ε* ∘ ∂ = ε*`.
* `TauCeti.LinExt.dualEquiv_promotion`, `TauCeti.LinExt.dualEquiv_evacuation`,
  `TauCeti.LinExt.dualEquiv_dualEvacuation`: the behavior under reversal of words.
* `OrderIso.linExtCongr_promotion`, `OrderIso.linExtCongr_evacuation`,
  `OrderIso.linExtCongr_dualEvacuation`: naturality in the poset.

## References

* M.-P. Schützenberger, *Promotion des morphismes d'ensembles ordonnés*, Discrete Math. 2 (1972),
  73–94.
* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, Theorem 2.1
  and its proof.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.20, Theorem 3.20.1.
* The derivation of the theorem from the word identities follows AxiomMath/EnumerativeCombinatorics
  (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`:
  `EnumerativeCombinatorics.evacuation_evacuation_labelFn`,
  `EnumerativeCombinatorics.promotion_iterate_card_labelFn` and
  `EnumerativeCombinatorics.promotion_evacuation_promotion_labelFn`. The comparison of `ε*` with
  evacuation in the opposite order follows
  `EnumerativeCombinatorics.dualEvacuation_labelFn_eq_tauAct`. There the operators are defined on
  label functions `P → ℕ`: promotion by sliding labels, evacuation by repeated promotion, and dual
  evacuation by evacuation in the opposite order; they are then shown to be given by these words.
-/

public section

namespace TauCeti

open Equiv

namespace LinExt

section Defs

variable (P : Type*) [Preorder P] (n : ℕ)

/-- Promotion `∂ = τ_(n-2) ∘ ⋯ ∘ τ_1 ∘ τ_0` of linear extensions. It is the inverse of the product
`δ_(n-1) = τ_0 τ_1 ⋯ τ_(n-2)` of permutations, as that product applies `τ_(n-2)` first. -/
noncomputable def promotion : Perm (LinExt P n) := (deltaWord (tauPerm P n) (n - 1))⁻¹

/-- Evacuation `ε` of linear extensions: the word `γ_(n-1) = δ_(n-1) δ_(n-2) ⋯ δ_1` in the `τ_i`,
where `δ_j = τ_0 τ_1 ⋯ τ_(j-1)`, its letters applied from left to right. -/
noncomputable def evacuation : Perm (LinExt P n) := (gammaWord (tauPerm P n) (n - 1))⁻¹

/-- Dual evacuation `ε*` of linear extensions: the word `γ*_(n-1)` in the `τ_i`, which is the
product over `k = 0, …, n - 2` of the words `τ_(n-2) τ_(n-3) ⋯ τ_k`, its letters applied from left
to right. It is evacuation in the opposite order, by `TauCeti.LinExt.dualEquiv_dualEvacuation`. -/
noncomputable def dualEvacuation : Perm (LinExt P n) := (gammaStarWord (tauPerm P n) (n - 1))⁻¹

theorem promotion_def : promotion P n = (deltaWord (tauPerm P n) (n - 1))⁻¹ := (rfl)

theorem evacuation_def : evacuation P n = (gammaWord (tauPerm P n) (n - 1))⁻¹ := (rfl)

theorem dualEvacuation_def : dualEvacuation P n = (gammaStarWord (tauPerm P n) (n - 1))⁻¹ := (rfl)

/-- The inverse of promotion is `∂⁻¹ = τ_0 ∘ τ_1 ∘ ⋯ ∘ τ_(n-2)`. -/
theorem promotion_inv : (promotion P n)⁻¹ = deltaWord (tauPerm P n) (n - 1) :=
  inv_inv _

/-- Promotion is the product `τ_(n-2) ⋯ τ_1 τ_0` of permutations. -/
theorem promotion_eq_prod :
    promotion P n = ((List.range (n - 1)).reverse.map (tauPerm P n)).prod :=
  inv_eq_of_mul_eq_one_right <| deltaWord_mul_prod_map_reverse_range fun i _ => tauPerm_mul_self i

/-- **Schützenberger's theorem**: evacuation is an involution. -/
@[simp]
theorem evacuation_mul_self : evacuation P n * evacuation P n = 1 := by
  rw [evacuation, ← mul_inv_rev, ← sq,
    gammaWord_sq (fun i _ => tauPerm_mul_self i) fun _ _ h _ => commute_tauPerm h, inv_one]

/-- **Schützenberger's theorem**: dual evacuation is an involution. -/
@[simp]
theorem dualEvacuation_mul_self : dualEvacuation P n * dualEvacuation P n = 1 := by
  rw [dualEvacuation, ← mul_inv_rev, ← sq,
    gammaStarWord_sq (fun i _ => tauPerm_mul_self i) fun _ _ h _ => commute_tauPerm h, inv_one]

@[simp]
theorem evacuation_inv : (evacuation P n)⁻¹ = evacuation P n :=
  inv_eq_of_mul_eq_one_left (evacuation_mul_self P n)

@[simp]
theorem dualEvacuation_inv : (dualEvacuation P n)⁻¹ = dualEvacuation P n :=
  inv_eq_of_mul_eq_one_left (dualEvacuation_mul_self P n)

/-- Evacuation is also the product `γ_(n-1)` of permutations, as it is an involution. -/
theorem evacuation_eq_gammaWord : evacuation P n = gammaWord (tauPerm P n) (n - 1) := by
  rw [← evacuation_inv, evacuation, inv_inv]

/-- Dual evacuation is also the product `γ*_(n-1)` of permutations, as it is an involution. -/
theorem dualEvacuation_eq_gammaStarWord :
    dualEvacuation P n = gammaStarWord (tauPerm P n) (n - 1) := by
  rw [← dualEvacuation_inv, dualEvacuation, inv_inv]

@[simp]
theorem evacuation_symm : (evacuation P n).symm = evacuation P n := by
  rw [← Perm.inv_def, evacuation_inv]

@[simp]
theorem dualEvacuation_symm : (dualEvacuation P n).symm = dualEvacuation P n := by
  rw [← Perm.inv_def, dualEvacuation_inv]

/-- **Schützenberger's theorem**: `∂ⁿ = ε* ∘ ε`, where evacuation is applied first. -/
theorem promotion_pow_eq_dualEvacuation_mul_evacuation :
    promotion P n ^ n = dualEvacuation P n * evacuation P n := by
  rcases n with _ | n
  · simp [evacuation, dualEvacuation]
  · rw [promotion, evacuation, dualEvacuation, Nat.add_sub_cancel, inv_pow, ← mul_inv_rev,
      deltaWord_pow_succ_eq_gammaWord_mul_gammaStarWord (fun i _ => tauPerm_mul_self i)
        fun _ _ h _ => commute_tauPerm h]

/-- **Schützenberger's theorem**: `∂ ∘ ε ∘ ∂ = ε`. -/
theorem promotion_mul_evacuation_mul_promotion :
    promotion P n * evacuation P n * promotion P n = evacuation P n := by
  rw [promotion, evacuation, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc,
    deltaWord_mul_gammaWord_mul_deltaWord (fun i _ => tauPerm_mul_self i)
      fun _ _ h _ => commute_tauPerm h]

/-- The dual form of `TauCeti.LinExt.promotion_mul_evacuation_mul_promotion`:
`∂ ∘ ε* ∘ ∂ = ε*`. -/
theorem promotion_mul_dualEvacuation_mul_promotion :
    promotion P n * dualEvacuation P n * promotion P n = dualEvacuation P n := by
  rw [promotion, dualEvacuation, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc,
    deltaWord_mul_gammaStarWord_mul_deltaWord (fun i _ => tauPerm_mul_self i)
      fun _ _ h _ => commute_tauPerm h]

variable {n}

@[simp]
theorem promotion_of_le_one (hn : n ≤ 1) : promotion P n = 1 := by
  simp [promotion, Nat.sub_eq_zero_of_le hn]

@[simp]
theorem evacuation_of_le_one (hn : n ≤ 1) : evacuation P n = 1 := by
  simp [evacuation, Nat.sub_eq_zero_of_le hn]

@[simp]
theorem dualEvacuation_of_le_one (hn : n ≤ 1) : dualEvacuation P n = 1 := by
  simp [dualEvacuation, Nat.sub_eq_zero_of_le hn]

end Defs

variable {P : Type*} [Preorder P] {n : ℕ} (w : LinExt P n)

/-- Promotion applies `τ_0`, then `τ_1`, and so on up to `τ_(n-2)`. -/
theorem promotion_apply : promotion P n w = (List.range (n - 1)).foldl tau w := by
  rw [foldl_tau, promotion, deltaWord_def]

/-- The inverse of promotion applies `τ_(n-2)`, then `τ_(n-3)`, and so on down to `τ_0`. -/
theorem promotion_symm_apply :
    (promotion P n).symm w = (List.range (n - 1)).reverse.foldl tau w := by
  rw [foldl_tau, ← promotion_eq_prod, Perm.inv_def]

/-- Evacuation applies the words `τ_0 τ_1 ⋯ τ_j` for `j = n - 2, …, 1, 0`, in this order. -/
theorem evacuation_apply :
    evacuation P n w =
      ((List.range (n - 1)).reverse.flatMap fun j => List.range (j + 1)).foldl tau w := by
  rw [foldl_tau, evacuation, gammaWord_def]
  simp [List.flatMap, List.prod_flatten, deltaWord_def, Function.comp_def]

/-- Dual evacuation applies the words `τ_(n-2) τ_(n-3) ⋯ τ_k` for `k = 0, 1, …, n - 2`, in this
order. -/
theorem dualEvacuation_apply :
    dualEvacuation P n w =
      ((List.range (n - 1)).flatMap fun k =>
        (List.range' k (n - 1 - k)).reverse).foldl tau w := by
  rw [foldl_tau, dualEvacuation, gammaStarWord_def]
  simp [List.flatMap, List.prod_flatten, Function.comp_def]

@[simp]
theorem evacuation_evacuation : evacuation P n (evacuation P n w) = w := by
  rw [← Perm.mul_apply, evacuation_mul_self, Perm.one_apply]

@[simp]
theorem dualEvacuation_dualEvacuation : dualEvacuation P n (dualEvacuation P n w) = w := by
  rw [← Perm.mul_apply, dualEvacuation_mul_self, Perm.one_apply]

@[simp]
theorem promotion_evacuation_promotion :
    promotion P n (evacuation P n (promotion P n w)) = evacuation P n w :=
  congr($(promotion_mul_evacuation_mul_promotion P n) w)

@[simp]
theorem promotion_dualEvacuation_promotion :
    promotion P n (dualEvacuation P n (promotion P n w)) = dualEvacuation P n w :=
  congr($(promotion_mul_dualEvacuation_mul_promotion P n) w)

/-- Conjugation by the reversal of words carries `τ_i` to `τ_(n-2-i)`. -/
private theorem permCongrHom_dualEquiv_tauPerm {i : ℕ} (hi : i < n - 1) :
    (dualEquiv P n).permCongrHom (tauPerm P n i) = tauPerm Pᵒᵈ n (n - 1 - 1 - i) := by
  ext1 w
  obtain ⟨w, rfl⟩ := (dualEquiv P n).surjective w
  simpa [Nat.sub_sub] using w.dualEquiv_tau (i := i) (by omega)

/-- Reversal of words carries promotion to the inverse of promotion in the opposite order. -/
@[simp]
theorem dualEquiv_promotion :
    dualEquiv P n (promotion P n w) = (promotion Pᵒᵈ n).symm (dualEquiv P n w) := by
  have h : (dualEquiv P n).permCongrHom (promotion P n) = (promotion Pᵒᵈ n)⁻¹ := by
    rw [promotion, promotion_eq_prod, prod_map_reverse_range_eq_deltaWord, map_inv, map_deltaWord,
      deltaWord_congr fun i hi => permCongrHom_dualEquiv_tauPerm hi]
  simpa using congr($h (dualEquiv P n w))

/-- Reversal of words carries the inverse of promotion to promotion in the opposite order: `∂⁻¹` is
the composite of the reversal, promotion in `Pᵒᵈ` and the reversal back. -/
@[simp]
theorem dualEquiv_promotion_symm :
    dualEquiv P n ((promotion P n).symm w) = promotion Pᵒᵈ n (dualEquiv P n w) := by
  rw [← symm_apply_eq, ← dualEquiv_promotion, apply_symm_apply]

/-- Reversal of words carries evacuation to dual evacuation in the opposite order. -/
@[simp]
theorem dualEquiv_evacuation :
    dualEquiv P n (evacuation P n w) = dualEvacuation Pᵒᵈ n (dualEquiv P n w) := by
  have h : (dualEquiv P n).permCongrHom (evacuation P n) = dualEvacuation Pᵒᵈ n := by
    rw [evacuation, dualEvacuation, gammaStarWord_eq_gammaWord, map_inv, map_gammaWord,
      gammaWord_congr fun i hi => permCongrHom_dualEquiv_tauPerm hi]
  simpa using congr($h (dualEquiv P n w))

/-- Reversal of words carries dual evacuation to evacuation in the opposite order: `ε*` is the
composite of the reversal, evacuation in `Pᵒᵈ` and the reversal back. -/
@[simp]
theorem dualEquiv_dualEvacuation :
    dualEquiv P n (dualEvacuation P n w) = evacuation Pᵒᵈ n (dualEquiv P n w) := by
  have h : (dualEquiv P n).permCongrHom (dualEvacuation P n) = evacuation Pᵒᵈ n := by
    rw [evacuation, dualEvacuation, gammaStarWord_eq_gammaWord, map_inv, map_gammaWord,
      gammaWord_congr fun i hi => ?_]
    rw [permCongrHom_dualEquiv_tauPerm (by omega), show n - 1 - 1 - (n - 1 - 1 - i) = i by omega]
  simpa using congr($h (dualEquiv P n w))

section cast

variable {m : ℕ} (v : LinExt P m) (h : m = n)

/-- Promotion commutes with the change of the number of letters to an equal one. -/
@[simp]
theorem promotion_cast : promotion P n (v.cast h) = (promotion P m v).cast h := by
  subst h
  simp

/-- The inverse of promotion commutes with the change of the number of letters to an equal one. -/
@[simp]
theorem promotion_symm_cast :
    (promotion P n).symm (v.cast h) = ((promotion P m).symm v).cast h := by
  subst h
  simp

/-- Evacuation commutes with the change of the number of letters to an equal one. -/
@[simp]
theorem evacuation_cast : evacuation P n (v.cast h) = (evacuation P m v).cast h := by
  subst h
  simp

/-- Dual evacuation commutes with the change of the number of letters to an equal one. -/
@[simp]
theorem dualEvacuation_cast :
    dualEvacuation P n (v.cast h) = (dualEvacuation P m v).cast h := by
  subst h
  simp

end cast

end LinExt

end TauCeti

namespace OrderIso

open TauCeti

variable {P Q : Type*} [Preorder P] [Preorder Q] {n : ℕ} (e : P ≃o Q) (w : LinExt P n)

/-- Promotion is natural in the poset. -/
@[simp]
theorem linExtCongr_promotion :
    e.linExtCongr n (LinExt.promotion P n w) = LinExt.promotion Q n (e.linExtCongr n w) := by
  simp only [LinExt.promotion_apply, linExtCongr_foldl_tau]

/-- The inverse of promotion is natural in the poset. -/
@[simp]
theorem linExtCongr_promotion_symm :
    e.linExtCongr n ((LinExt.promotion P n).symm w) =
      (LinExt.promotion Q n).symm (e.linExtCongr n w) := by
  simp only [LinExt.promotion_symm_apply, linExtCongr_foldl_tau]

/-- Evacuation is natural in the poset. -/
@[simp]
theorem linExtCongr_evacuation :
    e.linExtCongr n (LinExt.evacuation P n w) = LinExt.evacuation Q n (e.linExtCongr n w) := by
  simp only [LinExt.evacuation_apply, linExtCongr_foldl_tau]

/-- Dual evacuation is natural in the poset. -/
@[simp]
theorem linExtCongr_dualEvacuation :
    e.linExtCongr n (LinExt.dualEvacuation P n w) =
      LinExt.dualEvacuation Q n (e.linExtCongr n w) := by
  simp only [LinExt.dualEvacuation_apply, linExtCongr_foldl_tau]

end OrderIso
