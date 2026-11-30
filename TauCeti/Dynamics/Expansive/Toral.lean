/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Normed.Operator.SpectralPower

/-!
# Expanding toral endomorphisms are positively expansive

Let `A` be an integer matrix all of whose complex eigenvalues have modulus `> 1` (so `det A ≠ 0`).
Then the toral endomorphism `TauCeti.toralEndomorphism A` of `UnitAddTorus ι = (ℝ / ℤ)^ι`, with
its sup metric, is positively expansive (`TauCeti.isPositivelyExpansive_toralEndomorphism`).

By `LinearMap.exists_two_mul_norm_le_norm_pow_apply_of_one_lt_aroots`, some power `B = A^N` of
the real matrix at least doubles every sup norm. Choose `δ > 0` with `‖B‖ δ < 1/2`. If two points
stayed `δ`-close at all times, their difference `d` would lift to a vector `v` with `‖v‖ = ‖d‖`
and coordinates in `[-1/2, 1/2]`. Inductively `‖Bᵏ v‖ ≤ δ`: since `‖Bᵏ⁺¹ v‖ < 1/2`, the sup norm
of `Bᵏ⁺¹ v` is the torus norm of its image `Tᴺ⁽ᵏ⁺¹⁾ d`, which is at most `δ`. But
`‖Bᵏ v‖ ≥ 2ᵏ ‖v‖`, so `v = 0` and the points agree.

## Main results

* `TauCeti.UnitAddTorus.norm_coe_pi_of_abs_le`: on vectors with coordinates in `[-1/2, 1/2]`,
  the quotient map to the torus preserves the sup norm.
* `TauCeti.UnitAddTorus.exists_coe_pi_eq`: every point of the torus lifts to such a vector of
  the same norm.
* `TauCeti.eq_zero_of_forall_norm_toralEndomorphism_iterate_le`: the key step, for a power of
  the matrix that doubles norms.
* `TauCeti.isPositivelyExpansive_toralEndomorphism`: expanding toral endomorphisms are positively
  expansive.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι]

namespace UnitAddTorus

/-- On vectors with coordinates in `[-1/2, 1/2]`, the quotient map `ℝ^ι → (ℝ / ℤ)^ι` preserves
the sup norm. -/
theorem norm_coe_pi_of_abs_le {t : ι → ℝ} (ht : ∀ i, |t i| ≤ 1 / 2) :
    ‖(fun i ↦ (t i : UnitAddCircle) : UnitAddTorus ι)‖ = ‖t‖ := by
  have hi (i : ι) : ‖(t i : UnitAddCircle)‖ = ‖t i‖ := by
    rw [Real.norm_eq_abs]
    exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using ht i)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · exact (hi i).trans_le (norm_le_pi_norm t i)
  · exact (hi i).symm.trans_le (norm_le_pi_norm (fun i ↦ (t i : UnitAddCircle)) i)

/-- Every point of the torus `(ℝ / ℤ)^ι` is the image of a vector with coordinates in
`[-1/2, 1/2]` and the same sup norm. -/
theorem exists_coe_pi_eq (d : UnitAddTorus ι) :
    ∃ t : ι → ℝ, (fun i ↦ (t i : UnitAddCircle)) = d ∧ (∀ i, |t i| ≤ 1 / 2) ∧ ‖t‖ = ‖d‖ := by
  choose s hs using fun i ↦ QuotientAddGroup.mk_surjective (d i)
  have hround (x : ℝ) : ((x - round x : ℝ) : UnitAddCircle) = x := by
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  have hcoe : (fun i ↦ ((s i - round (s i) : ℝ) : UnitAddCircle)) = d :=
    funext fun i ↦ (hround (s i)).trans (hs i)
  have habs (i : ι) : |s i - round (s i)| ≤ 1 / 2 := abs_sub_round (s i)
  exact ⟨_, hcoe, habs, by rw [← norm_coe_pi_of_abs_le habs, hcoe]⟩

end UnitAddTorus

/-- The iterates of a toral endomorphism are additive. -/
theorem toralEndomorphism_iterate_sub (A : Matrix ι ι ℤ) (n : ℕ) (a b : UnitAddTorus ι) :
    (toralEndomorphism A)^[n] (a - b) =
      (toralEndomorphism A)^[n] a - (toralEndomorphism A)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

variable [DecidableEq ι]


/-- The toral endomorphism of `A` intertwines the real matrix action with the quotient map, for
all iterates. -/
theorem toralEndomorphism_iterate_coe_pi (A : Matrix ι ι ℤ) (n : ℕ) (t : ι → ℝ) :
    (toralEndomorphism A)^[n] (fun i ↦ (t i : UnitAddCircle)) =
      fun k ↦ ((((A.map ((↑) : ℤ → ℝ)).toLin' ^ n) t k : ℝ) : UnitAddCircle) := by
  have hsemi : Function.Semiconj (fun t : ι → ℝ ↦ fun i ↦ (t i : UnitAddCircle))
      (A.map ((↑) : ℤ → ℝ)).toLin' (toralEndomorphism A) := fun t ↦ by
    rw [toLin'_apply, toralEndomorphism_coe_pi]
  rw [← hsemi.iterate_right n t, FunLike.coe_pow_eq_iterate]

/-- If a power `B = A^N` of the real matrix at least doubles every sup norm and `‖B‖ δ < 1/2`,
then the only point of the torus whose forward orbit stays in the `δ`-ball around `0` is `0`. -/
theorem eq_zero_of_forall_norm_toralEndomorphism_iterate_le (A : Matrix ι ι ℤ) {N : ℕ}
    (hdouble : ∀ v, 2 * ‖v‖ ≤ ‖((A.map ((↑) : ℤ → ℝ)).toLin' ^ N) v‖) {δ : ℝ}
    (hKδ : ‖LinearMap.toContinuousLinearMap ((A.map ((↑) : ℤ → ℝ)).toLin' ^ N)‖ * δ < 1 / 2)
    {d : UnitAddTorus ι} (hd : ∀ n, ‖(toralEndomorphism A)^[n] d‖ ≤ δ) : d = 0 := by
  set B := (A.map ((↑) : ℤ → ℝ)).toLin' ^ N
  obtain ⟨v, hv, -, hvd⟩ := UnitAddTorus.exists_coe_pi_eq d
  -- The lift stays `δ`-small: while its image is below `1/2`, its norm is the torus norm.
  have hBk (k : ℕ) : ‖(B ^ k) v‖ ≤ δ := by
    induction k with
    | zero => simpa [hvd] using hd 0
    | succ k ih =>
      have hlt : ‖(B ^ (k + 1)) v‖ < 1 / 2 := by
        rw [pow_succ' B, mul_apply_eq_comp]
        calc ‖B ((B ^ k) v)‖ ≤ ‖LinearMap.toContinuousLinearMap B‖ * ‖(B ^ k) v‖ :=
              (LinearMap.toContinuousLinearMap B).le_opNorm _
          _ ≤ ‖LinearMap.toContinuousLinearMap B‖ * δ := by gcongr
          _ < 1 / 2 := hKδ
      have habs (i : ι) : |(B ^ (k + 1)) v i| ≤ 1 / 2 := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm _ i).trans hlt.le
      rw [← UnitAddTorus.norm_coe_pi_of_abs_le habs]
      have := hd (N * (k + 1))
      rwa [← hv, toralEndomorphism_iterate_coe_pi, pow_mul] at this
  -- But the powers of `B` double the norm.
  have hgrow (k : ℕ) : 2 ^ k * ‖v‖ ≤ ‖(B ^ k) v‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' B, mul_apply_eq_comp, pow_succ' (2 : ℝ), mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (hdouble _)
  have hv0 : v = 0 := by
    by_contra hv0
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (δ / ‖v‖) one_lt_two
    have := (hgrow k).trans (hBk k)
    rw [div_lt_iff₀ hpos] at hk
    linarith
  rw [← hv, hv0]
  funext _
  simp

/-- **Expanding toral endomorphisms are positively expansive.** If every complex eigenvalue of the
integer matrix `A` has modulus `> 1`, then the toral endomorphism of `A` is positively expansive
for the sup metric of `(ℝ / ℤ)^ι`. -/
theorem isPositivelyExpansive_toralEndomorphism (A : Matrix ι ι ℤ)
    (hA : ∀ z ∈ (A.map ((↑) : ℤ → ℝ)).charpoly.aroots ℂ, 1 < ‖z‖) :
    ∃ δ > 0, IsPositivelyExpansive (toralEndomorphism A) δ := by
  obtain ⟨N, -, hdouble⟩ :=
    (A.map ((↑) : ℤ → ℝ)).toLin'.exists_two_mul_norm_le_norm_pow_apply_of_one_lt_aroots
      (by rwa [charpoly_toLin'])
  set K := ‖LinearMap.toContinuousLinearMap ((A.map ((↑) : ℤ → ℝ)).toLin' ^ N)‖
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨1 / (4 * (K + 1)), by positivity, isPositivelyExpansive_iff.2 fun x y hxy ↦ ?_⟩
  by_contra! hclose
  refine hxy (sub_eq_zero.1 (eq_zero_of_forall_norm_toralEndomorphism_iterate_le A hdouble
    (δ := 1 / (4 * (K + 1))) ?_ fun n ↦ ?_))
  · rw [show K * (1 / (4 * (K + 1))) = K / (4 * (K + 1)) by ring, div_lt_iff₀ (by positivity)]
    linarith
  · rw [toralEndomorphism_iterate_sub, ← dist_eq_norm]
    exact hclose n

end TauCeti
