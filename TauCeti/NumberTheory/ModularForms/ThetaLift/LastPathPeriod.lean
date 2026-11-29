/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LinearKernelChain
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Finite summands of a last-path pairing

After unfolding the lifts into class kernels and using unweighted class sums at free levels,
there are two chains meeting at a common class. Expand their branching pairing into a sum over
one class at the meeting point and one class at every other stage. A coefficient that is a sum
of roots of unity can be distributed without increasing any individual local or archimedean
norm bound. The number of summands is controlled by the matrix data and the class numbers.

The expansion is the finite-sum step of `New.Data.exists_lastPathPeriod_mem_smul_norm_le` in
`New/Determinant/AuxiliaryForms/LastPath.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

namespace TauCeti

open scoped Classical in
/-- Expand a sum of class pairings of two kernel chains, indexed by rectangular matrices over
`F`, with each coefficient given as a sum of at most `N` roots of unity. The number of terms is
`L` times the product of the class counts, including the meeting class only once. If every
edge matrix has at most `s` entries, then `L ≤ N * ((#F)^s)^(#E)`.
Every term is a root of unity times a pairing of two pathwise composites, so it retains the
assumed norm bound after applying `σ` and the common multiplier `c`. -/
theorem exists_sum_pair_linearKernelChain {R : Type*} [CommSemiring R] {m n : ℕ}
    {A V : Fin (m + 1) → Type*} {B W : Fin (n + 1) → Type*}
    [Fintype (A 0)] [∀ i : Fin m, Fintype (A i.succ)] [∀ i : Fin n, Fintype (B i.succ)]
    [∀ i, AddCommMonoid (V i)] [∀ i, AddCommMonoid (W i)]
    [∀ i, Module R (V i)] [∀ i, Module R (W i)]
    {E F : Type*} [Fintype E] [Fintype F] [Nonempty F] {a b : E → ℕ} {N s : ℕ}
    (hs : ∀ e, a e * b e ≤ s)
    (e₀ : A 0 → B 0) (P : V 0 →ₗ[R] W 0 →ₗ[R] R)
    {l : (∀ e, Matrix (Fin (a e)) (Fin (b e)) F) → ℕ} (hl : ∀ d, l d ≤ N)
    (ζ : ∀ d, Fin (l d) → R) (hζ : ∀ d i, IsOfFinOrder (ζ d i))
    (K : (∀ e, Matrix (Fin (a e)) (Fin (b e)) F) →
      ∀ i : Fin m, Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc))
    (J : (∀ e, Matrix (Fin (a e)) (Fin (b e)) F) →
      ∀ i : Fin n, Matrix (B i.castSucc) (B i.succ) (W i.succ →ₗ[R] W i.castSucc))
    (v : A (Fin.last m) → V (Fin.last m)) (w : B (Fin.last n) → W (Fin.last n))
    {𝕜 : Type*} [NormedField 𝕜] (σ : R →+* 𝕜) (c : R) {M : ℝ}
    (hM : ∀ d j x y, ‖σ (c * P (linearKernelPath A V (K d) v (Fin.cons j x))
      (linearKernelPath B W (J d) w (Fin.cons (e₀ j) y)))‖ ≤ M) :
    ∃ L ≤ N * (Fintype.card F ^ s) ^ Fintype.card E,
      ∃ z : Fin (L * (Fintype.card (A 0) *
        (∏ i : Fin m, Fintype.card (A i.succ)) * (∏ i : Fin n, Fintype.card (B i.succ)))) → R,
        (∑ d, (∑ i, ζ d i) * ∑ j, P (linearKernelChain A V (K d) v j)
          (linearKernelChain B W (J d) w (e₀ j))) = ∑ i, z i ∧
        ∀ i, ‖σ (c * z i)‖ ≤ M := by
  classical
  let D := ∀ e, Matrix (Fin (a e)) (Fin (b e)) F
  let X := ∀ i : Fin m, A i.succ
  let Y := ∀ i : Fin n, B i.succ
  let U := (Σ d : D, Fin (l d)) × ((A 0 × X) × Y)
  let z : U → R := fun i ↦ ζ i.1.1 i.1.2 *
    P (linearKernelPath A V (K i.1.1) v (Fin.cons i.2.1.1 i.2.1.2))
      (linearKernelPath B W (J i.1.1) w (Fin.cons (e₀ i.2.1.1) i.2.2))
  have hcardD : Fintype.card D ≤ (Fintype.card F ^ s) ^ Fintype.card E := by
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _ : E, Fintype.card F ^ s := by
        refine Finset.prod_le_prod fun e _ ↦ ?_
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm (b e)]
        exact Nat.pow_le_pow_right Fintype.card_pos (hs e)
      _ = _ := by simp
  let L := ∑ d : D, l d
  have hL : L ≤ N * (Fintype.card F ^ s) ^ Fintype.card E := calc
    L ≤ ∑ _ : D, N := Finset.sum_le_sum fun d _ ↦ hl d
    _ = N * Fintype.card D := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hcardD
  have hcard : Fintype.card U = L * (Fintype.card (A 0) *
      (∏ i : Fin m, Fintype.card (A i.succ)) * (∏ i : Fin n, Fintype.card (B i.succ))) := by
    simp [U, X, Y, L, Fintype.card_sigma, Fintype.card_pi]
  let e := (Fintype.equivFin U).trans (finCongr hcard)
  refine ⟨L, hL, z ∘ e.symm, ?_, ?_⟩
  · refine Eq.trans ?_ (e.symm.sum_comp z).symm
    simp only [z, U, linearKernelChain_eq_sum_path, map_sum, LinearMap.sum_apply,
      Fintype.sum_prod_type, Fintype.sum_sigma]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_comm
  · have hz (i : U) : ‖σ (c * z i)‖ ≤ M := by
      rcases i with ⟨⟨d, j⟩, ⟨k, x⟩, y⟩
      -- The torsion scalar stays a unit in norm at both kinds of places.
      have hroot : ‖σ (ζ d j)‖ = 1 := (σ.toMonoidHom.isOfFinOrder (hζ d j)).norm_eq_one
      simpa [z, mul_left_comm c, map_mul, norm_mul, hroot] using hM d k x y
    exact fun i ↦ hz (e.symm i)

end TauCeti
