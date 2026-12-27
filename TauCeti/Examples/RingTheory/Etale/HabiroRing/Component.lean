/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing.Component
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Checks for the components of the arithmetic Habiro ring

* For `Δ = 1` there is only one component.
* For `Δ = 6` the orders `5` and `35` lie in the component of `1`, the order `10` lies in the
  component of `2`, and `18` is the index of its own component.
* Let `2` be invertible in `R` and let `i ∈ R` satisfy `i ^ 2 = -1`, as in `R = ℤ[i, 1/2]`. On the
  component of the order `4` for `Δ = 4`, which consists of the orders `m = 4 k` with `k` odd, the
  family with constant components `(1 - i ^ k ζ_4) / 2` is glued. Here `ζ_4` stands for its image
  in `A_m(R)`. This family is an idempotent other than `0` and `1`. So the arithmetic Habiro ring on
  a single component is not a domain in general, although `R` can be one.
-/

public section

open Ideal Polynomial

namespace TauCeti.Examples.HabiroRing

open DeltaRing

example (d : ℕ+) : orderComponent 1 d = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ mem_orderComponent_iff_factorization.mpr (by simp)

example : 5 ∈ orderComponent 6 1 ∧ 35 ∈ orderComponent 6 1 := by
  simp only [mem_orderComponent_one_iff (by decide : 6 ≠ 0)]
  decide

example : 10 ∈ orderComponent 6 2 :=
  (mem_orderComponent_iff_of_eq_mul (k := 5) (m := 2) (by decide) (by simp)).mpr
    (self_mem_orderComponent 6 2)

example : 18 ∈ primaryOrders 6 := by
  rw [mem_primaryOrders_iff (by decide)]
  intro p hp h
  have h' : p ∣ 6 ^ 2 := h.trans (by decide)
  exact hp.dvd_of_dvd_pow h'

section Gaussian

variable {R : Type*} [CommRing R]

/-- The image of the root `ζ_4` in `A_m(R)`, for `4 ∣ m`. -/
private noncomputable def zetaFour (R : Type*) [CommRing R] {m : ℕ} (h : 4 ∣ m) :
    AdjoinRoot (cyclotomic m R) :=
  cyclotomicTransition R h (AdjoinRoot.root _)

private theorem zetaFour_sq {m : ℕ} (h : 4 ∣ m) : zetaFour R h ^ 2 = -1 := by
  have h4 := aeval_root_cyclotomic R R 4
  rw [show aeval _ (cyclotomic 4 R) = aeval _ (X ^ 2 + 1 : R[X]) from
    congr(aeval _ $(cyclotomic_four R)), map_add, map_pow, aeval_X, map_one] at h4
  rw [zetaFour, ← map_pow, eq_neg_of_add_eq_zero_left h4, map_neg, map_one]

private theorem map_zetaFour {B : Type*} [CommRing B] (g : R →+* B) {m : ℕ} (h : 4 ∣ m) :
    AdjoinRoot.map g _ _ (map_cyclotomic m g).symm.dvd (zetaFour R h) = zetaFour B h := by
  rw [zetaFour, map_cyclotomicTransition, AdjoinRoot.map_root, zetaFour]

/-- The orders in the component of `4` for `Δ = 4` are the products `4 * k` with `k` odd. -/
private theorem mem_component_four {m : ℕ+} :
    m ∈ orderComponent 4 4 ↔ ∃ k : ℕ, Odd k ∧ (m : ℕ) = 4 * k := by
  have h4 : (4 : ℕ+) ∈ primaryOrders 4 := by simp [mem_primaryOrders_iff]
  have hc (k : ℕ) : k.Coprime 4 ↔ Odd k := by
    rw [show 4 = 2 ^ 2 by norm_num, Nat.coprime_pow_right_iff two_pos, Nat.coprime_two_right]
  simp only [mem_orderComponent_iff_exists_eq_mul (by decide : 4 ≠ 0) h4, hc, PNat.val_ofNat]

private theorem four_dvd (m : orderComponent 4 4) : 4 ∣ ((m : ℕ+) : ℕ) := by
  obtain ⟨k, -, h⟩ := mem_component_four.mp m.prop
  exact ⟨k, h⟩

/-- The element `(1 - i ^ k ζ_4) / 2` of `A_m(R)` for `m = 4 * k`, where `c` stands for `1 / 2`. -/
private noncomputable def halfSub (i c : R) {m : ℕ} (h : 4 ∣ m) : AdjoinRoot (cyclotomic m R) :=
  AdjoinRoot.of _ c * (1 - AdjoinRoot.of _ (i ^ (m / 4)) * zetaFour R h)

private theorem halfSub_four (i c : R) :
    halfSub i c (dvd_refl 4) = AdjoinRoot.mk (cyclotomic 4 R) (C c * (1 - C i * X)) := by
  rw [halfSub, zetaFour, cyclotomicTransition_refl, AlgHom.id_apply, Nat.div_self four_pos, pow_one]
  simp

/-- The element `(1 - i ζ_4) / 2` of `A_4(R)` is not a constant. -/
private theorem halfSub_four_ne [Nontrivial R] {i c : R} (hi : i ^ 2 = -1) (hc : 2 * c = 1)
    (u : R) : halfSub i c (dvd_refl 4) ≠ AdjoinRoot.mk (cyclotomic 4 R) (C u) := by
  intro h
  have h0 : AdjoinRoot.mk (cyclotomic 4 R) (C (-(c * i)) * X + C (c - u)) = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr ((halfSub_four i c).symm.trans h))
    rw [← map_sub]
    congr 1
    simp only [map_neg, map_mul, map_sub]
    ring
  refine AdjoinRoot.mk_ne_zero_of_degree_lt (cyclotomic.monic 4 R) (fun h ↦ ?_) ?_ h0
  · have h1 : c * i = 0 := by simpa using congr(($h).coeff 1)
    exact one_ne_zero (α := R) (by linear_combination hi + i ^ 2 * hc - 2 * i * h1)
  · rw [degree_cyclotomic]
    exact degree_linear_le.trans_lt (by decide)

private theorem isIdempotentElem_halfSub {i c : R} (hi : i ^ 2 = -1) (hc : 2 * c = 1)
    (m : orderComponent 4 4) : IsIdempotentElem (halfSub i c (four_dvd m)) := by
  obtain ⟨k, hk, hmk⟩ := mem_component_four.mp m.prop
  have hi' := congr(AdjoinRoot.of (cyclotomic ((m : ℕ+) : ℕ) R)
    $(show (i ^ k) ^ 2 = -1 by rw [pow_right_comm, hi, hk.neg_one_pow]))
  have hc' := congr(AdjoinRoot.of (cyclotomic ((m : ℕ+) : ℕ) R) $hc)
  rw [map_pow, map_neg, map_one] at hi'
  rw [map_mul, map_ofNat, map_one] at hc'
  rw [IsIdempotentElem, halfSub, show ((m : ℕ+) : ℕ) / 4 = k by lia]
  linear_combination AdjoinRoot.of _ c ^ 2 * zetaFour R (four_dvd m) ^ 2 * hi' -
    AdjoinRoot.of _ c ^ 2 * zetaFour_sq (R := R) (four_dvd m) +
    AdjoinRoot.of _ c * (1 - AdjoinRoot.of _ (i ^ k) * zetaFour R (four_dvd m)) * hc'

variable [Algebra.FormallyEtale ℤ R]

private theorem halfSub_mem {i c : R} (hi : i ^ 2 = -1) (hc : 2 * c = 1) :
    (fun m ↦ PowerSeries.C (halfSub i c (four_dvd m))) ∈
      arithmeticHabiroRingOn R (orderComponent 4 4) := by
  rw [mem_arithmeticHabiroRingOn_iff]
  intro p hp m n h
  obtain ⟨k, hk, hmk⟩ := mem_component_four.mp m.prop
  obtain ⟨l, hl, hnl⟩ := mem_component_four.mp n.prop
  have hlk : l = p * k := by
    rw [hmk, hnl] at h
    lia
  have hpo : Odd p := (Nat.odd_mul.mp (hlk ▸ hl)).1
  have hi4 : i ^ 4 = 1 := by rw [pow_mul i 2 2, hi, neg_one_sq]
  -- The Frobenius fixes `c = 1 / 2` and sends `i ^ (p * k)` to `i ^ k`.
  have hφc : isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R (algebraMap R _ c) =
      algebraMap R _ c := by
    have h2 := congr(algebraMap R (AdicCompletion (span {(p : R)}) R) $hc)
    have h2' := congr(isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R $h2)
    simp only [map_mul, map_ofNat, map_one] at h2 h2'
    exact (IsUnit.of_mul_eq_one _ h2).mul_left_cancel (h2'.trans h2.symm)
  have hφi : isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R
      (algebraMap R _ (i ^ l)) = algebraMap R _ (i ^ k) := by
    rw [isFrobeniusLift_id_int.completedEtaleFrobenius_algebraMap_of_pow_eq_one (n := 4)
      (by rwa [show 4 = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff two_pos, Nat.coprime_two_left])
      (by rw [pow_right_comm, hi4, one_pow])]
    obtain ⟨t, rfl⟩ := hpo
    rw [hlk, ← pow_mul, show (2 * t + 1) * k * (2 * t + 1) = 4 * (t * (t + 1) * k) + k by ring,
      pow_add, pow_mul, hi4, one_pow, one_mul]
  simp only [halfSub, PowerSeries.map_C, cyclotomicReexpand_C, map_mul, map_sub, map_one,
    map_zetaFour, AdjoinRoot.map_of, cyclotomicTransition_of, hφc, hφi,
    show ((m : ℕ+) : ℕ) / 4 = k by lia, show ((n : ℕ+) : ℕ) / 4 = l by lia]
  rw [zetaFour, cyclotomicTransition_cyclotomicTransition, ← zetaFour]

/-- The arithmetic Habiro ring on the component of the order `4` for `Δ = 4` has an idempotent other
than `0` and `1` if `2` is invertible in `R` and `-1` is a square in `R`. -/
theorem exists_isIdempotentElem_ne_zero_ne_one_orderComponent_four [Nontrivial R] {i c : R}
    (hi : i ^ 2 = -1) (hc : 2 * c = 1) :
    ∃ e : arithmeticHabiroRingOn R (orderComponent 4 4),
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  -- The component of order `(4 : ℕ+)` is taken in `A_4(R)`, since `((4 : ℕ+) : ℕ)` is `4` by
  -- definition. The types depend on the order, so it cannot be rewritten.
  refine ⟨⟨_, halfSub_mem hi hc⟩, Subtype.ext (funext fun m ↦ ?_),
    fun h ↦ halfSub_four_ne hi hc 0 ?_, fun h ↦ halfSub_four_ne hi hc 1 ?_⟩
  · exact (isIdempotentElem_halfSub hi hc m).map PowerSeries.C
  · have h4 : PowerSeries.C (halfSub i c (dvd_refl 4)) = 0 :=
      congr(($h).val ⟨4, self_mem_orderComponent 4 4⟩)
    rw [map_zero, map_zero]
    exact PowerSeries.C_injective (h4.trans (map_zero _).symm)
  · have h4 : PowerSeries.C (halfSub i c (dvd_refl 4)) = 1 :=
      congr(($h).val ⟨4, self_mem_orderComponent 4 4⟩)
    rw [map_one, map_one]
    exact PowerSeries.C_injective (h4.trans (map_one _).symm)

end Gaussian

end TauCeti.Examples.HabiroRing
