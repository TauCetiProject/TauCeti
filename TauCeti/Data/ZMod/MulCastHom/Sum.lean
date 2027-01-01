/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Data.ZMod.MulCastHom
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.Data.ZMod.Cast
import TauCeti.Data.ZMod.ChineseRemainder
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Sums over `ι → ZMod n` along reduction and multiplication

For `n = m * k ≠ 0`, the coordinatewise reduction `(ι → ZMod n) → (ι → ZMod k)` is a surjective
additive homomorphism whose fibers have `m ^ #ι` elements, so summing a function of the reduction
over `ι → ZMod n` counts every value `m ^ #ι` times. Dually, the vectors of `ι → ZMod n` killed by
`m` are exactly the images of `ι → ZMod m` under the coordinatewise multiplication by `k`
(`ZMod.mulCastHom`), each attained once, so a sum restricted to them is a sum over `ι → ZMod m`.

These are the two reindexings by which a character sum modulo `p ^ 2 * M` is reduced to one
modulo `M`. For nonzero coprime `m` and `n`, a sum over `ι → ZMod (m * n)` is a double sum over the
reductions modulo `m` and modulo `n`.

## Main results

In the first two results and the last one, `n = m * k ≠ 0`.

* `ZMod.sum_comp_castHom`: summing a function of the reduction modulo `k` over `ι → ZMod n`.
* `ZMod.card_filter_castHom_comp_mem`: a set of vectors modulo `k` has `m ^ #ι` times as many
  lifts modulo `n`.
* `ZMod.card_filter_forall_natCast_pow_dvd_sub`: the vectors modulo `p ^ M` congruent to a given
  one modulo `p ^ j` number `p ^ ((M - j) #ι)`, for `p ≠ 0`, with truncated subtraction `M - j`.
* `ZMod.sum_comp_castHom_castHom`: for nonzero coprime `m` and `n`, a sum over `ι → ZMod (m * n)`
  as a double sum over the two reductions.
* `ZMod.sum_ite_natCast_smul_eq_zero`: summing over the vectors of `ι → ZMod n` killed by `m`.
-/

public section

open Finset

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} (k : ℕ) (h : m * k = n)
  {R : Type*} [AddCommMonoid R]

/-- **Summing a function of the reduction.** For `n = m * k ≠ 0`, summing a function of the
coordinatewise reduction modulo `k` over `ι → ZMod n` counts every value `m ^ #ι` times. -/
theorem sum_comp_castHom [NeZero k] [NeZero n] (F : (ι → ZMod k) → R) :
    ∑ w : ι → ZMod n, F (fun i ↦ castHom (Dvd.intro_left m h) (ZMod k) (w i)) =
      m ^ Fintype.card ι • ∑ y, F y := by
  set φ : (ι → ZMod n) →+ (ι → ZMod k) :=
    AddMonoidHom.compLeft (castHom (Dvd.intro_left m h) (ZMod k)).toAddMonoidHom ι
  have hφ : Function.Surjective φ :=
    (ZMod.ringHom_surjective (castHom (Dvd.intro_left m h) (ZMod k))).comp_left
  have hsum := AddMonoidHom.sum_comp_of_surjective φ hφ F
  have hcard := AddMonoidHom.sum_comp_of_surjective φ hφ (fun _ ↦ (1 : ℕ))
  simp only [sum_const, card_univ, Fintype.card_pi, ZMod.card, prod_const, smul_eq_mul,
    mul_one, ← h, mul_pow] at hcard
  have hK : Nat.card φ.ker = m ^ Fintype.card ι :=
    (Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_neZero k) _) hcard).symm
  rw [← hK]
  exact hsum

/-- **Summing over the reductions to coprime moduli.** For nonzero coprime `m` and `n`, summing a
function of the coordinatewise reductions modulo `m` and modulo `n` over `ι → ZMod (m * n)` is
summing it over all pairs of vectors. -/
theorem sum_comp_castHom_castHom [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (F : (ι → ZMod m) → (ι → ZMod n) → R) :
    ∑ x : ι → ZMod (m * n), F (fun i ↦ castHom (Nat.dvd_mul_right m n) (ZMod m) (x i))
        (fun i ↦ castHom (Nat.dvd_mul_left n m) (ZMod n) (x i)) = ∑ y, ∑ z, F y z := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.piCongrRight fun _ ↦ (chineseRemainder hmn).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow ι _ _)) _ _ fun x ↦ ?_
  simp [Equiv.arrowProdEquivProdArrow, chineseRemainder_apply_eq_castHom]

/-- **Counting lifts.** For `n = m * k ≠ 0`, every set `X` of vectors modulo `k` has `m ^ #ι` times
as many lifts to vectors modulo `n`. -/
theorem card_filter_castHom_comp_mem [NeZero k] [NeZero n] (X : Finset (ι → ZMod k)) :
    #{w : ι → ZMod n | castHom (Dvd.intro_left m h) (ZMod k) ∘ w ∈ X} =
      m ^ Fintype.card ι * #X := by
  have hsum := sum_comp_castHom (R := ℕ) k h fun y ↦ if y ∈ X then 1 else 0
  simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, Function.comp_def,
    smul_eq_mul] using hsum

open scoped Classical in
/-- **Counting a congruence class.** For `p ≠ 0`, the vectors modulo `p ^ M` congruent to a given
vector `y` modulo `p ^ j` number `p ^ ((M - j) #ι)`; for `j ≥ M` this is the singleton `{y}`. -/
theorem card_filter_forall_natCast_pow_dvd_sub {p M j : ℕ} [NeZero p] (y : ι → ZMod (p ^ M)) :
    #{b : ι → ZMod (p ^ M) | ∀ i, (p : ZMod (p ^ M)) ^ j ∣ b i - y i} =
      p ^ ((M - j) * Fintype.card ι) := by
  rcases le_or_gt j M with hj | hj
  · have h : p ^ (M - j) * p ^ j = p ^ M := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hcard := card_filter_castHom_comp_mem (ι := ι) (p ^ j) h
      {castHom (Dvd.intro_left _ h) (ZMod (p ^ j)) ∘ y}
    rw [card_singleton, mul_one, ← pow_mul] at hcard
    rw [← hcard]
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff, Function.comp_apply,
      castHom_apply, cast_eq_cast_iff_natCast_dvd_sub (pow_dvd_pow p hj), Nat.cast_pow]
  · -- Beyond the modulus, `p ^ j = 0` and the congruence class is `{y}`.
    rw [Nat.sub_eq_zero_of_le hj.le, zero_mul, pow_zero, card_eq_one]
    refine ⟨y, ext fun b ↦ ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, natCast_pow_eq_zero_of_le p hj.le,
      zero_dvd_iff, sub_eq_zero, funext_iff]

/-- **Summing over the vectors killed by `m`.** For `n = m * k ≠ 0`, the vectors `x ∈ (ℤ/n)^ι` with
`m • x = 0` are exactly the images of the vectors `w ∈ (ℤ/m)^ι` under the coordinatewise
multiplication by `k`, each attained once. -/
theorem sum_ite_natCast_smul_eq_zero [NeZero m] [NeZero n] (g : (ι → ZMod n) → R) :
    ∑ x : ι → ZMod n, (if (m : ZMod n) • x = 0 then g x else 0) =
      ∑ w : ι → ZMod m, g fun i ↦ mulCastHom k h (w i) := by
  have hk : k ≠ 0 := right_ne_zero_of_mul (h ▸ NeZero.ne n)
  have hrange (t : ZMod n) : (m : ZMod n) * t = 0 ↔ ∃ s, mulCastHom k h s = t :=
    (natCast_mul_eq_zero_iff k h (NeZero.ne m) t).trans (exact_mulCastHom_castHom k h t)
  let Φ : (ι → ZMod m) ↪ (ι → ZMod n) :=
    ⟨fun w i ↦ mulCastHom k h (w i),
      fun w w' hw ↦ funext fun i ↦ mulCastHom_injective k h hk (congrFun hw i)⟩
  have himage : univ.map Φ = univ.filter fun x : ι → ZMod n ↦ (m : ZMod n) • x = 0 := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_filter, funext_iff, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, hrange, Φ]
    exact ⟨fun ⟨w, hw⟩ i ↦ ⟨w i, hw i⟩, fun h ↦ Classical.skolem.1 h⟩
  rw [← sum_filter, ← himage, sum_map]
  rfl

end ZMod
