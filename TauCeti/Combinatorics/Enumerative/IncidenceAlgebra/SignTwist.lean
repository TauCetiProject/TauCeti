/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Algebra.Ring.Parity

/-!
# Sign twisting in an incidence algebra

For a natural-valued function `ρ`, multiplication of the entry at `(a,b)` by
`(-1)^(ρ a + ρ b)` defines an involutive ring automorphism. When `ρ` is monotone,
this sign is `(-1)^(ρ b - ρ a)` on comparable pairs. This automorphism transports
both convolution inverse identities, for example in signed incidence inversion.

A graded poset is *Eulerian* when `μ(s, t) = (-1)^(ρ t - ρ s)` for all `s ≤ t`, where `ρ` is its
grade, that is, when the Möbius function is the sign twist of the zeta function. Since the Möbius
function is the inverse of the zeta function, this says that `∑_{u ∈ [s, t]} (-1)^(ρ u) = 0` for
all `s < t` (`TauCeti.forall_mu_eq_neg_one_pow_iff`, for any monotone `ρ`). Over `ℤ` this means
that every interval with more than one element has as many elements of even grade as of odd grade.
Removing the greatest or the least element from such an interval leaves a sum that is minus the
sign of the removed element (`TauCeti.sum_Ici_ne_top_neg_one_pow`,
`TauCeti.sum_Iic_ne_bot_neg_one_pow`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16, for Eulerian
  posets.
* `TauCeti.forall_mu_eq_neg_one_pow_iff` is ported from the formalization
  `AxiomMath/EnumerativeCombinatorics` (Apache-2.0, author Colin Defant), file
  `EnumerativeCombinatorics/Poset/Eulerian/PolygonFaces.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open IncidenceAlgebra

namespace TauCeti

variable {R α : Type*} [Ring R] [Preorder α] [LocallyFiniteOrder α]

/-- The involutive automorphism multiplying each entry by the signs of its endpoints.
No monotonicity of the labelling function is required. -/
noncomputable def incidenceSignTwist (ρ : α → ℕ) :
    IncidenceAlgebra R α ≃+* IncidenceAlgebra R α := by
  let t : IncidenceAlgebra R α → IncidenceAlgebra R α := fun f =>
    ⟨fun a b => (-1) ^ (ρ a + ρ b) * f a b,
      fun a b hab => by rw [apply_eq_zero_of_not_le hab, mul_zero]⟩
  have ht (f : IncidenceAlgebra R α) : t (t f) = f := by
    ext a b
    exact TauCeti.neg_one_pow_mul_neg_one_pow_mul _ _
  refine
    { toEquiv := Function.Involutive.toPerm t ht
      map_add' := by
        intro f g
        ext a b
        exact mul_add _ _ _
      map_mul' := by
        intro f g
        ext a b
        dsimp only [Function.Involutive.toPerm]
        simp only [t, coe_mk, IncidenceAlgebra.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have he : Even ((ρ a + ρ b) + (ρ a + ρ x) + (ρ x + ρ b)) :=
          ⟨ρ a + ρ b + ρ x, by omega⟩
        simpa only [he.neg_one_pow, one_mul] using
          (TauCeti.neg_one_pow_mul_mul_eq (a := ρ a + ρ b)
            (b := ρ a + ρ x) (c := ρ x + ρ b) (f a x) (g x b)) }

/-- The entry formula for sign twisting. -/
@[simp]
theorem incidenceSignTwist_apply (ρ : α → ℕ) (f : IncidenceAlgebra R α) (a b : α) :
    incidenceSignTwist ρ f a b = (-1) ^ (ρ a + ρ b) * f a b := (rfl)

/-- Sign twisting twice is the identity. -/
@[simp]
theorem incidenceSignTwist_incidenceSignTwist (ρ : α → ℕ) (f : IncidenceAlgebra R α) :
    incidenceSignTwist ρ (incidenceSignTwist ρ f) = f := by
  ext a b
  rw [incidenceSignTwist_apply, incidenceSignTwist_apply]
  exact neg_one_pow_mul_neg_one_pow_mul _ _

/-- Sign twisting is its own inverse automorphism. -/
@[simp]
theorem incidenceSignTwist_symm (ρ : α → ℕ) :
    (incidenceSignTwist (R := R) ρ).symm = incidenceSignTwist ρ := by
  apply RingEquiv.ext
  intro f
  apply (incidenceSignTwist ρ).injective
  simp

/-- Ordered endpoint labels give the usual rank-difference sign. -/
theorem incidenceSignTwist_apply_of_le (ρ : α → ℕ) (f : IncidenceAlgebra R α)
    {a b : α} (hab : ρ a ≤ ρ b) :
    incidenceSignTwist ρ f a b = (-1) ^ (ρ b - ρ a) * f a b := by
  rw [incidenceSignTwist_apply, TauCeti.neg_one_pow_add_eq_sub hab]

/-- **Eulerian posets by alternating sums.** Let `ρ` be a monotone natural-valued function on a
locally finite poset, for example the grade of a graded poset. The Möbius function is
`μ(s, t) = (-1)^(ρ t - ρ s)` for all `s ≤ t` if and only if `∑_{u ∈ [s, t]} (-1)^(ρ u) = 0` for all
`s < t`. -/
theorem forall_mu_eq_neg_one_pow_iff {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {ρ : α → ℕ} (hρ : Monotone ρ) :
    (∀ s t : α, s ≤ t → mu R s t = (-1) ^ (ρ t - ρ s)) ↔
      ∀ s t : α, s < t → ∑ u ∈ Finset.Icc s t, (-1 : R) ^ ρ u = 0 := by
  classical
  have hmul (s t : α) :
      (incidenceSignTwist ρ (zeta R) * zeta R : IncidenceAlgebra R α) s t =
        (-1) ^ ρ s * ∑ u ∈ Finset.Icc s t, (-1 : R) ^ ρ u := by
    rw [IncidenceAlgebra.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [incidenceSignTwist_apply, zeta_of_le (Finset.mem_Icc.1 hu).1,
      zeta_of_le (Finset.mem_Icc.1 hu).2, mul_one, mul_one, pow_add]
  constructor
  · intro h s t hst
    have hmu : incidenceSignTwist ρ (zeta R) = (mu R : IncidenceAlgebra R α) := by
      ext a b hab
      rw [incidenceSignTwist_apply_of_le _ _ (hρ hab), zeta_of_le hab, mul_one, h a b hab]
    have h0 := hmul s t
    rw [hmu, mu_mul_zeta, IncidenceAlgebra.one_apply, ite_eq_right hst.ne] at h0
    simpa using (congrArg ((-1 : R) ^ ρ s * ·) h0).symm
  · intro h s t hst
    have hmu : incidenceSignTwist ρ (zeta R) = (mu R : IncidenceAlgebra R α) := by
      refine left_inv_eq_right_inv ?_ zeta_mul_mu
      ext a b hab
      rw [hmul, IncidenceAlgebra.one_apply]
      split_ifs with heq
      · subst heq
        rw [Finset.Icc_self, Finset.sum_singleton, neg_one_pow_mul_neg_one_pow]
      · rw [h a b (lt_of_le_of_ne hab heq), mul_zero]
    rw [← hmu, incidenceSignTwist_apply_of_le _ _ (hρ hst), zeta_of_le hst, mul_one]

/-- If `∑_{a ≤ x} (-1)^(ρ x) = 0`, then the sum over the elements `x ≥ a` other than `⊤` is
`-(-1)^(ρ ⊤)`. In an Eulerian poset with grade `ρ`, this applies to every `a ≠ ⊤`. -/
theorem sum_Ici_ne_top_neg_one_pow {α : Type*} [Preorder α] [OrderTop α] [LocallyFiniteOrderTop α]
    [DecidablePred fun x : α => x ≠ ⊤] {ρ : α → ℕ} {a : {x : α // x ≠ ⊤}}
    (h : ∑ x ∈ Finset.Ici (a : α), (-1 : R) ^ ρ x = 0) :
    ∑ x ∈ Finset.Ici a, (-1 : R) ^ ρ x = -(-1) ^ ρ ⊤ := by
  classical
  have he : {x ∈ Finset.Ici (a : α) | x ≠ ⊤} = (Finset.Ici (a : α)).erase ⊤ := by
    ext x
    simp [and_comm]
  rw [Finset.subtype_Ici_eq, Finset.sum_subtype_eq_sum_filter (fun x : α => (-1 : R) ^ ρ x), he,
    Finset.sum_erase_eq_sub (Finset.mem_Ici.2 le_top), h, zero_sub]

/-- If `∑_{y ≤ b} (-1)^(ρ y) = 0`, then the sum over the elements `y ≤ b` other than `⊥` is
`-(-1)^(ρ ⊥)`. In an Eulerian poset with grade `ρ`, this applies to every `b ≠ ⊥`. -/
theorem sum_Iic_ne_bot_neg_one_pow {α : Type*} [Preorder α] [OrderBot α] [LocallyFiniteOrderBot α]
    [DecidablePred fun y : α => y ≠ ⊥] {ρ : α → ℕ} {b : {y : α // y ≠ ⊥}}
    (h : ∑ y ∈ Finset.Iic (b : α), (-1 : R) ^ ρ y = 0) :
    ∑ y ∈ Finset.Iic b, (-1 : R) ^ ρ y = -(-1) ^ ρ ⊥ := by
  classical
  have he : {y ∈ Finset.Iic (b : α) | y ≠ ⊥} = (Finset.Iic (b : α)).erase ⊥ := by
    ext y
    simp [and_comm]
  rw [Finset.subtype_Iic_eq, Finset.sum_subtype_eq_sum_filter (fun y : α => (-1 : R) ^ ρ y), he,
    Finset.sum_erase_eq_sub (Finset.mem_Iic.2 bot_le), h, zero_sub]

end TauCeti
