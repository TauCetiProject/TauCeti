/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The centre of a semidirect product group algebra

For a torsion-free abelian group `L` and a faithful action of `W` on `L`,
`MonoidAlgebra.mem_center_semidirectProduct_iff` characterizes the centre by coefficients.
A translation moved by `w ≠ 1` gives infinitely many conjugates of `(v, w)`, so this
element cannot occur in the finite support of a central element.
-/

@[expose] public section

namespace MonoidAlgebra

open SemidirectProduct

variable {A L W : Type*} [CommSemiring A] [CommGroup L] [Group W] {φ : W →* MulAut L}

/-- Centrality identifies the coefficients at two products with reversed factors. -/
private theorem coeff_mul_comm_of_mem_center {G : Type*} [Group G] {x : MonoidAlgebra A G}
    (hx : x ∈ Subalgebra.center A (MonoidAlgebra A G)) (a b : G) :
    x.coeff (a * b) = x.coeff (b * a) := by
  have h := congrArg (fun y : MonoidAlgebra A G => y.coeff (a * (b * a)))
    (Subalgebra.mem_center_iff.mp hx (single a 1))
  rw [coeff_single_mul_mul, ← mul_assoc, coeff_mul_single_mul, one_mul, mul_one] at h
  exact h.symm

/-- A moved translation forces the corresponding coefficient to vanish by finite support. -/
private theorem coeff_eq_zero_of_moved [IsMulTorsionFree L]
    {x : MonoidAlgebra A (L ⋊[φ] W)} (hx : x ∈ Subalgebra.center A (MonoidAlgebra A (L ⋊[φ] W)))
    (v : L) (w : W) {u : L} (hu : φ w u ≠ u) : x.coeff ⟨v, w⟩ = 0 := by
  by_contra hn
  let d := u / φ w u
  have hd : d ≠ 1 := fun h => hu (div_eq_one.mp h).symm
  let f (n : ℕ) : L ⋊[φ] W := ⟨v * d ^ n, w⟩
  have hf (n : ℕ) : x.coeff (f n) = x.coeff ⟨v, w⟩ := by
    let a : L ⋊[φ] W := inl (u ^ n)
    let b : L ⋊[φ] W := ⟨v / (φ w u) ^ n, w⟩
    have hab : a * b = f n := by
      ext
      · simp only [a, b, f, d, mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
          div_pow]
        rw [mul_comm (u ^ n), div_mul_eq_mul_div, mul_div_assoc]
      · exact one_mul w
    have hba : b * a = ⟨v, w⟩ := by
      ext
      · exact (congrArg (v / (φ w u) ^ n * ·) (map_pow (φ w) u n)).trans (div_mul_cancel _ _)
      · exact mul_one w
    rw [← hab, coeff_mul_comm_of_mem_center hx, hba]
  have hi : Function.Injective f := by
    intro m n h
    exact IsMulTorsionFree.pow_right_injective hd
      (mul_left_cancel (congrArg SemidirectProduct.left h))
  have hs : Set.range f ⊆ ↑x.coeff.support := by
    rintro _ ⟨n, rfl⟩
    exact Finsupp.mem_support_iff.mpr ((hf n).trans_ne hn)
  exact (Set.infinite_range_of_injective hi) (x.coeff.support.finite_toSet.subset hs)

/-- For a faithful action on a torsion-free abelian group, the central elements of the
semidirect product group algebra are exactly the invariant sums of translations. -/
theorem mem_center_semidirectProduct_iff [IsMulTorsionFree L] (hφ : Function.Injective φ)
    (x : MonoidAlgebra A (L ⋊[φ] W)) :
    x ∈ Subalgebra.center A (MonoidAlgebra A (L ⋊[φ] W)) ↔
      (∀ (v : L) (w : W), w ≠ 1 → x.coeff ⟨v, w⟩ = 0) ∧
      ∀ (v : L) (w : W), x.coeff (inl (φ w v)) = x.coeff (inl v) := by
  constructor
  · intro hx
    constructor
    · intro v w hw
      obtain ⟨u, hu⟩ : ∃ u, φ w u ≠ u := by
        by_contra! h
        exact hw (hφ (by rw [map_one]; ext u; exact h u))
      exact coeff_eq_zero_of_moved hx v w hu
    · intro v w
      rw [inl_aut, mul_assoc, coeff_mul_comm_of_mem_center hx (inr w)]
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · rintro ⟨hz, hinv⟩
    rw [Subalgebra.mem_center_iff]
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz' => rw [add_mul, mul_add, hy, hz']
    | single a r =>
      ext t
      obtain ⟨b, rfl⟩ : ∃ b, t = a * b * a := ⟨a⁻¹ * t * a⁻¹, by simp [mul_assoc]⟩
      rw [mul_assoc, coeff_single_mul_mul, ← mul_assoc, coeff_mul_single_mul, mul_comm _ r]
      apply congrArg (r * ·)
      by_cases h : a.right * b.right = 1
      · have hb : b.right = a.right⁻¹ := eq_inv_of_mul_eq_one_right h
        have hba : b.right * a.right = 1 := by rw [hb, inv_mul_cancel]
        have hab : a * b = inl (a.left * φ a.right b.left) := by ext <;> simp [h]
        have hba' : b * a = inl (b.left * φ b.right a.left) := by ext <;> simp [hba]
        rw [hab, hba', ← hinv (b.left * φ b.right a.left) a.right, map_mul,
          ← MulAut.mul_apply, ← map_mul,
          h, map_one, MulAut.one_apply, mul_comm]
      · have hba : b.right * a.right ≠ 1 := fun e => h (mul_eq_one_comm.mp e)
        exact (hz _ _ hba).trans (hz _ _ h).symm

end MonoidAlgebra
