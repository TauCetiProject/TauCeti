/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace

/-!
# The centre of a semidirect product group algebra

For a torsion-free abelian group `L` and a faithful action of `W` on `L`,
`MonoidAlgebra.mem_center_semidirectProduct_iff` characterizes the centre by coefficients.
A translation moved by `w ≠ 1` gives infinitely many conjugates of `(v, w)`, so this
element cannot occur in the finite support of a central element.

The orbit argument generalizes the proof of
`TauCeti.infinite_setOf_isConj_semidirectProduct_slTwo_of_map_right_ne_one`
from the action on `ℤ²` to torsion-free abelian groups.
-/

@[expose] public section

namespace MonoidAlgebra

open SemidirectProduct

variable {A L W : Type*} [CommSemiring A] [CommGroup L] [Group W] {φ : W →* MulAut L}

/-- A moved translation forces the corresponding coefficient to vanish by finite support. -/
private theorem coeff_eq_zero_of_moved [IsMulTorsionFree L]
    {x : MonoidAlgebra A (L ⋊[φ] W)} (hx : ∀ a b : L ⋊[φ] W, x.coeff (a * b * a⁻¹) = x.coeff b)
    (v : L) (w : W) {u : L} (hu : φ w u ≠ u) : x.coeff ⟨v, w⟩ = 0 := by
  by_contra hn
  let d := u / φ w u
  have hd : d ≠ 1 := div_ne_one.mpr hu.symm
  let f (n : ℕ) : L ⋊[φ] W := ⟨v * d ^ n, w⟩
  have hf (n : ℕ) : x.coeff (f n) = x.coeff ⟨v, w⟩ := by
    have hc := hx (inl (u ^ n)) ⟨v, w⟩
    rw [← MulAut.conj_apply, conj_inl_mk (u ^ n) v w] at hc
    rw [map_inv, map_pow, mul_comm (u ^ n)] at hc
    rw [mul_assoc, ← div_eq_mul_inv, ← div_pow] at hc
    exact hc
  have hi : Function.Injective f := by
    intro m n h
    exact IsMulTorsionFree.pow_right_injective hd
      (mul_left_cancel (congrArg SemidirectProduct.left h))
  exact (Set.infinite_of_injective_forall_mem (s := ↑x.coeff.support) hi
    (fun n => Finsupp.mem_support_iff.mpr ((hf n).trans_ne hn))) x.coeff.support.finite_toSet

/-- For a faithful action on a torsion-free abelian group, the central elements of the
semidirect product group algebra are exactly the invariant sums of translations. -/
theorem mem_center_semidirectProduct_iff [IsMulTorsionFree L] (hφ : Function.Injective φ)
    (x : MonoidAlgebra A (L ⋊[φ] W)) :
    x ∈ Subalgebra.center A (MonoidAlgebra A (L ⋊[φ] W)) ↔
      (∀ (v : L) (w : W), w ≠ 1 → x.coeff ⟨v, w⟩ = 0) ∧
      ∀ (v : L) (w : W), x.coeff (inl (φ w v)) = x.coeff (inl v) := by
  rw [← TauCeti.conjInvariants_top, TauCeti.mem_conjInvariants_iff_coeff]
  constructor
  · intro hx
    constructor
    · intro v w hw
      obtain ⟨u, hu⟩ : ∃ u, φ w u ≠ u := by
        simpa only [MulAut.one_apply] using DFunLike.exists_ne ((map_ne_one_iff φ hφ).mpr hw)
      exact coeff_eq_zero_of_moved (fun a => hx a (Subgroup.mem_top a)) v w hu
    · intro v w
      have h := hx (inr w) (Subgroup.mem_top _) (inl v)
      rw [mul_inl_mul_inv_of_comm, right_inr] at h
      exact h
  · rintro ⟨hz, hinv⟩ a _ g
    by_cases h : g.right = 1
    · rw [← inl_left_of_right_eq_one h, mul_inl_mul_inv_of_comm]
      exact hinv _ _
    · have hc : (a * g * a⁻¹).right ≠ 1 := by
        simpa only [mul_right, inv_right, ne_eq, conj_eq_one_iff] using h
      exact (hz _ _ hc).trans (hz _ _ h).symm

end MonoidAlgebra

