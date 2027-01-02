/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
import TauCeti.Data.Rat.NumDenDvd

/-!
# The colimit of the integers along multiplication

Consider copies of `ℤ` indexed by a directed preorder, in which the transition map from level `i`
to level `j` is multiplication by a natural number `c i j`, and let `d i` be positive integers with
`d i * c i j = d j`. The map that takes `n` at level `i` to `n / d i` is an injection of the
colimit into `ℚ` (`AddCommGroup.DirectLimit.mulLeftToRat`). If every positive integer divides some
`d i`, it is an isomorphism (`AddCommGroup.DirectLimit.mulLeftEquivRat`).

## References

* R. E. Kottwitz, *B(G) for all local and global fields* (2014), §10.5, p. 47.
-/

public section

namespace AddCommGroup.DirectLimit

variable {ι : Type*} [Preorder ι] [DecidableEq ι] {c : ∀ i j : ι, i ≤ j → ℕ} {d : ι → ℕ}

/-- The map to `ℚ` from the colimit of copies of `ℤ` along multiplication by `c i j`. It takes
`n` at level `i` to `n / d i`. -/
noncomputable def mulLeftToRat (hd : ∀ i, d i ≠ 0) (hc : ∀ i j h, d i * c i j h = d j) :
    AddCommGroup.DirectLimit (fun _ : ι ↦ ℤ)
      (fun i j h ↦ AddMonoidHom.mulLeft (c i j h : ℤ)) →+ ℚ :=
  AddCommGroup.DirectLimit.lift _ _ ℚ
    (fun i ↦ (AddMonoidHom.mulRight (d i : ℚ)⁻¹).comp (Int.castAddHom ℚ))
    fun i j h n ↦ by
      have hcij : (c i j h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ hd j (by
        rw [← hc i j h, h0, mul_zero])
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight,
        Int.coe_castAddHom, ← hc i j h]
      push_cast
      rw [mul_inv_rev, mul_comm (c i j h : ℚ) (n : ℚ), mul_assoc, mul_inv_cancel_left₀ hcij]

/-- `mulLeftToRat` takes `n` at level `i` to `n / d i`. -/
@[simp] theorem mulLeftToRat_of (hd : ∀ i, d i ≠ 0) (hc : ∀ i j h, d i * c i j h = d j)
    (i : ι) (n : ℤ) :
    mulLeftToRat hd hc (AddCommGroup.DirectLimit.of _ _ i n) = n / d i := by
  simp only [mulLeftToRat, AddCommGroup.DirectLimit.lift_of, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulRight, Int.coe_castAddHom, div_eq_mul_inv]

variable [IsDirectedOrder ι]

/-- The map `mulLeftToRat` is injective. -/
theorem mulLeftToRat_injective (hd : ∀ i, d i ≠ 0) (hc : ∀ i j h, d i * c i j h = d j) :
    Function.Injective (mulLeftToRat hd hc) := by
  unfold mulLeftToRat
  apply AddCommGroup.DirectLimit.lift_injective
  intro i
  rw [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulRight, Int.coe_castAddHom]
  exact (mul_left_injective₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (hd i)))).comp Int.cast_injective

omit [IsDirectedOrder ι] in
/-- The map `mulLeftToRat` is surjective if every positive integer divides some `d i`. -/
theorem mulLeftToRat_surjective (hd : ∀ i, d i ≠ 0) (hc : ∀ i j h, d i * c i j h = d j)
    (hdiv : ∀ m : ℕ, m ≠ 0 → ∃ i, m ∣ d i) : Function.Surjective (mulLeftToRat hd hc) := by
  intro q
  obtain ⟨i, hi⟩ := hdiv q.den q.den_ne_zero
  obtain ⟨k, hk⟩ := (Rat.den_dvd_iff_exists_eq_intCast_div (hd i)).mp hi
  exact ⟨AddCommGroup.DirectLimit.of _ _ i k, by rw [mulLeftToRat_of, ← hk]⟩

/-- The map `mulLeftToRat` is bijective if every positive integer divides some `d i`. -/
theorem mulLeftToRat_bijective (hd : ∀ i, d i ≠ 0) (hc : ∀ i j h, d i * c i j h = d j)
    (hdiv : ∀ m : ℕ, m ≠ 0 → ∃ i, m ∣ d i) : Function.Bijective (mulLeftToRat hd hc) :=
  ⟨mulLeftToRat_injective hd hc, mulLeftToRat_surjective hd hc hdiv⟩

/-- If every positive integer divides some `d i`, the colimit of copies of `ℤ` along
multiplication by `c i j`, where `d i * c i j = d j` and `d i ≠ 0`, is `ℚ`. -/
noncomputable def mulLeftEquivRat (hd : ∀ i, d i ≠ 0) (hc : ∀ i j h, d i * c i j h = d j)
    (hdiv : ∀ m : ℕ, m ≠ 0 → ∃ i, m ∣ d i) :
    AddCommGroup.DirectLimit (fun _ : ι ↦ ℤ)
      (fun i j h ↦ AddMonoidHom.mulLeft (c i j h : ℤ)) ≃+ ℚ :=
  AddEquiv.ofBijective (mulLeftToRat hd hc) (mulLeftToRat_bijective hd hc hdiv)

/-- `mulLeftEquivRat` takes `n` at level `i` to `n / d i`. -/
@[simp] theorem mulLeftEquivRat_of (hd : ∀ i, d i ≠ 0) (hc : ∀ i j h, d i * c i j h = d j)
    (hdiv : ∀ m : ℕ, m ≠ 0 → ∃ i, m ∣ d i) (i : ι) (n : ℤ) :
    mulLeftEquivRat hd hc hdiv (AddCommGroup.DirectLimit.of _ _ i n) = n / d i := by
  rw [mulLeftEquivRat, AddEquiv.ofBijective_apply, mulLeftToRat_of]

end AddCommGroup.DirectLimit
