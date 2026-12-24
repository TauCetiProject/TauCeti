/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.GroupTheory.Finiteness
public import TauCeti.LinearAlgebra.Matrix.Integer
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Integer characters approximating rational and ordered characters

A rational-valued additive character on a finite product of copies of `ℤ` becomes
integer valued after multiplication by a positive natural number. This supplies a
discrete grading from a rational one while preserving its strict inequalities.
The common denominator is obtained from Mathlib's `Matrix.den` and `Matrix.num`.

A character `f : A →+ R` of a finitely generated abelian group with values in a linearly ordered
abelian group, for example in `ℝ`, need not have an integer-valued multiple. On a finite set,
however, its signs are those of an integer-valued character
(`AddMonoidHom.exists_int_sign_apply_eq`). This is a theorem of the alternative: by Tucker's
theorem over `ℤ`, the obstruction would be a nontrivial relation with natural-number coefficients
among positive elements of `R`.

## References

* A. W. Tucker, *Dual systems of homogeneous linear relations*, in *Linear Inequalities and
  Related Systems*, Annals of Mathematics Studies 38, 1956.
-/

public section

namespace AddMonoidHom

/-- A positive natural multiple of a rational character on a finite integer product is
the cast of an integer character. -/
theorem exists_pos_nat_mul_eq_intCast {ι : Type*} [Finite ι] (f : (ι → ℤ) →+ ℚ) :
    ∃ (n : ℕ) (degree : (ι → ℤ) →+ ℤ), 0 < n ∧
      ∀ μ, n * f μ = (degree μ : ℚ) := by
  classical
  let := Fintype.ofFinite ι
  let a : Matrix Unit ι ℚ := fun _ i => f (Pi.single i 1)
  let degree : (ι → ℤ) →+ ℤ :=
    { toFun μ := ∑ i, a.num () i * μ i
      map_zero' := by simp
      map_add' := fun μ ν => by simp [mul_add, Finset.sum_add_distrib] }
  refine ⟨a.den, degree, Nat.pos_of_ne_zero a.den_ne_zero, fun μ => Eq.symm ?_⟩
  have hnum (i : ι) : (a.num () i : ℚ) = a.den * a () i := a.num_apply_eq_den_mul () i
  have hμ : μ = ∑ i, μ i • Pi.single i (1 : ℤ) := by
    ext j
    simp [Pi.single_apply]
  have hmap : f μ = ∑ i, μ i • a () i := by
    conv_lhs => rw [hμ, map_sum]
    simp only [map_zsmul, a]
  calc
    (degree μ : ℚ) = ∑ i, (a.den : ℚ) * (μ i • a () i) := by
      simp [degree, hnum, zsmul_eq_mul, mul_comm, mul_assoc]
    _ = a.den * f μ := by
      rw [hmap, Finset.mul_sum]

/-- **Integer characters with prescribed signs.** On a finite set, a character of a finitely
generated abelian group with values in a linearly ordered abelian group has the signs of some
integer-valued character. -/
theorem exists_int_sign_apply_eq {A R : Type*} [AddCommGroup A] [IsAddFG A] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (f : A →+ R) {S : Set A} (hS : S.Finite) :
    ∃ g : A →+ ℤ, ∀ a ∈ S, SignType.sign (g a) = SignType.sign (f a) := by
  classical
  have := hS.to_subtype
  cases nonempty_fintype S
  -- Apply Tucker's theorem to the absolute values of the nonzero values of `f` on `S`.
  let v (a : {a : S // f a ≠ 0}) : f.range := |f.rangeRestrict a.val|
  have hv (a) : 0 < v a := abs_pos.mpr fun h ↦ a.property (by
    rw [← f.coe_rangeRestrict, h, ZeroMemClass.coe_zero])
  obtain ⟨x, μ, hsum, -, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos v
  -- Positive elements satisfy no nontrivial relation with natural-number coefficients.
  have hx (a) : x a = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ nsmul_nonneg (hv a).le (x a)).mp hsum a
      (Finset.mem_univ a)
    exact (smul_eq_zero.mp h).resolve_right (hv a).ne'
  have hμ (a : A) (ha : a ∈ S) (h0 : f a ≠ 0) : 0 < μ |f.rangeRestrict a| := by
    simpa [hx, v] using hpos ⟨⟨a, ha⟩, h0⟩
  refine ⟨μ.comp f.rangeRestrict, fun a ha ↦ ?_⟩
  rw [comp_apply]
  rcases lt_trichotomy (f a) 0 with h | h | h
  · have h' : f.rangeRestrict a < 0 := by
      rwa [← Subtype.coe_lt_coe, f.coe_rangeRestrict, ZeroMemClass.coe_zero]
    have hpos := hμ a ha h.ne
    rw [abs_of_neg h', map_neg, neg_pos] at hpos
    rw [sign_neg h, sign_neg hpos]
  · have h' : f.rangeRestrict a = 0 := Subtype.ext (by
      rwa [f.coe_rangeRestrict, ZeroMemClass.coe_zero])
    rw [h', map_zero, h, sign_zero, sign_zero]
  · have h' : 0 < f.rangeRestrict a := by
      rwa [← Subtype.coe_lt_coe, f.coe_rangeRestrict, ZeroMemClass.coe_zero]
    have hpos := hμ a ha h.ne'
    rw [abs_of_pos h'] at hpos
    rw [sign_pos h, sign_pos hpos]

end AddMonoidHom
