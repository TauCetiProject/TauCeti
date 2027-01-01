/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.GaussSum.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.NumberTheory.MulChar.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.Count

/-!
# Primitive Dirichlet Gauss sums in characteristic zero

This file extends the Gauss-sum API from finite fields to primitive Dirichlet characters of an
arbitrary level. For a primitive character `χ` and a primitive additive character `e` of
`ZMod N`, the product of the Gauss sums for `(χ, e)` and `(χ⁻¹, e⁻¹)` is `N`. Against the
same additive character, the product is `χ (-1) * N`. For a quadratic character this gives
the familiar square formula
`gaussSum χ e ^ 2 = χ (-1) * N`.

The characteristic-zero specialization `gaussSumOfPrimitiveRoot χ hζ` uses the additive
character defined by a primitive root of unity `ζ`. Its Galois action is χ⁻¹ applied to the
cyclotomic character, so its stabilizer is the kernel of χ. This is the form needed to identify
quadratic subfields of cyclotomic fields.

A primitive character is recovered from additive characters through the Gauss sum of its
inverse: `gaussSum χ⁻¹ e * χ a = ∑ u, χ⁻¹ u * e (u * a)` over the units `u` of `ZMod n`
(`DirichletCharacter.IsPrimitive.gaussSum_inv_mul_apply_eq_sum_units`).

For a primitive complex character `φ` of level `v`, the inverse `φ⁻¹` pulled back to the
residues modulo a multiple `N` of `v` has Fourier coefficients supported on the multiples of
`N / v`, where they are multiples of `φ` by the Gauss sum `g(φ⁻¹)`
(`DirichletCharacter.IsPrimitive.sum_inv_mul_stdAddChar`). Dually, a primitive `ψ` modulo `u`
carried to the multiples of `v` modulo `u v` has Fourier coefficients `ψ⁻¹` times the Gauss sum
`g(ψ)` (`DirichletCharacter.IsPrimitive.sum_ite_dvd_val_mul_stdAddChar`).

For a primitive `ψ` modulo `N`, the sum `∑_{a ∈ (ℤ/N)ˣ} 𝓕ψ(a) e(-a⁻¹ / N)` is the square
`τ(ψ)²` of its Gauss sum (`DirichletCharacter.IsPrimitive.sum_units_dft_mul_stdAddChar_neg_inv`).

The Gauss-sum identities are classical; see K. Ireland and M. Rosen, *A Classical Introduction to
Modern Number Theory*, Chapter 6.
-/

public section

open AddChar

namespace DirichletCharacter

/-! ### Gauss sums of primitive Dirichlet characters -/

/-- The Gauss sums of a primitive Dirichlet character and its inverse, taken against inverse
additive characters, multiply to the level. This holds for composite levels, unlike the
finite-field result `gaussSum_mul_gaussSum_eq_card`.
-/
theorem gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    {χ : DirichletCharacter R n} (hχ : IsPrimitive χ)
    {e : AddChar (ZMod n) R} (he : e.IsPrimitive) :
    gaussSum χ e * gaussSum χ⁻¹ e⁻¹ = Fintype.card (ZMod n) :=
  TauCeti.gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift
    (gaussSum_mulShift_of_isPrimitive e hχ) he

/-- **Gauss expansion of a primitive character.** For a primitive Dirichlet character `χ` modulo
`n`, any additive character `e` of `ZMod n` and any residue `a`,
`gaussSum χ⁻¹ e * χ a = ∑ u, χ⁻¹ u * e (u * a)`, the sum being over the units of `ZMod n`. The
residue `a` need not be a unit. -/
theorem IsPrimitive.gaussSum_inv_mul_apply_eq_sum_units {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} [NeZero n] {χ : DirichletCharacter R n} (hχ : χ.IsPrimitive)
    (e : AddChar (ZMod n) R) (a : ZMod n) :
    gaussSum χ⁻¹ e * χ a = ∑ u : (ZMod n)ˣ, χ⁻¹ u * e (u * a) := by
  have h := gaussSum_mulShift_of_isPrimitive e hχ.inv a
  rw [inv_inv, gaussSum, MulChar.sum_mul_eq_sum_units] at h
  simpa [mul_comm, AddChar.mulShift_apply] using h.symm

/-- The absolute value of a primitive complex Dirichlet Gauss sum is the square root of
its level, for any primitive additive character. -/
theorem IsPrimitive.norm_gaussSum {n : ℕ} [NeZero n]
    {χ : DirichletCharacter ℂ n} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod n) ℂ} (he : e.IsPrimitive) : ‖gaussSum χ e‖ = Real.sqrt n := by
  rw [TauCeti.norm_gaussSum_of_forall_mulShift (gaussSum_mulShift_of_isPrimitive e hχ) he,
    ZMod.card]

/-- A primitive character has Gauss sums of norm at most the square root of its level
against every additive character, including imprimitive ones. -/
theorem IsPrimitive.norm_gaussSum_le {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (e : AddChar (ZMod n) ℂ) : ‖gaussSum χ e‖ ≤ Real.sqrt n := by
  by_cases he : e.IsPrimitive
  · exact (hχ.norm_gaussSum he).le
  · rw [gaussSum_eq_zero_of_isPrimitive_of_not_isPrimitive e hχ he, norm_zero]
    exact Real.sqrt_nonneg _

/-- For a primitive Dirichlet character and a primitive additive character, the Gauss sums of
the character and its inverse against the same additive character multiply to the character's
value at `-1` times the level. -/
theorem gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    {χ : DirichletCharacter R n} (hχ : IsPrimitive χ)
    {e : AddChar (ZMod n) R} (he : e.IsPrimitive) :
    gaussSum χ e * gaussSum χ⁻¹ e = χ (-1) * Fintype.card (ZMod n) := by
  have hshift : gaussSum χ⁻¹ e⁻¹ = χ (-1) * gaussSum χ⁻¹ e := by
    rw [e.inv_mulShift, ← Units.coe_neg_one, gaussSum_mulShift_eq, inv_inv]
  have hprod := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hχ he
  rw [hshift] at hprod
  calc
    _ = χ (-1) * (gaussSum χ e * (χ (-1) * gaussSum χ⁻¹ e)) := by
      symm
      calc
        _ = (χ (-1) * χ (-1)) * (gaussSum χ e * gaussSum χ⁻¹ e) := by ring
        _ = _ := by rw [χ.apply_neg_one_mul_self, one_mul]
    _ = _ := by rw [hprod]

/-- For a primitive Dirichlet character `χ` of positive modulus `n` and a residue `a`,
`τ(χ) · 𝓕(χ⁻¹)(a) = n · χ(a)`, where `τ(χ)` is the Gauss sum against the standard additive
character. -/
theorem IsPrimitive.gaussSum_mul_dft_inv {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) (a : ZMod n) :
    gaussSum χ ZMod.stdAddChar * ZMod.dft (⇑χ⁻¹) a = n * χ a := by
  have hprod := gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
    (ZMod.isPrimitive_stdAddChar n)
  rw [ZMod.card] at hprod
  rw [hχ.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, ← neg_one_mul, map_mul]
  linear_combination (χ a * χ (-1)) * hprod + ((n : ℂ) * χ a) * χ.apply_neg_one_mul_self

/-- The Gauss sum of a primitive Dirichlet character against a primitive additive character is
nonzero. -/
theorem gaussSum_ne_zero_of_isPrimitive
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    {χ : DirichletCharacter R n} (hχ : IsPrimitive χ)
    {e : AddChar (ZMod n) R} (he : e.IsPrimitive) :
    gaussSum χ e ≠ 0 := by
  have hprod := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hχ he
  rw [ZMod.card] at hprod
  exact left_ne_zero_of_mul (hprod ▸ he.natCast_ne_zero)

/-- The Gauss sum of the inverse of a primitive Dirichlet character against a primitive additive
character is nonzero. -/
theorem gaussSum_inv_ne_zero_of_isPrimitive
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    {χ : DirichletCharacter R n} (hχ : IsPrimitive χ)
    {e : AddChar (ZMod n) R} (he : e.IsPrimitive) :
    gaussSum χ⁻¹ e ≠ 0 :=
  gaussSum_ne_zero_of_isPrimitive hχ.inv he

/-- The square of the Gauss sum of a primitive quadratic Dirichlet character is its value at
`-1` times the level. -/
theorem gaussSum_sq_of_isPrimitive_of_isQuadratic
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    {χ : DirichletCharacter R n} (hχ : IsPrimitive χ) (hquad : χ.IsQuadratic)
    {e : AddChar (ZMod n) R} (he : e.IsPrimitive) :
    gaussSum χ e ^ 2 = χ (-1) * Fintype.card (ZMod n) := by
  simpa only [hquad.inv, pow_two] using
    gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ he

/-! ### Galois action in characteristic zero -/

variable {L : Type*} [Field L] [CharZero L] {N : ℕ} [NeZero N]

/-- The Gauss sum of an integer-valued Dirichlet character, formed with the additive character
defined by a primitive root of unity in a characteristic-zero field. -/
noncomputable def gaussSumOfPrimitiveRoot (χ : DirichletCharacter ℤ N) {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) : L :=
  gaussSum (χ.ringHomComp (Int.castRingHom L)) (AddChar.zmodChar N hζ.pow_eq_one)

omit [CharZero L] in
/-- Expresses `gaussSumOfPrimitiveRoot` using the underlying Dirichlet Gauss sum. -/
theorem gaussSumOfPrimitiveRoot_def (χ : DirichletCharacter ℤ N) {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) :
    gaussSumOfPrimitiveRoot χ hζ =
      gaussSum (χ.ringHomComp (Int.castRingHom L)) (AddChar.zmodChar N hζ.pow_eq_one) := by
  rfl

/-- The square formula for the Gauss sum formed from a primitive root of unity. -/
theorem gaussSumOfPrimitiveRoot_sq (χ : DirichletCharacter ℤ N) (hχ : IsPrimitive χ)
    (hquad : χ.IsQuadratic) {ζ : L} (hζ : IsPrimitiveRoot ζ N) :
    gaussSumOfPrimitiveRoot χ hζ ^ 2 =
      (χ.ringHomComp (Int.castRingHom L)) (-1) * Fintype.card (ZMod N) := by
  apply gaussSum_sq_of_isPrimitive_of_isQuadratic
  · exact (isPrimitive_ringHomComp_iff χ (Int.castRingHom L) Int.cast_injective).mpr hχ
  · exact hquad.comp _
  · exact AddChar.zmodChar_primitive_of_primitive_root N hζ

/-- A Galois automorphism acts on a Dirichlet Gauss sum through the inverse character evaluated at
its cyclotomic character. -/
theorem map_gaussSumOfPrimitiveRoot (χ : DirichletCharacter ℤ N) {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (σ : L ≃ₐ[ℚ] L) :
    σ (gaussSumOfPrimitiveRoot χ hζ) =
      (χ.ringHomComp (Int.castRingHom L))⁻¹ (hζ.autToPow ℚ σ) *
        gaussSumOfPrimitiveRoot χ hζ := by
  -- `σ` fixes the integer values of `χ` and sends `ζ` to `ζ ^ c` for the cyclotomic character `c`.
  have hχ : (χ.ringHomComp (Int.castRingHom L)).ringHomComp (σ : L →+* L) =
      χ.ringHomComp (Int.castRingHom L) := by
    ext u
    simp
  have hψ : AddChar.zmodChar N hζ.pow_eq_one ^ N = 1 := by
    ext x
    simp
  have h := TauCeti.map_gaussSum_of_compAddChar_eq_pow hχ
    (MonoidHom.compAddChar_eq_pow hψ hζ (σ := ((σ : L →+* L) : L →* L))
      (hζ.autToPow_spec ℚ σ).symm)
    (by rw [ZMod.natCast_zmod_val]; exact Units.isUnit _)
  rw [gaussSumOfPrimitiveRoot_def]
  simpa [ZMod.natCast_zmod_val] using h

/-- The Gauss sum attached to a primitive integer-valued Dirichlet character does not vanish in a
characteristic-zero field. -/
theorem gaussSumOfPrimitiveRoot_ne_zero (χ : DirichletCharacter ℤ N)
    (hχ : IsPrimitive χ) {ζ : L} (hζ : IsPrimitiveRoot ζ N) :
    gaussSumOfPrimitiveRoot χ hζ ≠ 0 := by
  let χL := χ.ringHomComp (Int.castRingHom L)
  let e := AddChar.zmodChar N hζ.pow_eq_one
  have hcard : (Fintype.card (ZMod N) : L) ≠ 0 := by
    rw [ZMod.card]
    exact Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hχL : IsPrimitive χL :=
    (isPrimitive_ringHomComp_iff χ (Int.castRingHom L) Int.cast_injective).mpr hχ
  have he : e.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root N hζ
  intro hzero
  have hprod := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hχL he
  have hz : gaussSum χL e = 0 := by
    simpa only [gaussSumOfPrimitiveRoot, χL, e] using hzero
  rw [hz, zero_mul] at hprod
  exact hcard hprod.symm

/-- The stabilizer of a primitive Dirichlet Gauss sum is the kernel of the character composed with
the cyclotomic character. -/
theorem stabilizer_gaussSumOfPrimitiveRoot (χ : DirichletCharacter ℤ N)
    (hχ : IsPrimitive χ) {ζ : L} (hζ : IsPrimitiveRoot ζ N) :
    MulAction.stabilizer Gal(L/ℚ) (gaussSumOfPrimitiveRoot χ hζ) =
      (χ.toUnitHom.comp (hζ.autToPow ℚ)).ker := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, MonoidHom.mem_ker,
    MonoidHom.comp_apply, map_gaussSumOfPrimitiveRoot]
  have hg := gaussSumOfPrimitiveRoot_ne_zero χ hχ hζ
  constructor
  · intro h
    have hc : (χ.ringHomComp (Int.castRingHom L))⁻¹ (hζ.autToPow ℚ σ) = 1 := by
      apply (mul_left_inj' hg).mp
      simpa using h
    rw [MulChar.inv_apply_eq_inv, MulChar.ringHomComp_apply] at hc
    have hc' := congrArg Ring.inverse hc
    have hu : IsUnit ((Int.castRingHom L) (χ (hζ.autToPow ℚ σ : ZMod N))) := by
      simpa only [MulChar.ringHomComp_apply] using
        (hζ.autToPow ℚ σ).isUnit.map (χ.ringHomComp (Int.castRingHom L))
    rw [Ring.inverse_inverse hu, Ring.inverse_one] at hc'
    rw [eq_intCast, Int.cast_eq_one] at hc'
    apply Units.ext
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using hc'
  · intro h
    have hv := congrArg ((↑) : ℤˣ → ℤ) h
    simp only [MulChar.coe_toUnitHom, Units.val_one] at hv
    simp only [MulChar.inv_apply_eq_inv, MulChar.ringHomComp_apply, hv, map_one,
      Ring.inverse_one, one_mul]

/-! ### Fourier coefficients of a primitive character modulo a multiple of its level -/

/-- For primitive `φ` modulo `v ∣ N`, the Fourier coefficient modulo `N` of `φ⁻¹` pulled back
from `ZMod v`: it is `(N / v) φ(m / (N / v)) g(φ⁻¹)` if `N / v ∣ m`, and `0` otherwise. -/
theorem IsPrimitive.sum_inv_mul_stdAddChar {v N : ℕ} [NeZero v] [NeZero N]
    {φ : DirichletCharacter ℂ v} (hφ : φ.IsPrimitive) (hv : v ∣ N) (m : ZMod N) :
    ∑ j : ZMod N, φ⁻¹ (j.val : ZMod v) * ZMod.stdAddChar (m * j) =
      if N / v ∣ m.val then
        (N / v : ℕ) * (φ ((m.val / (N / v) : ℕ) : ZMod v) * gaussSum φ⁻¹ ZMod.stdAddChar)
      else 0 := by
  have hsum : ∑ j : ZMod N, φ⁻¹ (j.val : ZMod v) * ZMod.stdAddChar (m * j) =
      ZMod.dft (fun j : ZMod N ↦ φ⁻¹ (j.val : ZMod v)) ((-(m.val : ℤ) : ℤ) : ZMod N) := by
    rw [ZMod.dft_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hsum, ZMod.dft_comp_natCast_val hv]
  simp only [Int.dvd_neg, Int.natCast_dvd_natCast]
  split_ifs with h
  · rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr h),
      hφ.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, Int.cast_neg, neg_neg, nsmul_eq_mul,
      ← Int.natCast_div, Int.cast_natCast]
  · rfl

/-- For primitive `ψ` modulo `u`, the Fourier coefficient modulo `u v` of `ψ` carried to the
multiples of `v`, that is of `y ↦ ψ(y / v)` if `v ∣ y` and `0` otherwise: it is `ψ⁻¹(m) g(ψ)`. -/
theorem IsPrimitive.sum_ite_dvd_val_mul_stdAddChar {u v : ℕ} [NeZero u] [NeZero v]
    {ψ : DirichletCharacter ℂ u} (hψ : ψ.IsPrimitive) (m : ZMod (u * v)) :
    ∑ y : ZMod (u * v), (if v ∣ y.val then ψ ((y.val / v : ℕ) : ZMod u) else 0) *
      ZMod.stdAddChar (y * m) = ψ⁻¹ ((m.val : ℕ) : ZMod u) * gaussSum ψ ZMod.stdAddChar := by
  have hsum := ZMod.sum_ite_dvd_val (m := u) (n := u * v) (dvd_mul_right u v)
    (fun q ↦ ψ (q : ZMod u) * ZMod.stdAddChar (((v * q : ℕ) : ZMod (u * v)) * m))
  rw [Nat.mul_div_cancel_left v (NeZero.pos u)] at hsum
  convert hsum using 1
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h
    · rw [Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]
    · rw [zero_mul]
  · -- the additive character modulo `u v` at `v k m` is the one modulo `u` at `k m`
    have hchar (k : ℕ) : ZMod.stdAddChar (((v * k : ℕ) : ZMod (u * v)) * m) =
        ZMod.stdAddChar ((k : ZMod u) * ((m.val : ℕ) : ZMod u)) := by
      have h := ZMod.stdAddChar_intCast_natCast_mul (m := u) (n := v) rfl ((k : ℤ) * m.val)
      push_cast at h
      rw [Nat.cast_mul]
      rwa [ZMod.natCast_zmod_val, ← mul_assoc] at h
    simp_rw [hchar, ZMod.natCast_zmod_val, ← gaussSum_mulShift_of_isPrimitive _ hψ, gaussSum,
      AddChar.mulShift_apply, mul_comm]

/-- For a primitive Dirichlet character `ψ` modulo `N`, the sum over the units of its Fourier
coefficients twisted by `e(-u⁻¹ / N)` is the square of its Gauss sum:
`∑_{u ∈ (ℤ/N)ˣ} 𝓕ψ(u) e(-u⁻¹ / N) = τ(ψ)²`. -/
theorem IsPrimitive.sum_units_dft_mul_stdAddChar_neg_inv {N : ℕ} [NeZero N]
    {ψ : DirichletCharacter ℂ N} (hψ : ψ.IsPrimitive) :
    ∑ u : (ZMod N)ˣ, ZMod.dft ψ u * ZMod.stdAddChar (-(u : ZMod N)⁻¹) =
      gaussSum ψ ZMod.stdAddChar ^ 2 := by
  -- `𝓕ψ = τ(ψ) ψ⁻¹(-·)`, and reindexing by `u ↦ -u⁻¹` leaves `τ(ψ) ∑_u ψ(u) e(u / N)`
  simp_rw [hψ.fourierTransform_eq_inv_mul_gaussSum, ZMod.inv_coe_unit]
  rw [sq, MulChar.gaussSum_eq_sum_units ψ ZMod.stdAddChar, Finset.mul_sum,
    ← MulChar.gaussSum_eq_sum_units]
  refine Fintype.sum_equiv ((Equiv.inv (ZMod N)ˣ).trans (Equiv.neg (ZMod N)ˣ)) _ _ fun u ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.neg_apply, Units.val_neg]
  rw [MulChar.inv_apply, ← Units.val_neg, Ring.inverse_unit, inv_neg, Units.val_neg]
  ring

end DirichletCharacter
