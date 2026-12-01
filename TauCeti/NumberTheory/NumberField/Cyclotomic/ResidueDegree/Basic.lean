/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification

/-!
# The residue degree in a cyclotomic extension

The classical cyclotomic splitting law: at a prime `𝔭` not dividing `m`, the residue degree of a
prime of `F` above `𝔭` is the multiplicative order of `𝔑𝔭` modulo `m`. Over `ℚ` this is the
familiar statement that `f(p)` is the order of `p` in `(ZMod m)ˣ` — so `p` splits completely
exactly when `p ≡ 1 (mod m)`, and is inert exactly when `p` generates `(ZMod m)ˣ`.

The law is stated twice: once with the residue degree as the order of the cyclotomic character
at a Frobenius element, and once with it as the order of a unit of `ZMod m` reducing to `𝔑𝔭`.
The second form is the computational one — it turns a question about prime splitting into a
multiplicative order in `(ZMod m)ˣ` — and takes that unit from the caller, together with the
proof that it reduces to `𝔑𝔭`, so that a caller may pass whichever presentation it holds. Over
`ℚ` that is typically `ZMod.unitOfCoprime p`.

## Main results

* `IsPrimitiveRoot.inertiaDeg_eq_orderOf_autToPow`: the residue degree is the order of the
  cyclotomic character at a Frobenius element at `Q`.
* `IsPrimitiveRoot.inertiaDeg_eq_orderOf_of_val_eq_absNorm`: equivalently, the order of `𝔑𝔭`
  in `(ZMod m)ˣ`.
* `Ideal.absNorm_eq_pow_lcm_orderOf_neg_of_absNorm_eq_sq`: over a prime of norm `p²` away
  from the level, the absolute norm is `p ^ lcm(2, ordₘ(−p))`. When the signed order is even,
  it is itself the exponent.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §10.
-/

public section

open IsDedekindDomain NumberField

open scoped NumberField

namespace IsPrimitiveRoot

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [IsGalois K F]

/-- **The residue degree of `Q` is the order of the cyclotomic character at a Frobenius element
at `Q`**, for `Q` unramified over `𝓞 K`. -/
theorem inertiaDeg_eq_orderOf_autToPow {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    [IsCyclotomicExtension {m} K F]
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 K) Q]
    {σ : F ≃ₐ[K] F} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) = orderOf (hζ.autToPow K σ) := by
  -- The character is injective, hence order-preserving.
  rw [orderOf_injective _ (hζ.autToPow_injective K),
    Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ]

/-- **The cyclotomic splitting law.** At a prime `𝔭` not dividing `m`, the residue degree of `Q`
above `𝔭` is the multiplicative order in `(ZMod m)ˣ` of any unit `u` reducing to `𝔑𝔭`. -/
theorem inertiaDeg_eq_orderOf_of_val_eq_absNorm {m : ℕ} [NeZero m] {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) [IsCyclotomicExtension {m} K F]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (u : (ZMod m)ˣ) (hu : (u : ZMod m) = Ideal.absNorm 𝔭.asIdeal) :
    Q.inertiaDeg (𝓞 K) = orderOf u := by
  have := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F m hm Q
  -- A unit of `ZMod m` is determined by its value, so `u` is the character at `σ`.
  have hueq : u = hζ.autToPow K σ :=
    Units.ext (by rw [hu, hσ.autToPow_eq_absNorm hζ 𝔭 hm Q])
  rw [hueq, hζ.inertiaDeg_eq_orderOf_autToPow Q hσ]

end IsPrimitiveRoot

namespace Ideal

/-- Over a base prime of norm `p²` not dividing the cyclotomic level `n`, the absolute norm
of `Q` is `p ^ lcm(2, ordₙ(−p))`. In particular this applies over an inert quadratic prime
away from `n`, and the exponent simplifies to the signed order when it is even.

The even-order case is `New.Data.IsExceptional.card_residueField` in
`grh/src/New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`. -/
theorem absNorm_eq_pow_lcm_orderOf_neg_of_absNorm_eq_sq {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] {n p : ℕ} [IsCyclotomicExtension {n} K F]
    (Q : Ideal (𝓞 F)) [Q.IsPrime] (v : HeightOneSpectrum (𝓞 K)) [Q.LiesOver v.asIdeal]
    (hn : (n : 𝓞 K) ∉ v.asIdeal) (hv : absNorm v.asIdeal = p ^ 2) :
    absNorm Q = p ^ (2 : ℕ).lcm (orderOf (-(p : ZMod n))) := by
  let : NeZero n := ⟨fun h ↦ hn (by simp [h])⟩
  let : IsGalois K F := IsCyclotomicExtension.isGalois {n} K F
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q (ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  have hζ := IsCyclotomicExtension.zeta_spec n K F
  have hnorm := hσ.autToPow_eq_absNorm hζ v hn Q
  have hd : Q.inertiaDeg (𝓞 K) = orderOf ((-(p : ZMod n)) ^ 2) := calc
    Q.inertiaDeg (𝓞 K) = orderOf (hζ.autToPow K σ) :=
      hζ.inertiaDeg_eq_orderOf_of_val_eq_absNorm v hn Q hσ _ hnorm
    _ = orderOf (absNorm v.asIdeal : ZMod n) := by rw [← orderOf_units, hnorm]
    _ = orderOf ((-(p : ZMod n)) ^ 2) := by simp only [hv, Nat.cast_pow, neg_sq]
  have hexp : 2 * Q.inertiaDeg (𝓞 K) = (2 : ℕ).lcm (orderOf (-(p : ZMod n))) := by
    rw [hd, orderOf_pow' _ two_ne_zero, Nat.lcm_eq_mul_div,
      Nat.gcd_comm (orderOf (-(p : ZMod n))), Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  calc
    absNorm Q = absNorm v.asIdeal ^ Q.inertiaDeg (𝓞 K) := (absNorm_pow_inertiaDeg v.asIdeal Q).symm
    _ = p ^ (2 * Q.inertiaDeg (𝓞 K)) := by rw [hv, pow_mul]
    _ = p ^ (2 : ℕ).lcm (orderOf (-(p : ZMod n))) := by rw [hexp]

end Ideal
