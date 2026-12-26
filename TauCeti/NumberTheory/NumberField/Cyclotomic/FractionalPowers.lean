/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Radicals
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.IsAlgClosed.Units

/-!
# Equality of fractional evaluations at prime powers

Write `[r]` for the monomial of exponent `r` in the rational group algebra `K[ℚ]`,
the coordinate ring of the slope protorus. By `TauCeti.SlopeProtorus.pointsMulEquiv`,
an evaluation with `[1] ↦ q` amounts to choosing compatible roots of `q`. It sends
`[a / n]` to the `a`-th power of the chosen `n`-th root, including for negative `a`.

For `K` cyclotomic of level prime to `p`, all evaluations at `p` are conjugate over `K`.
Consequently equality between two finite sums of fractional powers with coefficients in
`K` is independent of the choice. At `p ^ d` with `d > 1`, the relation `[1 / d] = p`
distinguishes two evaluations.

This applies to the scalar part of fractional character counts in Groechenig, Wyss and
Ziegler, *Mirror symmetry for moduli spaces of Higgs bundles via p-adic integration*,
§2.5, Definition 2.16 and Theorem 2.18. The character count supplies the coefficients
by additivity. Only evaluation of the formal powers uses an algebra homomorphism.
-/

public section

open Multiplicative WithConv TauCeti TauCeti.SlopeProtorus

namespace IsCyclotomicExtension.Rat

variable {m p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
  [IsCyclotomicExtension {m} ℚ K] {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]

/-- Evaluations of the rational group algebra at a prime away from the cyclotomic level
are conjugate over the coefficient field. -/
theorem exists_algEquiv_comp_eq_of_apply_single_eq_prime (hm : ¬ p ∣ m)
    {f g : CoordinateRing K →ₐ[K] Ω}
    (hf : f (MonoidAlgebra.single (ofAdd 1) 1) = p)
    (hg : g (MonoidAlgebra.single (ofAdd 1) 1) = p) :
    ∃ σ : Ω ≃ₐ[K] Ω, σ.toAlgHom.comp f = g := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_compatibleRoots_of_not_dvd K hm
    (s := pointsMulEquiv K Ω (toConv f)) (t := pointsMulEquiv K Ω (toConv g))
    (by simpa using hf) (by simpa using hg)
  have he : AlgHom.mapValue σ.toAlgHom (toConv f) = toConv g := by
    apply (pointsMulEquiv K Ω).injective
    refine Subtype.ext (funext fun n ↦ Units.ext ?_)
    rw [val_pointsMulEquiv_mapValue]
    exact hσ n
  exact ⟨σ, by simpa using congrArg ofConv he⟩

variable (K Ω) in
/-- Among positive powers of a prime away from the cyclotomic level, precisely the first
power has root-independent equality relations on all fractional expressions. -/
theorem forall_eval_eq_prime_pow_iff
    (hm : ¬ p ∣ m) (d : ℕ+) :
    (∀ f g : CoordinateRing K →ₐ[K] Ω,
      f (MonoidAlgebra.single (ofAdd 1) 1) = (p : Ω) ^ (d : ℕ) →
      g (MonoidAlgebra.single (ofAdd 1) 1) = (p : Ω) ^ (d : ℕ) →
      ∀ x y, f x = f y ↔ g x = g y) ↔ d = 1 := by
  constructor
  · intro h
    by_contra hd
    have hd' : 1 < (d : ℕ) := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨d.ne_zero, fun e ↦ hd (PNat.eq e)⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (d : ℕ)
    have hp0 : (p : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    obtain ⟨f, hf, hfx⟩ := (exists_algHom_apply_single_inv_natCast_iff K d
      ((p : Ω) ^ (d : ℕ)) p).mpr ⟨isUnit_iff_ne_zero.mpr hp0, rfl⟩
    obtain ⟨g, hg, hgx⟩ := (exists_algHom_apply_single_inv_natCast_iff K d
      ((p : Ω) ^ (d : ℕ)) (ζ * p)).mpr
      ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero (hζ.ne_zero d.ne_zero) hp0),
        by rw [mul_pow, hζ.pow_eq_one, one_mul]⟩
    have he := (h f g hf hg (MonoidAlgebra.single (ofAdd ((d : ℕ) : ℚ)⁻¹) 1) p).mp
      (by rw [hfx, map_natCast])
    rw [hgx, map_natCast, mul_eq_right₀ hp0] at he
    exact hζ.ne_one hd' he
  · rintro rfl f g hf hg x y
    simp only [PNat.val_ofNat, pow_one] at hf hg
    obtain ⟨σ, rfl⟩ := exists_algEquiv_comp_eq_of_apply_single_eq_prime hm hf hg
    exact σ.injective.eq_iff.symm

end IsCyclotomicExtension.Rat
