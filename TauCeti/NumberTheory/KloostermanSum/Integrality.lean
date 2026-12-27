/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Series
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Integrality of the symmetric-power Kloosterman moments

Let `F` be a finite field of characteristic `p` and `ψ` a complex additive character of `F`. The
symmetric-power moment `m_k(ψ) = ∑_{a ∈ Fˣ} h_k(-Kl₂(a), q)` is built from sums and products of
values of `ψ`, which are `p`-th roots of unity, so a priori it is an algebraic integer of
`ℚ(ζ_p)`. This file proves that it is a rational integer.

The argument is Galois-theoretic. Let `ζ` be a primitive `p`-th root of unity in a field `K` of
characteristic zero, and `ψ_ζ(x) = ζ ^ Tr(x)` the trace character of `F` with values in `K`. A
field automorphism `σ` of `ℚ(ζ)` sends `ζ` to a power `ζ ^ c`, so it carries `ψ_ζ` to the shift
`ψ_ζ(c ·)`, and `c` is a unit of `F` because `σ ∘ ψ_ζ` is still nontrivial. The moments are
unchanged under shifts by units (`TauCeti.symPowerKloostermanMoment_mulShift`) and commute with
ring homomorphisms of the coefficients (`TauCeti.map_symPowerKloostermanMoment`), so `σ` fixes
the moment of `ψ_ζ`. As `ℚ(ζ)/ℚ` is Galois the moment is rational, and as the values of `ψ_ζ` are
integral over `ℤ`, so is the moment; a rational number integral over `ℤ` is an integer. Over `ℂ`,
every nontrivial character has the moments of `ψ_ζ` for `ζ = exp (2 π i / p)`
(`TauCeti.symPowerKloostermanMoment_eq_of_ne_one`), and the trivial character has the moments of
the integer-valued trivial character.

The generating series `Z_k(p; X) = exp (∑_{m ≥ 1} m_k(p^m) X^m / m)` is then the image of
the same substitution into the exponential series over `ℚ`, so it has rational coefficients.
Integrality of those coefficients, and polynomiality of `Z_k(p; X)` for `k ≥ 1`, are not proved
here: they come from the cohomological interpretation of `Z_k(p; X)` as a reciprocal
characteristic polynomial of Frobenius.

## Main results

* `TauCeti.map_symPowerKloostermanMoment_traceChar`: a ring endomorphism of a field `K` fixes the
  moments of the trace character `ψ_ζ` attached to a primitive `p`-th root of unity `ζ ∈ K`.
* `TauCeti.exists_intCast_eq_symPowerKloostermanMoment_traceChar`: in a field of characteristic
  zero, the moments of `ψ_ζ` are integers.
* `TauCeti.exists_intCast_eq_symPowerKloostermanMoment`: the moments of every complex additive
  character of a finite field are integers.
* `TauCeti.exists_intCast_eq_symPowerKloostermanMomentAt`: the moments `m_k(p^m)` of the canonical
  additive characters of the extensions `𝔽_{p^m}` are integers.
* `TauCeti.exists_map_eq_symPowerKloostermanMomentSeries`: the moment generating series
  `Z_k(p; X)` has rational coefficients.

## References

* J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. 171 (2022), 1649–1747, §1.1: the moments are rational integers, independent of the
  nontrivial additive character.
-/

public section

open PowerSeries

namespace TauCeti

variable {F : Type*} [Field F] [Finite F]

section TraceChar

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {K : Type*} [Field K] {ζ : K}

/-- **Galois invariance of the moments.** A ring endomorphism `f` of a field `K` fixes the
symmetric-power moments of the trace character `x ↦ ζ ^ Tr(x)` of a finite field of
characteristic `p`, for a primitive `p`-th root of unity `ζ ∈ K`. -/
theorem map_symPowerKloostermanMoment_traceChar (hζ : IsPrimitiveRoot ζ p) (f : K →+* K)
    (k : ℕ) :
    f (symPowerKloostermanMoment (AddChar.traceChar F hζ) k) =
      symPowerKloostermanMoment (AddChar.traceChar F hζ) k := by
  -- The image of `ζ` is again a `p`-th root of unity, hence a power `ζ ^ c`, and `f` carries the
  -- character to its shift by `c`.
  obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one (ξ := f ζ) (by rw [← map_pow, hζ.pow_eq_one,
    map_one])
  have hfψ : f.toMonoidHom.compAddChar (AddChar.traceChar F hζ) =
      (AddChar.traceChar F hζ).mulShift (c : F) := by
    ext x
    exact AddChar.map_traceChar_apply_eq_mulShift hζ hc.symm x
  -- The shift is by a unit, since `f ∘ ψ_ζ` is nontrivial along with `ψ_ζ`.
  have hc0 : (c : F) ≠ 0 := by
    intro h0
    rw [h0, AddChar.mulShift_zero] at hfψ
    refine AddChar.traceChar_ne_one (F := F) hζ ?_
    ext x
    apply f.injective
    simpa using congr($hfψ x)
  rw [map_symPowerKloostermanMoment, hfψ, ← Units.val_mk0 hc0,
    symPowerKloostermanMoment_mulShift]

/-- The moments of a trace character are carried by an injective ring homomorphism `f` to the
moments of the trace character at the image `f ξ = ζ` of the root of unity. -/
private theorem map_symPowerKloostermanMoment_traceChar_of_injective {R : Type*} [CommRing R]
    {ξ : R} (hξ : IsPrimitiveRoot ξ p) (hζ : IsPrimitiveRoot ζ p) {f : R →+* K}
    (hf : Function.Injective f) (hfξ : f ξ = ζ) (k : ℕ) :
    f (symPowerKloostermanMoment (AddChar.traceChar F hξ) k) =
      symPowerKloostermanMoment (AddChar.traceChar F hζ) k := by
  subst hfξ
  rw [map_symPowerKloostermanMoment, AddChar.compAddChar_traceChar hξ hf]

/-- The moments of a trace character with values in a finite Galois extension of `ℚ` are
integers. -/
private theorem exists_intCast_eq_symPowerKloostermanMoment_traceChar_of_isGalois
    [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K] (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    ∃ n : ℤ, (n : K) = symPowerKloostermanMoment (AddChar.traceChar F hζ) k := by
  -- The moment is fixed by `Gal(K/ℚ)`, hence rational.
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    (symPowerKloostermanMoment (AddChar.traceChar F hζ) k)).2 fun σ ↦
      map_symPowerKloostermanMoment_traceChar hζ (σ : K →+* K) k
  -- The moment is integral over `ℤ`: it is the moment of the trace character with values in the
  -- integral closure of `ℤ` in `K`, which contains `ζ`.
  let O := integralClosure ℤ K
  have hζO : IsPrimitiveRoot (⟨ζ, hζ.isIntegral (Fact.out : p.Prime).pos⟩ : O) p :=
    IsPrimitiveRoot.of_map_of_injective (f := O.val) hζ Subtype.val_injective
  have hint : IsIntegral ℤ (symPowerKloostermanMoment (AddChar.traceChar F hζ) k) := by
    rw [← map_symPowerKloostermanMoment_traceChar_of_injective hζO hζ
      (f := (O.val : O →+* K)) Subtype.val_injective rfl]
    exact (mem_integralClosure_iff ℤ K).mp
      (symPowerKloostermanMoment (AddChar.traceChar F hζO) k).property
  -- A rational number that is integral over `ℤ` is an integer.
  rw [← hr, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hint
  obtain ⟨n, rfl⟩ := hint
  exact ⟨n, by rw [← hr, eq_intCast, map_intCast]⟩

/-- **Integrality of the moments of a trace character.** For a primitive `p`-th root of unity `ζ`
in a field `K` of characteristic zero, the symmetric-power moments of the trace character
`x ↦ ζ ^ Tr(x)` of a finite field of characteristic `p` are rational integers. -/
theorem exists_intCast_eq_symPowerKloostermanMoment_traceChar [CharZero K]
    (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    ∃ n : ℤ, (n : K) = symPowerKloostermanMoment (AddChar.traceChar F hζ) k := by
  -- Compute the moment in the cyclotomic field `ℚ(ζ) ⊆ K`, which is finite and Galois over `ℚ`.
  let L := IntermediateField.adjoin ℚ {ζ}
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {p} ℚ L
  have := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have hζL : IsPrimitiveRoot (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : L) p :=
    IsPrimitiveRoot.of_map_of_injective (f := L.val) hζ Subtype.val_injective
  obtain ⟨n, hn⟩ :=
    exists_intCast_eq_symPowerKloostermanMoment_traceChar_of_isGalois (F := F) hζL k
  refine ⟨n, ?_⟩
  rw [← map_symPowerKloostermanMoment_traceChar_of_injective hζL hζ
    (f := (L.val : L →+* K)) Subtype.val_injective rfl, ← hn, map_intCast]

end TraceChar

/-- **Integrality of the moments.** The symmetric-power Kloosterman moments of a complex additive
character of a finite field are rational integers. -/
theorem exists_intCast_eq_symPowerKloostermanMoment (ψ : AddChar F ℂ) (k : ℕ) :
    ∃ n : ℤ, (n : ℂ) = symPowerKloostermanMoment ψ k := by
  by_cases hψ : ψ = 1
  · -- The trivial character takes integer values.
    subst hψ
    refine ⟨symPowerKloostermanMoment (1 : AddChar F ℤ) k, ?_⟩
    rw [← eq_intCast (Int.castRingHom ℂ), map_symPowerKloostermanMoment]
    congr 1
    ext x
    simp
  -- A nontrivial character has the moments of the trace character at `exp (2 π i / p)`.
  obtain ⟨p, _⟩ := CharP.exists F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  let := ZMod.algebra F p
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  rw [symPowerKloostermanMoment_eq_of_ne_one (AddChar.traceChar_ne_one hζ) hψ]
  exact exists_intCast_eq_symPowerKloostermanMoment_traceChar hζ k

/-- **Integrality of the moments over `𝔽_{p^m}`.** The symmetric-power Kloosterman moment
`m_k(p^m)` of the canonical additive character of `𝔽_{p^m}` is a rational integer. -/
theorem exists_intCast_eq_symPowerKloostermanMomentAt (p : ℕ) [Fact p.Prime] (k m : ℕ) :
    ∃ n : ℤ, (n : ℂ) = symPowerKloostermanMomentAt p k m := by
  rw [symPowerKloostermanMomentAt_def]
  exact exists_intCast_eq_symPowerKloostermanMoment _ k

/-- The symmetric-power Kloosterman moment generating series `Z_k(p; X)` has rational
coefficients: it is the image of a series over `ℚ`. -/
theorem exists_map_eq_symPowerKloostermanMomentSeries (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ Q : ℚ⟦X⟧, map (algebraMap ℚ ℂ) Q = symPowerKloostermanMomentSeries p k := by
  -- Substitute the rational logarithm `∑ m_k(p^j) X^j / j` into `exp` over `ℚ`.
  choose m hm using exists_intCast_eq_symPowerKloostermanMomentAt p k
  refine ⟨(exp ℚ).subst (mk fun j ↦ (j : ℚ)⁻¹ * (m j : ℚ)), ?_⟩
  rw [map_subst_exp _ (HasSubst.of_constantCoeff_zero' (by simp)),
    symPowerKloostermanMomentSeries_def]
  congr 1
  ext j
  simp [hm, Algebra.smul_def]

end TauCeti
