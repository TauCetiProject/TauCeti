/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KrullDimension.PureDimension
public import TauCeti.RingTheory.TrivSqZeroExt
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.KrullDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Tests for the pure dimension of torsion-free algebras and of supports

For an ideal `I` of a domain `R`, the algebra `R ⊕ I ε` with `ε² = 0` is torsion-free over `R`, so
its spectrum is pure of the dimension of `R`, although the algebra is not reduced if `I ≠ 0`. For
the Tate algebra `R = K⟨X, Y⟩` and `I = (X, Y)`, this is Buzzard's example of a Hecke algebra: the
commuting matrices `φ = !![1, X; 0, 1]` and `t = !![0, Y; 0, 0]` generate it inside the
endomorphisms of `R²`. The support of `R²` over every commutative `R`-algebra acting on it is pure
of the same dimension.

Torsion-freeness cannot be replaced by faithfulness: `ℤ × ℤ/2` is a faithful finite `ℤ`-algebra, but
its spectrum has a component of dimension one and an isolated point.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations* (2007), Section 5
-/

public section

open Module

namespace TauCeti.Examples.PureDimension

section Domain

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The spectrum of `R ⊕ I ε` is pure of the dimension of the domain `R`. -/
theorem isPureDimensional_trivSqZeroExt [IsDomain R] {d : ℕ} (hd : ringKrullDim R = d) :
    IsPureDimensional d (PrimeSpectrum (TrivSqZeroExt R I)) := by
  have : IsTorsionFree R (TrivSqZeroExt R I) := inferInstanceAs (IsTorsionFree R (R × I))
  exact (isPureDimensional_primeSpectrum_iff_ringKrullDim_eq.mpr hd).of_isIntegral_of_isTorsionFree
    (Set.toFinite _)

/-- `R ⊕ I ε` is not reduced if `I ≠ 0`. -/
example (hI : I ≠ ⊥) : ¬ IsReduced (TrivSqZeroExt R I) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  intro h
  have := (TrivSqZeroExt.isNilpotent_inr (R := R) (⟨x, hx⟩ : I)).eq_zero
  exact hx0 (by simpa using congrArg TrivSqZeroExt.snd this)

/-- If a commutative algebra `T` over a domain `R` acts on `R²`, then the support of `R²` in
`Spec T` is pure of the dimension of `R`. For `R = K⟨X, Y⟩` this applies to the polynomial ring in
two variables acting by `φ` and `t`. -/
example {T : Type*} [CommRing T] [IsDomain R] [Algebra R T] [Module T (Fin 2 → R)]
    [IsScalarTower R T (Fin 2 → R)] {d : ℕ} (hd : ringKrullDim R = d) :
    IsPureDimensional d (support T (Fin 2 → R)) :=
  isPureDimensional_support_of_isDomain hd

end Domain

/-- For the Tate algebra `R = K⟨X, Y⟩` over a complete nonarchimedean field, the spectrum of
`R ⊕ I ε` is pure of dimension two. -/
example {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (I : Ideal (MvPowerSeries.IsRestricted.subring (R := K) fun _ : Fin 2 ↦ 1)) :
    IsPureDimensional 2 (PrimeSpectrum
      (TrivSqZeroExt (MvPowerSeries.IsRestricted.subring (R := K) fun _ : Fin 2 ↦ 1) I)) :=
  isPureDimensional_trivSqZeroExt I <| by
    simpa using MvPowerSeries.ringKrullDim_isRestricted_subring (K := K) (σ := Fin 2)

section Union

variable {A T M N : Type*} [CommRing A] [IsDomain A] [CommRing T] [Algebra A T]
  [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [Module T N] [IsScalarTower A T N] [Module.Finite A N]

/-- A union of two supports is the support of a direct sum, so it is pure of the same dimension. -/
example [IsTorsionFree A M] [IsTorsionFree A N] {d : ℕ} (hd : ringKrullDim A = d) :
    IsPureDimensional d ↥(support T M ∪ support T N) := by
  rw [← support_of_exact (f := LinearMap.inl T M N) (g := LinearMap.snd T M N) .inl_snd
    LinearMap.inl_injective LinearMap.snd_surjective]
  exact isPureDimensional_support_of_isDomain hd

end Union

/-- `ℤ × ℤ/2` is a faithful finite `ℤ`-algebra, but its spectrum is not pure-dimensional. -/
example (d : ℕ) : ¬ IsPureDimensional d (PrimeSpectrum (ℤ × ZMod 2)) := by
  intro h
  rw [isPureDimensional_primeSpectrum_iff] at h
  -- The kernel of a homomorphism to a domain is a minimal prime if an element outside it kills it.
  have key {D : Type} [CommRing D] [IsDomain D] (f : ℤ × ZMod 2 →+* D) (e : ℤ × ZMod 2)
      (he : f e ≠ 0) (hker : ∀ x, f x = 0 → e * x = 0) :
      RingHom.ker f ∈ minimalPrimes (ℤ × ZMod 2) := by
    refine ⟨⟨RingHom.ker_isPrime f, bot_le⟩, fun p hp hpf x hx ↦ ?_⟩
    exact (hp.1.mem_or_mem (hker x hx ▸ p.zero_mem)).resolve_left fun h ↦ he (hpf h)
  have h₁ := h _ (key (RingHom.fst ℤ (ZMod 2)) (1, 0) (by simp) (by simp))
  have h₂ := h _ (key (RingHom.snd ℤ (ZMod 2)) (0, 1) (by simp) (by simp))
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective Prod.fst_surjective),
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField] at h₁
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective Prod.snd_surjective),
    ringKrullDim_eq_zero_of_field] at h₂
  exact one_ne_zero (h₁.trans h₂.symm)

end TauCeti.Examples.PureDimension
