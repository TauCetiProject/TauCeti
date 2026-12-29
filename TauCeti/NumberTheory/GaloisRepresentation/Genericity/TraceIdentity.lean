/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.GaloisRepresentation.Genericity.FinTwo
import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Restriction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RelativeSplitting
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Decomposed genericity in the trace-identity case

For a rank-two residual representation with inverse cyclotomic determinant, suppose that each
matrix with nontrivial determinant satisfies `trace² = (1 + det)²`. Every decomposed-generic
rational prime must then be congruent to one modulo the coefficient characteristic, so it remains
decomposed generic after adjoining the corresponding roots of unity.

The trace identity is the condition occurring in Caraiani and Newton's proof of Theorem 5.2 and
Allen, Khare and Thorne's proof of Theorem A.14. The preservation of the generic prime allows
cyclotomic base change in this case.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, arXiv:2301.10509v3, proof of Theorem 5.2.
* P. B. Allen, C. Khare and J. A. Thorne, *Modularity of `GL₂(𝔽_p)`-representations over CM fields*,
  arXiv:1910.12986v2, proof of Theorem A.14.
-/

public section

open Matrix NumberField Ideal IntermediateField

namespace MonoidHom

variable {K L k : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
  {ζ : L} {r : Gal(L/K) →* GL (Fin 2) k}

/-- If a two-dimensional representation has inverse cyclotomic determinant and satisfies the
trace identity at elements of nontrivial determinant, every decomposed-generic prime is
congruent to one modulo the coefficient characteristic. -/
theorem IsDecomposedGenericPrime.modEq_one_of_trace_sq_eq {q : ℕ}
    (hq : r.IsDecomposedGenericPrime q) (hζ : IsPrimitiveRoot ζ ℓ)
    (hdet : ∀ σ, (r σ : Matrix (Fin 2) (Fin 2) k).det =
      (ZMod.castHom (dvd_refl ℓ) k (hζ.autToPow K σ : ZMod ℓ))⁻¹)
    (htrace : ∀ σ, (r σ : Matrix (Fin 2) (Fin 2) k).det ≠ 1 →
      (r σ : Matrix (Fin 2) (Fin 2) k).trace ^ 2 =
        (1 + (r σ : Matrix (Fin 2) (Fin 2) k).det) ^ 2) : q ≡ 1 [MOD ℓ] := by
  classical
  have : Fact q.Prime := ⟨hq.prime⟩
  let f := ZMod.castHom (dvd_refl ℓ) k
  have hqℓ : ¬ q ∣ ℓ := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq.prime (Fact.out : ℓ.Prime)).1 hd
    exact hq.natCast_ne_zero (heq ▸ CharP.cast_eq_zero k ℓ)
  obtain ⟨Q, hQ⟩ : ((span {(q : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have := hQ.1
  have := hQ.2
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (ne_bot_of_liesOver_of_ne_bot (p := span {(q : ℤ)}) (by simpa using hq.prime.ne_zero) Q)
  have hpow := hσ.apply_eq_pow_absNorm_under_of_pow_eq_one hζ.pow_eq_one Q
    ((Ideal.natCast_mem_iff_dvd_of_liesOver Q).not.mpr hqℓ)
  rw [hq.absNorm_eq (Q.under (𝓞 K))] at hpow
  have hcycl := hζ.coe_autToPow_eq_natCast_iff.2 hpow
  have hd : (r σ : Matrix (Fin 2) (Fin 2) k).det = (q : k)⁻¹ := by
    rw [hdet σ, hcycl, map_natCast]
  have hg := (isGenericAt_iff.mp (hq.isGenericAt Q hσ)).2
  rw [Matrix.isGenericAt_iff_mul_trace_sq_ne] at hg
  have hq_one : (q : k) = 1 := by
    by_contra hn
    have ht := htrace σ (by rw [hd]; simpa using hn)
    apply hg
    rw [ht, hd]
    field_simp [hq.natCast_ne_zero]
  apply (ZMod.natCast_eq_natCast_iff q 1 ℓ).1
  apply f.injective
  simpa only [map_natCast, map_one, Nat.cast_one] using hq_one

/-- In the trace-identity case the very same decomposed-generic prime is retained on restricting
to the Galois group over `K(ζ)`. This includes the genericity condition at every place above
that rational prime. -/
theorem IsDecomposedGenericPrime.comp_restrictScalarsHom_adjoin_of_trace_sq_eq {q : ℕ}
    (hq : r.IsDecomposedGenericPrime q) (hζ : IsPrimitiveRoot ζ ℓ)
    (hdet : ∀ σ, (r σ : Matrix (Fin 2) (Fin 2) k).det =
      (ZMod.castHom (dvd_refl ℓ) k (hζ.autToPow K σ : ZMod ℓ))⁻¹)
    (htrace : ∀ σ, (r σ : Matrix (Fin 2) (Fin 2) k).det ≠ 1 →
      (r σ : Matrix (Fin 2) (Fin 2) k).trace ^ 2 =
        (1 + (r σ : Matrix (Fin 2) (Fin 2) k).det) ^ 2) :
    (r.comp (AlgEquiv.restrictScalarsHom K : Gal(L/K⟮ζ⟯) →* Gal(L/K))).IsDecomposedGenericPrime
      q := by
  have : IsCyclotomicExtension {ℓ} K K⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension K
  exact hq.comp_restrictScalarsHom
    (IsCyclotomicExtension.ncard_primesOver_eq_finrank_of_modEq_one hq.prime
      (hq.modEq_one_of_trace_sq_eq hζ hdet htrace) hq.ncard_primesOver_eq_finrank)

end MonoidHom
