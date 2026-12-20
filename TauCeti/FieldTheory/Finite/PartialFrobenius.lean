/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.FieldTheory.Finite.ProdXSubC
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Drinfeld's lemma for connected components

Let `K` be a finite field with `q` elements, and let `R` and `S` be `K`-algebras with connected
spectra. The spectrum of `R ⊗[K] S` need not be connected: for `R = S = 𝔽_{q²}` it has two points.
Drinfeld's lemma says that it becomes connected modulo the partial Frobenius, which is the
`q`-Frobenius on `R` and the identity on `S`. This file proves the statement for idempotents.

The main step is that the elements of `R` with `x ^ q = x` are the elements of `K`. For such an `x`
and for `c` in `K`, the power `(x - c) ^ (q - 1)` is idempotent, thus `x - c` is zero or a unit. The
product of all `x - c` is `x ^ q - x = 0`, so one factor is zero. The functor `- ⊗[K] S` is exact,
and it gives the elements of `R ⊗[K] S` that the partial Frobenius fixes: they are `1 ⊗ s`.

## Main results

* `FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`: the solutions of `x ^ q = x`.
* `FiniteField.map_frobeniusAlgHom_id_eq_self_iff`: the invariants of the partial Frobenius.
* `FiniteField.eq_zero_or_eq_one_of_map_frobeniusAlgHom_id_eq_self`: Drinfeld's lemma for
  idempotents.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Chapter IV.7.
-/

public section

open TensorProduct

namespace FiniteField

variable {K R S : Type*} [Field K] [Fintype K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- In a `K`-algebra with connected spectrum, over a finite field `K` with `q` elements, the
solutions of `x ^ q = x` are the elements of `K`. The algebra can have zero divisors. -/
theorem pow_card_eq_self_iff_mem_range_algebraMap [ConnectedSpace (PrimeSpectrum R)] {x : R} :
    x ^ Fintype.card K = x ↔ x ∈ Set.range (algebraMap K R) := by
  classical
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    -- A translate `x - c` is zero or a unit, because its power `q - 1` is idempotent.
    have key (c : K) : x = algebraMap K R c ∨ IsUnit (x - algebraMap K R c) := by
      have hy : (x - algebraMap K R c) ^ Fintype.card K = x - algebraMap K R c := by
        have h := map_sub (frobeniusAlgHom K R) x (algebraMap K R c)
        simpa only [AlgHom.commutes, coe_frobeniusAlgHom, hx] using h
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fintype.one_lt_card (α := K))
      rw [hm] at hy
      set y := x - algebraMap K R c
      have hi : IsIdempotentElem (y ^ (m + 1)) := by
        change y ^ (m + 1) * y ^ (m + 1) = _
        calc y ^ (m + 1) * y ^ (m + 1) = y ^ (1 + 1 + m) * y ^ m := by ring
          _ = y ^ (m + 1) := by rw [hy, ← pow_succ']
      rcases hi.eq_zero_or_eq_one_of_preconnectedSpace with h | h
      · left
        refine sub_eq_zero.mp (hy.symm.trans ?_)
        rw [show Nat.succ 1 + m = m + 1 + 1 by lia, pow_succ, h, zero_mul]
      · exact .inr (.of_pow_eq_one h (Nat.succ_ne_zero m))
    by_contra hne
    have hu (c : K) : IsUnit (x - algebraMap K R c) :=
      (key c).resolve_left fun h ↦ hne ⟨c, h.symm⟩
    have hprod : ∏ c : K, (x - algebraMap K R c) = 0 := by
      have h := congrArg (Polynomial.aeval x)
        (TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X (K := K))
      simpa [map_prod, hx] using h
    exact not_isUnit_zero (hprod ▸ (IsUnit.prod_univ_iff.mpr hu))
  · rintro ⟨c, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

/-- **Invariants of a partial Frobenius.** Let `R` and `S` be algebras over a finite field `K`, with
`Spec R` connected. The elements of `R ⊗ S` that the Frobenius of `R` fixes are the elements
`1 ⊗ s`. -/
theorem map_frobeniusAlgHom_id_eq_self_iff [ConnectedSpace (PrimeSpectrum R)] {x : R ⊗[K] S} :
    Algebra.TensorProduct.map (frobeniusAlgHom K R) (.id K S) x = x ↔
      ∃ s : S, 1 ⊗ₜ s = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hexact : Function.Exact (Algebra.linearMap K R)
        ((frobeniusAlgHom K R).toLinearMap - (LinearMap.id : R →ₗ[K] R)) := fun r ↦ by
      refine Iff.trans ?_ (pow_card_eq_self_iff_mem_range_algebraMap (K := K) (x := r))
      rw [LinearMap.sub_apply, sub_eq_zero]
      rfl
    have h := (Module.Flat.rTensor_exact S hexact x).mp (by
      rw [LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.rTensor_id_apply, sub_eq_zero]
      exact hx)
    obtain ⟨y, rfl⟩ := h
    refine ⟨TensorProduct.lid K S y, ?_⟩
    clear hx
    induction y with
    | tmul c s => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add a b ha hb => rw [map_add, map_add, TensorProduct.tmul_add, ha, hb]
  · rintro ⟨s, rfl⟩
    simp

/-- **Drinfeld's lemma for connected components.** Let `R` and `S` be algebras over a finite field
with connected spectra. Then `R ⊗ S` has no nontrivial idempotent that the partial Frobenius of
`R` fixes, although `Spec (R ⊗ S)` need not be connected. -/
theorem eq_zero_or_eq_one_of_map_frobeniusAlgHom_id_eq_self [ConnectedSpace (PrimeSpectrum R)]
    [PreconnectedSpace (PrimeSpectrum S)] {e : R ⊗[K] S} (he : IsIdempotentElem e)
    (hF : Algebra.TensorProduct.map (frobeniusAlgHom K R) (.id K S) e = e) : e = 0 ∨ e = 1 := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  obtain ⟨s, rfl⟩ := map_frobeniusAlgHom_id_eq_self_iff.mp hF
  have hinj := Algebra.TensorProduct.includeRight_injective (R := K) (A := R) (B := S)
    (algebraMap K R).injective
  have hs : IsIdempotentElem s := hinj (by simpa [IsIdempotentElem] using he)
  rcases hs.eq_zero_or_eq_one_of_preconnectedSpace with rfl | rfl
  · exact .inl (TensorProduct.tmul_zero _ _)
  · exact .inr rfl

end FiniteField
