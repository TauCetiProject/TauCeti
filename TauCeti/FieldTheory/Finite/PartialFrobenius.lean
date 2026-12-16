/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# The partial Frobenius on a tensor product over a finite field

Let `K` be a finite field with `q` elements and let `S`, `R` be commutative `K`-algebras. The
partial Frobenius of `S ⊗[K] R` is `id ⊗ Frob_R`, where `Frob_R` is the `q`-power map. When the
only solutions of `r ^ q = r` in `R` are the elements of `K` (for example when `R` is a
domain), the elements of `S ⊗[K] R` fixed by the partial Frobenius are exactly the elements
`s ⊗ 1`. So the partial Frobenius descends `S ⊗[K] R` to `S`.

As a consequence, if moreover `S` has no idempotents other than `0` and `1`, then neither does the
subring of `S ⊗[K] R` fixed by the partial Frobenius. Geometrically, `(Spec S × Spec R) / Frob_R`
is connected when `Spec S` is connected and `R` is a domain. This is a step of Drinfeld's lemma.

## Main results

* `TauCeti.FiniteField.map_frobeniusAlgHom_eq_self_iff`: the fixed elements of the partial
  Frobenius are the elements `s ⊗ 1`, when the fixed elements of `Frob_R` come from `K`.
* `TauCeti.FiniteField.map_frobeniusAlgHom_eq_self_iff_of_isDomain`: the same for a domain `R`.
* `TauCeti.FiniteField.eq_zero_or_eq_one_of_map_frobeniusAlgHom_eq_self`: a fixed idempotent of
  `S ⊗[K] R` is `0` or `1` when `S` has no other idempotents.

## References

* V. G. Drinfeld, *Langlands' conjecture for GL(2) over functional fields*, Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), Proposition 1.
-/

public section

open TensorProduct

namespace TauCeti.FiniteField

variable {K : Type*} [Field K] [Fintype K] {S R : Type*} [CommRing S] [Algebra K S] [CommRing R]
  [Algebra K R]

/-- **The fixed elements of the partial Frobenius.** If the only solutions of `r ^ q = r` in
`R` come from `K`, an element of `S ⊗[K] R` is fixed by `id ⊗ Frob_R` exactly when it is
`s ⊗ 1`. -/
theorem map_frobeniusAlgHom_eq_self_iff
    (hR : ∀ r : R, r ^ Fintype.card K = r → r ∈ Set.range (algebraMap K R)) (x : S ⊗[K] R) :
    Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R) x = x ↔
      ∃ s : S, s ⊗ₜ[K] (1 : R) = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hmem : x ∈ AlgHom.equalizer
        (Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R))
        (Algebra.TensorProduct.map (AlgHom.id K S) (AlgHom.id K R)) := by
      rw [AlgHom.mem_equalizer, hx, Algebra.TensorProduct.map_id, AlgHom.id_apply]
    obtain ⟨y, hy⟩ := (AlgHom.tensorEqualizerEquiv K S (FiniteField.frobeniusAlgHom K R)
      (AlgHom.id K R)).surjective ⟨x, hmem⟩
    have hx' : Algebra.TensorProduct.map (AlgHom.id K S)
        (AlgHom.equalizer (FiniteField.frobeniusAlgHom K R) (AlgHom.id K R)).val y = x := by
      simpa only [AlgHom.tensorEqualizerEquiv_apply, AlgHom.coe_tensorEqualizer] using
        congrArg Subtype.val hy
    rw [← hx']
    clear hx hmem hy hx'
    induction y with
    | tmul s r =>
      obtain ⟨c, hc⟩ := hR r.val ((AlgHom.mem_equalizer _ _ _).1 r.property)
      exact ⟨c • s, by simp [← hc, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [TensorProduct.add_tmul, ha, hb, map_add]⟩
  · rintro ⟨s, rfl⟩
    simp

/-- For a domain `R`, the elements of `S ⊗[K] R` fixed by `id ⊗ Frob_R` are the elements
`s ⊗ 1`. -/
theorem map_frobeniusAlgHom_eq_self_iff_of_isDomain [IsDomain R] (x : S ⊗[K] R) :
    Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R) x = x ↔
      ∃ s : S, s ⊗ₜ[K] (1 : R) = x :=
  map_frobeniusAlgHom_eq_self_iff (fun r ↦ (pow_card_eq_self_iff_mem_range_algebraMap r).1) x

/-- **Connectedness of the partial Frobenius quotient.** If the only solutions of `r ^ q = r` in
`R` come from `K` and `S` has no idempotents other than `0` and `1`, then every
idempotent of `S ⊗[K] R` fixed by `id ⊗ Frob_R` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_map_frobeniusAlgHom_eq_self
    (hR : ∀ r : R, r ^ Fintype.card K = r → r ∈ Set.range (algebraMap K R))
    (hS : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) {e : S ⊗[K] R}
    (he : IsIdempotentElem e)
    (hfix : Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R) e = e) :
    e = 0 ∨ e = 1 := by
  cases subsingleton_or_nontrivial R
  · exact Or.inl (Subsingleton.elim _ _)
  obtain ⟨s, rfl⟩ := (map_frobeniusAlgHom_eq_self_iff hR e).1 hfix
  have hinj : Function.Injective fun s : S ↦ s ⊗ₜ[K] (1 : R) :=
    Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K R).injective
  have hs : IsIdempotentElem s := hinj (by simpa [IsIdempotentElem] using he.eq)
  rcases hS s hs with rfl | rfl
  · exact Or.inl (TensorProduct.zero_tmul _ _)
  · exact Or.inr rfl

end TauCeti.FiniteField
