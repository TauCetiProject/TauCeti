/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.CharP.Frobenius.Range
public import TauCeti.Algebra.Group.Idempotent
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Frobenius on tensor products

The tensor product of Frobenius endomorphisms agrees with Frobenius on the tensor product over a
finite field (`TauCeti.tensorProductMap_frobeniusAlgHom_pow`); this identity makes Frobenius
commute with bialgebra comultiplication, allowing the algebra endomorphism to be promoted to a
bialgebra endomorphism. Over an arbitrary commutative semiring `k`, surjectivity of Frobenius
transfers from two `k`-algebras to their tensor product
(`TauCeti.frobenius_surjective_tensorProduct`), which feeds Witt-vector base change. Over a
perfect commutative semiring, the `p ^ n`-th power of a tensor lies in the image of the tensor
product of the subalgebras of `p ^ n`-th powers
(`TauCeti.pow_mem_range_map_iterateFrobeniusRange`), which makes the subalgebra of `p ^ n`-th
powers of a bialgebra stable under comultiplication.

Let `K` be a finite field with `q` elements. The partial Frobenius on `S ⊗[K] R` acts as the
identity on `S` and the `q`-power map on `R`. The fixed-idempotent criterion below is used in
the affine connectedness argument for Drinfeld's lemma.

## Main results

* `TauCeti.FiniteField.map_frobeniusAlgHom_eq_self_iff`: if every Frobenius-fixed element of `R`
  comes from `K`, the fixed subring of `S ⊗[K] R` is the image of `S` under `s ↦ s ⊗ 1`.
* `TensorProduct.map_frobeniusAlgHom_eq_self_iff_of_isDomain`: the fixed-element criterion when
  `R` is a domain.
* `TauCeti.FiniteField.eq_zero_or_eq_one_of_map_frobeniusAlgHom_eq_self`: if every Frobenius-fixed
  element of `R` comes from `K` and every idempotent of `S` is `0` or `1`, then every
  idempotent fixed by the partial Frobenius is `0` or `1`.

## References

* Mathlib's `FiniteField.frobeniusAlgHom`, the finite-field Frobenius algebra endomorphism.
* Mathlib's `AlgHom.tensorEqualizerEquiv` identifies the equalizer after flat base change.
* V. G. Drinfeld, *Langlands' conjecture for GL(2) over functional fields*, Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), Proposition 1.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

variable (K : Type u) (S : Type v) (T : Type w)
  [Field K] [Fintype K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]

/-- The tensor product of the `n`th Frobenius iterates is the `n`th Frobenius iterate of the
tensor product over the finite field `K`. -/
@[simp]
theorem tensorProductMap_frobeniusAlgHom_pow (n : ℕ) :
    Algebra.TensorProduct.map (FiniteField.frobeniusAlgHom K S ^ n)
        (FiniteField.frobeniusAlgHom K T ^ n) =
      FiniteField.frobeniusAlgHom K (S ⊗[K] T) ^ n :=
  Algebra.TensorProduct.ext' fun _ _ => by
    simp [FiniteField.coe_frobeniusAlgHom, pow_iterate, Algebra.TensorProduct.tmul_pow]

/-- If Frobenius is surjective on two `k`-algebras `R` and `B`, then it is surjective on their
tensor product `R ⊗[k] B`. -/
theorem frobenius_surjective_tensorProduct {k R B : Type*} [CommSemiring k] [CommSemiring R]
    [CommSemiring B] [Algebra k R] [Algebra k B] {p : ℕ} [ExpChar R p] [ExpChar B p]
    [ExpChar (R ⊗[k] B) p] (hfrobR : Function.Surjective (frobenius R p))
    (hfrobB : Function.Surjective (frobenius B p)) :
    Function.Surjective (frobenius (R ⊗[k] B) p) := fun x ↦
  x.inductionOn
    (fun r b ↦ by
      obtain ⟨r', hr'⟩ := hfrobR r
      obtain ⟨b', hb'⟩ := hfrobB b
      exact ⟨r' ⊗ₜ[k] b', by
        simp [← hr', ← hb', frobenius_def, Algebra.TensorProduct.tmul_pow]⟩)
    (fun _ _ ⟨x', hx'⟩ ⟨y', hy'⟩ ↦ ⟨x' + y', by rw [map_add, hx', hy']⟩)

/-- The `p ^ n`-th power of a tensor lies in the image of the tensor product of the subalgebras
of `p ^ n`-th powers. For a bialgebra this makes the subalgebra of `p ^ n`-th powers stable under
comultiplication. -/
theorem pow_mem_range_map_iterateFrobeniusRange {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] {p n : ℕ} [ExpChar k p] [PerfectRing k p]
    [ExpChar A p] [ExpChar B p] [ExpChar (A ⊗[k] B) p] (t : A ⊗[k] B) :
    t ^ p ^ n ∈ LinearMap.range (TensorProduct.map
      (Subalgebra.toSubmodule (iterateFrobeniusRange k A p n)).subtype
      (Subalgebra.toSubmodule (iterateFrobeniusRange k B p n)).subtype) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_pow]
    exact ⟨⟨a ^ p ^ n, pow_mem_iterateFrobeniusRange k n a⟩ ⊗ₜ[k]
      ⟨b ^ p ^ n, pow_mem_iterateFrobeniusRange k n b⟩, rfl⟩
  | add s t hs ht =>
    rw [add_pow_expChar_pow]
    exact add_mem hs ht

end TauCeti

namespace TauCeti.FiniteField

variable {K : Type*} [Field K] [Fintype K] {S R : Type*} [CommRing S] [Algebra K S] [CommRing R]
  [Algebra K R]

/-- If every Frobenius-fixed element of `R` comes from `K`, the fixed elements of
`id ⊗ Frob_R` on `S ⊗[K] R` are exactly the elements `s ⊗ 1`. -/
theorem map_frobeniusAlgHom_eq_self_iff
    (hR : ∀ r : R, r ^ Fintype.card K = r → r ∈ Set.range (algebraMap K R)) (x : S ⊗[K] R) :
    Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R) x = x ↔
      ∃ s : S, s ⊗ₜ[K] (1 : R) = x := by
  constructor
  · intro hx
    let E := AlgHom.equalizer (FiniteField.frobeniusAlgHom K R) (AlgHom.id K R)
    have hE : Function.Surjective (algebraMap K E) := by
      intro r
      have hr := (AlgHom.mem_equalizer (FiniteField.frobeniusAlgHom K R)
        (AlgHom.id K R) (r : R)).mp r.property
      obtain ⟨k, hk⟩ := hR r (by
        simpa only [FiniteField.coe_frobeniusAlgHom, AlgHom.id_apply] using hr)
      refine ⟨k, Subtype.ext ?_⟩
      simpa only [Subalgebra.coe_algebraMap] using hk
    obtain ⟨y, hy⟩ := (AlgHom.tensorEqualizerEquiv K S
      (FiniteField.frobeniusAlgHom K R) (AlgHom.id K R)).surjective
        ⟨x, by
          simpa only [AlgHom.mem_equalizer, Algebra.TensorProduct.map_id,
            AlgHom.id_apply] using hx⟩
    obtain ⟨s, rfl⟩ := Algebra.TensorProduct.includeLeft_surjective K S hE y
    refine ⟨s, ?_⟩
    simpa only [AlgHom.tensorEqualizerEquiv_apply, AlgHom.coe_tensorEqualizer,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      map_one] using congrArg Subtype.val hy
  · rintro ⟨s, rfl⟩
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- **Idempotents fixed by the partial Frobenius.** Suppose every Frobenius-fixed element of
`R` comes from `K` and every idempotent of `S` is `0` or `1`. Then every idempotent of
`S ⊗[K] R` fixed by `id ⊗ Frob_R` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_map_frobeniusAlgHom_eq_self
    (hR : ∀ r : R, r ^ Fintype.card K = r → r ∈ Set.range (algebraMap K R))
    (hS : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) {e : S ⊗[K] R}
    (he : IsIdempotentElem e)
    (hfix : Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R) e = e) :
    e = 0 ∨ e = 1 := by
  cases subsingleton_or_nontrivial R
  · exact Or.inl (Subsingleton.elim _ _)
  obtain ⟨s, rfl⟩ := (map_frobeniusAlgHom_eq_self_iff hR e).mp hfix
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] R) :=
    Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K R).injective
  have hs : IsIdempotentElem s := by
    rw [← IsIdempotentElem.map_iff hinj, Algebra.TensorProduct.includeLeft_apply]
    exact he
  rcases hS s hs with rfl | rfl
  · exact Or.inl (TensorProduct.zero_tmul _ _)
  · exact Or.inr Algebra.TensorProduct.one_def.symm

end TauCeti.FiniteField

namespace TensorProduct

/-- For a domain `R`, the elements of `S ⊗[K] R` fixed by `id ⊗ Frob_R` are exactly the
elements `s ⊗ 1`. -/
theorem map_frobeniusAlgHom_eq_self_iff_of_isDomain
    {K : Type*} [Field K] [Fintype K] {S R : Type*} [CommRing S] [Algebra K S] [CommRing R]
    [Algebra K R] [IsDomain R] (x : S ⊗[K] R) :
    Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R) x = x ↔
      ∃ s : S, s ⊗ₜ[K] (1 : R) = x :=
  TauCeti.FiniteField.map_frobeniusAlgHom_eq_self_iff
    (fun r ↦ (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap r).mp) x

end TensorProduct
