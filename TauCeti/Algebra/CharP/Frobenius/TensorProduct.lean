/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.CharP.Frobenius.Range
public import TauCeti.Algebra.Group.Idempotent
public import TauCeti.RingTheory.IsTensorProduct.EqLocus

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

* `TauCeti.tensorProductMap_id_eq_self_iff`: if `S` is flat over `K` and every fixed element
  of a `K`-algebra endomorphism `φ` of `R` comes from `K`, the elements of `S ⊗[K] R`
  fixed by the induced map are exactly the tensors `s ⊗ 1`.
* `TauCeti.eq_zero_or_eq_one_of_tensorProductMap_id_eq_self_of_injective`: with the same
  hypotheses, if `K → R` is injective and every idempotent of `S` is `0` or `1`, then
  every fixed idempotent of `S ⊗[K] R` is `0` or `1`.
* `TauCeti.eq_zero_or_eq_one_of_tensorProductMap_id_eq_self`: the fixed-idempotent
  criterion over a field, including when `R` is the zero ring.
* `TauCeti.FiniteField.map_frobeniusAlgHom_eq_self_iff`: the fixed-element criterion for
  partial Frobenius over a finite field.

## References

* Mathlib's `FiniteField.frobeniusAlgHom`, the finite-field Frobenius algebra endomorphism.
* `RingHom.eqLocus_eq_range_of_isPushout` gives the flat base-change criterion for equalizers.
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
      exact ⟨r' ⊗ₜ[k] b', by simp [← hr', ← hb', frobenius_def, Algebra.TensorProduct.tmul_pow]⟩)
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

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- If every fixed element of `φ` comes from `K`, the elements fixed by
`Algebra.TensorProduct.map (AlgHom.id K S) φ` are exactly the tensors `s ⊗ 1`. -/
theorem tensorProductMap_id_eq_self_iff {K S R : Type*} [CommRing K] [CommRing S] [CommRing R]
    [Algebra K S] [Algebra K R] [Module.Flat K S]
    (φ : R →ₐ[K] R) (hφ : ∀ r, φ r = r → r ∈ Set.range (algebraMap K R))
    (x : S ⊗[K] R) :
    Algebra.TensorProduct.map (AlgHom.id K S) φ x = x ↔ ∃ s : S, s ⊗ₜ[K] (1 : R) = x := by
  let f := Algebra.TensorProduct.map (AlgHom.id K S) φ
  have hbase : (algebraMap R R).eqLocus φ.toRingHom = (algebraMap K R).range := by
    ext r
    rw [RingHom.mem_eqLocus, RingHom.mem_range, Algebra.algebraMap_self_apply]
    constructor
    · intro hr
      exact hφ r hr.symm
    · rintro ⟨k, rfl⟩
      exact (φ.commutes k).symm
  have hright : f.toRingHom.comp (algebraMap R (S ⊗[K] R)) =
      (algebraMap R (S ⊗[K] R)).comp φ.toRingHom :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight (AlgHom.id K S) φ)
  have hleft : f.toRingHom.comp (algebraMap S (S ⊗[K] R)) =
      (algebraMap (S ⊗[K] R) (S ⊗[K] R)).comp (algebraMap S (S ⊗[K] R)) :=
    congrArg AlgHom.toRingHom
      ((Algebra.TensorProduct.map_comp_includeLeft (AlgHom.id K S) φ).trans (AlgHom.comp_id _))
  have hfixed := RingHom.eqLocus_eq_range_of_isPushout
    (R := K) (R' := S) (A := R) (B := R) (A' := S ⊗[K] R) (B' := S ⊗[K] R)
    hbase hright hleft
  -- Express the pure tensors as values of the left algebra map to use `RingHom.mem_range`.
  change f x = x ↔ ∃ s : S, (algebraMap S (S ⊗[K] R)) s = x
  rw [← RingHom.mem_range, ← hfixed, RingHom.mem_eqLocus, Algebra.algebraMap_self_apply]
  exact eq_comm

/-- If `S` is flat over `K`, `K → R` is injective, every fixed element of `φ` comes from `K`,
and every idempotent of `S` is `0` or `1`, then every idempotent fixed by the induced map on
`S ⊗[K] R` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_tensorProductMap_id_eq_self_of_injective
    {K S R : Type*} [CommRing K] [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]
    [Module.Flat K S] (hinj : Function.Injective (algebraMap K R))
    (φ : R →ₐ[K] R) (hφ : ∀ r, φ r = r → r ∈ Set.range (algebraMap K R))
    (hS : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) {e : S ⊗[K] R}
    (he : IsIdempotentElem e)
    (hfix : Algebra.TensorProduct.map (AlgHom.id K S) φ e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨s, rfl⟩ := (tensorProductMap_id_eq_self_iff φ hφ e).mp hfix
  have hleft : Function.Injective
      (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] R) :=
    Algebra.TensorProduct.includeLeft_injective (S := K) hinj
  have hs : IsIdempotentElem s := by
    rw [← IsIdempotentElem.map_iff hleft, Algebra.TensorProduct.includeLeft_apply]
    exact he
  rcases hS s hs with rfl | rfl
  · exact Or.inl (TensorProduct.zero_tmul _ _)
  · exact Or.inr Algebra.TensorProduct.one_def.symm

/-- If every fixed element of `φ` comes from the field `K` and every idempotent of `S` is
`0` or `1`, then every idempotent fixed by the induced map on `S ⊗[K] R` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_tensorProductMap_id_eq_self {K S R : Type*} [Field K]
    [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]
    (φ : R →ₐ[K] R) (hφ : ∀ r, φ r = r → r ∈ Set.range (algebraMap K R))
    (hS : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) {e : S ⊗[K] R}
    (he : IsIdempotentElem e)
    (hfix : Algebra.TensorProduct.map (AlgHom.id K S) φ e = e) : e = 0 ∨ e = 1 := by
  cases subsingleton_or_nontrivial R
  · exact Or.inl (Subsingleton.elim _ _)
  exact eq_zero_or_eq_one_of_tensorProductMap_id_eq_self_of_injective
    (algebraMap K R).injective φ hφ hS he hfix

end TauCeti

namespace TauCeti.FiniteField

/-- If every Frobenius-fixed element of `R` comes from `K`, the fixed elements of
`id ⊗ Frob_R` on `S ⊗[K] R` are exactly the elements `s ⊗ 1`. -/
theorem map_frobeniusAlgHom_eq_self_iff {K S R : Type*} [Field K] [Fintype K]
    [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]
    (hR : ∀ r : R, r ^ Fintype.card K = r → r ∈ Set.range (algebraMap K R)) (x : S ⊗[K] R) :
    Algebra.TensorProduct.map (AlgHom.id K S) (FiniteField.frobeniusAlgHom K R) x = x ↔
      ∃ s : S, s ⊗ₜ[K] (1 : R) = x := by
  refine tensorProductMap_id_eq_self_iff (FiniteField.frobeniusAlgHom K R) ?_ x
  intro r hr
  exact hR r (by simpa only [FiniteField.coe_frobeniusAlgHom] using hr)

end TauCeti.FiniteField
