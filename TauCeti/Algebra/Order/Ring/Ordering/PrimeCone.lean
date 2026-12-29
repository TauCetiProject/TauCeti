/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Space
public import TauCeti.FieldTheory.RealClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import TauCeti.Algebra.Order.Monoid.Submonoid.Map
import TauCeti.Algebra.Order.Ring.Ordering.Extension
import TauCeti.Algebra.Order.Ring.Ordering.PreorderingClosure

/-! # Prime cones are pullbacks of orderings of real closed fields

An ordering of a commutative ring `A` (Mathlib's `Subsemiring.IsOrdering`, a prime cone in the
terminology of Bochnak–Coste–Roy) is a subsemiring `P` with `P ∪ -P = A` whose support
`P ∩ -P` is a prime ideal. This file shows that the orderings of `A` are exactly the sets
`{a | 0 ≤ φ a}` for ring homomorphisms `φ` from `A` to ordered real closed fields
(`Subsemiring.isOrdering_iff_exists_ringHom`). This is how the formal Positivstellensatz turns an
ordering into a homomorphism to a real closed field at which prescribed elements have prescribed
signs.

An ordering `P` induces an ordering of the fraction field `K` of `A ⧸ supp P`, in which `a / b` is
nonnegative exactly when `a * b ∈ P`, and `P` is its pullback along `A → K`
(`Subsemiring.IsOrdering.exists_isOrdering_comap_eq`). Composing with a real closure of `K` gives
the homomorphism `φ`. Conversely, the pullback of the nonnegative cone of an ordered field is an
ordering, by `Subsemiring.IsOrdering.comap`.

More generally, let `T` be a subsemiring of `A` containing every square and `𝔭` a prime ideal
such that `u ^ 2 + t ∉ 𝔭` whenever `u ∉ 𝔭` and `t ∈ T`. The theorems
`TauCeti.exists_linearOrder_fractionRing_quotient` and `TauCeti.exists_ringHom_isRealClosed_ker_eq`
extend the residue field and real closure constructions to this setting.

## Main statements

* `Subsemiring.IsOrdering.exists_isOrdering_comap_eq`: an ordering is the pullback of an ordering
  of the fraction field of the quotient by its support.
* `Subsemiring.isOrdering_iff_exists_ringHom`: a subsemiring is an ordering exactly when it is the
  pullback of the nonnegative cone of an ordered real closed field.
* `TauCeti.exists_linearOrder_fractionRing_quotient`: the residue field at `𝔭` admits a field
  ordering in which the image of every element of `T` is nonnegative.
* `TauCeti.exists_ringHom_isRealClosed_ker_eq`: there is a ring homomorphism from `A` to an
  ordered real closed field with kernel `𝔭` that is nonnegative on `T`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), Proposition 4.3.4,
  Lemma 4.3.5 and Theorem 4.3.7, (ii) ⇒ (iii), pp. 89–90.
* M. Schweighofer, *Real Algebraic Geometry, Positivity and Convexity*, lecture notes,
  arXiv:2205.04211v1, Lemma 3.1.12 and Propositions 3.1.13 and 3.1.16, pp. 62–63.

The residue-field construction is adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, `POLY/Positivity/PrimeCone.lean`.
-/

public section

universe u

namespace TauCeti

variable {A : Type*} [CommRing A]

/-- **Ordering of the residue field.** Let `T` be a subsemiring of `A` containing every square
and `𝔭` an ideal such that `u² + t ∉ 𝔭` for all `t ∈ T` and `u ∉ 𝔭`. Then every fraction
field `k` of `A ⧸ 𝔭` (one exists exactly when `𝔭` is prime) has a linear order, making it an
ordered field, in which the image of every element of `T` is nonnegative. -/
theorem exists_linearOrder_fractionRing_quotient {T : Subsemiring A}
    (hT : ∀ x : A, IsSquare x → x ∈ T) (𝔭 : Ideal A)
    (h𝔭 : ∀ t ∈ T, ∀ u ∉ 𝔭, u ^ 2 + t ∉ 𝔭) (k : Type*) [Field k] [Algebra (A ⧸ 𝔭) k]
    [IsFractionRing (A ⧸ 𝔭) k] :
    ∃ o : LinearOrder k, letI := o
      IsStrictOrderedRing k ∧ ∀ t ∈ T, 0 ≤ algebraMap (A ⧸ 𝔭) k (Ideal.Quotient.mk 𝔭 t) := by
  have : IsDomain (A ⧸ 𝔭) := IsDomain.of_faithfulSMul _ k
  set π : A →+* k := (algebraMap (A ⧸ 𝔭) k).comp (Ideal.Quotient.mk 𝔭)
  have hπ (u : A) : π u = 0 ↔ u ∈ 𝔭 := by
    simp [π, Ideal.Quotient.eq_zero_iff_mem]
  have : 𝔭.IsPrime := (Ideal.Quotient.isDomain_iff_prime 𝔭).mp inferInstance
  have hfrac (y : k) : ∃ b ∈ 𝔭.primeCompl, ∃ a, y * π b = π a := by
    obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ 𝔭)) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b, fun h ↦ nonZeroDivisors.ne_zero hb ((Ideal.Quotient.eq_zero_iff_mem).2 h), a, e⟩
  let f := (Subtype.val : T → A)
  have hle : preorderingClosure f ≤ T := preorderingClosure_le_iff.2 ⟨hT, fun t ↦ t.prop⟩
  have hneg : -1 ∉ preorderingClosure (π ∘ f) := by
    intro h
    obtain ⟨u, hu, t, ht, e⟩ := π.exists_mul_sq_eq_of_mem_preorderingClosure_comp hfrac f h
    apply h𝔭 t (hle ht) u hu
    exact (hπ _).1 (by simp [map_add, map_pow, ← e])
  obtain ⟨o, ho, hnn⟩ := ((isPreordering_preorderingClosure_iff _).2 hneg).exists_linearOrder
  exact ⟨o, ho, fun t ht ↦ hnn _ (apply_mem_preorderingClosure (π ∘ f) ⟨t, ht⟩)⟩

/-- **Homomorphisms to real closed fields with a given kernel.** Let `T` be a subsemiring of `A`
containing every square and `𝔭` a prime ideal such that `u² + t ∉ 𝔭` for all `t ∈ T` and
`u ∉ 𝔭`. Then there are an ordered real closed field `F`, in the universe of `A`, and a ring
homomorphism `φ : A →+* F` with kernel `𝔭` that is nonnegative on `T`. The pullback
`{a | 0 ≤ φ a}` is then an ordering containing `T` with support `𝔭`. -/
theorem exists_ringHom_isRealClosed_ker_eq {A : Type u} [CommRing A] {T : Subsemiring A}
    (hT : ∀ x : A, IsSquare x → x ∈ T) (𝔭 : Ideal A) [𝔭.IsPrime]
    (h𝔭 : ∀ t ∈ T, ∀ u ∉ 𝔭, u ^ 2 + t ∉ 𝔭) :
    ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
      (_ : IsRealClosed F) (φ : A →+* F), (∀ t ∈ T, 0 ≤ φ t) ∧ RingHom.ker φ = 𝔭 := by
  obtain ⟨o, ho, hnn⟩ := exists_linearOrder_fractionRing_quotient hT 𝔭 h𝔭 (FractionRing (A ⧸ 𝔭))
  let _ := o
  have := ho
  obtain ⟨F, _, _, _, hF, ι, hι, -⟩ := RealClosure.exists_realClosure (FractionRing (A ⧸ 𝔭))
  refine ⟨F, _, _, ‹_›, hF, ι.comp ((algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)), fun t ht ↦ ?_,
    ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← map_zero ι, hι.le_iff_le]
    exact hnn t ht
  · ext a
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

end TauCeti

namespace Subsemiring

namespace IsOrdering

variable {A : Type*} [CommRing A] {P : Subsemiring A}

/-- An ordering `P` of a commutative ring `A` is the pullback of an ordering of the fraction field
`K` of `A ⧸ supp P` along the canonical map `A → K`. The ordering of `K` is the one in which `a / b`
is nonnegative exactly when `a * b ∈ P`. -/
theorem exists_isOrdering_comap_eq (hP : P.IsOrdering) (K : Type*) [Field K]
    [Algebra (A ⧸ P.supportIdeal hP.isSpanning) K]
    [IsFractionRing (A ⧸ P.supportIdeal hP.isSpanning) K] :
    ∃ Q : Subsemiring K, Q.IsOrdering ∧
      Q.comap ((algebraMap (A ⧸ P.supportIdeal hP.isSpanning) K).comp
        (Ideal.Quotient.mk (P.supportIdeal hP.isSpanning))) = P := by
  have := hP.isPrime_supportIdeal
  set π := (algebraMap (A ⧸ P.supportIdeal hP.isSpanning) K).comp
    (Ideal.Quotient.mk (P.supportIdeal hP.isSpanning))
  have hπ (a : A) (ha : π a = 0) : a ∈ P := by
    have hs : a ∈ P.support := by simpa [π, Ideal.Quotient.eq_zero_iff_mem] using ha
    exact (mem_support.mp hs).1
  obtain ⟨o, ho, hnn⟩ := TauCeti.exists_linearOrder_fractionRing_quotient
    (fun _ hx ↦ hP.isPreordering.mem_of_isSquare hx) _ hP.sq_add_notMem_supportIdeal K
  let := o
  refine ⟨nonneg K, isOrdering_nonneg K, ?_⟩
  ext a
  rw [mem_comap, mem_nonneg]
  simpa using (P.toAddSubmonoid.mem_iff_nonneg_of_ker_le hP.isSpanning
    π.toAddMonoidHom hnn hπ a).symm

end IsOrdering

/-- A subsemiring `P` of a commutative ring `A` is an ordering exactly when there are an ordered
real closed field `F` and a ring homomorphism `φ : A →+* F` with `P = {a | 0 ≤ φ a}`. The field
`F` can be taken in the universe of `A`. -/
theorem isOrdering_iff_exists_ringHom {A : Type u} [CommRing A] (P : Subsemiring A) :
    P.IsOrdering ↔ ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F)
      (_ : IsStrictOrderedRing F) (_ : IsRealClosed F) (φ : A →+* F), ∀ a, a ∈ P ↔ 0 ≤ φ a := by
  refine ⟨fun hP ↦ ?_, fun ⟨F, _, _, _, _, φ, hφ⟩ ↦ ?_⟩
  · have := hP.isPrime_supportIdeal
    obtain ⟨F, _, _, _, hF, φ, hnn, hker⟩ := TauCeti.exists_ringHom_isRealClosed_ker_eq
      (fun _ hx ↦ hP.isPreordering.mem_of_isSquare hx) _ hP.sq_add_notMem_supportIdeal
    have hφ (a : A) (ha : φ a = 0) : a ∈ P := by
      have hk : a ∈ RingHom.ker φ := RingHom.mem_ker.mpr ha
      rw [hker, mem_supportIdeal] at hk
      exact (mem_support.mp hk).1
    refine ⟨F, _, _, ‹_›, hF, φ, ?_⟩
    simpa using P.toAddSubmonoid.mem_iff_nonneg_of_ker_le hP.isSpanning φ.toAddMonoidHom hnn hφ
  · have hP : P = (TauCeti.OrderingSpace.ofLinearOrder F).cone.comap φ := by
      ext a
      simp [hφ]
    exact hP ▸ (TauCeti.OrderingSpace.ofLinearOrder F).isOrdering.comap φ

end Subsemiring
