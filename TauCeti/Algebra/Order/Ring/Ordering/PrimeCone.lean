/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Space
public import TauCeti.FieldTheory.RealClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

## Main statements

* `Subsemiring.IsOrdering.exists_isOrdering_comap_eq`: an ordering is the pullback of an ordering
  of the fraction field of the quotient by its support.
* `Subsemiring.isOrdering_iff_exists_ringHom`: a subsemiring is an ordering exactly when it is the
  pullback of the nonnegative cone of an ordered real closed field.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), Proposition 4.3.4,
  Lemma 4.3.5 and Theorem 4.3.7, (ii) ⇒ (iii), pp. 89–90.
* M. Schweighofer, *Real Algebraic Geometry, Positivity and Convexity*, lecture notes,
  arXiv:2205.04211v1, Lemma 3.1.12 and Propositions 3.1.13 and 3.1.16, pp. 62–63.
-/

public section

universe u

namespace Subsemiring

namespace IsOrdering

variable {A : Type*} [CommRing A] {P : Subsemiring A}

/-- The square of an element outside the support of an ordering is outside the support. -/
private theorem sq_notMem_support (hP : P.IsOrdering) {d : A} (hd : d ∉ P.support) :
    d ^ 2 ∉ P.support := by
  simpa [sq] using hP.isPrime_supportIdeal.mul_notMem hd hd

section FractionCone

variable (hP : P.IsOrdering) {K : Type*} [Field K] (π : A →+* K)

/-- The cone of the `x : K` with `π d ^ 2 * x ∈ π P` for some `d` outside the support of `P`. When
`K` consists of the fractions `π a / π b`, this is the set of fractions with `a * b ∈ P`. -/
private def fractionCone : Subsemiring K where
  carrier := {x | ∃ c ∈ P, ∃ d ∉ P.support, π c = π d ^ 2 * x}
  zero_mem' := ⟨0, P.zero_mem, 1, hP.isPreordering.one_notMem_support, by simp⟩
  one_mem' := ⟨1, P.one_mem, 1, hP.isPreordering.one_notMem_support, by simp⟩
  add_mem' := by
    rintro x y ⟨c, hc, d, hd, hx⟩ ⟨c', hc', d', hd', hy⟩
    refine ⟨d' ^ 2 * c + d ^ 2 * c', P.add_mem (P.mul_mem (hP.isPreordering.pow_two_mem d') hc)
      (P.mul_mem (hP.isPreordering.pow_two_mem d) hc'), d * d',
      hP.isPrime_supportIdeal.mul_notMem hd hd', ?_⟩
    simp only [map_add, map_mul, map_pow, hx, hy]
    ring
  mul_mem' := by
    rintro x y ⟨c, hc, d, hd, hx⟩ ⟨c', hc', d', hd', hy⟩
    refine ⟨c * c', P.mul_mem hc hc', d * d', hP.isPrime_supportIdeal.mul_notMem hd hd', ?_⟩
    simp only [map_mul, hx, hy]
    ring

private theorem mem_fractionCone {x : K} :
    x ∈ fractionCone hP π ↔ ∃ c ∈ P, ∃ d ∉ P.support, π c = π d ^ 2 * x :=
  Iff.rfl

variable {hP π}

/-- A fraction `π a / π b` with `b` outside the support lies in the cone when `a * b ∈ P`. -/
private theorem div_mem_fractionCone (hπ : ∀ a, π a = 0 ↔ a ∈ P.support) {a b : A}
    (hb : b ∉ P.support) (hab : a * b ∈ P) : π a / π b ∈ fractionCone hP π := by
  refine (mem_fractionCone hP π).mpr ⟨a * b, hab, b, hb, ?_⟩
  have : π b ≠ 0 := fun h ↦ hb ((hπ b).mp h)
  rw [map_mul]
  field_simp

/-- If the kernel of `π` is the support of `P` and `K` consists of the fractions `π a / π b`, the
cone is an ordering of `K`. -/
private theorem isOrdering_fractionCone (hπ : ∀ a, π a = 0 ↔ a ∈ P.support)
    (hdiv : ∀ x : K, ∃ a b, b ∉ P.support ∧ x = π a / π b) : (fractionCone hP π).IsOrdering := by
  have hspan : (fractionCone hP π).IsSpanning := isSpanning_def.mpr fun x ↦ by
    obtain ⟨a, b, hb, rfl⟩ := hdiv x
    refine (isSpanning_def.mp hP.isSpanning (a * b)).imp (div_mem_fractionCone hπ hb) fun hab ↦ ?_
    rw [← neg_div, ← map_neg]
    exact div_mem_fractionCone hπ hb (by rwa [neg_mul])
  refine IsPreordering.isOrdering_of_isSpanning
    { mem_of_isSquare := ?_, neg_one_notMem := fun h ↦ ?_ } hspan
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := hdiv x
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
    exact div_mem_fractionCone hπ (hP.isPrime_supportIdeal.mul_notMem hb hb) (by
      simpa [mul_mul_mul_comm] using hP.isPreordering.mul_self_mem (a * b))
  · obtain ⟨c, hc, d, hd, h⟩ := (mem_fractionCone hP π).mp h
    -- `π (c + d ^ 2) = 0`, so `-(d ^ 2) = -(c + d ^ 2) + c ∈ P` and `d ^ 2 ∈ supp P`.
    have hcd : c + d ^ 2 ∈ P.support := (hπ _).mp (by rw [map_add, h, map_pow]; ring)
    have hneg : -(d ^ 2) ∈ P := by
      simpa using P.add_mem (mem_support.mp hcd).2 hc
    exact hP.sq_notMem_support hd (mem_support.mpr ⟨hP.isPreordering.pow_two_mem d, hneg⟩)

/-- If the kernel of `π` is the support of `P`, the cone pulls back to `P`. -/
private theorem comap_fractionCone (hπ : ∀ a, π a = 0 ↔ a ∈ P.support) :
    (fractionCone hP π).comap π = P := by
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦
    ⟨a, ha, 1, hP.isPreordering.one_notMem_support, by simp⟩
  obtain ⟨c, hc, d, hd, h⟩ := (mem_fractionCone hP π).mp (mem_comap.mp ha)
  -- `π (c - d ^ 2 * a) = 0`, so `d ^ 2 * a = c + -(c - d ^ 2 * a) ∈ P`.
  have hcd : c - d ^ 2 * a ∈ P.support :=
    (hπ _).mp (by rw [map_sub, map_mul, map_pow, h, sub_self])
  have hda : d ^ 2 * a ∈ P := by
    simpa using P.add_mem hc (mem_support.mp hcd).2
  exact (hP.mul_mem_iff_of_mem_of_notMem_support (hP.isPreordering.pow_two_mem d)
    (hP.sq_notMem_support hd)).mp hda

end FractionCone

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
  have hπ (a : A) : π a = 0 ↔ a ∈ P.support := by simp [π, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fractionCone hP π, isOrdering_fractionCone hπ fun x ↦ ?_, comap_fractionCone hπ⟩
  obtain ⟨a, b, hb, rfl⟩ :=
    IsFractionRing.div_surjective (A := A ⧸ P.supportIdeal hP.isSpanning) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, b, fun h ↦ nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.mpr h), rfl⟩

end IsOrdering

/-- A subsemiring `P` of a commutative ring `A` is an ordering exactly when there are an ordered
real closed field `F` and a ring homomorphism `φ : A →+* F` with `P = {a | 0 ≤ φ a}`. The field
`F` can be taken in the universe of `A`. -/
theorem isOrdering_iff_exists_ringHom {A : Type u} [CommRing A] (P : Subsemiring A) :
    P.IsOrdering ↔ ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F)
      (_ : IsStrictOrderedRing F) (_ : IsRealClosed F) (φ : A →+* F), ∀ a, a ∈ P ↔ 0 ≤ φ a := by
  refine ⟨fun hP ↦ ?_, fun ⟨F, _, _, _, _, φ, hφ⟩ ↦ ?_⟩
  · have := hP.isPrime_supportIdeal
    let K := FractionRing (A ⧸ P.supportIdeal hP.isSpanning)
    obtain ⟨Q, hQ, hQP⟩ := hP.exists_isOrdering_comap_eq K
    let O : TauCeti.OrderingSpace K := ⟨Q, hQ⟩
    let := O.linearOrder
    have := O.isStrictOrderedRing_linearOrder
    obtain ⟨R, _, _, _, _, ι, hι, -⟩ := TauCeti.RealClosure.exists_realClosure K
    refine ⟨R, _, _, ‹_›, ‹_›, ι.comp ((algebraMap (A ⧸ P.supportIdeal hP.isSpanning) K).comp
      (Ideal.Quotient.mk _)), fun a ↦ ?_⟩
    rw [RingHom.comp_apply, ← map_zero ι, hι.le_iff_le, O.linearOrder_nonneg_iff]
    exact (SetLike.ext_iff.mp hQP a).symm
  · have hP : P = (TauCeti.OrderingSpace.ofLinearOrder F).cone.comap φ := by
      ext a
      simp [hφ]
    exact hP ▸ (TauCeti.OrderingSpace.ofLinearOrder F).isOrdering.comap φ

end Subsemiring
