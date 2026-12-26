/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Space
public import TauCeti.FieldTheory.RealClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import TauCeti.Algebra.Order.Ring.Ordering.Extension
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

More generally, a cone containing all squares induces a preordering of the residue field at
a prime at which `u² + t` cannot vanish for nonzero residue `u` and cone element `t`.
This gives a homomorphism to a real closed field with that prime as kernel.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), Proposition 4.3.4,
  Lemma 4.3.5 and Theorem 4.3.7, (ii) ⇒ (iii), pp. 89–90.
* M. Schweighofer, *Real Algebraic Geometry, Positivity and Convexity*, lecture notes,
  arXiv:2205.04211v1, Lemma 3.1.12 and Propositions 3.1.13 and 3.1.16, pp. 62–63.
-/

public section

universe u

/-- Clear a square denominator from `M` to test membership in the image of `P`. -/
private def TauCeti.coneOfFractions {A K : Type*} [CommSemiring A] [CommSemiring K]
    {P : Subsemiring A}
    (hP : ∀ a : A, a ^ 2 ∈ P) (M : Submonoid A) (π : A →+* K) : Subsemiring K where
  carrier := {x | ∃ c ∈ P, ∃ d ∈ M, π c = π d ^ 2 * x}
  zero_mem' := ⟨0, P.zero_mem, 1, M.one_mem, by simp⟩
  one_mem' := ⟨1, P.one_mem, 1, M.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨c, hc, d, hd, hx⟩ ⟨c', hc', d', hd', hy⟩
    refine ⟨d' ^ 2 * c + d ^ 2 * c', P.add_mem (P.mul_mem (hP d') hc)
      (P.mul_mem (hP d) hc'), d * d',
      M.mul_mem hd hd', ?_⟩
    simp only [map_add, map_mul, map_pow, hx, hy]
    ring
  mul_mem' := by
    rintro x y ⟨c, hc, d, hd, hx⟩ ⟨c', hc', d', hd', hy⟩
    refine ⟨c * c', P.mul_mem hc hc', d * d', M.mul_mem hd hd', ?_⟩
    simp only [map_mul, hx, hy]
    ring

namespace Subsemiring

namespace IsOrdering

variable {A : Type*} [CommRing A] {P : Subsemiring A}

section FractionCone

variable (hP : P.IsOrdering) {K : Type*} [Field K] (π : A →+* K)

/-- The cone of the `x : K` with `π d ^ 2 * x ∈ π P` for some `d` outside the support of `P`. When
`K` consists of the fractions `π a / π b`, this is the set of fractions with `a * b ∈ P`. -/
private def fractionCone : Subsemiring K := by
  have := hP.isPrime_supportIdeal
  exact TauCeti.coneOfFractions hP.isPreordering.pow_two_mem
    (P.supportIdeal hP.isSpanning).primeCompl π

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
  refine (IsPreordering.of_isSpanning hspan fun h ↦ ?_).isOrdering_of_isSpanning hspan
  obtain ⟨c, hc, d, hd, h⟩ :=
    (mem_fractionCone hP π).mp (h ▸ mem_top (-1 : K))
  refine hP.sq_add_notMem_supportIdeal c hc d (mt (mem_supportIdeal _).mp hd)
    ((mem_supportIdeal _).mpr ((hπ _).mp ?_))
  rw [map_add, map_pow, h]
  ring

/-- If the kernel of `π` is the support of `P`, the cone pulls back to `P`. -/
private theorem comap_fractionCone (hπ : ∀ a, π a = 0 ↔ a ∈ P.support) :
    (fractionCone hP π).comap π = P := by
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦ mem_comap.mpr
    ((mem_fractionCone hP π).mpr ⟨a, ha, 1, hP.isPreordering.one_notMem_support, by simp⟩)
  obtain ⟨c, hc, d, hd, h⟩ := (mem_fractionCone hP π).mp (mem_comap.mp ha)
  -- `π (c - d ^ 2 * a) = 0`, so `d ^ 2 * a = c + -(c - d ^ 2 * a) ∈ P`.
  have hcd : c - d ^ 2 * a ∈ P.support :=
    (hπ _).mp (by rw [map_sub, map_mul, map_pow, h, sub_self])
  have hda : d ^ 2 * a ∈ P := by
    simpa using P.add_mem hc (mem_support.mp hcd).2
  exact (hP.mul_mem_iff_of_mem_of_notMem_support (hP.isPreordering.pow_two_mem d)
    (sq d ▸ hP.mul_notMem_support hd hd)).mp hda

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
  exact ⟨a, b, fun h ↦ nonZeroDivisors.ne_zero hb
    (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_supportIdeal _).mpr h)), rfl⟩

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
    conv_lhs => rw [← hQP, mem_comap]
  · have hP : P = (TauCeti.OrderingSpace.ofLinearOrder F).cone.comap φ := by
      ext a
      simp [hφ]
    exact hP ▸ (TauCeti.OrderingSpace.ofLinearOrder F).isOrdering.comap φ

end Subsemiring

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
  -- the preordering `{t / u² | t ∈ T, u ∉ 𝔭}` of `k`
  have : 𝔭.IsPrime := (Ideal.Quotient.isDomain_iff_prime 𝔭).mp inferInstance
  let P := coneOfFractions (fun a ↦ hT _ (.sq a)) 𝔭.primeCompl π
  have hP : P.IsPreordering :=
    { mem_of_isSquare := by
        rintro _ ⟨w, rfl⟩
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ 𝔭) w
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hb' : π b ≠ 0 := by
          simpa [π] using IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := k) hb
        refine ⟨a ^ 2, hT _ (.sq a), b, fun h ↦ hb' ((hπ b).2 h), ?_⟩
        simp only [π, RingHom.comp_apply, map_pow] at hb' ⊢
        field_simp
      neg_one_notMem := by
        rintro ⟨t, ht, u, hu, h⟩
        refine h𝔭 t ht u hu ((hπ _).1 ?_)
        rw [map_add, map_pow, h]
        ring }
  obtain ⟨o, ho, hnn⟩ := hP.exists_linearOrder
  exact ⟨o, ho, fun t ht => hnn _ ⟨t, ht, 1, 𝔭.primeCompl.one_mem, by simp [π]⟩⟩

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
