/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.MonoidAlgebra.MapDomain.Lift
import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# Evaluating a group algebra through a pairing

Let `A` be an additive monoid, `G` a type with a multiplication and a unit, `k` a commutative
semiring and `S` a domain that contains `k`. A pairing `B : A × G → Sˣ`, a homomorphism in both
variables, and a character `r : A → Sˣ` give for each `g : G` a character `a ↦ r(a) B(a, g)` of `A`
(`MonoidHom.pairingChar`), and so an evaluation `k[A] → S`. By Dedekind's independence of characters
these evaluations detect whether an element of `k[A]` is zero, if `B` separates the elements of its
support (`AddMonoidAlgebra.eq_zero_of_forall_lift_pairingChar_eq_zero`). More generally, two
elements of a monoid algebra are equal if they have the same evaluations through a pairing that
separates the elements of their supports (`MonoidAlgebra.eq_of_forall_lift_mul_flip_eq`, with the
additive form `AddMonoidAlgebra.eq_of_forall_lift_mul_flip_eq`). In particular, if the
multiplicative maps from `G` to a domain separate the elements of `G`, then the algebra
homomorphisms from `k[G]` to this domain separate the elements of `k[G]`
(`MonoidAlgebra.eq_of_forall_algHom_apply_eq`).

If `A` is a group, and `B` and `r` are trivial on a normal subgroup `T`, the evaluations factor
through `k[A ⧸ T]`. They then detect whether the image of an element there is zero, if `B` separates
the classes modulo `T` of the elements of its support
(`AddMonoidAlgebra.mapDomain_mk_eq_zero_iff_forall_lift_pairingChar`).

Let `G` be a finitely generated commutative group and let `k` be an algebraically closed field. The
characters `G →* kˣ` of finite order invertible in `k` are the torsion points of order invertible
in `k` of the diagonalizable group with character group `G`. An element of `k[G]` that vanishes at
all of them vanishes at each character
(`MonoidAlgebra.lift_eq_zero_of_forall_orderOf_ne_zero`), so that these points are dense.
-/

public section

open Multiplicative

namespace MonoidHom

variable {M G R : Type*} [MulOneClass M] [MulOneClass G] [CommMonoid R]

/-- The character `a ↦ r(a) B(a, g)` of `M` given by a pairing `B`, a character `r` and a point
`g`. -/
def pairingChar (B : M →* G →* Rˣ) (r : M →* Rˣ) (g : G) : M →* R :=
  (Units.coeHom R).comp (r * (MonoidHom.eval g).comp B)

@[simp]
theorem pairingChar_apply (B : M →* G →* Rˣ) (r : M →* Rˣ) (g : G) (a : M) :
    B.pairingChar r g a = r a * B a g := (rfl)

end MonoidHom

/-- **A separating pairing determines the elements of a monoid algebra.** Let `A` be a domain that
is a faithful algebra over a commutative semiring `R`, let `P : G →* X →* A` be a pairing, and let
`r : G →* A` have no zero value. If `P` separates the elements of the supports of `a = ∑ a_g g` and
`b = ∑ b_g g` in `R[G]`, and `∑ a_g r(g) P(g, x) = ∑ b_g r(g) P(g, x)` for every `x` in `X`, then
`a = b`. -/
theorem MonoidAlgebra.eq_of_forall_lift_mul_flip_eq {R A G X : Type*} [CommSemiring R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Monoid G] [MulOneClass X] {P : G →* X →* A}
    {r : G →* A} (hr : ∀ g, r g ≠ 0) {a b : MonoidAlgebra R G}
    (hP : Set.InjOn P (a.coeff.support ∪ b.coeff.support))
    (h : ∀ x, MonoidAlgebra.lift R A G (r * P.flip x) a =
      MonoidAlgebra.lift R A G (r * P.flip x) b) : a = b := by
  classical
  have hli : LinearIndependent A fun g : ↥(a.coeff.support ∪ b.coeff.support) ↦ (P g : X → A) :=
    (linearIndependent_monoidHom X A).comp (fun g : ↥(a.coeff.support ∪ b.coeff.support) ↦ P g)
      fun g g' hg ↦ Subtype.ext (hP (by rw [← Finset.coe_union]; exact g.property)
        (by rw [← Finset.coe_union]; exact g'.property) hg)
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  by_cases hg : g ∈ a.coeff.support ∪ b.coeff.support
  · have h0 := Fintype.linearIndependent_iff.1 hli
      (fun g ↦ (algebraMap R A (a.coeff g) - algebraMap R A (b.coeff g)) * r g)
      (funext fun x ↦ ?_) ⟨g, hg⟩
    · exact FaithfulSMul.algebraMap_injective R A
        (sub_eq_zero.1 ((mul_eq_zero_iff_right (hr g)).1 h0))
    · have hx := h x
      rw [MonoidAlgebra.lift_apply', MonoidAlgebra.lift_apply',
        Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp),
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp), ← sub_eq_zero,
        ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at hx
      simpa [sub_mul, mul_assoc] using hx
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hg
    rw [hg.1, hg.2]

/-- **If characters separate the elements of a monoid, then points separate the elements of its
monoid algebra.** Let `A` be a domain that is a faithful algebra over `R`. If the homomorphisms
`G →* A` separate the elements of `G`, then the algebra homomorphisms `R[G] → A` separate the
elements of `R[G]`. -/
theorem MonoidAlgebra.eq_of_forall_algHom_apply_eq {R A G : Type*} [CommSemiring R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Monoid G]
    (hG : ∀ g g' : G, (∀ χ : G →* A, χ g = χ g') → g = g') {a b : MonoidAlgebra R G}
    (h : ∀ f : MonoidAlgebra R G →ₐ[R] A, f a = f b) : a = b :=
  eq_of_forall_lift_mul_flip_eq (A := A) (P := MonoidHom.eval) (r := 1) (by simp)
    (Function.Injective.injOn fun g g' hg ↦ hG g g' (DFunLike.congr_fun hg)) fun _ ↦ h _

/-- **The torsion points of a diagonalizable group are dense.** Let `G` be a finitely generated
commutative group, `k` an algebraically closed field and `K` a domain over `k`. If an element of
`K[G]` vanishes at each character `G →* kˣ` whose order is finite and invertible in `k`, then it
vanishes at each character `G →* Kˣ`. The group `G` can have `p`-torsion for the characteristic `p`
of `k`, and then the element is not always zero. -/
theorem MonoidAlgebra.lift_eq_zero_of_forall_orderOf_ne_zero {k K G : Type*} [Field k]
    [IsAlgClosed k] [CommRing K] [IsDomain K] [Algebra k K] [CommGroup G] [IsMulFG G]
    {a : MonoidAlgebra K G}
    (h : ∀ χ : G →* kˣ, (orderOf χ : k) ≠ 0 →
      MonoidAlgebra.lift K K G (((algebraMap k K : k →* K).comp (Units.coeHom k)).comp χ) a = 0)
    (z : G →* Kˣ) : MonoidAlgebra.lift K K G ((Units.coeHom K).comp z) a = 0 := by
  -- The group `T` of the torsion characters, and the subgroup `P.ker` on which they are trivial.
  let T : Submonoid (G →* kˣ) :=
    { carrier := {χ | (orderOf χ : k) ≠ 0}
      one_mem' := by simp
      mul_mem' {χ χ'} hχ hχ' := by
        obtain ⟨m, hm⟩ := (Commute.all χ χ').orderOf_mul_dvd_mul_orderOf
        refine left_ne_zero_of_mul (b := (m : k)) ?_
        rw [← Nat.cast_mul, ← hm, Nat.cast_mul]
        exact mul_ne_zero hχ hχ' }
  let P : G →* T →* kˣ := T.subtype.flip
  have hz : P.ker ≤ z.ker := fun x hx ↦ by
    by_contra hzx
    obtain ⟨φ, hφ, hφx⟩ := CommGroup.exists_apply_ne_one_and_orderOf_ne_zero k
      (a := z.rangeRestrict x) (fun h ↦ hzx (congrArg Subtype.val h)) fun h0 h0' ↦ by
        -- The order of `z x` is the order of a root of unity in `K`, so it is nonzero in `K`.
        have : NeZero (orderOf (z x)) := ⟨by simpa [← Subgroup.orderOf_coe] using h0⟩
        have hprim := (IsPrimitiveRoot.orderOf (z x)).map_of_injective
          (f := Units.coeHom K) Units.val_injective
        refine hprim.neZero'.out ?_
        rw [← Subgroup.orderOf_coe, MonoidHom.coe_rangeRestrict] at h0'
        rw [← map_natCast (algebraMap k K), h0', map_zero]
    have hT : (orderOf (φ.comp z.rangeRestrict) : k) ≠ 0 := by
      obtain ⟨m, hm⟩ : orderOf (φ.comp z.rangeRestrict) ∣ orderOf φ :=
        orderOf_map_dvd (MonoidHom.compHom' z.rangeRestrict) φ
      exact fun h0 ↦ hφ (by rw [hm, Nat.cast_mul, h0, zero_mul])
    exact hφx (DFunLike.congr_fun (MonoidHom.mem_ker.1 hx) ⟨φ.comp z.rangeRestrict, hT⟩)
  -- The characters in `T` separate the elements of `G ⧸ P.ker`, so the image of `a` there is zero.
  have ha : MonoidAlgebra.mapDomain (QuotientGroup.mk' P.ker) a = 0 := by
    refine MonoidAlgebra.eq_of_forall_lift_mul_flip_eq (A := K) (X := T)
      (P := (MonoidHom.compHom ((algebraMap k K : k →* K).comp (Units.coeHom k))).comp
        (QuotientGroup.kerLift P)) (r := 1) (by simp) (Function.Injective.injOn fun y y' hy ↦
          QuotientGroup.kerLift_injective P (MonoidHom.ext fun χ ↦ Units.ext
            ((algebraMap k K).injective (DFunLike.congr_fun hy χ)))) fun χ ↦ ?_
    rw [map_zero, MonoidAlgebra.lift_mapDomain, ← h χ.val χ.property]
    congr 2
    ext x
    simp [P]
  have hz' : (Units.coeHom K).comp z =
      ((Units.coeHom K).comp (QuotientGroup.lift P.ker z hz)).comp (QuotientGroup.mk' P.ker) :=
    MonoidHom.ext fun x ↦ by simp
  rw [hz', ← MonoidAlgebra.lift_mapDomain, ha, map_zero]

namespace AddMonoidAlgebra

section Monoid

variable {A G k S : Type*} [AddMonoid A] [MulOneClass G] [CommSemiring k] [CommRing S] [IsDomain S]
  [Algebra k S] [FaithfulSMul k S] {B : Multiplicative A →* G →* Sˣ} {r : Multiplicative A →* Sˣ}

/-- **A separating pairing determines the elements of an additive monoid algebra**: let `P` be a
pairing that separates the elements of the supports of `f` and `f'`, and let `r` have no zero value.
If `f` and `f'` have the same value under every character `a ↦ r(a) P(a, g)`, then `f = f'`. This is
the additive form of `MonoidAlgebra.eq_of_forall_lift_mul_flip_eq`. -/
theorem eq_of_forall_lift_mul_flip_eq {P : Multiplicative A →* G →* S}
    {r : Multiplicative A →* S} (hr : ∀ a, r a ≠ 0) {f f' : AddMonoidAlgebra k A}
    (hP : Set.InjOn (fun a ↦ P (ofAdd a)) (f.coeff.support ∪ f'.coeff.support))
    (h : ∀ g, lift k S A (r * P.flip g) f = lift k S A (r * P.flip g) f') : f = f' := by
  have hlift (χ : Multiplicative A →* S) (f : AddMonoidAlgebra k A) :
      MonoidAlgebra.lift k S _ χ (toMultiplicative k A f) = lift k S A χ f := by
    simp [MonoidAlgebra.lift_apply', lift_apply', Finsupp.sum_mapDomain_index, add_mul]
  have hsupp {f : AddMonoidAlgebra k A} {a : Multiplicative A}
      (ha : a ∈ (toMultiplicative k A f).coeff.support) : a.toAdd ∈ f.coeff.support := by
    obtain ⟨a, rfl⟩ := ofAdd.surjective a
    simpa [Finsupp.mapDomain_apply_of_injective ofAdd.injective] using ha
  refine (toMultiplicative k A).injective
    (MonoidAlgebra.eq_of_forall_lift_mul_flip_eq (P := P) hr (fun a ha a' ha' haa' ↦ ?_)
      fun g ↦ by rw [hlift, hlift, h g])
  exact toAdd.injective (hP (ha.imp hsupp hsupp) (ha'.imp hsupp hsupp) haa')

/-- **The evaluations through a pairing detect zero**: if `k` embeds in the domain `S`, `B`
separates the elements of the support of `f`, and `f` vanishes under every character
`a ↦ r(a) B(a, g)`, then `f = 0`. -/
theorem eq_zero_of_forall_lift_pairingChar_eq_zero {f : AddMonoidAlgebra k A}
    (hB : Set.InjOn (fun a ↦ B (ofAdd a)) f.coeff.support)
    (h : ∀ g, lift k S A (B.pairingChar r g) f = 0) : f = 0 := by
  let P : Multiplicative A →* G →* S := (MonoidHom.compHom (Units.coeHom S)).comp B
  have hP : Set.InjOn (fun a ↦ P (ofAdd a)) f.coeff.support := fun a ha a' ha' haa' ↦
    hB ha ha' (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun haa' g))
  have hchar (g : G) : (Units.coeHom S).comp r * P.flip g = B.pairingChar r g :=
    MonoidHom.ext fun a ↦ by simp [P]
  refine eq_of_forall_lift_mul_flip_eq (P := P) (r := (Units.coeHom S).comp r)
    (fun a ↦ (r a).ne_zero) (by simpa using hP) fun g ↦ ?_
  rw [hchar, h g, map_zero]

end Monoid

section Quotient

variable {A k : Type*} [AddGroup A] [CommSemiring k] {T : AddSubgroup A} [T.Normal]

/-- A character `χ` that is trivial on a normal subgroup `T` vanishes on the elements of `k[A]`
whose image in `k[A ⧸ T]` is zero. -/
theorem lift_eq_zero_of_mapDomain_mk_eq_zero {S : Type*} [Semiring S] [Algebra k S]
    {χ : Multiplicative A →* S} (hχ : ∀ t ∈ T, χ (ofAdd t) = 1) {f : AddMonoidAlgebra k A}
    (h : mapDomain (QuotientAddGroup.mk' T) f = 0) : lift k S A χ f = 0 := by
  let χ' : Multiplicative (A ⧸ T) →* S := AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift T (MonoidHom.toAdditiveRight χ) fun t ht ↦ by simp [hχ t ht])
  have hχ' : χ'.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' T)) = χ :=
    MonoidHom.ext fun a ↦ by simp [χ']
  rw [← hχ', ← lift_mapDomain, h, map_zero]

variable {G S : Type*} [MulOneClass G]

/-- If `B` and `r` are trivial on `T`, then every character `a ↦ r(a) B(a, g)` vanishes on the
elements whose image in `k[A ⧸ T]` is zero. -/
theorem lift_pairingChar_eq_zero_of_mapDomain_mk_eq_zero [CommSemiring S] [Algebra k S]
    {B : Multiplicative A →* G →* Sˣ} {r : Multiplicative A →* Sˣ}
    (hB : ∀ t ∈ T, B (ofAdd t) = 1) (hr : ∀ t ∈ T, r (ofAdd t) = 1) {f : AddMonoidAlgebra k A}
    (h : mapDomain (QuotientAddGroup.mk' T) f = 0) (g : G) :
    lift k S A (B.pairingChar r g) f = 0 :=
  lift_eq_zero_of_mapDomain_mk_eq_zero (fun t ht ↦ by simp [hB t ht, hr t ht]) h

/-- **The evaluations through a pairing detect zero modulo a normal subgroup.** Let `k` embed in
the domain `S`, let `B` and `r` be trivial on `T`, and let `B` separate the classes modulo `T` of
the elements of the support of `f`. Then the image of `f` in `k[A ⧸ T]` is zero exactly when `f`
vanishes under every character `a ↦ r(a) B(a, g)`. -/
theorem mapDomain_mk_eq_zero_iff_forall_lift_pairingChar [CommRing S] [IsDomain S] [Algebra k S]
    [FaithfulSMul k S] {B : Multiplicative A →* G →* Sˣ} {r : Multiplicative A →* Sˣ}
    (hB : ∀ t ∈ T, B (ofAdd t) = 1) (hr : ∀ t ∈ T, r (ofAdd t) = 1) {f : AddMonoidAlgebra k A}
    (hf : ∀ a ∈ f.coeff.support, ∀ a' ∈ f.coeff.support,
      B (ofAdd (a - a')) = 1 → a - a' ∈ T) :
    mapDomain (QuotientAddGroup.mk' T) f = 0 ↔ ∀ g, lift k S A (B.pairingChar r g) f = 0 := by
  classical
  let B' : Multiplicative (A ⧸ T) →* G →* Sˣ := AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift (M := Additive (G →* Sˣ)) T (MonoidHom.toAdditiveRight B) fun t ht ↦ by
      simp [hB t ht])
  let r' : Multiplicative (A ⧸ T) →* Sˣ := AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift T (MonoidHom.toAdditiveRight r) fun t ht ↦ by simp [hr t ht])
  have hB' (a : A) : B' (ofAdd (a : A ⧸ T)) = B (ofAdd a) := by simp [B']
  have hcomp (g : G) : (B'.pairingChar r' g).comp
      (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' T)) = B.pairingChar r g :=
    MonoidHom.ext fun a ↦ by simp [B', r']
  refine ⟨lift_pairingChar_eq_zero_of_mapDomain_mk_eq_zero hB hr, fun h ↦
    eq_zero_of_forall_lift_pairingChar_eq_zero (B := B') (r := r') ?_ fun g ↦ by
      rw [lift_mapDomain, hcomp, h]⟩
  have hsupp (x) (hx : x ∈ (mapDomain (QuotientAddGroup.mk' T) f).coeff.support) :
      ∃ a ∈ f.coeff.support, (a : A ⧸ T) = x := by
    rw [coeff_mapDomain] at hx
    simpa using Finsupp.mapDomain_support hx
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := hsupp x hx
  obtain ⟨a', ha', rfl⟩ := hsupp y hy
  simp only [hB'] at hxy
  refine (QuotientAddGroup.eq_iff_sub_mem).mpr (hf a ha a' ha' ?_)
  rw [ofAdd_sub, map_div, hxy, div_self']

end Quotient

end AddMonoidAlgebra
