/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.RingTheory.Ideal.PrimesOver
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Ramification and inertia in Galois extensions

This file records Galois consequences of the fundamental identity for primes in finite
extensions of domains. First, in a Galois extension the number of primes above a prime ideal is
maximal exactly when the common ramification index and inertia degree are both `1`, and, by
orbit–stabilizer alone, exactly when the decomposition group of one (equivalently, every) prime
above it is trivial; neither criterion needs separability of the residue extensions. The same
orbit–stabilizer count shows that every decomposition group has order `e * f`. Second, the
cardinality of the inertia subgroup of a prime `P` upstairs is the ramification index of `P`
itself over the base, rather than the `Ideal.ramificationIdxIn` of the prime below it.

The rest of the file is about how unramifiedness and inertia subgroups vary with the prime.
Translating a prime by `σ` preserves unramifiedness and conjugates its inertia subgroup by `σ`.
Because the Galois group acts transitively on the primes above a fixed prime of the base,
unramifiedness at one of them gives it at all of them, and when one of their inertia subgroups is
normal (for instance when the Galois group is commutative) they all share that inertia subgroup.
That uniformity is what lets a statement about ramification in an intermediate field be tested at
a single prime upstairs.

The number-field specialization also compares the `galRestrict` action on primes over a
base ideal with the pointwise ideal action on the ring of integers, including stabilizers and
transitivity.

## Main results

* `TauCeti.coe_galRestrict_eq_toRingHom`: restriction agrees with the canonical action.
* `TauCeti.smul_primesOver_galRestrict_eq`: the two actions agree on the prime fiber.
* `TauCeti.coe_smul_primesOver_ringOfIntegers` and
  `TauCeti.stabilizer_primesOver_ringOfIntegers`: the primes-over action and its stabilizers
  agree with those on the underlying ideals.
* `TauCeti.isPretransitive_primesOver_ringOfIntegers`: transitivity for Galois extensions.
* `TauCeti.primesAboveRingOfIntegersMulAction` and
  `TauCeti.sigmaPrimesOverEquivPrimesAbove_smul`: the canonical primes-above action and its
  equivariant comparison with the fibre indexing.
* `TauCeti.asIdeal_smul_primesAbove_ringOfIntegers`: the induced action on underlying ideals.

* `Ideal.ncard_primesOver_eq_natCard_iff_of_isGaloisGroup`: the domain/flat Galois counting
  criterion.
* `Ideal.ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot`,
  `Ideal.ncard_primesOver_eq_natCard_iff_forall_stabilizer_eq_bot`: the same count is maximal
  exactly when the decomposition groups above the prime are trivial.
* `Ideal.galEquivPrimesOver`: evaluating at a prime above a completely split ideal identifies
  the finite Galois group with the fiber of primes.
* `Ideal.forall_stabilizer_le_normalCore_iff`: the decomposition groups above a prime all lie in
  a subgroup exactly when they all lie in its normal core.
* `Ideal.stabilizer_eq_bot_iff_ramificationIdxIn_eq_one_and_inertiaDegIn_eq_one`: a decomposition
  group is trivial exactly when `e = f = 1`.
* `Ideal.card_stabilizer_eq_ramificationIdxIn_mul_inertiaDegIn`: the decomposition group of any
  prime has order `e * f`, without a residue-separability hypothesis.
* `Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg`: the same formula in terms of the
  ramification index and inertia degree of the upstairs ideal.
* `Ideal.natCard_smul_eq_eq_ramificationIdx_mul_inertiaDeg`: for primes `P` and `Q` over the same
  base prime, the number of `g ∈ G` with `g • P = Q` is `P.ramificationIdx R * P.inertiaDeg R`.
* `Ideal.ramificationIdx_mul_inertiaDeg_eq_natCard_iff_forall_smul_eq`: a prime has `e * f = |G|`
  exactly when `G` fixes it.
* `Ideal.card_inertia_eq_ramificationIdx`: the un-`In` form of the inertia count.
* `Ideal.relIndex_stabilizer_eq_ramificationIdx_mul_inertiaDeg`: for the Galois group `H` of `C`
  over an intermediate ring `B`, the decomposition group `D_P` meets `H` with index
  `e(u/A) * f(u/A)`, where `u = P ∩ B`.
* `Ideal.relIndex_inertia_eq_ramificationIdx`: with separable residue field extensions, the
  inertia group `I_P` meets `H` with index `e(u/A)`.
* `Ideal.card_quotient_inertia_eq_ncard_primesOver_mul_inertiaDeg`: with separable residue field
  extensions, the number of inertia cosets in a finite Galois group is the number of primes
  above the base prime times the residue degree.
* `Ideal.isUnramifiedAt_pointwise_smul_iff`: unramifiedness is invariant under translation by
  an algebra automorphism.
* `Ideal.isUnramifiedAt_of_isUnramifiedAt_of_isGaloisGroup`: unramifiedness transfers between
  primes above the same base prime in a Galois extension.
* `Ideal.mem_inertia_pointwise_smul_iff`: translation conjugates inertia subgroups.
* `Ideal.inertia_pointwise_smul`: translation leaves a normal inertia subgroup unchanged.
* `Ideal.inertia_eq_of_liesOver`: when one of them is normal, all the primes above a fixed prime of
  the base have the same inertia subgroup.
* `Ideal.inertia_le_of_liesOver`: a normal subgroup containing the inertia subgroup of one prime
  above a fixed prime of the base contains those of all of them.

## Provenance

Built directly on Mathlib's Galois fundamental identity
(`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`), on its description of the
primes above a prime as one orbit (`Algebra.IsInvariant.orbit_eq_primesOver`) together with
orbit–stabilizer (`MulAction.index_stabilizer`), on its inertia count
(`Ideal.card_inertia_eq_ramificationIdxIn`), on its conjugation formula for inertia subgroups
(`Ideal.inertia_smul`) and on its transitivity statement
(`Ideal.exists_smul_eq_of_isGaloisGroup`), together with the transport of unramifiedness along
algebra isomorphisms `AlgEquiv.isUnramifiedAt_iff_of_eq_comap`.
-/

public section

open Module

namespace Ideal

open scoped Pointwise

/-- In a finite flat Galois extension of domains, the number of primes over a prime ideal
equals the order of the Galois group iff the common ramification index and inertia degree are
both `1`. -/
theorem ncard_primesOver_eq_natCard_iff_of_isGaloisGroup {A B : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [Module.Flat A B] (G : Type*) [Group G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (P : Ideal A) [P.IsPrime] : (primesOver P B).ncard = Nat.card G ↔
      P.ramificationIdxIn B = 1 ∧ P.inertiaDegIn B = 1 := by
  have := IsGaloisGroup.finite G A B
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P B G
  rw [← mul_eq_one, ← h, left_eq_mul₀ (left_ne_zero_of_mul (h ▸ Nat.card_pos.ne'))]

section Stabilizer

open MulAction

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (G : Type*) [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]

/-- **Complete splitting through the decomposition group.** If `G` acts on `B` with invariants
`A`, then the number of primes of `B` over `P` equals the order of `G` exactly when the
decomposition group `stabilizer G Q` of one prime `Q` over `P` is trivial. This is
orbit–stabilizer for the transitive action of `G` on the primes over `P`; no hypothesis on the
residue extensions is needed. -/
theorem ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot (P : Ideal A) (Q : Ideal B)
    [Q.IsPrime] [Q.LiesOver P] :
    (P.primesOver B).ncard = Nat.card G ↔ stabilizer G Q = ⊥ := by
  rw [← Algebra.IsInvariant.orbit_eq_primesOver A B G P Q, ← index_stabilizer]
  refine ⟨fun h ↦ Subgroup.card_eq_one.1 ?_, fun h ↦ by rw [h, Subgroup.index_bot]⟩
  have hmul := (stabilizer G Q).card_mul_index
  rw [h] at hmul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [hmul, one_mul])

/-- **Complete splitting through all decomposition groups.** If `G` acts on `B` with invariants
`A`, then the number of primes of `B` over a prime `P` of `A` equals the order of `G` exactly when
the decomposition group of every prime over `P` is trivial. -/
theorem ncard_primesOver_eq_natCard_iff_forall_stabilizer_eq_bot [FaithfulSMul A B]
    (P : Ideal A) [P.IsPrime] :
    (P.primesOver B).ncard = Nat.card G ↔ ∀ Q ∈ P.primesOver B, stabilizer G Q = ⊥ := by
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  obtain ⟨⟨Q, _, _⟩⟩ := (inferInstance : Nonempty (P.primesOver B))
  exact ⟨fun h Q' ⟨_, _⟩ ↦ (ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot G P Q').1 h,
    fun h ↦ (ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot G P Q).2 (h Q ⟨‹_›, ‹_›⟩)⟩

end Stabilizer

section Torsor

open MulAction

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [IsGaloisGroup G A B]

/-- If there are `Nat.card G` primes above `P`, evaluation at `Q` identifies the finite Galois
group `G` of `B` over `A` with the primes above `P`. -/
noncomputable def galEquivPrimesOver (P : Ideal A)
    (Q : P.primesOver B) (hP : (P.primesOver B).ncard = Nat.card G) : G ≃ P.primesOver B := by
  have : Finite (P.primesOver B) := Finite.of_surjective _ (exists_smul_eq G Q)
  have hcard : Nat.card G = Nat.card (P.primesOver B) := by
    rw [Nat.card_coe_set_eq, hP]
  have h : stabilizer G Q = ⊥ := TauCeti.stabilizer_eq_bot_of_natCard_eq hcard Q
  exact (QuotientGroup.quotientBot.symm.toEquiv.trans
    (Subgroup.quotientEquivOfEq h.symm)).trans
    (TauCeti.quotientStabilizerEquiv G Q)

/-- The Galois torsor bijection evaluates a group element at the chosen prime. -/
@[simp]
theorem galEquivPrimesOver_apply (P : Ideal A)
    (Q : P.primesOver B) (hP : (P.primesOver B).ncard = Nat.card G)
    (g : G) : P.galEquivPrimesOver Q hP g = g • Q := by
  have hmk : QuotientGroup.quotientBot.symm.toEquiv g = QuotientGroup.mk g :=
    QuotientGroup.quotientBot_symm_apply g
  simp only [galEquivPrimesOver, Equiv.trans_apply, hmk, Subgroup.quotientEquivOfEq_mk,
    TauCeti.quotientStabilizerEquiv_mk]

/-- The inverse Galois torsor bijection recovers the group element carrying `Q` to `g • Q`. -/
@[simp]
theorem galEquivPrimesOver_symm_smul (P : Ideal A)
    (Q : P.primesOver B) (hP : (P.primesOver B).ncard = Nat.card G)
    (g : G) : (P.galEquivPrimesOver Q hP).symm (g • Q) = g := by
  rw [← P.galEquivPrimesOver_apply Q hP, Equiv.symm_apply_apply]

/-- The element assigned to `R` by the inverse torsor bijection carries `Q` to `R`. -/
@[simp]
theorem galEquivPrimesOver_symm_apply_smul (P : Ideal A)
    (Q : P.primesOver B) (hP : (P.primesOver B).ncard = Nat.card G)
    (R : P.primesOver B) : (P.galEquivPrimesOver Q hP).symm R • Q = R := by
  simpa only [galEquivPrimesOver_apply] using (P.galEquivPrimesOver Q hP).apply_symm_apply R

end Torsor

section Conjugation

open MulAction

variable {A B G : Type*} [CommSemiring A] [Semiring B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- **Decomposition groups and the normal core.** If `G` acts on `B` by `A`-algebra
automorphisms, then the decomposition groups of the primes of `B` above an ideal `p` of `A` all
lie in a subgroup `H` exactly when they all lie in the normal core of `H`. This holds because
the decomposition group of `σ • Q` is the conjugate of that of `Q` by `σ`. -/
theorem forall_stabilizer_le_normalCore_iff (p : Ideal A) (H : Subgroup G) :
    (∀ Q ∈ p.primesOver B, stabilizer G Q ≤ H.normalCore) ↔
      ∀ Q ∈ p.primesOver B, stabilizer G Q ≤ H := by
  refine ⟨fun h Q hQ ↦ (h Q hQ).trans H.normalCore_le, fun h Q ⟨_, _⟩ g hg σ ↦ ?_⟩
  refine h (σ • Q) ⟨inferInstance, inferInstance⟩ ?_
  rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, mem_stabilizer_iff.1 hg]

end Conjugation

/-- **The decomposition group is trivial exactly when `e = f = 1`.** In a finite flat Galois
extension of domains, the decomposition group of a prime `Q` over `P` is trivial exactly when the
common ramification index and inertia degree over `P` are both `1`. Unlike
`Ideal.card_stabilizer_eq`, this needs no separability of the residue extension. -/
theorem stabilizer_eq_bot_iff_ramificationIdxIn_eq_one_and_inertiaDegIn_eq_one {A B : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [Module.Flat A B] (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P] :
    MulAction.stabilizer G Q = ⊥ ↔ P.ramificationIdxIn B = 1 ∧ P.inertiaDegIn B = 1 := by
  rw [← ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot G P Q,
    ncard_primesOver_eq_natCard_iff_of_isGaloisGroup G P]

section DecompositionGroup

open MulAction

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [IsGaloisGroup G R S]
  [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Flat R S]

include G

/-- The order of the decomposition group is `e * f`, without a separability hypothesis on the
residue extension and for an arbitrary prime `P`. -/
theorem card_stabilizer_eq_ramificationIdxIn_mul_inertiaDegIn (p : Ideal R) [p.IsPrime]
    (P : Ideal S) [P.LiesOver p] [P.IsPrime] :
    Nat.card (stabilizer G P) = p.ramificationIdxIn S * p.inertiaDegIn S := by
  have := IsGaloisGroup.finite G R S
  have horbit : (p.primesOver S).ncard * Nat.card (stabilizer G P) = Nat.card G := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver R S G p P, ← index_stabilizer,
      Subgroup.index_mul_card]
  exact mul_left_cancel₀ (left_ne_zero_of_mul (horbit.trans_ne Nat.card_pos.ne'))
    (horbit.trans (ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G).symm)

/-- The order of the decomposition group is the product of the ramification index and inertia
degree of the upstairs ideal. -/
theorem card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (P : Ideal S) [P.IsPrime] :
    Nat.card (stabilizer G P) = P.ramificationIdx R * P.inertiaDeg R := by
  have := IsGaloisGroup.finite G R S
  rw [← ramificationIdxIn_eq_ramificationIdx (P.under R) P G,
    ← inertiaDegIn_eq_inertiaDeg (P.under R) P G]
  exact card_stabilizer_eq_ramificationIdxIn_mul_inertiaDegIn (G := G) (P.under R) P

/-- For primes `P` and `Q` of `S` lying over the same prime of `R`, the number of elements `g ∈ G`
sending `P` to `Q` is `P.ramificationIdx R * P.inertiaDeg R`. -/
theorem natCard_smul_eq_eq_ramificationIdx_mul_inertiaDeg (P Q : Ideal S) [P.IsPrime]
    [Q.IsPrime] [Q.LiesOver (P.under R)] :
    Nat.card {g : G // g • P = Q} = P.ramificationIdx R * P.inertiaDeg R := by
  have := IsGaloisGroup.finite G R S
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_isGaloisGroup (P.under R) P Q G
  have heq : Nat.card {g : G // g • P = σ • P} = Nat.card (stabilizer G P) :=
    Nat.card_congr ((Equiv.mulLeft σ⁻¹).subtypeEquiv fun g ↦ by
      rw [mem_stabilizer_iff, Equiv.coe_mulLeft, mul_smul, inv_smul_eq_iff])
  rw [heq, card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := R) (G := G) P]

/-- **`e * f = |G|` means `G` fixes the prime.** A prime `P` of `S` has
`P.ramificationIdx R * P.inertiaDeg R = |G|` exactly when every element of `G` fixes `P`, since its
decomposition group has order `e * f`. For `P` unramified over `R`, this says that `P` has inertia
degree `|G|` exactly when `G` fixes it. -/
theorem ramificationIdx_mul_inertiaDeg_eq_natCard_iff_forall_smul_eq (P : Ideal S) [P.IsPrime] :
    P.ramificationIdx R * P.inertiaDeg R = Nat.card G ↔ ∀ g : G, g • P = P := by
  have := IsGaloisGroup.finite G R S
  rw [← card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := R) (G := G) P,
    Subgroup.card_eq_iff_eq_top, Subgroup.eq_top_iff']
  simp only [mem_stabilizer_iff]

end DecompositionGroup

/-- The cardinality of the inertia subgroup of `P` is the ramification index of `P` over `R`.
This is `Ideal.card_inertia_eq_ramificationIdxIn` stated with the ramification index of `P`
itself rather than with `Ideal.ramificationIdxIn` of the ideal below it. -/
theorem card_inertia_eq_ramificationIdx (R : Type*) {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Flat R S] (G : Type*)
    [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] (P : Ideal S) [P.IsPrime]
    [Algebra.HasSeparableResidueFieldsAt R S (P.under R)] :
    Nat.card (P.inertia G) = P.ramificationIdx R :=
  have := IsGaloisGroup.finite G R S
  (card_inertia_eq_ramificationIdxIn (G := G) (P.under R) P).trans
    (ramificationIdxIn_eq_ramificationIdx (P.under R) P G)

/-- With separable residue field extensions at `p`, the number of cosets of the inertia
subgroup at `P` in the finite Galois group equals the number of primes above `p` times the
residue degree of `P`.

Adapted from the cardinality formula in Axiom Math's `frobeniusQuotientOrder` in
*DedekindZetaZeroFree*. -/
theorem card_quotient_inertia_eq_ncard_primesOver_mul_inertiaDeg
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal S) [P.IsPrime] (p : Ideal R) [p.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
    [Algebra.HasSeparableResidueFieldsAt R S p] :
    Nat.card (G ⧸ P.inertia G) = (p.primesOver S).ncard * P.inertiaDeg R := by
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := G) p P
  have hi := (P.inertia G).card_eq_card_quotient_mul_card_subgroup
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P.inertia G))
  calc
    _ = Nat.card G := hi.symm
    _ = _ := by simpa only [mul_assoc, mul_comm, mul_left_comm] using h.symm

section Intermediate

open MulAction

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Algebra A C] [IsScalarTower A B C] [IsDomain A] [IsDomain B] [IsDomain C]
  [Module.Finite A C] [Module.Flat A C] [Module.Flat B C]
  {G : Type*} [Group G] [MulSemiringAction G C] [IsGaloisGroup G A C]
  (H : Subgroup G) [IsGaloisGroup H B C]

/-- The index of `H ⊓ K` in `K`, multiplied by the order of `K` viewed as a subgroup of `H`, is the
order of `K`. -/
private theorem relIndex_mul_natCard_subgroupOf (K : Subgroup G) :
    H.relIndex K * Nat.card (K.subgroupOf H) = Nat.card K := by
  rw [← Subgroup.relIndex_mul_card (H := H) (K := K), inf_comm, ← Subgroup.subgroupOf_map_subtype,
    Subgroup.card_map_of_injective H.subtype_injective]

/-- **Decomposition groups and intermediate rings.** Let `G` be a finite Galois group of `C/A` and
`H ≤ G` the Galois group of `C` over an intermediate ring `B`. For a prime `P` of `C` lying over
the prime `u = P ∩ B`, the decomposition group `D_P` meets `H` with index
`[D_P : D_P ∩ H] = e(u/A) * f(u/A)`: by the order formula `|D_P| = e(P/A) * f(P/A)` and the
corresponding one for `D_P ∩ H` over `B`, together with multiplicativity of `e` and `f` in towers.
No separability of the residue field extensions is needed. -/
theorem relIndex_stabilizer_eq_ramificationIdx_mul_inertiaDeg (P : Ideal C) [P.IsPrime] :
    H.relIndex (stabilizer G P) = (P.under B).ramificationIdx A * (P.under B).inertiaDeg A := by
  have : Module.Finite B C := .of_restrictScalars_finite A B C
  have := IsGaloisGroup.finite H B C
  have hG := card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := A) (G := G) P
  have hH := card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := B) (G := H) P
  rw [ramificationIdx_tower (P.under B) P, inertiaDeg_tower (P.under B) P] at hG
  have hH' : Nat.card ((stabilizer G P).subgroupOf H) = P.ramificationIdx B * P.inertiaDeg B := by
    rw [stabilizer_subgroupOf]
    exact hH
  rw [← relIndex_mul_natCard_subgroupOf H, hH'] at hG
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ?_) (hG.trans (by ring))
  rw [← hH]
  exact Nat.card_pos.ne'

/-- **Inertia groups and intermediate rings.** Let `G` be a finite Galois group of `C/A` and
`H ≤ G` the Galois group of `C` over an intermediate ring `B`. For a prime `P` of `C` lying over
the prime `u = P ∩ B`, with separable residue field extensions, the inertia group `I_P` meets `H`
with index `[I_P : I_P ∩ H] = e(u/A)`. -/
theorem relIndex_inertia_eq_ramificationIdx (P : Ideal C) [P.IsPrime]
    [Algebra.HasSeparableResidueFieldsAt A C (P.under A)]
    [Algebra.HasSeparableResidueFieldsAt B C (P.under B)] :
    H.relIndex (P.inertia G) = (P.under B).ramificationIdx A := by
  have : Module.Finite B C := .of_restrictScalars_finite A B C
  have := IsGaloisGroup.finite H B C
  have hG := card_inertia_eq_ramificationIdx A G P
  have hH := card_inertia_eq_ramificationIdx B H P
  rw [ramificationIdx_tower (P.under B) P, ← relIndex_mul_natCard_subgroupOf H,
    AddSubgroup.subgroupOf_inertia, hH] at hG
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ?_) hG
  rw [← hH]
  exact Nat.card_pos.ne'

end Intermediate

section Unramified

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- **Unramifiedness is invariant under algebra automorphisms.** Translating a prime by an
`R`-algebra action automorphism preserves unramifiedness over `R`. -/
@[simp]
theorem isUnramifiedAt_pointwise_smul_iff (Q : Ideal S) [Q.IsPrime] (g : G) :
    Algebra.IsUnramifiedAt R (g • Q) ↔ Algebra.IsUnramifiedAt R Q :=
  (MulSemiringAction.toAlgEquiv R S g).symm.isUnramifiedAt_iff_of_eq_comap
    (pointwise_smul_eq_comap Q)

end Unramified

/-- Unramifiedness at one prime above `p` implies unramifiedness at every prime above `p`
when the Galois group acts transitively on them. -/
theorem isUnramifiedAt_of_isUnramifiedAt_of_isGaloisGroup
    {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (p : Ideal A) (P Q : Ideal B) [P.IsPrime] [P.LiesOver p]
    [Q.IsPrime] [Q.LiesOver p] (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G B] [IsGaloisGroup G A B]
    [Algebra.IsUnramifiedAt A P] : Algebra.IsUnramifiedAt A Q := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_isGaloisGroup p P Q G
  exact (isUnramifiedAt_pointwise_smul_iff P σ).mpr inferInstance

section Inertia

variable {S : Type*} [Ring S] {G : Type*} [Group G] [MulSemiringAction G S]

/-- **Inertia is conjugated by the Galois action.** An element `τ` lies in the inertia subgroup of
the translated ideal `σ • P` exactly when its conjugate `σ⁻¹ τ σ` lies in the inertia subgroup
of `P`. -/
theorem mem_inertia_pointwise_smul_iff {σ τ : G} {P : Ideal S} :
    τ ∈ (σ • P).inertia G ↔ σ⁻¹ * τ * σ ∈ P.inertia G := by
  simp [inertia_smul, Subgroup.map_equiv_eq_comap_symm]

/-- **Translation leaves a normal inertia subgroup unchanged.** This applies in particular to
every inertia subgroup of a commutative group. -/
@[simp]
theorem inertia_pointwise_smul (σ : G) (P : Ideal S) [(P.inertia G).Normal] :
    (σ • P).inertia G = P.inertia G := by
  rw [inertia_smul, Subgroup.Normal.map_conj_eq]

end Inertia

/-- **The primes over a fixed prime share a normal inertia subgroup.** In a Galois extension, if
the inertia subgroup of one prime `P` above `p` is normal (for instance when the Galois group is
commutative), then every prime `Q` above `p` has the same inertia subgroup. -/
theorem inertia_eq_of_liesOver {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) (P Q : Ideal B) [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    [(P.inertia G).Normal] : P.inertia G = Q.inertia G := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_isGaloisGroup p P Q G
  exact (inertia_pointwise_smul σ P).symm

/-- **A normal subgroup containing one inertia subgroup above a prime contains them all.** In a
Galois extension the primes `P` and `Q` above `p` are conjugate, so their inertia subgroups are
conjugate, and a normal subgroup such as the kernel of a character is stable under conjugation. -/
theorem inertia_le_of_liesOver {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) (P Q : Ideal B) [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    {N : Subgroup G} [N.Normal] (h : P.inertia G ≤ N) : Q.inertia G ≤ N := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_isGaloisGroup p P Q G
  rw [inertia_smul, ← Subgroup.Normal.map_conj_eq (H := N) σ]
  exact Subgroup.map_mono h

end Ideal

namespace TauCeti

open NumberField
open scoped NumberField Pointwise

section GalRestrict

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  {A : Type*} [CommRing A] [Algebra A K] [IsFractionRing A K] [Algebra A (𝓞 L)]
  [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] [IsIntegralClosure (𝓞 L) A L]

/-- Restriction to the ring of integers agrees with the canonical automorphism action. -/
theorem coe_galRestrict_eq_toRingHom [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) :
    (galRestrict A K L (𝓞 L) σ : 𝓞 L →+* 𝓞 L) =
      MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) σ := by
  ext1 z
  apply RingOfIntegers.ext
  exact (algebraMap_galRestrict_apply A σ z).trans (algebraMap_smul_eq_apply σ z).symm

/-- The `galRestrict` action on primes above a base ideal agrees with the canonical action on
their underlying ideals. -/
@[simp]
theorem coe_smul_primesOver_ringOfIntegers [FiniteDimensional K L] {p : Ideal A}
    (σ : L ≃ₐ[K] L) (P : p.primesOver (𝓞 L)) :
    (σ • P).val = σ • P.val := by
  rw [Ideal.coe_smul_primesOver_eq_map_galRestrict, Ideal.pointwise_smul_def,
    ← Ideal.map_coe, coe_galRestrict_eq_toRingHom]

/-- On the prime fiber, the `galRestrict` action agrees with the action induced by the
canonical automorphism action on the ring of integers. Open the `PrimesOver` scope to use
this normalization with `simp`. -/
theorem smul_primesOver_galRestrict_eq [FiniteDimensional K L] [SMulCommClass Gal(L/K) A (𝓞 L)]
    {p : Ideal A} (σ : Gal(L/K)) (P : p.primesOver (𝓞 L)) :
    σ • P = (letI : MulAction Gal(L/K) (p.primesOver (𝓞 L)) :=
      Ideal.instMulActionElemPrimesOver
      σ • P) :=
  Subtype.ext (coe_smul_primesOver_ringOfIntegers K L σ P)

scoped[PrimesOver] attribute [simp] TauCeti.smul_primesOver_galRestrict_eq

end GalRestrict

section PrimesOver

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- A prime above a base ideal has the same stabilizer as its underlying ideal. -/
@[simp]
theorem stabilizer_primesOver_ringOfIntegers {p : Ideal (𝓞 K)} (P : p.primesOver (𝓞 L)) :
    MulAction.stabilizer (L ≃ₐ[K] L) P =
      MulAction.stabilizer (L ≃ₐ[K] L) (P : Ideal (𝓞 L)) := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff, ← Subtype.val_inj,
    coe_smul_primesOver_ringOfIntegers]

/-- The Galois group acts transitively on primes above any fixed base ideal. -/
instance isPretransitive_primesOver_ringOfIntegers [IsGalois K L] {p : Ideal (𝓞 K)} :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (p.primesOver (𝓞 L)) where
  exists_smul_eq P Q := by
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P.val Q.val (L ≃ₐ[K] L)
    exact ⟨σ, Subtype.ext ((coe_smul_primesOver_ringOfIntegers K L σ P).trans hσ)⟩

/-- The automorphism action on primes above a set, transported from the primes-over fibres. -/
noncomputable instance primesAboveRingOfIntegersMulAction
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    MulAction (L ≃ₐ[K] L)
      ↥(IsDedekindDomain.HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) :=
  (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).symm.mulAction (L ≃ₐ[K] L)

/-- The canonical primes-above carrier and its fibre reindexing are equivariantly equivalent. -/
@[simp]
theorem sigmaPrimesOverEquivPrimesAbove_smul
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (p : Σ v : S, v.val.asIdeal.primesOver (𝓞 L)) :
    sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S (σ • p) =
      σ • sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S p := by
  -- The transported action applies the inverse reindexing, the fibre action, then reindexing.
  change _ = sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S
    (σ • (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).symm
      (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S p))
  rw [Equiv.symm_apply_apply]

/-- On underlying ideals, the primes-above action is the canonical pointwise ideal action. -/
@[simp]
theorem asIdeal_smul_primesAbove_ringOfIntegers
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (w : ↥(IsDedekindDomain.HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)) :
    (σ • w).val.asIdeal = σ • w.val.asIdeal := by
  obtain ⟨p, rfl⟩ := (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).surjective w
  rw [← sigmaPrimesOverEquivPrimesAbove_smul]
  rcases p with ⟨v, P⟩
  simp only [sigmaPrimesOverEquivPrimesAbove_apply_asIdeal, Sigma.smul_mk,
    coe_smul_primesOver_ringOfIntegers]

end PrimesOver

end TauCeti
