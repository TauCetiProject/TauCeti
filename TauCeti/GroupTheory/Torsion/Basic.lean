/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The torsion subgroup under a product decomposition

Let `A` be an abelian group isomorphic to `Multiplicative (M × T)`, where `M` is a torsion-free
additive group and `T` is a torsion additive group. Then the torsion subgroup of `A` is exactly the
preimage of the factor `T`, and the quotient `A ⧸ torsion A` is identified with `M`.
The torsion-factor identification needs only additive monoid structures on the factors; the
quotient construction additionally uses an additive group structure on `M`.

These are the statements behind the uniqueness clauses of the structure theorems for finitely
generated abelian groups and for topologically finitely generated abelian pro-`p` groups: in a
decomposition `A ≅ M × T` of this shape the factor `T` is the torsion subgroup and `M` is the
torsion-free quotient, so both are determined by `A` up to isomorphism. The topological version
of the quotient identification is `TauCeti.quotientTorsionContinuousMulEquiv` in
`TauCeti.Topology.Algebra.Group.Torsion`.

## Main definitions

* `TauCeti.subsingleton_of_mulEquiv`: if `A` is torsion-free, the factor `T` is trivial (this
  needs no torsion-freeness hypothesis on `M`).
* `TauCeti.mem_torsion_iff_of_mulEquiv`: an element is torsion exactly when its `M`-coordinate
  vanishes.
* `TauCeti.torsionMulEquiv`: the torsion subgroup of `A` is isomorphic to `T`.
* `TauCeti.natCard_torsion_of_mulEquiv`, `TauCeti.finite_torsion_of_mulEquiv`,
  `TauCeti.isCyclic_torsion_of_mulEquiv`: the torsion subgroup of `A` has the cardinality of `T`,
  and it is finite, respectively cyclic, when `T` is.
* `TauCeti.torsionFactorAddEquiv`: two decompositions of `A` have isomorphic torsion factors.
* `TauCeti.quotientTorsionMulEquiv`: the quotient of `A` by its torsion subgroup is isomorphic to
  `M`.
-/

/-!
# `p`-primary torsion abelian groups

An additive commutative group `M` is `p`-primary torsion when every element is annihilated by
some power of `p`: this is Mathlib's `IsAddPGroup p M`, and it says that Mathlib's `p`-primary
component `AddCommGroup.primaryComponent M p` is all of `M`. It is the class of coefficient
modules that cohomological dimension at `p` is tested on.

Unlike a bound on the exponent, the condition is elementwise: for prime `p`,
`⨁ₖ ZMod (p ^ k)` is `p`-primary torsion but is killed by no single power of `p`.

## Main results

* `TauCeti.isAddPGroup_iff_primaryComponent_eq_top`: `M` is `p`-primary torsion exactly when its
  `p`-primary component is all of `M`.
* `TauCeti.primaryComponent_eq_bot_of_injective_nsmul`: injective multiplication by `p`
  makes the `p`-primary component trivial.
* `AddEquiv.primaryComponent_eq_bot_iff`: an additive equivalence preserves the triviality of
  the `p`-primary component.
* `IsAddPGroup.isAddTorsion`: a `p`-primary torsion group is torsion when `p ≠ 0`.
* `IsAddTorsion.of_natCast_eq_zero`: a semiring in which a positive integer maps to `0` has
  torsion underlying additive monoid.
* `TauCeti.AddCommGroup.prime_dvd_natCard_torsion_iff`: a prime `p` divides the order of a finite
  torsion subgroup exactly when some nonzero element is killed by `p`.
-/

public section

/-- The additive subgroup and additive submonoid primary components agree after forgetting
additive inverses. -/
@[simp]
theorem AddCommGroup.primaryComponent_toAddSubmonoid {G : Type*} [AddCommGroup G] (p : ℕ) :
    (AddCommGroup.primaryComponent G p).toAddSubmonoid = AddCommMonoid.primaryComponent G p :=
  (rfl)

namespace TauCeti

/-- The multiplicative type tag of an additive monoid is torsion if and only if the original
additive monoid is torsion. -/
@[simp]
theorem isMulTorsion_multiplicative_iff {A : Type*} [AddMonoid A] :
    IsMulTorsion (Multiplicative A) ↔ IsAddTorsion A :=
  ⟨fun h a ↦ isOfFinOrder_ofAdd_iff.mp (h (.ofAdd a)),
    fun h g ↦ (isOfFinOrder_ofAdd_iff (α := A)).mpr (h g.toAdd)⟩

/-- The additive type tag of a monoid is torsion if and only if the original monoid is torsion. -/
@[simp]
theorem isAddTorsion_additive_iff {A : Type*} [Monoid A] :
    IsAddTorsion (Additive A) ↔ IsMulTorsion A :=
  ⟨fun h a ↦ isOfFinAddOrder_ofMul_iff.mp (h (.ofMul a)),
    fun h g ↦ (isOfFinAddOrder_ofMul_iff (G := A)).mpr (h g.toMul)⟩

open CommGroup (torsion)
open Multiplicative

variable {A M T : Type*}

section Monoid

variable [AddMonoid M] [AddMonoid T]

/-- Under an isomorphism `A ≃* Multiplicative (M × T)` with `T` torsion, if `A` is torsion-free
then the factor `T` is trivial: every element of `T` embeds as a torsion element of `A`. -/
theorem subsingleton_of_mulEquiv [Monoid A] [IsMulTorsionFree A] (hT : IsAddTorsion T)
    (e : A ≃* Multiplicative (M × T)) : Subsingleton T :=
  subsingleton_of_forall_eq 0 fun t ↦ by
    have h := e.symm.toMonoidHom.isOfFinOrder
      (isOfFinOrder_ofAdd_iff.2 ((IsOfFinAddOrder.zero (G := M)).prod_mk (hT t)))
    simpa using (isOfFinOrder_iff_eq_one _).1 h

variable [CommGroup A] [IsAddTorsionFree M]

/-- Under an isomorphism `A ≃* Multiplicative (M × T)` with `M` torsion-free and `T` torsion, an
element of `A` is torsion exactly when its `M`-coordinate vanishes. -/
theorem mem_torsion_iff_of_mulEquiv (hT : IsAddTorsion T) (e : A ≃* Multiplicative (M × T))
    {x : A} : x ∈ torsion A ↔ (e x).toAdd.1 = 0 := by
  rw [CommGroup.mem_torsion, ← e.injective.isOfFinOrder_iff (f := e.toMonoidHom),
    MulEquiv.coe_toMonoidHom, ← ofAdd_toAdd (e x), isOfFinOrder_ofAdd_iff]
  simp [IsOfFinAddOrder.prod_iff, isOfFinAddOrder_iff_eq_zero, hT (e x).toAdd.2]

/-- Under an isomorphism `A ≃* Multiplicative (M × T)` with `M` torsion-free and `T` torsion, the
torsion subgroup of `A` is the factor `T`. -/
def torsionMulEquiv (hT : IsAddTorsion T) (e : A ≃* Multiplicative (M × T)) :
    torsion A ≃* Multiplicative T where
  toFun x := ofAdd (e x).toAdd.2
  invFun t := ⟨e.symm (ofAdd (0, t.toAdd)), (mem_torsion_iff_of_mulEquiv hT e).2 (by simp)⟩
  left_inv x :=
    Subtype.ext (e.symm_apply_eq.2 (Multiplicative.ext
      (Prod.ext ((mem_torsion_iff_of_mulEquiv hT e).1 x.property).symm rfl)))
  right_inv t := by simp
  map_mul' x y := by simp

@[simp]
theorem torsionMulEquiv_apply (hT : IsAddTorsion T) (e : A ≃* Multiplicative (M × T))
    (x : torsion A) : torsionMulEquiv hT e x = ofAdd (e x).toAdd.2 :=
  (rfl)

@[simp]
theorem coe_torsionMulEquiv_symm_apply (hT : IsAddTorsion T) (e : A ≃* Multiplicative (M × T))
    (t : Multiplicative T) : ((torsionMulEquiv hT e).symm t : A) = e.symm (ofAdd (0, t.toAdd)) :=
  (rfl)

/-- Two decompositions of `A` as torsion-free times torsion have isomorphic torsion factors: both
are the torsion subgroup of `A`. -/
def torsionFactorAddEquiv {M' T' : Type*} [AddMonoid M'] [IsAddTorsionFree M']
    [AddMonoid T'] (hT : IsAddTorsion T) (hT' : IsAddTorsion T')
    (e : A ≃* Multiplicative (M × T)) (e' : A ≃* Multiplicative (M' × T')) : T ≃+ T' :=
  AddEquiv.toMultiplicative.symm ((torsionMulEquiv hT e).symm.trans (torsionMulEquiv hT' e'))

@[simp]
theorem torsionFactorAddEquiv_apply {M' T' : Type*} [AddMonoid M'] [IsAddTorsionFree M']
    [AddMonoid T'] (hT : IsAddTorsion T) (hT' : IsAddTorsion T')
    (e : A ≃* Multiplicative (M × T)) (e' : A ≃* Multiplicative (M' × T')) (t : T) :
    torsionFactorAddEquiv hT hT' e e' t = (e' (e.symm (ofAdd (0, t)))).toAdd.2 :=
  (rfl)

@[simp]
theorem torsionFactorAddEquiv_symm_apply {M' T' : Type*} [AddMonoid M'] [IsAddTorsionFree M']
    [AddMonoid T'] (hT : IsAddTorsion T) (hT' : IsAddTorsion T')
    (e : A ≃* Multiplicative (M × T)) (e' : A ≃* Multiplicative (M' × T')) (t' : T') :
    (torsionFactorAddEquiv hT hT' e e').symm t' = (e (e'.symm (ofAdd (0, t')))).toAdd.2 :=
  (rfl)

/-- Under an isomorphism `A ≃* Multiplicative (M × T)` with `M` torsion-free and `T` torsion, the
torsion subgroup of `A` has the cardinality of `T`. -/
theorem natCard_torsion_of_mulEquiv (hT : IsAddTorsion T) (e : A ≃* Multiplicative (M × T)) :
    Nat.card (torsion A) = Nat.card T := by
  rw [Nat.card_congr (torsionMulEquiv hT e).toEquiv, Nat.card_congr toAdd]

end Monoid

section AddGroup

variable [CommGroup A] [AddMonoid M] [AddGroup T] [IsAddTorsionFree M]

/-- Under an isomorphism `A ≃* Multiplicative (M × T)` with `M` torsion-free and `T` finite, the
torsion subgroup of `A` is finite. -/
theorem finite_torsion_of_mulEquiv [Finite T] (e : A ≃* Multiplicative (M × T)) :
    Finite (torsion A) :=
  Finite.of_equiv _ (torsionMulEquiv isAddTorsion_of_finite e).symm.toEquiv

/-- Under an isomorphism `A ≃* Multiplicative (M × T)` with `M` torsion-free and `T` cyclic, the
torsion subgroup of `A` is cyclic. -/
theorem isCyclic_torsion_of_mulEquiv [IsAddCyclic T] (e : A ≃* Multiplicative (M × T)) :
    IsCyclic (torsion A) := by
  refine isCyclic_of_injective
    (G' := Multiplicative T)
    { toFun := fun x ↦ ofAdd (e x).toAdd.2
      map_one' := by simp
      map_mul' := fun x y ↦ by simp } fun x y hxy ↦ ?_
  have hfst (z : torsion A) : (e z).toAdd.1 = 0 := by
    have h := e.toMonoidHom.isOfFinOrder ((CommGroup.mem_torsion _).1 z.property)
    rw [MulEquiv.coe_toMonoidHom, ← ofAdd_toAdd (e z), isOfFinOrder_ofAdd_iff] at h
    exact (isOfFinAddOrder_iff_eq_zero _).1 (by simpa using h.fst)
  refine Subtype.ext (e.injective (Multiplicative.ext (Prod.ext ?_ ?_)))
  · rw [hfst x, hfst y]
  · simpa using hxy

end AddGroup

section Quotient

variable [CommGroup A] [AddGroup M] [AddMonoid T] [IsAddTorsionFree M]

/-- Under an isomorphism `A ≃* Multiplicative (M × T)` with `M` torsion-free and `T` torsion, the
quotient of `A` by its torsion subgroup is the factor `M`. -/
noncomputable def quotientTorsionMulEquiv (hT : IsAddTorsion T)
    (e : A ≃* Multiplicative (M × T)) : A ⧸ torsion A ≃* Multiplicative M :=
  QuotientGroup.liftEquiv (torsion A)
    (φ := (AddMonoidHom.fst M T).toMultiplicative.comp e.toMonoidHom)
    (fun v ↦ ⟨e.symm (ofAdd (v.toAdd, 0)), by simp [AddMonoidHom.coe_toMultiplicative]⟩)
    (by
      ext x
      rw [MonoidHom.mem_ker, mem_torsion_iff_of_mulEquiv hT e]
      simp)

@[simp]
theorem quotientTorsionMulEquiv_mk (hT : IsAddTorsion T) (e : A ≃* Multiplicative (M × T))
    (x : A) : quotientTorsionMulEquiv hT e (x : A ⧸ torsion A) = ofAdd (e x).toAdd.1 :=
  (rfl)

@[simp]
theorem quotientTorsionMulEquiv_symm_apply (hT : IsAddTorsion T) (e : A ≃* Multiplicative (M × T))
    (v : Multiplicative M) :
    (quotientTorsionMulEquiv hT e).symm v = ((e.symm (ofAdd (v.toAdd, 0)) : A) : A ⧸ torsion A) :=
  (quotientTorsionMulEquiv hT e).injective (by simp)

end Quotient

variable {p : ℕ} {M : Type*} [AddCommGroup M]

/-- A group is `p`-primary torsion exactly when its `p`-primary component is everything. -/
theorem isAddPGroup_iff_primaryComponent_eq_top :
    IsAddPGroup p M ↔ AddCommGroup.primaryComponent M p = ⊤ :=
  (AddSubgroup.eq_top_iff' (AddCommGroup.primaryComponent M p)).symm

/-- If multiplication by `p` is injective, the `p`-primary component is trivial. -/
theorem primaryComponent_eq_bot_of_injective_nsmul
    (hp : Function.Injective fun x : M => p • x) :
    AddCommGroup.primaryComponent M p = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.mp hx
  have hpPow : Function.Injective fun y : M => p ^ m • y := by
    rw [← smul_iterate]
    exact hp.iterate m
  exact hpPow (by simpa using hm)

/-- An additive equivalence preserves the triviality of the `p`-primary component: the
`p`-primary component of `M` is trivial exactly when that of `N` is. -/
theorem _root_.AddEquiv.primaryComponent_eq_bot_iff {N : Type*} [AddCommGroup N] (e : M ≃+ N) :
    AddCommGroup.primaryComponent M p = ⊥ ↔ AddCommGroup.primaryComponent N p = ⊥ := by
  simp only [AddSubgroup.eq_bot_iff_forall, AddCommGroup.mem_primaryComponent, e.surjective.forall,
    ← map_nsmul, map_eq_zero_iff e e.injective]

/-- A `p`-primary torsion group is torsion, for `p ≠ 0`: the power of `p` killing an element is a
positive natural number. The hypothesis is used, since `0 ^ k • m = 0` holds for `k = 1` and
every `m`. -/
theorem _root_.IsAddPGroup.isAddTorsion {M : Type*} [AddGroup M] (h : IsAddPGroup p M)
    (hp : p ≠ 0) : IsAddTorsion M := fun m ↦ h.isOfFinAddOrder hp m

/-- A semiring in which a positive integer `p` maps to `0` has torsion underlying additive monoid:
every element is killed by `p`. -/
theorem _root_.IsAddTorsion.of_natCast_eq_zero {S : Type*} [NonAssocSemiring S] (hp : 0 < p)
    (h : (p : S) = 0) : IsAddTorsion S :=
  fun z ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp, by rw [nsmul_eq_mul, h, zero_mul]⟩

/-- **Cauchy's theorem for the torsion subgroup.** For a prime `p` and an abelian group whose
torsion subgroup is finite, `p` divides the order of the torsion subgroup exactly when some
nonzero element is killed by `p`. -/
theorem AddCommGroup.prime_dvd_natCard_torsion_iff [Finite (AddCommGroup.torsion M)]
    (hp : p.Prime) : p ∣ Nat.card (AddCommGroup.torsion M) ↔ ∃ g : M, g ≠ 0 ∧ p • g = 0 := by
  have := Fact.mk hp
  refine ⟨fun hdvd ↦ ?_, fun ⟨g, hg0, hg⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
    rw [← AddSubgroup.addOrderOf_coe] at hx
    refine ⟨x, fun hx0 ↦ ?_, hx ▸ addOrderOf_nsmul_eq_zero _⟩
    rw [hx0, addOrderOf_zero] at hx
    exact hp.one_lt.ne hx
  · let x : AddCommGroup.torsion M := ⟨g, (AddCommGroup.mem_torsion g).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp.pos, hg⟩)⟩
    have hx : addOrderOf x = p := by
      rw [AddSubgroup.addOrderOf_mk]
      exact addOrderOf_eq_prime hg hg0
    exact hx ▸ addOrderOf_dvd_natCard x

end TauCeti

/-!
# Elements of prime order in torsion groups

* `IsMulTorsion.exists_prime_orderOf_mem`: a nontrivial subgroup of a torsion group contains an
  element of prime order.
* `IsMulTorsion.subsingleton_of_forall_primaryComponent_eq_bot`: a torsion commutative group with
  trivial `p`-primary component for every prime `p` is trivial.
* `MonoidHom.injective_domRestrict_of_isMulTorsion`: a homomorphism with torsion-free kernel is
  injective on every torsion subgroup, in particular on every finite subgroup.

# Powers modulo the torsion subgroup

* `CommGroup.mk_torsion_pow_eq_one_iff`: a nontrivial power of the class of `x` modulo the torsion
  subgroup is trivial exactly when `x` has finite order.
-/

/-- For `n ≠ 0`, the `n`-th power of the class of `x` modulo the torsion subgroup is trivial exactly
when `x` has finite order. -/
@[to_additive /-- For `n ≠ 0`, the `n`-fold multiple of the class of `x` modulo the torsion subgroup
is zero exactly when `x` has finite order. -/]
theorem CommGroup.mk_torsion_pow_eq_one_iff {G : Type*} [CommGroup G] {n : ℕ} (hn : n ≠ 0) {x : G} :
    (x : G ⧸ CommGroup.torsion G) ^ n = 1 ↔ IsOfFinOrder x := by
  rw [pow_eq_one_iff_left hn, QuotientGroup.eq_one_iff, CommGroup.mem_torsion]

section PrimeOrder

variable {G : Type*} [Group G]

/-- **Elements of prime order in a nontrivial subgroup.** A nontrivial subgroup of a torsion group
contains an element of prime order: if `g ≠ 1` has order `n` and the prime `p` divides `n`, then
`g ^ (n / p)` has order `p`. For a finite group this is a weak form of Cauchy's theorem. -/
@[to_additive /-- **Elements of prime order in a nontrivial additive subgroup.** A nontrivial
additive subgroup of a torsion additive group contains an element of prime order. -/]
theorem IsMulTorsion.exists_prime_orderOf_mem (hG : IsMulTorsion G) {H : Subgroup G}
    (hH : H ≠ ⊥) : ∃ g ∈ H, (orderOf g).Prime := by
  obtain ⟨g, hgH, hg⟩ := H.bot_or_exists_ne_one.resolve_left hH
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.mpr hg)
  refine ⟨g ^ (orderOf g / p), H.pow_mem hgH _, ?_⟩
  rwa [orderOf_pow_orderOf_div (hG g).orderOf_pos.ne' hpg]

/-- **Primary components detect a torsion group.** A torsion commutative group is trivial if its
`p`-primary component is trivial for every prime `p`. -/
@[to_additive /-- **Primary components detect a torsion group.** A torsion additive commutative
group is trivial if its `p`-primary component is trivial for every prime `p`. -/]
theorem IsMulTorsion.subsingleton_of_forall_primaryComponent_eq_bot {A : Type*} [CommGroup A]
    (hA : IsMulTorsion A) (h : ∀ p : ℕ, p.Prime → CommGroup.primaryComponent A p = ⊥) :
    Subsingleton A := by
  by_contra hne
  have := not_subsingleton_iff_nontrivial.1 hne
  obtain ⟨g, -, hg⟩ := hA.exists_prime_orderOf_mem (H := ⊤) top_ne_bot
  have hmem : g ∈ CommGroup.primaryComponent A (orderOf g) :=
    CommGroup.mem_primaryComponent.2 ⟨1, by rw [pow_one, pow_orderOf_eq_one]⟩
  rw [h _ hg, Subgroup.mem_bot] at hmem
  exact hg.ne_one (orderOf_eq_one_iff.2 hmem)

/-- **Injectivity on torsion subgroups.** A group homomorphism whose kernel is torsion-free is
injective on every torsion subgroup: two elements with the same image differ by an element of the
kernel, which has finite order when the subgroup is torsion. -/
@[to_additive /-- An additive group homomorphism whose kernel is torsion-free is injective on
every torsion subgroup. -/]
theorem MonoidHom.injective_domRestrict_of_isMulTorsion {H : Type*} [Group H] (f : G →* H)
    [IsMulTorsionFree f.ker] {K : Subgroup G} (hK : IsMulTorsion K) :
    Function.Injective (f.domRestrict K) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  have hker : (x : G) ∈ f.ker := f.mem_ker.mpr (by simpa using hx)
  have hfin : IsOfFinOrder (⟨x, hker⟩ : f.ker) :=
    Submonoid.isOfFinOrder_coe.1 (Submonoid.isOfFinOrder_coe.2 (hK x) : IsOfFinOrder (x : G))
  have h1 : (x : G) = 1 := congrArg Subtype.val hfin.eq_one'
  exact Subtype.ext h1

end PrimeOrder

/-- Reindexing a family preserves uniqueness and existence of a decomposition into a torsion
factor and a product of integral powers. The exponents follow the same reindexing as the family. -/
theorem Equiv.existsUnique_eq_torsion_mul_prod_zpow {G : Type*} [CommGroup G]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {ε : κ → G} {x : G}
    (h : ∃! ζa : CommGroup.torsion G × (κ → ℤ),
      x = ζa.1 * ∏ j, ε j ^ ζa.2 j) :
    ∃! ζa : CommGroup.torsion G × (ι → ℤ),
      x = ζa.1 * ∏ i, ε (e i) ^ ζa.2 i := by
  let E := Equiv.prodCongr (Equiv.refl (CommGroup.torsion G))
    (e.symm.arrowCongr (Equiv.refl ℤ))
  refine (E.existsUnique_congr ?_).mp h
  rintro ⟨ζ, a⟩
  simp [E, e.prod_comp (fun j ↦ ε j ^ a j)]
