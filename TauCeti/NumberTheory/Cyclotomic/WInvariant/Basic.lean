/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RingTheory.RootsOfUnity.Twist
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.GroupTheory.Torsion.Decomposition
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Torsion

/-!
# The groups `W_i(F)` and the numbers `w_i(F)`

Let `F` be a field, `K` a separable closure of `F` and `i` an integer. The roots of unity of `K`
form the prime-to-characteristic part of `ℚ/ℤ`, noncanonically, and their `i`-th twist
`TauCeti.rootsOfUnityTwist Gal(K/F) K i`, on which `σ` acts as `σ ^ i`, is the Galois module
`ℚ/ℤ(i)`. This file defines

`W_i(F) = H⁰(F, ℚ/ℤ(i))`,

the group `TauCeti.WInvariant F K i` of the roots of unity fixed by `σ ^ i` for all
`σ ∈ Gal(K/F)`, and its order `w_i(F)`, the number `TauCeti.wInvariant F K i`. For `i = 1` they
are the roots of unity of `F` and their number. The numbers `w_i(F)` are the orders of the torsion
subgroups of the odd K-groups of rings of integers in totally imaginary number fields.

The definitions make sense for every field extension `K / F`, and `K` is an explicit argument. In
this way the groups `W_i(E)` of the intermediate fields `E` of `K / F` are all subgroups of the one
group of roots of unity of `K`. The order `w_i(F)` does not depend on the choice of the separable
closure `K`, but an isomorphism between the groups for two separable closures depends on the chosen
isomorphism of the closures.

The group `W_0(F)` consists of all roots of unity of `K`, so it is infinite when `K` is separably
closed, and `w_0(F)` then has the junk value `0`.

## Main definitions

* `TauCeti.WInvariant F K i`: the group `W_i(F)`, as a subgroup of the additively written group of
  roots of unity of `K`.
* `TauCeti.wInvariant F K i`: the order `w_i(F)`, with value `0` when `W_i(F)` is infinite.
* `TauCeti.WInvariant.primary F K i ℓ`: the `ℓ`-primary part of `W_i(F)`.
* `TauCeti.WInvariant.oneEquivRootsOfUnity`: `W_1(F)` is the group of roots of unity of `F`.

## Main results

* `TauCeti.WInvariant.neg_eq`, `TauCeti.WInvariant.zero_eq_top`: `W_{-i}(F) = W_i(F)`, and `W_0(F)`
  is the group of all roots of unity of `K`.
* `TauCeti.WInvariant.mem_iff_forall_cyclotomicCharacter`: the description of the `ℓ`-primary part
  by the `ℓ`-adic cyclotomic character.
* `TauCeti.WInvariant.mem_iff_of_forall_exists_apply_eq_pow`: if `Gal(K/F)` acts on a root of unity
  through the powers of a Frobenius element `ζ ↦ ζ ^ q`, it lies in `W_i(F)` exactly when it is
  killed by `q ^ |i| - 1`.
* `TauCeti.WInvariant.isInternal_primary`: `W_i(F)` is the direct sum of its primary parts.
* `TauCeti.WInvariant.natCard_primary`: the `ℓ`-primary part of a finite `W_i(F)` has order the
  full power of `ℓ` dividing `w_i(F)`.
* `TauCeti.WInvariant.isAddCyclic`: `W_i(F)` is cyclic when it is finite.
* `TauCeti.WInvariant.natCard_torsionBy`: the `n`-torsion of a finite `W_i(F)` has order
  `gcd(n, w_i(F))`.
* `TauCeti.wInvariant_eq_prod_primary`: `w_i(F)` is the product of the orders of the primary parts.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Definitions 1.7 and 2.1 and
  Examples 2.1.1.
-/

public section

namespace TauCeti

variable (F K : Type*) [Field F] [Field K] [Algebra F K] (i : ℤ)

/-- **The group `W_i(F) = H⁰(F, ℚ/ℤ(i))`**, for a separable closure `K` of the field `F`: the
invariants of `Gal(K/F)` in the `i`-th twist of the group of roots of unity of `K`. -/
noncomputable def WInvariant : Submodule ℤ (Additive (CommGroup.torsion Kˣ)) :=
  (rootsOfUnityTwist Gal(K/F) K i).invariants

/-- **The number `w_i(F)`**, the order of `W_i(F)`. It is `0` when `W_i(F)` is infinite. -/
noncomputable def wInvariant : ℕ := Nat.card (WInvariant F K i)

/-- `W_i(F)` is the group of invariants of the `i`-th twist of the group of roots of unity. -/
theorem WInvariant.eq_invariants :
    WInvariant F K i = (rootsOfUnityTwist Gal(K/F) K i).invariants :=
  (rfl)

/-- `w_i(F)` is the cardinality of `W_i(F)`. -/
theorem wInvariant_def : wInvariant F K i = Nat.card (WInvariant F K i) :=
  (rfl)

variable {F K i}

namespace WInvariant

/-- `W_i(F)` consists of the elements of the `i`-th twist fixed by `Gal(K/F)`. -/
theorem mem_iff_forall_rootsOfUnityTwist_apply {x : Additive (CommGroup.torsion Kˣ)} :
    x ∈ WInvariant F K i ↔ ∀ σ, rootsOfUnityTwist Gal(K/F) K i σ x = x := by
  rw [eq_invariants, Representation.mem_invariants]

/-- A root of unity of `K` lies in `W_i(F)` exactly when it is fixed by the `i`-th power of every
automorphism of `K` over `F`. -/
theorem mem_iff {x : Additive (CommGroup.torsion Kˣ)} :
    x ∈ WInvariant F K i ↔ ∀ σ : Gal(K/F), (σ ^ i) ((x.toMul : Kˣ) : K) = ((x.toMul : Kˣ) : K) := by
  simp only [mem_iff_forall_rootsOfUnityTwist_apply, rootsOfUnityTwist_apply_eq_self_iff,
    AlgEquiv.smul_def]

/-- **`W_i(F)` through the cyclotomic character.** Let `K` contain all roots of unity of `ℓ`-power
order. A root of unity killed by `ℓ ^ n` lies in `W_i(F)` exactly when it is fixed by the
multiplication by `χ(σ) ^ i` modulo `ℓ ^ n` for all `σ ∈ Gal(K/F)`, where `χ` is the `ℓ`-adic
cyclotomic character. -/
theorem mem_iff_forall_cyclotomicCharacter (ℓ : ℕ) [Fact ℓ.Prime]
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] {n : ℕ} {x : Additive (CommGroup.torsion Kˣ)}
    (hx : ℓ ^ n • x = 0) :
    x ∈ WInvariant F K i ↔ ∀ σ : Gal(K/F),
      (PadicInt.toZModPow n
        (cyclotomicCharacter K ℓ σ.toRingEquiv ^ i : ℤ_[ℓ]ˣ).val).val • x = x := by
  have hσ (σ : Gal(K/F)) : MulSemiringAction.toRingAut Gal(K/F) K σ = σ.toRingEquiv :=
    RingEquiv.ext fun y ↦ AlgEquiv.smul_def σ y
  simp only [mem_iff_forall_rootsOfUnityTwist_apply, rootsOfUnityTwist_apply_eq_nsmul ℓ hx, hσ]

variable (F K i) in
/-- **`W_{-i}(F) = W_i(F)`** as groups of roots of unity: `σ ^ (-i)` fixes a root of unity exactly
when `σ ^ i` does. -/
@[simp]
theorem neg_eq : WInvariant F K (-i) = WInvariant F K i := by
  ext x
  simp only [mem_iff_forall_rootsOfUnityTwist_apply, rootsOfUnityTwist_neg_apply]
  exact (inv_surjective.forall (p := fun σ ↦ rootsOfUnityTwist Gal(K/F) K i σ x = x)).symm

variable (F K) in
/-- **`W_0(F)` consists of all roots of unity** of `K`. -/
@[simp]
theorem zero_eq_top : WInvariant F K 0 = ⊤ :=
  Representation.invariants_eq_top _

/-- **`W_i(F)` through a Frobenius element.** Let `x` be a root of unity of `K` such that some
automorphism `φ` of `K / F` raises `x` to the `q`-th power and every automorphism raises `x` to a
power of the form `q ^ k`. Then `x` lies in `W_i(F)` exactly when it is killed by `q ^ |i| - 1`. -/
theorem mem_iff_of_forall_exists_apply_eq_pow {q : ℕ} {x : Additive (CommGroup.torsion Kˣ)}
    {φ : Gal(K/F)} (hφ : φ ((x.toMul : Kˣ) : K) = ((x.toMul : Kˣ) : K) ^ q)
    (h : ∀ σ : Gal(K/F), ∃ k : ℕ, σ ((x.toMul : Kˣ) : K) = ((x.toMul : Kˣ) : K) ^ q ^ k) :
    x ∈ WInvariant F K i ↔ (q ^ i.natAbs - 1) • x = 0 := by
  obtain ⟨n, hn, hi⟩ : ∃ n : ℕ, WInvariant F K i = WInvariant F K n ∧ i.natAbs = n := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · exact ⟨n, rfl, by simp⟩
    · exact ⟨n, neg_eq F K n, by simp⟩
  obtain rfl | hq := q.eq_zero_or_pos
  · -- For `q = 0` the automorphism `φ` sends `x` to `1`, so `x` is trivial.
    have hx : x = 0 := by
      ext
      simpa using hφ
    simp [hx]
  rw [hn, hi, sub_nsmul _ (Nat.one_le_pow _ _ hq), one_nsmul, add_neg_eq_zero,
    mem_iff_forall_rootsOfUnityTwist_apply]
  refine ⟨fun hx ↦ ?_, fun hx σ ↦ ?_⟩
  · rw [← rootsOfUnityTwist_natCast_apply_of_smul_eq_pow ((AlgEquiv.smul_def φ _).trans hφ) n]
    exact hx _
  · obtain ⟨k, hk⟩ := h σ
    rw [rootsOfUnityTwist_natCast_apply_of_smul_eq_pow ((AlgEquiv.smul_def σ _).trans hk) n,
      ← pow_mul, mul_comm, pow_mul]
    rw [pow_smul_eq_of_smul_eq (μ := (1 : ℕ)) (by rw [hx, one_nsmul]) k, one_pow, one_nsmul]

/-- `W_i(F) ⊆ W_j(F)` when `i` divides `j`. -/
theorem le_of_dvd {j : ℤ} (h : i ∣ j) : WInvariant F K i ≤ WInvariant F K j := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  rw [mem_iff] at hx ⊢
  intro σ
  rw [mul_comm, zpow_mul]
  exact hx (σ ^ k)

/-- If some positive integer `n` kills `W_i(F)`, then `W_i(F)` is finite: it is contained in the
group of `n`-th roots of unity of `K`. -/
theorem finite_of_forall_nsmul_eq_zero {n : ℕ} [NeZero n]
    (h : ∀ x ∈ WInvariant F K i, n • x = 0) : Finite (WInvariant F K i) := by
  refine .of_injective (fun x ↦ (⟨_, nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1
    (h x x.property)⟩ : rootsOfUnity n K)) fun x y hxy ↦ ?_
  simpa using hxy

/-- `W_i(F)` is cyclic when it is finite. -/
instance isAddCyclic [Finite (WInvariant F K i)] : IsAddCyclic (WInvariant F K i) := by
  rw [← isCyclic_multiplicative_iff]
  let f : Multiplicative (WInvariant F K i) →* K :=
    ((Units.coeHom K).comp (CommGroup.torsion Kˣ).subtype).comp
      (WInvariant F K i).subtype.toAddMonoidHom.toMultiplicativeLeft
  refine isCyclic_of_injective_ringHom f fun x y h ↦ ?_
  ext
  simpa [f] using h

/-- **The `n`-torsion of a finite `W_i(F)` has order `gcd(n, w_i(F))`**, as `W_i(F)` is cyclic. -/
theorem natCard_torsionBy [Finite (WInvariant F K i)] (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (WInvariant F K i) n) = n.gcd (wInvariant F K i) := by
  rw [IsAddCyclic.natCard_torsionBy, wInvariant_def]

section One

variable (F K)

private theorem torsionMap_algebraMap_mem (x : Additive (CommGroup.torsion Fˣ)) :
    (Units.map (algebraMap F K : F →* K)).torsionMap.toAdditive x ∈ WInvariant F K 1 :=
  mem_iff.2 fun σ ↦ by simp

variable [Normal F K]

private theorem bijective_codRestrict_torsionMap_algebraMap :
    Function.Bijective
      ((Units.map (algebraMap F K : F →* K)).torsionMap.toAdditive.codRestrict
        (WInvariant F K 1) (torsionMap_algebraMap_mem F K)) := by
  have hf : Function.Injective (Units.map (algebraMap F K : F →* K)) :=
    Units.map_injective (algebraMap F K).injective
  refine ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
  · ext
    simpa using congrArg
      (fun z : WInvariant F K 1 ↦ (((z : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K)) h
  have hx := CommGroup.isOfFinOrder_coe_torsion (x : Additive (CommGroup.torsion Kˣ)).toMul
  obtain ⟨a, ha⟩ := mem_range_algebraMap_of_isSeparable_of_fixed
    ((Units.isOfFinOrder_val.2 hx).isSeparable F) fun σ ↦ by simpa using mem_iff.1 x.property σ
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact Units.ne_zero _ (ha.symm.trans (map_zero _))
  have hmap : Units.map (algebraMap F K : F →* K) (Units.mk0 a ha0) =
      (x : Additive (CommGroup.torsion Kˣ)).toMul := Units.ext ha
  have hfin : IsOfFinOrder (Units.mk0 a ha0) :=
    hf.isOfFinOrder_iff.1 (hmap ▸ hx)
  refine ⟨Additive.ofMul ⟨_, (CommGroup.mem_torsion _).2 hfin⟩, ?_⟩
  ext
  simpa using ha

/-- **`W_1(F)` is the group of roots of unity of `F`**, for a normal extension `K / F`. -/
noncomputable def oneEquivRootsOfUnity :
    WInvariant F K 1 ≃+ Additive (CommGroup.torsion Fˣ) :=
  (AddEquiv.ofBijective _ (bijective_codRestrict_torsionMap_algebraMap F K)).symm

/-- The element of `W_1(F)` attached to a root of unity of `F` is its image in `K`. -/
@[simp]
theorem coe_oneEquivRootsOfUnity_symm (x : Additive (CommGroup.torsion Fˣ)) :
    ((((oneEquivRootsOfUnity F K).symm x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) =
      algebraMap F K ((x.toMul : Fˣ) : F) := by
  simp [oneEquivRootsOfUnity]

/-- The root of unity of `F` attached to an element of `W_1(F)` has that element as image in
`K`. -/
@[simp]
theorem algebraMap_oneEquivRootsOfUnity (x : WInvariant F K 1) :
    algebraMap F K (((oneEquivRootsOfUnity F K x).toMul : Fˣ) : F) =
      (((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) := by
  rw [← coe_oneEquivRootsOfUnity_symm, AddEquiv.symm_apply_apply]

end One

section Primary

variable (F K i)

/-- The **`ℓ`-primary part** of `W_i(F)`, consisting of the roots of unity in `W_i(F)` of
`ℓ`-power order. When `ℓ` is a prime different from the characteristic of `F` and `K` is separably
closed, this is `H⁰(F, ℚ_ℓ/ℤ_ℓ(i))`. -/
noncomputable def primary (ℓ : ℕ) : Submodule ℤ (WInvariant F K i) :=
  (AddCommGroup.primaryComponent (WInvariant F K i) ℓ).toIntSubmodule

variable {F K i} in
/-- The `ℓ`-primary part consists of the elements killed by a power of `ℓ`. -/
@[simp]
theorem mem_primary_iff {ℓ : ℕ} {x : WInvariant F K i} :
    x ∈ primary F K i ℓ ↔ ∃ n : ℕ, ℓ ^ n • x = 0 :=
  AddCommGroup.mem_primaryComponent

/-- Every element of `W_i(F)` has finite order. -/
theorem isAddTorsion : IsAddTorsion (WInvariant F K i) := fun x ↦ by
  rw [← (WInvariant F K i).subtype_injective.isOfFinAddOrder_iff
    (f := (WInvariant F K i).subtype.toAddMonoidHom), LinearMap.toAddMonoidHom_coe,
    Submodule.subtype_apply, ← ofMul_toMul (x : Additive (CommGroup.torsion Kˣ)),
    isOfFinAddOrder_ofMul_iff, ← (CommGroup.torsion Kˣ).subtype_injective.isOfFinOrder_iff]
  exact CommGroup.isOfFinOrder_coe_torsion _

/-- **`W_i(F)` is the internal direct sum of its primary parts.** -/
theorem isInternal_primary :
    DirectSum.IsInternal fun ℓ : Nat.Primes ↦ primary F K i ℓ :=
  (isAddTorsion F K i).primaryComponent_isInternal

/-- For a prime `ℓ`, the `ℓ`-primary part of `W_i(F)` has order the full power of `ℓ` dividing
`w_i(F)`, when `W_i(F)` is finite. -/
theorem natCard_primary [Finite (WInvariant F K i)] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (primary F K i ℓ) = ℓ ^ (wInvariant F K i).factorization ℓ :=
  AddCommGroup.natCard_primaryComponent _ hℓ

/-- The number `w_i(F)` and the order of the `ℓ`-primary part of `W_i(F)` have the same greatest
common divisor with a power of `ℓ`, when `W_i(F)` is finite: both are the number of elements of
`W_i(F)` killed by that power. -/
theorem gcd_pow_natCard_primary [Finite (WInvariant F K i)] (ℓ m : ℕ) :
    (ℓ ^ m).gcd (Nat.card (primary F K i ℓ)) = (ℓ ^ m).gcd (wInvariant F K i) := by
  have : IsAddCyclic (primary F K i ℓ) :=
    isAddCyclic_of_injective (primary F K i ℓ).subtype.toAddMonoidHom Subtype.val_injective
  rw [← natCard_torsionBy, ← IsAddCyclic.natCard_torsionBy]
  have hmem (x : WInvariant F K i) :
      x ∈ Submodule.torsionBy ℤ (WInvariant F K i) (ℓ ^ m : ℕ) ↔ ℓ ^ m • x = 0 := by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  refine Nat.card_congr
    { toFun x := ⟨x.val, (hmem _).2 ?_⟩
      invFun y := ⟨⟨y, mem_primary_iff.2 ⟨m, (hmem _).1 y.property⟩⟩, ?_⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  · have hx := (Submodule.mem_torsionBy_iff _ _).1 x.property
    rw [natCast_zsmul] at hx
    exact congrArg Subtype.val hx
  · rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    exact Subtype.ext ((hmem _).1 y.property)

/-- In characteristic `ℓ` there are no nontrivial roots of unity of `ℓ`-power order, so the
`ℓ`-primary part of `W_i(F)` is trivial. -/
theorem primary_eq_bot (ℓ : ℕ) [ExpChar K ℓ] : primary F K i ℓ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := mem_primary_iff.1 hx
  have h : ((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) ∈ rootsOfUnity (ℓ ^ n) K :=
    nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1 (by simpa using congrArg Subtype.val hn)
  have h1 := congrArg Subtype.val <|
    (subsingleton_rootsOfUnity_prime_pow (R := K) ℓ n).elim ⟨_, h⟩ 1
  ext
  simpa using h1

end Primary

end WInvariant

variable (F K i)

/-- `w_{-i}(F) = w_i(F)`. -/
@[simp]
theorem wInvariant_neg : wInvariant F K (-i) = wInvariant F K i := by
  rw [wInvariant_def, WInvariant.neg_eq, wInvariant_def]

/-- **`w_i(F)` is the product of the orders of the primary parts** of `W_i(F)`, when `W_i(F)` is
finite. -/
theorem wInvariant_eq_prod_primary [Finite (WInvariant F K i)] :
    wInvariant F K i =
      ∏ ℓ ∈ (wInvariant F K i).primeFactors, Nat.card (WInvariant.primary F K i ℓ) := by
  refine (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').trans ?_
  exact Finset.prod_congr rfl fun ℓ hℓ ↦
    (WInvariant.natCard_primary F K i (Nat.prime_of_mem_primeFactors hℓ)).symm

variable {F K i} in
/-- **`w_i(F)` from finitely many primary parts.** When `W_i(F)` is finite, `w_i(F)` is the product
of the orders of the `ℓ`-primary parts over any finite set `S` of primes containing all `ℓ` with
nontrivial `ℓ`-primary part. -/
theorem wInvariant_eq_prod_primary_of_forall_notMem [Finite (WInvariant F K i)] {S : Finset ℕ}
    (hS : ∀ ℓ ∈ S, ℓ.Prime) (h : ∀ ℓ, ℓ.Prime → ℓ ∉ S → WInvariant.primary F K i ℓ = ⊥) :
    wInvariant F K i = ∏ ℓ ∈ S, Nat.card (WInvariant.primary F K i ℓ) := by
  rw [wInvariant_eq_prod_primary]
  refine Finset.prod_subset (fun ℓ hℓ ↦ ?_) fun ℓ hℓ hn ↦ ?_
  · -- For a prime divisor `ℓ` of `w_i(F)`, the `ℓ`-primary part is not trivial.
    have hp := Nat.prime_of_mem_primeFactors hℓ
    by_contra hn
    have hcard := WInvariant.natCard_primary F K i hp
    rw [h ℓ hp hn, Nat.card_unique, eq_comm, Nat.pow_eq_one] at hcard
    exact hcard.elim hp.ne_one (Finsupp.mem_support_iff.1 (by simpa using hℓ))
  · rw [WInvariant.natCard_primary F K i (hS ℓ hℓ),
      Finsupp.notMem_support_iff.1 (by simpa using hn), pow_zero]

end TauCeti
