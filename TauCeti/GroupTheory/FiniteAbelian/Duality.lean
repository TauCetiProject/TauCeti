/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Filtration
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.GroupTheory.Coset.Fiber

/-!
# The character group of a finite group is the dual of its abelianization

A linear character of a group `G`, a homomorphism `G →* Mˣ` into the units of a commutative
monoid, kills every commutator, so it factors uniquely through the abelianization. Mathlib's
`Group.Abelianization.lift` is that bijection, and Mathlib's
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` counts the characters of a finite *commutative*
group. Composing the two counts the characters of an arbitrary finite group:

`Nat.card (G →* Mˣ) = Nat.card (Group.Abelianization G)`.

The hypothesis is the one Mathlib's counting theorem carries, asked of the abelianization rather
than of `G`: writing `n` for `Monoid.exponent (Group.Abelianization G)`, `HasEnoughRootsOfUnity M n`
asks
that `M` contain a primitive `n`-th root of unity and that the `n`-th roots of unity in `M` form a
cyclic group. An algebraically closed field of characteristic zero satisfies it for every `n`. It is
a sufficient condition, not one shown here to be necessary, but some hypothesis on `M` is needed:
a character group can collapse for want of roots of unity — over `ℝ` the group `ZMod 3` has only the
trivial character, while its abelianization is itself — and it can also grow, since over `ℝ × ℝ`
the group `ZMod 2` has four characters rather than two.

In particular a finite group has a nontrivial linear character exactly when it is not perfect, and
a perfect group has none at all; the count is what turns a computation of the abelianization into a
complete list of linear characters.

## Main statements

* `TauCeti.card_monoidHom_eq_card_abelianization`: **the linear characters of a finite group are
  counted by its abelianization.**
* `CommGroup.exists_notMem_range_powMonoidHom`: an element of a finitely generated commutative group
  whose order is a multiple of `q ≠ 1`, for example `0`, is not a `q ^ n`-th power for some `n`.
* `CommGroup.exists_apply_ne_one_and_orderOf_ne_zero`: for a finitely generated
  commutative group and an algebraically closed field `M`, the characters of finite order invertible
  in `M` separate from `1` the elements `a ≠ 1` whose order, if finite, is invertible in `M`.
* `CommGroup.card_monoidHom_le_ker`, `CommGroup.card_monoidHom_not_le_ker`: for a finite
  commutative group `G` and a subgroup `H`, the characters of `G` that are trivial on `H` are
  `#(G ⧸ H)` in number, since they are the characters of `G ⧸ H` (Mathlib's
  `CommGroup.card_domRestrictHom_ker`), and those nontrivial on `H` are `#G - #(G ⧸ H)`.
* `CommGroup.nonempty_subgroupOrderIsoSubgroupMonoidHom_mulEquiv_quotient`,
  `CommGroup.nonempty_quotient_subgroupOrderIsoSubgroupMonoidHom_mulEquiv`: for a subgroup `H` of
  a finite commutative group `G`, the characters trivial on `H` form a group isomorphic to
  `G ⧸ H`, and the character group of `G` modulo them is isomorphic to `H`. Mathlib's
  `CommGroup.subgroupOrderIsoSubgroupMonoidHom` therefore exchanges the isomorphism types of
  subgroup and quotient.
* `CommGroup.finsum_domRestrictHom`: for a subgroup `H` of a finite commutative group `G`, a
  function of the restriction to `H`, summed over the characters of `G`, is `#(G ⧸ H)` times its
  sum over the characters of `H`.
* `MonoidHom.exists_comp_eq_iff_ker_le_ker`: a character extends along a homomorphism into a
  finite commutative group exactly when it kills the kernel of that homomorphism. This is
  Mathlib's `MonoidHom.domRestrict_surjective` applied to the range of the homomorphism.
* `MonoidHom.dual_ker_eq_zpowers`: the characters of a finite commutative group trivial on
  `ker ψ` are exactly the powers of `ψ`.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Chapter 2, where the
  linear characters of `G` are identified with the characters of `G / G'`.
-/

public section

namespace TauCeti

/-- **The linear characters of a finite group are counted by its abelianization.** Every
homomorphism `G →* Mˣ` factors uniquely through `Group.Abelianization G`, and the characters of a
finite
commutative group with enough roots of unity in `M` are as many as its elements. -/
theorem card_monoidHom_eq_card_abelianization (G M : Type*) [Group G] [Finite G] [CommMonoid M]
    [HasEnoughRootsOfUnity M (Monoid.exponent (Group.Abelianization G))] :
    Nat.card (G →* Mˣ) = Nat.card (Group.Abelianization G) := by
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Group.Abelianization G) M]
  exact Nat.card_congr Group.Abelianization.lift

end TauCeti

/-- **Elements that are not divisible by all powers of `q`.** Let `G` be a finitely generated
commutative group and let `q ≠ 1` divide the order of `a`, for example `a` of infinite order (then
`orderOf a = 0`). Then `a` is not a `q ^ n`-th power for some `n`. -/
theorem CommGroup.exists_notMem_range_powMonoidHom {G : Type*} [CommGroup G] [IsMulFG G] {a : G}
    {q : ℕ} (hq : q ≠ 1) (hqa : q ∣ orderOf a) :
    ∃ n : ℕ, a ∉ (powMonoidHom (q ^ n) : G →* G).range := by
  by_contra! hall
  -- By Krull's intersection theorem, `a` is fixed by a multiple of `q`.
  obtain ⟨⟨r, hr⟩, hra⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (R := ℤ) (M := Additive G)
    (Ideal.span {(q : ℤ)}) (Additive.ofMul a)).1 <| (Submodule.mem_iInf _).2 fun i ↦ by
      obtain ⟨b, hb⟩ := hall i
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      exact ⟨Additive.ofMul b, trivial, by
        rw [← hb, DistribSMul.toLinearMap_apply, ← Nat.cast_pow, natCast_zsmul,
          powMonoidHom_apply, ofMul_pow]⟩
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.1 hr
  have h1 : a ^ ((q : ℤ) * m - 1) = 1 := by
    rw [zpow_sub_one, mul_inv_eq_one]
    exact congrArg Additive.toMul hra
  have h2 := (Int.natCast_dvd_natCast.2 hqa).trans (orderOf_dvd_iff_zpow_eq_one.2 h1)
  have h3 : (q : ℤ) ∣ 1 := by simpa using (dvd_mul_right (q : ℤ) m).sub h2
  exact hq (Nat.dvd_one.1 (by exact_mod_cast h3))

/-- **Characters of finite invertible order separate from `1` the elements whose order, if finite,
is invertible.** Let `G` be a finitely generated commutative group, let `M` be an algebraically
closed field and let `a ≠ 1`. If the order of `a` is finite, assume that it is invertible in `M`.
Then there is a homomorphism `φ : G →* Mˣ` of finite order invertible in `M` such that `φ a ≠ 1`. -/
theorem CommGroup.exists_apply_ne_one_and_orderOf_ne_zero {G : Type*} [CommGroup G] [IsMulFG G]
    (M : Type*) [Field M] [IsAlgClosed M] {a : G} (ha : a ≠ 1)
    (hM : orderOf a ≠ 0 → (orderOf a : M) ≠ 0) :
    ∃ φ : G →* Mˣ, (orderOf φ : M) ≠ 0 ∧ φ a ≠ 1 := by
  -- Choose a prime `q ≠ 0` in `M` that divides the order of `a`.
  obtain ⟨q, hq, hqM, hqa⟩ : ∃ q : ℕ, q.Prime ∧ (q : M) ≠ 0 ∧ q ∣ orderOf a := by
    rcases eq_or_ne (orderOf a) 0 with h | h
    · obtain ⟨q, hq, hqM⟩ := TauCeti.exists_prime_natCast_ne_zero M
      exact ⟨q, hq, hqM, h ▸ dvd_zero q⟩
    · obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 ha)
      exact ⟨q, hq, ne_zero_of_dvd_ne_zero (hM h) (Nat.cast_dvd_cast hqa), hqa⟩
  -- Some quotient by `q ^ n`-th powers is finite and detects `a`; its characters separate its
  -- elements.
  obtain ⟨n, hn⟩ := exists_notMem_range_powMonoidHom hq.ne_one hqa
  let N := (powMonoidHom (q ^ n) : G →* G).range
  have : N.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg G (pow_ne_zero n hq.ne_zero)
  have hexp (b : G ⧸ N) : b ^ q ^ n = 1 := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact (QuotientGroup.eq_one_iff (b ^ q ^ n)).2 ⟨b, rfl⟩
  have hne {m : ℕ} (hm : m ∣ q ^ n) : (m : M) ≠ 0 :=
    ne_zero_of_dvd_ne_zero (by simpa using pow_ne_zero n hqM) (Nat.cast_dvd_cast hm)
  have : NeZero (Monoid.exponent (G ⧸ N) : M) :=
    ⟨hne (Monoid.exponent_dvd_of_forall_pow_eq_one hexp)⟩
  obtain ⟨φ, hφ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ N) M
    (mt (QuotientGroup.eq_one_iff a).1 hn)
  refine ⟨φ.comp (QuotientGroup.mk' N), hne (orderOf_dvd_of_pow_eq_one ?_), hφ⟩
  ext b
  simp [← map_pow, hexp]

namespace CommGroup

variable {G : Type*} (M : Type*) [CommGroup G] [Finite G] [CommMonoid M]
  [HasEnoughRootsOfUnity M (Monoid.exponent G)]

/-- **The characters trivial on a subgroup.** If `M` has enough roots of unity, the
homomorphisms `G →* Mˣ` of a finite commutative group that are trivial on a subgroup `H` are
`#(G ⧸ H)` in number: they are the kernel of restriction to `H`. -/
theorem card_monoidHom_le_ker (H : Subgroup G) :
    Nat.card {φ : G →* Mˣ // H ≤ φ.ker} = Nat.card (G ⧸ H) := by
  rw [← card_domRestrictHom_ker M H]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun φ ↦ by simp [IsMemLE.le_iff_mem_imp_mem])

/-- **The characters nontrivial on a subgroup.** If `M` has enough roots of unity, the
homomorphisms `G →* Mˣ` of a finite commutative group that are not trivial on a subgroup `H` are
`#G - #(G ⧸ H)` in number: those trivial on `H` are the characters of `G ⧸ H`. -/
theorem card_monoidHom_not_le_ker (H : Subgroup G) :
    Nat.card {φ : G →* Mˣ // ¬H ≤ φ.ker} = Nat.card G - Nat.card (G ⧸ H) := by
  classical
  have := Fintype.ofFinite (G →* Mˣ)
  rw [← card_monoidHom_of_hasEnoughRootsOfUnity G M, ← card_monoidHom_le_ker M H,
    Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- **Summing over characters through a restriction.** If `M` has enough roots of unity, every
character of a subgroup `H` of a finite commutative group `G` extends to exactly `#(G ⧸ H)`
characters of `G`. So a function `g` of the restriction to `H`, summed over the characters of `G`,
is `#(G ⧸ H)` times its sum over the characters of `H`. -/
theorem finsum_domRestrictHom {N : Type*} [AddCommMonoid N] (H : Subgroup G)
    (g : (H →* Mˣ) → N) :
    ∑ᶠ χ : G →* Mˣ, g (MonoidHom.domRestrictHom H Mˣ χ) =
      Nat.card (G ⧸ H) • ∑ᶠ ψ : H →* Mˣ, g ψ := by
  have : HasEnoughRootsOfUnity M (Monoid.exponent H) :=
    HasEnoughRootsOfUnity.of_dvd M (Monoid.exponent_submonoid_dvd H.toSubmonoid)
  have := Fintype.ofFinite (G →* Mˣ)
  have := Fintype.ofFinite (H →* Mˣ)
  -- Restriction is surjective, so each fibre is a coset of its kernel, of order `#(G ⧸ H)`.
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← card_domRestrictHom_ker M H]
  -- Apply the multiplicative fibre-counting formula in `Multiplicative N` and transport it back.
  simpa only [Function.comp_apply, toAdd_prod, toAdd_pow, toAdd_ofAdd] using
    congrArg Multiplicative.toAdd <| MonoidHom.prod_comp_of_surjective _
      (MonoidHom.domRestrict_surjective M H) (Multiplicative.ofAdd ∘ g)

/-- **The dual subgroup is the dual of the quotient.** If `M` has enough roots of unity, the
characters of a finite commutative group `G` trivial on a subgroup `H` form a group isomorphic
to `G ⧸ H`: they are the characters of `G ⧸ H`, and a finite commutative group is isomorphic to
its character group. -/
theorem nonempty_subgroupOrderIsoSubgroupMonoidHom_mulEquiv_quotient (H : Subgroup G) :
    Nonempty ((subgroupOrderIsoSubgroupMonoidHom G M H).ofDual ≃* G ⧸ H) := by
  have : HasEnoughRootsOfUnity M (Monoid.exponent (G ⧸ H)) :=
    HasEnoughRootsOfUnity.of_dvd M (Group.exponent_quotient_dvd H)
  exact ⟨(MonoidHom.domRestrictHomKerEquiv Mˣ H).trans
    (monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (G ⧸ H) M).some⟩

/-- **The quotient by the dual subgroup is the dual of the subgroup.** If `M` has enough roots
of unity, the quotient of the character group of a finite commutative group `G` by the characters
trivial on a subgroup `H` is isomorphic to `H`: restriction to `H` is onto the characters of `H`
with exactly that kernel, and a finite commutative group is isomorphic to its character group. -/
theorem nonempty_quotient_subgroupOrderIsoSubgroupMonoidHom_mulEquiv (H : Subgroup G) :
    Nonempty (((G →* Mˣ) ⧸ (subgroupOrderIsoSubgroupMonoidHom G M H).ofDual) ≃* H) := by
  have : HasEnoughRootsOfUnity M (Monoid.exponent H) :=
    HasEnoughRootsOfUnity.of_dvd M (Monoid.exponent_submonoid_dvd H.toSubmonoid)
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective _
    (MonoidHom.domRestrict_surjective M H)).trans
    (monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H M).some⟩

end CommGroup

namespace MonoidHom

variable {A B R : Type*} [Group B] [CommMonoid R]

/-- A character extends along a homomorphism into a finite commutative group exactly when it kills
the kernel of that homomorphism. -/
theorem exists_comp_eq_iff_ker_le_ker [CommGroup A] [Finite A]
    [HasEnoughRootsOfUnity R (Monoid.exponent A)] (f : B →* A) (χ : B →* Rˣ) :
    (∃ ψ : A →* Rˣ, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [← comap_ker]
    exact f.ker_le_comap _
  · intro hχ
    obtain ⟨ψ, hψ⟩ := domRestrict_surjective (M := R) _
      (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ, by rwa [ker_rangeRestrict]⟩)
    refine ⟨ψ, MonoidHom.ext fun b ↦ ?_⟩
    simpa using DFunLike.congr_fun hψ (f.rangeRestrict b)

/-- The characters trivial on the kernel of a character of a finite abelian group are exactly
its powers. -/
theorem dual_ker_eq_zpowers [CommGroup A] [Finite A]
    [HasEnoughRootsOfUnity R (Monoid.exponent A)] (ψ : A →* Rˣ) :
    (CommGroup.subgroupOrderIsoSubgroupMonoidHom A R ψ.ker).ofDual = Subgroup.zpowers ψ := by
  have h : (CommGroup.subgroupOrderIsoSubgroupMonoidHom A R).symm
      (OrderDual.toDual (Subgroup.zpowers ψ)) = ψ.ker := by
    ext g
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff, mem_ker]
    constructor
    · exact fun h ↦ h ψ (Subgroup.mem_zpowers ψ)
    · intro hg φ hφ
      obtain ⟨n, rfl⟩ := hφ
      simp [hg]
  exact congrArg OrderDual.ofDual ((OrderIso.symm_apply_eq _).mp h).symm

end MonoidHom
