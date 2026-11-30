/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.FiniteAbelian.Duality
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
* `CommGroup.card_monoidHom_not_le_ker`: for a finite commutative group `G` and a subgroup `H`,
  the characters of `G` that are nontrivial on `H` are `#G - #(G ⧸ H)` in number, since those
  trivial on `H` are the characters of `G ⧸ H` (Mathlib's `CommGroup.card_domRestrictHom_ker`).
* `CommGroup.finsum_domRestrictHom`: for a subgroup `H` of a finite commutative group `G`, a
  function of the restriction to `H`, summed over the characters of `G`, is `#(G ⧸ H)` times its
  sum over the characters of `H`.
* `MonoidHom.exists_comp_eq_iff_ker_le_ker`: a character extends along a homomorphism into a
  finite commutative group exactly when it kills the kernel of that homomorphism. This is
  Mathlib's `MonoidHom.domRestrict_surjective` applied to the range of the homomorphism.
* `MonoidHom.dual_ker_eq_zpowers`: the characters of a finite commutative group trivial on
  `ker ψ` are exactly the powers of `ψ`.
* `MonoidHom.orderOf_comp_subtype_eq_relIndex`: the order of the restriction of `ψ` to a
  subgroup `H` is `ψ.ker.relIndex H`.
* `MonoidHom.zpowersEquivCosetCharacters`: when restriction to `H` preserves the order of `ψ`,
  the powers of `ψ` are isomorphic to the characters of `H ⧸ ψ.ker.subgroupOf H`.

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

namespace CommGroup

variable {G : Type*} (M : Type*) [CommGroup G] [Finite G] [CommMonoid M]
  [HasEnoughRootsOfUnity M (Monoid.exponent G)]

/-- **The characters nontrivial on a subgroup.** If `M` has enough roots of unity, the
homomorphisms `G →* Mˣ` of a finite commutative group that are not trivial on a subgroup `H` are
`#G - #(G ⧸ H)` in number: those trivial on `H` are the characters of `G ⧸ H`. -/
theorem card_monoidHom_not_le_ker (H : Subgroup G) :
    Nat.card {φ : G →* Mˣ // ¬H ≤ φ.ker} = Nat.card G - Nat.card (G ⧸ H) := by
  classical
  have := Fintype.ofFinite (G →* Mˣ)
  have hle : Nat.card {φ : G →* Mˣ // H ≤ φ.ker} = Nat.card (G ⧸ H) := by
    rw [← card_domRestrictHom_ker M H]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun φ ↦ by simp [IsConcreteLE.le_iff])
  rw [← card_monoidHom_of_hasEnoughRootsOfUnity G M, ← hle, Nat.card_eq_fintype_card,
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

/-- The order of the restriction of a character to a subgroup `H` is the index of
`ψ.ker ⊓ H` in `H`. -/
theorem orderOf_comp_subtype_eq_relIndex [CommGroup A] [Finite A]
    [HasEnoughRootsOfUnity R (Monoid.exponent A)] (ψ : A →* Rˣ) (H : Subgroup A) :
    orderOf (ψ.comp H.subtype) = ψ.ker.relIndex H := by
  have : HasEnoughRootsOfUnity R (Monoid.exponent H) :=
    HasEnoughRootsOfUnity.of_dvd R (Monoid.exponent_submonoid_dvd H.toSubmonoid)
  calc
    orderOf (ψ.comp H.subtype) = Nat.card (Subgroup.zpowers (ψ.comp H.subtype)) :=
      (Nat.card_zpowers _).symm
    _ = (ψ.comp H.subtype).ker.index := by
      rw [← dual_ker_eq_zpowers, CommGroup.card_subgroupOrderIsoSubgroupMonoidHom,
        Subgroup.index_eq_card]
    _ = ψ.ker.relIndex H := by
      rw [← comap_ker, Subgroup.relIndex, Subgroup.subgroupOf]

/-- If restriction to `H` preserves the order of `ψ`, its powers give all characters of
`H / ker(ψ|_H)` without repetition. -/
noncomputable def zpowersEquivCosetCharacters [CommGroup A] [Finite A] (ψ : A →* Rˣ)
    (H : Subgroup A) [HasEnoughRootsOfUnity R (Monoid.exponent H)]
    (horder : orderOf (ψ.comp H.subtype) = orderOf ψ) :
    Subgroup.zpowers ψ ≃* ((H ⧸ ψ.ker.subgroupOf H) →* Rˣ) := by
  let r := domRestrictHom H Rˣ
  have hr : r ψ = ψ.comp H.subtype := by ext; simp [r]
  have heq : (Subgroup.zpowers ψ).map r = (domRestrictHom (ψ.ker.subgroupOf H) Rˣ).ker := by
    rw [r.map_zpowers, hr, ← dual_ker_eq_zpowers, ← comap_ker, Subgroup.comap_subtype]
    ext φ
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff, mem_ker, domRestrictHom_apply,
      domRestrict_eq_one_iff]
  have hψfin : IsOfFinOrder ψ := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card A, Nat.card_pos, MonoidHom.ext fun a ↦ by
      simp only [pow_apply, one_apply, ← map_pow, pow_card_eq_one', map_one]⟩
  have : Finite ↥(Subgroup.zpowers ψ) := hψfin.finite_zpowers
  have hb : Function.Bijective (r.subgroupMap (Subgroup.zpowers ψ)) :=
    (Nat.bijective_iff_surjective_and_card _).mpr ⟨r.subgroupMap_surjective _, by
      rw [r.map_zpowers, Nat.card_zpowers, Nat.card_zpowers, hr, horder]⟩
  exact (MulEquiv.ofBijective _ hb).trans <| (MulEquiv.subgroupCongr heq).trans <|
    domRestrictHomKerEquiv Rˣ _

/-- The quotient character evaluates on a coset representative as the original power does. -/
@[simp] theorem zpowersEquivCosetCharacters_apply_mk [CommGroup A] [Finite A] (ψ : A →* Rˣ)
    (H : Subgroup A) [HasEnoughRootsOfUnity R (Monoid.exponent H)]
    (horder : orderOf (ψ.comp H.subtype) = orderOf ψ) (χ : Subgroup.zpowers ψ) (t : H) :
    ψ.zpowersEquivCosetCharacters H horder χ (t : H ⧸ ψ.ker.subgroupOf H) = χ.val t := by
  rw [zpowersEquivCosetCharacters, MulEquiv.trans_apply, MulEquiv.trans_apply,
    domRestrictHomKerEquiv_apply_coe]
  simp only [MulEquiv.subgroupCongr_apply, MulEquiv.ofBijective_apply, subgroupMap_apply_coe,
    domRestrictHom_apply, domRestrict_apply]

end MonoidHom
