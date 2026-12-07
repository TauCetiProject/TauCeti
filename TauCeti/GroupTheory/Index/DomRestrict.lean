/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Data.ZMod.Two
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Restricting homomorphisms to subgroups of finite index

Let `H` be a subgroup of a commutative group `G`, and let `A` be a commutative group. Every
element `g` of `G` has its power `g ^ [G : H]` in `H`. When raising to the power `[G : H]` is a
bijection of `A`, a homomorphism `G →* A` is therefore determined by its restriction to `H`, and
every homomorphism `H →* A` extends: restriction `(G →* A) → (H →* A)` is a bijection
(`MonoidHom.domRestrictHom_bijective_of_bijective_pow`). For `A = ℤ/n` this applies as soon as
`[G : H]` is prime to `n` (`AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`).

For a prime `p`, a nonzero homomorphism `χ : G → ℤ/p` from any group `G` has kernel of index `p`,
so for `H` of index `p` it vanishes on `H` exactly when its kernel is `H`
(`AddMonoidHom.domRestrict_eq_zero_iff_of_index_eq`). For `p = 2` a homomorphism is determined
by its kernel (`AddMonoidHom.eq_of_ker_eq_zmod_two`), so restriction to a subgroup of index two
kills exactly two homomorphisms `G → ℤ/2`: zero and the one with kernel `H`.

With `G = H₁(C; ℤ)` of a torus `C`, the homomorphisms `G → ℤ/2` are the real flat sign lines on
`C`. A finite connected cover of `C` is again a torus, and its `H₁` maps isomorphically onto a
subgroup `H` of finite index, so the homomorphisms `H → ℤ/2` are the sign lines of the cover.
These statements then describe the pullback of sign lines along such covers: covers of odd degree
pull them back bijectively, and the double cover defined by a sign line `ι` trivializes exactly
`0` and `ι`. When `G` has rank two, the other two sign lines `χ` and `χ + ι` are exactly those
not trivialized, and they have the same pullback
(`TauCeti.setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two`). More generally, the sign lines
that an arbitrary subgroup `H` of a lattice of rank two trivializes are only `0`, or `0` and one
nonzero `ι`, or all four (`TauCeti.domRestrictHom_injective_or_exists_or_forall_eq_zero`).

A homomorphism `φ : ker ι → ℤ/2` on the double cover is pulled back from `G` exactly when it
vanishes at `g₀ + g₀` for some, equivalently every, `g₀` with `ι g₀ = 1`
(`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`). The sign lines of the double cover not
pulled back from `C` are those with `φ (g₀ + g₀) = 1`
(`AddMonoidHom.exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne`).

For a homomorphism `f : G' →+ G` with image of finite index and a finite target `B`, only finitely
many homomorphisms `G →+ B` have a given pullback along `f`
(`AddMonoidHom.finite_setOf_comp_eq`): for a finite cover of `C`, finitely many sign lines of `C`
pull back to a given sign line of the cover. For a cover of a cover, a product over the sign lines
of `C` pulling back to a sign line of the top cover splits over their pullbacks to the
intermediate cover (`AddMonoidHom.finprod_mem_setOf_comp_eq_comp`). A subgroup whose finite index
is divisible by a prime
`p` lies in the kernel of a nonzero homomorphism to `ℤ/p`
(`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`); for `p = 2`, a cover of even degree
factors through a double cover. More precisely, a subgroup of relative index `p ^ (k + 1)` lies
in a subgroup of relative index `p` in which it has relative index `p ^ k`
(`AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_relIndex_eq_pow_succ`): a cover of degree
`2 ^ (k + 1)` factors through a double cover over which it has degree `2 ^ k`.

## Main results

* `MonoidHom.domRestrict_eq_comp_subtype`, `MonoidHom.domRestrict_comp_codRestrict`: restriction
  to a subgroup is composition with its inclusion, and undoes a corestriction.
* `MonoidHom.domRestrictHom_bijective_of_bijective_pow`,
  `AddMonoidHom.domRestrictHom_bijective_of_bijective_nsmul`: restriction to `H` is bijective
  when raising to the power `[G : H]` is bijective on the target.
* `AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`: restriction of homomorphisms to `ℤ/n`
  is bijective when `[G : H]` is prime to `n`.
* `AddMonoidHom.finite_setOf_comp_eq`: finitely many homomorphisms to a finite group have a given
  pullback along a homomorphism with image of finite index.
* `AddMonoidHom.finprod_mem_setOf_comp_eq_comp`: a product over the homomorphisms with a given
  pullback along a composite, grouped by their pullbacks along the first map.
* `AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`: a subgroup of finite index divisible by
  a prime `p` lies in the kernel of a nonzero homomorphism to `ℤ/p`.
* `AddMonoidHom.domRestrict_ker_add_self`: adding `ι` does not change restrictions to `ker ι`.
* `AddMonoidHom.index_ker_zmod`: a nonzero homomorphism to `ℤ/p` has kernel of index `p`.
* `AddMonoidHom.domRestrict_eq_zero_iff_of_index_eq`: for `H` of index `p`, a homomorphism to
  `ℤ/p` vanishes on `H` iff it is zero or has kernel `H`.
* `AddMonoidHom.eq_of_ker_eq_zmod_two`: homomorphisms to `ℤ/2` with equal kernels are equal.
* `AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two`: the homomorphisms to `ℤ/2` vanishing on the
  kernel of a nonzero `ι` are `0` and `ι`.
* `AddMonoidHom.domRestrict_ker_eq_domRestrict_ker_iff_zmod_two`: the homomorphisms to `ℤ/2`
  restricting to the kernel of a nonzero `ι` like `χ₀` are `χ₀` and `χ₀ + ι`.
* `AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_relIndex_eq_pow_succ`: for a prime `p`, a
  subgroup of relative index `p ^ (k + 1)` lies in a subgroup of relative index `p`, in which it
  has relative index `p ^ k`.
* `AddMonoidHom.setOf_comp_inclusion_map_ker_eq_zmod_two`: the homomorphisms to `ℤ/2` restricting
  to the image of the kernel of a nonzero `ι` like `χ₀` are `χ₀` and `χ₀ + ι`.
* `AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`: a homomorphism `ker ι → ℤ/2` is a
  restriction exactly when it vanishes at `g₀ + g₀`, for `ι g₀ = 1`.
* `AddMonoidHom.exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne`: a
  homomorphism `ker ι → ℤ/2` that is not a restriction is `1` at `g₀ + g₀` for some `ι g₀ = 1`.
* `TauCeti.setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two`: on a lattice of rank two, the
  homomorphisms to `ℤ/2` not vanishing on the kernel of a nonzero `ι` are `χ` and `χ + ι`.
* `TauCeti.domRestrictHom_injective_or_exists_or_forall_eq_zero`: on a lattice of rank two, the
  homomorphisms to `ℤ/2` vanishing on a subgroup are `0` alone, `0` and one nonzero `ι`, or all
  of them.
-/

public section

namespace MonoidHom

/-- Restricting a homomorphism to a subgroup `H` is composing it with the inclusion of `H`. -/
@[to_additive /-- Restricting a homomorphism to an additive subgroup `H` is composing it with the
inclusion of `H`. -/]
theorem domRestrict_eq_comp_subtype {G N : Type*} [Group G] [MulOneClass N] (f : G →* N)
    (H : Subgroup G) : f.domRestrict H = f.comp H.subtype :=
  rfl

/-- Restricting `g` to `s` after corestricting `f` to `s` gives back the composite `g ∘ f`. -/
@[to_additive (attr := simp) /-- Restricting `g` to `s` after corestricting `f` to `s` gives back
the composite `g ∘ f`. -/]
theorem domRestrict_comp_codRestrict {M N P S : Type*} [MulOneClass M] [MulOneClass N]
    [MulOneClass P] [SetLike S N] [SubmonoidClass S N] (g : N →* P) (f : M →* N) (s : S)
    (h : ∀ x, f x ∈ s) : (g.domRestrict s).comp (f.codRestrict s h) = g.comp f :=
  rfl

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- If raising to the power `[G : H]` is a bijection of the commutative group `A`, then
restriction of homomorphisms `G →* A` to the subgroup `H` is a bijection. -/
@[to_additive /-- If multiplication by `[G : H]` is a bijection of the commutative group `A`, then
restriction of homomorphisms `G →+ A` to the subgroup `H` is a bijection. -/]
theorem domRestrictHom_bijective_of_bijective_pow (H : Subgroup G)
    (hA : Function.Bijective (powMonoidHom (α := A) H.index)) :
    Function.Bijective (domRestrictHom H A) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun χ hχ ↦ ?_, fun ψ ↦ ?_⟩
  · ext g
    apply hA.1
    have := DFunLike.congr_fun hχ ⟨_, H.pow_index_mem g⟩
    simpa [map_pow] using this
  · let e := MulEquiv.ofBijective (powMonoidHom (α := A) H.index) hA
    refine ⟨(e.symm : A →* A).comp
      (ψ.comp ((powMonoidHom H.index).codRestrict H fun g ↦ by simpa using H.pow_index_mem g)), ?_⟩
    ext h
    refine e.symm_apply_eq.2 ?_
    simp only [e, MulEquiv.ofBijective_apply, powMonoidHom_apply, ← map_pow]
    exact congrArg ψ (Subtype.ext (by simp))

end MonoidHom

namespace AddMonoidHom

section Comm

variable {G : Type*} [AddCommGroup G]

/-- If the index of `H` is prime to `n`, restriction of homomorphisms `G →+ ℤ/n` to `H` is a
bijection. -/
theorem domRestrictHom_zmod_bijective_of_coprime {n : ℕ} (H : AddSubgroup G)
    (h : H.index.Coprime n) : Function.Bijective (domRestrictHom H (ZMod n)) := by
  refine domRestrictHom_bijective_of_bijective_nsmul H ?_
  have : (nsmulAddMonoidHom (α := ZMod n) H.index : ZMod n → ZMod n) =
      ((ZMod.unitOfCoprime _ h : ZMod n) * ·) := by
    ext a
    simp [nsmul_eq_mul]
  rw [this]
  exact (Units.mulLeft _).bijective

/-- **Homomorphisms on a double cover pulled back from the base.** Let `ι : G →+ ℤ/2` and
`g₀ : G` with `ι g₀ = 1`, so that `ker ι` has index two and `g₀ + g₀ ∈ ker ι`. A homomorphism
`φ : ker ι →+ ℤ/2` is the restriction of a homomorphism `G →+ ℤ/2` if and only if it vanishes at
`g₀ + g₀`. -/
theorem exists_domRestrict_ker_eq_iff_zmod_two {ι : G →+ ZMod 2} {g₀ : G} (hg₀ : ι g₀ = 1)
    {φ : ι.ker →+ ZMod 2} :
    (∃ χ : G →+ ZMod 2, χ.domRestrict ι.ker = φ) ↔
      φ ⟨g₀ + g₀, add_self_mem_ker_zmod_two ι g₀⟩ = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨χ, rfl⟩
    simpa using add_self_mem_ker_zmod_two χ g₀
  -- The extension is `g ↦ φ (g - n • g₀)` with `n ∈ {0, 1}` the value of `ι g`. It is additive
  -- because the two corrections at `g` and `g'` add up to that at `g + g'` plus a multiple of
  -- `g₀ + g₀`, where `φ` vanishes.
  have hmem : ∀ g, g - (ι g).val • g₀ ∈ ι.ker := fun g ↦ by simp [hg₀]
  refine ⟨AddMonoidHom.mk' (fun g ↦ φ ⟨_, hmem g⟩) fun g g' ↦ ?_, ?_⟩
  · have e : (⟨_, hmem (g + g')⟩ : ι.ker) = ⟨_, hmem g⟩ + ⟨_, hmem g'⟩ +
        (((ι g).val + (ι g').val) / 2) • ⟨g₀ + g₀, add_self_mem_ker_zmod_two ι g₀⟩ := by
      ext
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, map_add, ZMod.val_add]
      have key : (((ι g).val + (ι g').val) % 2) • g₀ =
          (ι g).val • g₀ + (ι g').val • g₀ - (((ι g).val + (ι g').val) / 2) • (g₀ + g₀) := by
        rw [← add_nsmul]
        generalize (ι g).val + (ι g').val = n
        have hn : n • g₀ = (n % 2 + n / 2 * 2) • g₀ := by rw [Nat.mod_add_div']
        rw [hn]
        module
      rw [key]
      abel
    rw [e, map_add, map_nsmul, h, smul_zero, add_zero, map_add]
  · ext ⟨g, hg⟩
    simp [mem_ker.1 hg]

/-- **Homomorphisms on a double cover not pulled back from the base.** If `φ : ker ι →+ ℤ/2` is not
the restriction of any homomorphism `G →+ ℤ/2`, then `ι` is nonzero (otherwise `φ` is the
restriction of itself), so `ι g₀ = 1` for some `g₀`, and `φ (g₀ + g₀) = 1`
(`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`). -/
theorem exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne {ι : G →+ ZMod 2}
    {φ : ι.ker →+ ZMod 2} (hφ : ∀ χ : G →+ ZMod 2, χ.domRestrict ι.ker ≠ φ) :
    ∃ g₀ : G, ι g₀ = 1 ∧ φ ⟨g₀ + g₀, add_self_mem_ker_zmod_two ι g₀⟩ = 1 := by
  rcases eq_or_ne ι 0 with rfl | hι
  · exact (hφ (φ.comp ((AddMonoidHom.id G).codRestrict _ fun g ↦ by simp)) (by ext; simp)).elim
  obtain ⟨g₀, hg₀⟩ := ι.exists_eq_one_of_ne_zero hι
  exact ⟨g₀, hg₀, ZMod.ne_zero_iff_eq_one.1 fun h ↦
    ((exists_domRestrict_ker_eq_iff_zmod_two hg₀).2 h).elim fun χ hχ ↦ hφ χ hχ⟩

/-- **A character to `ℤ/p` for a subgroup of index divisible by `p`.** For a prime `p` dividing the
finite index of `H`, the subgroup `H` lies in the kernel of a nonzero homomorphism
`ι : G →+ ℤ/p`. For `p = 2`, a cover of even degree factors through a double cover. -/
theorem exists_ne_zero_le_ker_zmod_of_dvd_index {p : ℕ} [Fact p.Prime] {H : AddSubgroup G}
    [H.FiniteIndex] (h : p ∣ H.index) : ∃ ι : G →+ ZMod p, ι ≠ 0 ∧ H ≤ ι.ker := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- By Cauchy's theorem `G ⧸ H` has an element `q` of order `p`.
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' (G := G ⧸ H) p
    (by rwa [← AddSubgroup.index_eq_card])
  -- Multiplication by `p` kills `q ≠ 0`, so it is not injective on the finite group `G ⧸ H`,
  -- hence not onto.
  obtain ⟨y, hy⟩ : ∃ y : G ⧸ H, y ∉ (nsmulAddMonoidHom p : G ⧸ H →+ G ⧸ H).range := by
    by_contra! hall
    have hinj := Finite.injective_iff_surjective.2 fun y ↦ AddMonoidHom.mem_range.1 (hall y)
    have hq0 : q = 0 := hinj (by
      simp only [nsmulAddMonoidHom_apply, smul_zero]
      rw [← hq, addOrderOf_nsmul_eq_zero])
    rw [hq0, addOrderOf_zero] at hq
    exact (Fact.out : p.Prime).one_lt.ne hq
  set N := (nsmulAddMonoidHom p : G ⧸ H →+ G ⧸ H).range
  -- The quotient by the `p`-th multiples is killed by `p`, and the class of `y` in it is nonzero;
  -- `ι` comes from a homomorphism to `ℤ/p` on it not vanishing there.
  have hy' : (y : (G ⧸ H) ⧸ N) ≠ 0 := by rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero (n := p) (fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H x => rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨x, rfl⟩) hy'
  refine ⟨ψ.comp ((QuotientAddGroup.mk' N).comp (QuotientAddGroup.mk' H)), ?_, fun g hg ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact fun h0 ↦ hψ (by simpa using DFunLike.congr_fun h0 g)
  · simp [(QuotientAddGroup.eq_zero_iff g).2 hg]

end Comm

variable {G : Type*} [AddGroup G]

/-- **Finitely many homomorphisms with a given pullback.** Let `f : G' →+ G` have image of finite
index and let `B` be finite. Then only finitely many homomorphisms `χ : G →+ B` have a given
pullback `χ ∘ f = φ`. For a finite cover of a torus, with `f` the inclusion of the lattice of
the cover and `B = ℤ/2`, these are the sign characters of the torus restricting to `φ`. -/
theorem finite_setOf_comp_eq {G' B : Type*} [AddGroup G'] [AddMonoid B] [Finite B]
    (f : G' →+ G) [f.range.FiniteIndex] (φ : G' →+ B) :
    {χ : G →+ B | χ.comp f = φ}.Finite := by
  refine Set.Finite.of_finite_image (f := fun χ (q : G ⧸ f.range) ↦ χ q.out) (Set.toFinite _) ?_
  intro χ (hχ : χ.comp f = φ) χ' (hχ' : χ'.comp f = φ) h
  ext g
  -- `g` is the representative of its coset plus an element `f x` of the image.
  obtain ⟨x, hx⟩ : -(g : G ⧸ f.range).out + g ∈ f.range :=
    QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
  have hg : g = (g : G ⧸ f.range).out + f x := by rw [hx, add_neg_cancel_left]
  have hfx : χ (f x) = χ' (f x) := by
    rw [← AddMonoidHom.comp_apply, hχ, ← hχ', AddMonoidHom.comp_apply]
  have hout : χ (g : G ⧸ f.range).out = χ' (g : G ⧸ f.range).out := congrFun h _
  rw [hg, map_add, map_add, hfx, hout]

/-- **Pullbacks along a composite, fibre by fibre.** Let `f : G' →+ G` and `g : G'' →+ G'` have
images of finite index and let `B` be finite. A product over the homomorphisms `χ : G →+ B` with
`χ ∘ f ∘ g = φ` is the product, over the homomorphisms `ψ : G' →+ B` with `ψ ∘ g = φ`, of the
products over the `χ` with `χ ∘ f = ψ`. For a tower of finite covers of a torus, this groups the
sign characters of the torus restricting to a sign character `φ` of the top cover by their
restrictions to the intermediate cover. -/
theorem finprod_mem_setOf_comp_eq_comp {G' G'' B M : Type*} [AddGroup G'] [AddGroup G'']
    [AddMonoid B] [Finite B] [CommMonoid M] (f : G' →+ G) [f.range.FiniteIndex] (g : G'' →+ G')
    [g.range.FiniteIndex] (s : (G →+ B) → M) (φ : G'' →+ B) :
    ∏ᶠ ψ ∈ {ψ : G' →+ B | ψ.comp g = φ}, ∏ᶠ χ ∈ {χ : G →+ B | χ.comp f = ψ}, s χ =
      ∏ᶠ χ ∈ {χ : G →+ B | χ.comp (f.comp g) = φ}, s χ := by
  -- The homomorphisms pulling back to `φ` along `f ∘ g` are the disjoint union of the fibres of
  -- pullback along `f` over the `ψ` pulling back to `φ` along `g`.
  have hU : {χ : G →+ B | χ.comp (f.comp g) = φ} =
      ⋃ ψ ∈ {ψ : G' →+ B | ψ.comp g = φ}, {χ : G →+ B | χ.comp f = ψ} := by
    ext χ
    simp [← comp_assoc]
  rw [hU, finprod_mem_biUnion (fun ψ _ ψ' _ hne ↦ Set.disjoint_left.2 fun χ h₁ h₂ ↦
    hne ((h₁ : χ.comp f = ψ).symm.trans h₂)) (finite_setOf_comp_eq g φ)
    fun ψ _ ↦ finite_setOf_comp_eq f ψ]

/-- Adding a homomorphism `ι` does not change the restriction of a homomorphism to the kernel of
`ι`. -/
@[simp]
theorem domRestrict_ker_add_self {A : Type*} [AddCommGroup A] (χ ι : G →+ A) :
    (χ + ι).domRestrict ι.ker = χ.domRestrict ι.ker := by
  ext x
  simp [mem_ker.1 x.property]

/-- A nonzero homomorphism to `ℤ/p`, for a prime `p`, has kernel of index `p`. -/
theorem index_ker_zmod {p : ℕ} [Fact p.Prime] {χ : G →+ ZMod p} (hχ : χ ≠ 0) :
    χ.ker.index = p := by
  rw [AddSubgroup.index_ker]
  have hdvd : Nat.card χ.range ∣ p := by
    simpa using χ.range.card_addSubgroup_dvd_card
  refine ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left fun h ↦ hχ ?_
  exact range_eq_bot_iff.1 (AddSubgroup.card_eq_one.1 h)

/-- For a subgroup `H` of prime index `p`, a homomorphism to `ℤ/p` vanishes on `H` if and only if
it is zero or its kernel is `H`. -/
theorem domRestrict_eq_zero_iff_of_index_eq {p : ℕ} [Fact p.Prime] {H : AddSubgroup G}
    (hH : H.index = p) {χ : G →+ ZMod p} : χ.domRestrict H = 0 ↔ χ = 0 ∨ χ.ker = H := by
  have hle : χ.domRestrict H = 0 ↔ H ≤ χ.ker := by
    simp [IsMemLE.le_iff_mem_imp_mem]
  rw [hle]
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hχ ↦ le_antisymm ?_ h, ?_⟩
  · have hmul := AddSubgroup.relIndex_mul_index h
    rw [index_ker_zmod hχ, hH] at hmul
    exact AddSubgroup.relIndex_eq_one.1
      (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (by rw [hmul, one_mul]))
  · rintro (rfl | h)
    · simp
    · exact h.ge

/-- Two homomorphisms to `ℤ/2` with the same kernel are equal. -/
theorem eq_of_ker_eq_zmod_two {χ ψ : G →+ ZMod 2} (h : χ.ker = ψ.ker) : χ = ψ := by
  ext g
  have hg : χ g = 0 ↔ ψ g = 0 := by simpa using SetLike.ext_iff.1 h g
  revert hg
  generalize χ g = a
  generalize ψ g = b
  revert a b
  decide

/-- The homomorphisms to `ℤ/2` that vanish on the kernel of a nonzero homomorphism `ι : G → ℤ/2`
are `0` and `ι`. -/
theorem domRestrict_ker_eq_zero_iff_zmod_two {ι χ : G →+ ZMod 2} (hι : ι ≠ 0) :
    χ.domRestrict ι.ker = 0 ↔ χ = 0 ∨ χ = ι := by
  rw [domRestrict_eq_zero_iff_of_index_eq (index_ker_zmod hι)]
  exact or_congr_right ⟨eq_of_ker_eq_zmod_two, fun h ↦ h ▸ rfl⟩

/-- The homomorphisms to `ℤ/2` with the same restriction as `χ₀` to the kernel of a nonzero
`ι : G → ℤ/2` are `χ₀` and `χ₀ + ι`. -/
theorem domRestrict_ker_eq_domRestrict_ker_iff_zmod_two {ι χ χ₀ : G →+ ZMod 2} (hι : ι ≠ 0) :
    χ.domRestrict ι.ker = χ₀.domRestrict ι.ker ↔ χ = χ₀ ∨ χ = χ₀ + ι := by
  rw [← sub_eq_zero, ← domRestrictHom_apply, ← domRestrictHom_apply, ← map_sub,
    domRestrictHom_apply, domRestrict_ker_eq_zero_iff_zmod_two hι, sub_eq_zero,
    sub_eq_iff_eq_add']

/-- **A cover of degree `p ^ (k + 1)` factors through a cover of degree `p`.** For a prime `p`, if
`H ≤ L` has relative index `p ^ (k + 1)`, then `H` lies in the image `K` in `A` of the kernel of a
nonzero homomorphism `ι : L → ℤ/p`, with relative index `p ^ k` in `K`, and `K` has relative index
`p` in `L`. For `p = 2`, a cover of degree `2 ^ (k + 1)` factors through a double cover. -/
theorem exists_ne_zero_le_map_ker_zmod_of_relIndex_eq_pow_succ {A : Type*} [AddCommGroup A]
    {p : ℕ} [Fact p.Prime] {H L : AddSubgroup A} (hHL : H ≤ L) {k : ℕ}
    (hk : H.relIndex L = p ^ (k + 1)) :
    ∃ ι : L →+ ZMod p, ι ≠ 0 ∧ H ≤ ι.ker.map L.subtype ∧
      H.relIndex (ι.ker.map L.subtype) = p ^ k ∧ (ι.ker.map L.subtype).relIndex L = p := by
  have hp := (Fact.out : p.Prime).pos
  have hk' := hk
  rw [AddSubgroup.relIndex] at hk'
  have : (H.addSubgroupOf L).FiniteIndex :=
    AddSubgroup.finiteIndex_iff.2 (by rw [hk']; positivity)
  obtain ⟨ι, hι, hle⟩ := exists_ne_zero_le_ker_zmod_of_dvd_index (p := p)
    (H := H.addSubgroupOf L) (by rw [hk']; exact dvd_pow_self p (Nat.succ_ne_zero k))
  have hHK : H ≤ ι.ker.map L.subtype := fun z hz ↦
    AddSubgroup.mem_map.2 ⟨⟨z, hHL hz⟩, hle (AddSubgroup.mem_addSubgroupOf.2 hz), rfl⟩
  -- The kernel of `ι` has index `p` in `L`, and so has its image in `A`.
  have hKL : (ι.ker.map L.subtype).relIndex L = p := by
    have h := AddSubgroup.relIndex_map_map_of_injective ι.ker ⊤ L.subtype_injective
    rw [← range_eq_map, AddSubgroup.range_subtype, AddSubgroup.relIndex_top_right] at h
    rw [h]
    exact index_ker_zmod hι
  refine ⟨ι, hι, hHK, ?_, hKL⟩
  have h := AddSubgroup.relIndex_mul_relIndex H _ L hHK (AddSubgroup.map_subtype_le _)
  rw [hKL, hk, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right hp h

/-- Restricting a homomorphism `χ` on `L` to the image `ι.ker.map L.subtype` of the kernel of `ι`,
read through `ι.ker ≃ ι.ker.map L.subtype`, is restricting it to `ι.ker`. -/
theorem comp_inclusion_map_ker_comp_equivMapOfInjective {A M B : Type*} [AddCommGroup A]
    [AddMonoid M] [AddMonoid B] {L : AddSubgroup A} (ι : L →+ M) (χ : L →+ B) :
    (χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker))).comp
        (ι.ker.equivMapOfInjective L.subtype L.subtype_injective).toAddMonoidHom =
      χ.domRestrict ι.ker :=
  AddMonoidHom.ext fun _ ↦ rfl

/-- The homomorphisms `L → ℤ/2` with the same restriction as `χ₀` to the image
`ι.ker.map L.subtype` of the kernel of a nonzero `ι : L → ℤ/2` are `χ₀` and `χ₀ + ι`: the form of
`AddMonoidHom.domRestrict_ker_eq_domRestrict_ker_iff_zmod_two` for the subgroups of `A` that
`AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_relIndex_eq_pow_succ` produces. -/
theorem setOf_comp_inclusion_map_ker_eq_zmod_two {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} {ι : L →+ ZMod 2} (hι : ι ≠ 0) (χ₀ : L →+ ZMod 2) :
    {χ : L →+ ZMod 2 | χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker)) =
      χ₀.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker))} = {χ₀, χ₀ + ι} := by
  ext χ
  rw [Set.mem_ofPred_eq, ← AddMonoidHom.cancel_right
      (f := (ι.ker.equivMapOfInjective L.subtype L.subtype_injective).toAddMonoidHom)
      (ι.ker.equivMapOfInjective L.subtype L.subtype_injective).surjective,
    comp_inclusion_map_ker_comp_equivMapOfInjective,
    comp_inclusion_map_ker_comp_equivMapOfInjective,
    domRestrict_ker_eq_domRestrict_ker_iff_zmod_two hι, Set.mem_insert_iff,
    Set.mem_singleton_iff]

end AddMonoidHom

namespace TauCeti

open Module

variable {Λ : Type*} [AddCommGroup Λ]

/-- **Pullback to the double cover.** On a lattice of rank two, let `ι` be a nonzero homomorphism
to `ℤ/2` and `χ` one that does not vanish on `ker ι`. Then the homomorphisms to `ℤ/2` that do not
vanish on `ker ι` are exactly `χ` and `χ + ι`, which have the same restriction to `ker ι` by
`AddMonoidHom.domRestrict_ker_add_self`. -/
theorem setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (h : finrank ℤ Λ = 2) {ι χ : Λ →+ ZMod 2} (hι : ι ≠ 0) (hχ : χ.domRestrict ι.ker ≠ 0) :
    {ψ : Λ →+ ZMod 2 | ψ.domRestrict ι.ker ≠ 0} = {χ, χ + ι} := by
  obtain ⟨hχ₀, hχι⟩ : χ ≠ 0 ∧ χ ≠ ι := by
    simpa [not_or] using (AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι).not.1 hχ
  have := nodup_addMonoidHom_zmod_two hι hχ₀ hχι
  ext ψ
  rcases addMonoidHom_zmod_two_eq_zero_or_eq_or_eq_or_eq_add_of_finrank_eq_two h hι hχ₀ hχι ψ
    with rfl | rfl | rfl | rfl <;>
    simp_all [AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι,
      eq_comm (a := (0 : Λ →+ ZMod 2))]

/-- **The homomorphisms to `ℤ/2` vanishing on a subgroup of a lattice of rank two.** For a
subgroup `H` of a lattice `Λ` of rank two, the homomorphisms `Λ → ℤ/2` vanishing on `H` form a
subgroup of the four homomorphisms `Λ → ℤ/2`, so they are

* only `0`, and restriction to `H` is injective: this is the case `H + 2Λ = Λ`;
* exactly `0` and one nonzero `ι`: the case `H + 2Λ = ker ι`; or
* all four: the case `H ≤ 2Λ`. -/
theorem domRestrictHom_injective_or_exists_or_forall_eq_zero [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (h : finrank ℤ Λ = 2) (H : AddSubgroup Λ) :
    Function.Injective (AddMonoidHom.domRestrictHom H (ZMod 2)) ∨
      (∃ ι : Λ →+ ZMod 2, ι ≠ 0 ∧
        ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 ↔ ψ = 0 ∨ ψ = ι) ∨
      ∀ ψ : Λ →+ ZMod 2, ψ.domRestrict H = 0 := by
  by_cases h₁ : ∃ ι : Λ →+ ZMod 2, ι ≠ 0 ∧ ι.domRestrict H = 0
  swap
  · refine Or.inl <| (injective_iff_map_eq_zero _).2 fun ψ hψ ↦ by_contra fun hne ↦ h₁ ⟨ψ, hne, hψ⟩
  obtain ⟨ι, hι, hιH⟩ := h₁
  refine Or.inr ?_
  by_cases h₂ : ∃ χ : Λ →+ ZMod 2, χ ≠ 0 ∧ χ ≠ ι ∧ χ.domRestrict H = 0
  · -- Two distinct nonzero homomorphisms vanish on `H`, hence so does their sum, the fourth.
    obtain ⟨χ, hχ₀, hχι, hχH⟩ := h₂
    refine Or.inr fun ψ ↦ ?_
    rcases addMonoidHom_zmod_two_eq_zero_or_eq_or_eq_or_eq_add_of_finrank_eq_two h hι hχ₀ hχι ψ
      with rfl | rfl | rfl | rfl
    · simp
    · exact hιH
    · exact hχH
    · simpa [hχH, hιH] using map_add (AddMonoidHom.domRestrictHom H (ZMod 2)) χ ι
  · refine Or.inl ⟨ι, hι, fun ψ ↦ ⟨fun hψ ↦ ?_, ?_⟩⟩
    · by_contra hne
      rw [not_or] at hne
      exact h₂ ⟨ψ, hne.1, hne.2, hψ⟩
    · rintro (rfl | rfl)
      · simp
      · exact hιH

end TauCeti
