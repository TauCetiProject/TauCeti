/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Data.ZMod.Two
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.GroupTheory.Transfer.Basic
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Restricting homomorphisms to subgroups of finite index

Let `H` be a subgroup of a commutative group `G`, and let `A` be a commutative group. Every
element `g` of `G` has its power `g ^ [G : H]` in `H`. When raising to the power `[G : H]` is a
bijection of `A`, a homomorphism `G →* A` is therefore determined by its restriction to `H`, and
every homomorphism `H →* A` extends: restriction `(G →* A) → (H →* A)` is a bijection
(`MonoidHom.domRestrictHom_bijective_of_bijective_pow`). For `A = ℤ/n` this applies as soon as
`[G : H]` is prime to `n` (`AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`), and
relative to a subgroup `K ≥ H`, every homomorphism `H →+ ℤ/n` is the composite with the inclusion
of exactly one homomorphism `K →+ ℤ/n` when `[K : H]` is prime to `n`
(`AddMonoidHom.comp_inclusion_zmod_bijective_of_coprime`).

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
pull back to a given sign line of the cover. A subgroup whose finite index is divisible by a prime
`p` lies in the kernel of a nonzero homomorphism to `ℤ/p`
(`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`); for `p = 2`, a cover of even degree
factors through a double cover. The same holds relative to a subgroup `L ≥ H`, as for towers of
covers: when `p` divides the finite relative index of `H` in `L`, some nonzero `ι : L →+ ℤ/p` has
kernel, read in the ambient group, containing `H` and of index `p` in `L`
(`AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex`). A homomorphism on `L` vanishes on
an image `H = N.map L.subtype` exactly when it vanishes on `N`
(`AddMonoidHom.comp_inclusion_eq_zero_iff_of_eq_map`).

## Main results

* `MonoidHom.domRestrict_eq_comp_subtype`, `MonoidHom.domRestrict_comp_codRestrict`: restriction
  to a subgroup is composition with its inclusion, and undoes a corestriction.
* `MonoidHom.domRestrictHom_bijective_of_bijective_pow`,
  `AddMonoidHom.domRestrictHom_bijective_of_bijective_nsmul`: restriction to `H` is bijective
  when raising to the power `[G : H]` is bijective on the target.
* `AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`: restriction of homomorphisms to `ℤ/n`
  is bijective when `[G : H]` is prime to `n`.
* `AddMonoidHom.comp_inclusion_zmod_bijective_of_coprime`: the same for composition with the
  inclusion `H → K`, when `[K : H]` is prime to `n`.
* `AddMonoidHom.finite_setOf_comp_eq`: finitely many homomorphisms to a finite group have a given
  pullback along a homomorphism with image of finite index.
* `AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`: a subgroup of finite index divisible by
  a prime `p` lies in the kernel of a nonzero homomorphism to `ℤ/p`.
* `AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex`: for `H ≤ L` of finite relative
  index divisible by a prime `p`, a kernel of index `p` in `L` containing `H`.
* `AddMonoidHom.comp_inclusion_eq_zero_iff_of_eq_map`: a homomorphism on `L` vanishes on
  `N.map L.subtype` iff its restriction to `N` vanishes.
* `AddMonoidHom.domRestrict_ker_add_self`: adding `ι` does not change restrictions to `ker ι`.
* `AddMonoidHom.index_ker_zmod`: a nonzero homomorphism to `ℤ/p` has kernel of index `p`.
* `AddMonoidHom.domRestrict_eq_zero_iff_of_index_eq`: for `H` of index `p`, a homomorphism to
  `ℤ/p` vanishes on `H` iff it is zero or has kernel `H`.
* `AddMonoidHom.eq_of_ker_eq_zmod_two`: homomorphisms to `ℤ/2` with equal kernels are equal.
* `AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two`: the homomorphisms to `ℤ/2` vanishing on the
  kernel of a nonzero `ι` are `0` and `ι`.
* `AddMonoidHom.domRestrict_ker_eq_domRestrict_ker_iff_zmod_two`: the homomorphisms to `ℤ/2`
  restricting to the kernel of a nonzero `ι` like `χ₀` are `χ₀` and `χ₀ + ι`.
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
restriction of homomorphisms `G →* A` to the subgroup `H` is a bijection. This is
`MonoidHom.existsUnique_comp_subtype_eq` for a commutative group, where conjugation is trivial. -/
theorem domRestrictHom_bijective_of_bijective_pow (H : Subgroup G)
    (hA : Function.Bijective (powMonoidHom (α := A) H.index)) :
    Function.Bijective (domRestrictHom H A) := by
  have hpow : ⇑(powMonoidHom (α := A) H.index) = (· ^ H.index) := funext (powMonoidHom_apply _)
  rw [hpow] at hA
  refine (Function.bijective_iff_existsUnique _).2 fun ϕ ↦ ?_
  simp only [domRestrictHom_apply, domRestrict_eq_comp_subtype]
  exact existsUnique_comp_subtype_eq hA ϕ fun g h ↦
    congrArg ϕ (Subtype.ext (by simp [MulAut.conjNormal_apply]))

end MonoidHom

namespace AddMonoidHom

section Comm

variable {G : Type*} [AddCommGroup G]

/-- If multiplication by `[G : H]` is a bijection of the commutative group `A`, then
restriction of homomorphisms `G →+ A` to the subgroup `H` is a bijection. -/
theorem domRestrictHom_bijective_of_bijective_nsmul {A : Type*} [AddCommGroup A]
    (H : AddSubgroup G) (hA : Function.Bijective (nsmulAddMonoidHom (α := A) H.index)) :
    Function.Bijective (domRestrictHom H A) := by
  -- `Multiplicative` is a type synonym: `hA` and the conclusion are by definition the
  -- multiplicative statements for `Multiplicative G` and `Multiplicative A`.
  have h := MonoidHom.domRestrictHom_bijective_of_bijective_pow (A := Multiplicative A)
    (AddSubgroup.toSubgroup H) (by rw [AddSubgroup.index_toSubgroup]; exact hA)
  exact (toMultiplicative.bijective.of_comp_iff' _).1 (h.comp toMultiplicative.bijective)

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

/-- If `H ≤ K` and the relative index `[K : H]` is prime to `n`, every homomorphism `H →+ ℤ/n` is
the composite with the inclusion `H → K` of exactly one homomorphism `K →+ ℤ/n`. -/
theorem comp_inclusion_zmod_bijective_of_coprime {n : ℕ} {H K : AddSubgroup G} (h : H ≤ K)
    (hc : (H.relIndex K).Coprime n) :
    Function.Bijective fun ψ : K →+ ZMod n ↦ ψ.comp (AddSubgroup.inclusion h) := by
  set e := AddSubgroup.addSubgroupOfEquivOfLe h
  have hcomp : (fun ψ : K →+ ZMod n ↦ ψ.comp (AddSubgroup.inclusion h)) =
      (fun φ ↦ φ.comp e.symm.toAddMonoidHom) ∘ domRestrictHom (H.addSubgroupOf K) (ZMod n) := by
    ext ψ x
    exact congrArg ψ (Subtype.ext (by simp [e]))
  rw [hcomp]
  exact (Function.bijective_iff_has_inverse.2 ⟨fun φ ↦ φ.comp e.toAddMonoidHom,
    fun φ ↦ by ext; simp, fun φ ↦ by ext; simp⟩).comp
    (domRestrictHom_zmod_bijective_of_coprime _ hc)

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

/-- A homomorphism on `L` vanishes on a subgroup `H ≤ L` of the ambient group that is the image of a
subgroup `N` of `L` exactly when its restriction to `N` vanishes. -/
theorem comp_inclusion_eq_zero_iff_of_eq_map {A : Type*} [AddZeroClass A] {H L : AddSubgroup G}
    {N : AddSubgroup L} (hH : H = N.map L.subtype) (hHL : H ≤ L) (ψ : L →+ A) :
    ψ.comp (AddSubgroup.inclusion hHL) = 0 ↔ ψ.domRestrict N = 0 := by
  constructor
  · intro h
    ext ⟨g, hg⟩
    exact DFunLike.congr_fun h ⟨g, hH ▸ AddSubgroup.mem_map_of_mem L.subtype hg⟩
  · intro h
    ext ⟨g, hg⟩
    obtain ⟨g', hg', rfl⟩ := AddSubgroup.mem_map.1 (hH ▸ hg)
    exact DFunLike.congr_fun h ⟨g', hg'⟩

/-- **A subgroup of index `p` between `H` and `L`.** For subgroups `H ≤ L` of a commutative group
with finite relative index divisible by a prime `p`, there is a nonzero `ι : L →+ ℤ/p` whose
kernel, read as a subgroup of the ambient group, contains `H` and has index `p` in `L`. For
`p = 2`, a cover of even degree factors through the double cover cut out by `ι`. -/
theorem exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex {G : Type*} [AddCommGroup G] {p : ℕ}
    [Fact p.Prime] {H L : AddSubgroup G} (hHL : H ≤ L) (hH : H.relIndex L ≠ 0)
    (h : p ∣ H.relIndex L) :
    ∃ ι : L →+ ZMod p, ι ≠ 0 ∧ H ≤ ι.ker.map L.subtype ∧ (ι.ker.map L.subtype).relIndex L = p := by
  have : (H.addSubgroupOf L).FiniteIndex := ⟨hH⟩
  obtain ⟨ι, hι, hle⟩ := exists_ne_zero_le_ker_zmod_of_dvd_index (H := H.addSubgroupOf L) h
  refine ⟨ι, hι, fun x hx ↦ AddSubgroup.mem_map.2
    ⟨⟨x, hHL hx⟩, hle (AddSubgroup.mem_addSubgroupOf.2 hx), rfl⟩, ?_⟩
  -- The relative index of the image of `ker ι` in `L` is the index of `ker ι`.
  have hmap := AddSubgroup.relIndex_map_map_of_injective ι.ker ⊤ L.subtype_injective
  rw [← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype,
    AddSubgroup.relIndex_top_right] at hmap
  rw [hmap, index_ker_zmod hι]

end AddMonoidHom

namespace TauCeti

open Module

variable {Λ : Type*} [AddCommGroup Λ]

/-- **Pullback to the double cover.** On a lattice of rank two, let `ι` be a nonzero homomorphism
to `ℤ/2` and `χ` one that does not vanish on `ker ι`. Then the homomorphisms to `ℤ/2` that do not
vanish on `ker ι` are exactly `χ` and `χ + ι`, which have the same restriction to `ker ι` by
`AddMonoidHom.domRestrict_ker_add_self`. -/
theorem setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two [Module.Free ℤ Λ]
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
theorem domRestrictHom_injective_or_exists_or_forall_eq_zero [Module.Free ℤ Λ]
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
