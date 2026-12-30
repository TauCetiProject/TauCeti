/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.Index.Comap

/-!
# Commuting endomorphisms with finite kernels

Let `f` and `g` be commuting endomorphisms of a group, with finite kernels, and let `g` be
surjective. Then the range of `f` contains the kernel of `g`. Indeed the kernel of `f ∘ g = g ∘ f`
has `|ker g| * |ker f|` elements when counted along `g`, and `|ker f| * |ker g ∩ range f|` elements
when counted along `f`.

This applies to an endomorphism `f` of a divisible abelian group `M` and to multiplication by an
integer `n` on the subgroup of the elements of `M` killed by a power of `n`. If each power of `n`
kills only finitely many elements of `M`, and `f` has finite kernel on this subgroup, then `f` maps
it onto itself. For example, on the points of an abelian
variety over an algebraic closure of a finite field, this shows that Frobenius minus the identity is
surjective on `n`-power torsion.

## Main results

* `MonoidHom.ker_le_range_of_comp_eq_comp`: the inclusion `ker g ≤ range f`.
* `AddMonoidHom.exists_apply_eq_of_pow_zsmul_eq_zero`: the application to elements killed by a power
  of an integer.
-/

public section

/-- **Commuting endomorphisms with finite kernels.** Let `f` and `g` be commuting endomorphisms of
a group with finite kernels. If `g` is surjective, the range of `f` contains the kernel of `g`. -/
@[to_additive /-- **Commuting endomorphisms with finite kernels.** Let `f` and `g` be commuting
endomorphisms of an additive group with finite kernels. If `g` is surjective, the range of `f`
contains the kernel of `g`. -/]
theorem MonoidHom.ker_le_range_of_comp_eq_comp {G : Type*} [Group G] {f g : G →* G}
    [Finite f.ker] [Finite g.ker] (h : f.comp g = g.comp f) (hg : Function.Surjective g) :
    g.ker ≤ f.range := by
  -- count the kernel of `f ∘ g = g ∘ f` in two ways
  have hcard : Nat.card (f.ker.comap g) = Nat.card (g.ker.comap f) := by
    rw [MonoidHom.comap_ker, MonoidHom.comap_ker, h]
  rw [Subgroup.natCard_comap, Subgroup.natCard_comap, MonoidHom.range_eq_top.2 hg, top_inf_eq,
    mul_comm, Nat.mul_right_inj Nat.card_pos.ne'] at hcard
  exact inf_eq_right.1 (Subgroup.eq_of_le_of_card_ge inf_le_right hcard.le)

/-- **Endomorphisms with finite kernel on `n`-power torsion are surjective there.** Let `f` be an
endomorphism of an additive commutative group `M` on which multiplication by `n` is surjective.
Suppose that `f` kills only finitely many of the elements that are killed by a power of `n`. Let `y`
be killed by `n ^ j`, and suppose that `n ^ j` kills only finitely many elements. Then `y` is the
image under `f` of an element that is killed by a power of `n`. -/
theorem AddMonoidHom.exists_apply_eq_of_pow_zsmul_eq_zero {M : Type*} [AddCommGroup M] {n : ℤ}
    (hn : Function.Surjective fun x : M ↦ n • x) (f : M →+ M)
    (hf : {x : M | f x = 0 ∧ ∃ i : ℕ, n ^ i • x = 0}.Finite) {j : ℕ}
    (hj : {x : M | n ^ j • x = 0}.Finite) {y : M} (hy : n ^ j • y = 0) :
    ∃ x : M, (∃ i : ℕ, n ^ i • x = 0) ∧ f x = y := by
  -- the subgroup `T` of the elements killed by a power of `n`, with the restrictions `f'` of `f`
  -- and `g` of multiplication by `n ^ j`
  let T : AddSubgroup M := (Submodule.torsion' ℤ M (Submonoid.powers n)).toAddSubgroup
  have hT {x : M} : x ∈ T ↔ ∃ i : ℕ, n ^ i • x = 0 := by
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_torsion'_iff, Subtype.exists]
    simp only [Submonoid.mem_powers_iff, Submonoid.mk_smul, exists_prop, exists_exists_eq_and]
  let f' : T →+ T := (f.comp T.subtype).codRestrict T fun x ↦ by
    obtain ⟨i, hi⟩ := hT.1 x.property
    exact hT.2 ⟨i, by rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, ← map_zsmul, hi,
      map_zero]⟩
  let g : T →+ T := zsmulAddGroupHom (n ^ j)
  have hf' (x : T) : (f' x : M) = f x := rfl
  have hg' (x : T) : (g x : M) = n ^ j • (x : M) := rfl
  have hker {e : T →+ T} {x : T} : x ∈ e.ker ↔ (e x : M) = 0 := by
    rw [AddMonoidHom.mem_ker, ZeroMemClass.coe_eq_zero]
  have : Finite f'.ker := by
    have := hf.to_subtype
    exact Finite.of_injective (fun x ↦ (⟨x, (hf' x).symm.trans (hker.1 x.property),
      hT.1 (x : T).property⟩ : {x : M | f x = 0 ∧ ∃ i : ℕ, n ^ i • x = 0}))
      fun a b hab ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  have : Finite g.ker := by
    have := hj.to_subtype
    exact Finite.of_injective (fun x ↦ (⟨x, (hg' x).symm.trans (hker.1 x.property)⟩ :
      {x : M | n ^ j • x = 0})) fun a b hab ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨i, hi⟩ := hT.1 x.property
    obtain ⟨z, hz⟩ := hn.iterate j x
    replace hz : n ^ j • z = x := (congrFun (smul_iterate n j) z).symm.trans hz
    exact ⟨⟨z, hT.2 ⟨i + j, by rw [pow_add, mul_smul, hz, hi]⟩⟩, Subtype.ext ((hg' _).trans hz)⟩
  have hcomm : f'.comp g = g.comp f' := AddMonoidHom.ext fun x ↦ map_zsmul f' (n ^ j) x
  obtain ⟨x, hx⟩ := AddMonoidHom.ker_le_range_of_comp_eq_comp hcomm hg
    (hker.2 ((hg' ⟨y, hT.2 ⟨j, hy⟩⟩).trans hy))
  exact ⟨x, hT.1 x.property, (hf' x).symm.trans (congrArg Subtype.val hx)⟩
