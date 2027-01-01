/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Module.Torsion.Free.Quotient
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.GroupTheory.Finiteness

/-!
# Homomorphisms with values in two subgroups

Let `M` be a finitely generated monoid, `a : P → I` a homomorphism of commutative groups
and `W` a subgroup of `I`. This file compares two subgroups of the group of homomorphisms `M → I`:
those that lift along `a`, and those with values in `W`. The second one is written as the
intersection of the preimages of `W` under the evaluations at the elements of `M`.

* If `a(P)` and `W` together have finite index in `I`, and `W` contains the torsion of `I`, then the
  two subgroups together have finite index.
* If `a(P) ∩ W` is finitely generated, then so is the intersection of the two subgroups.

For `M` free these are statements about finite powers of `I`. If `M` is a group, its torsion does no
harm in the first one because every homomorphism maps it into `W`.

For `I` the finite ideles of a number field, `P` the nonzero elements of the field and `W` the
everywhere integral units, the hypotheses are the finiteness of the class group and Dirichlet's unit
theorem, and the conclusions concern the diagonalizable group with character group `M`.

## Main results

* `MonoidHom.finiteIndex_range_compHom_sup`: the first statement.
* `MonoidHom.isMulFG_range_compHom_inf`: the second statement.
-/

public section

namespace MonoidHom

variable {M P I : Type*} [Monoid M] [IsMulFG M] [CommGroup P] [CommGroup I]

/-- Let `M` be a finitely generated monoid, `a : P → I` a homomorphism of commutative
groups and `W` a subgroup of `I` that contains the torsion. If the image of `a` and `W` together
have finite index in `I`, then the homomorphisms `M → I` that lift along `a` and those with values
in `W` together have finite index in the group of all homomorphisms `M → I`. -/
theorem finiteIndex_range_compHom_sup (a : P →* I) (W : Subgroup I) [(a.range ⊔ W).FiniteIndex]
    (hW : ∀ x, IsOfFinOrder x → x ∈ W) :
    ((compHom (M := M) a).range ⊔ ⨅ x : M, W.comap (eval x)).FiniteIndex := by
  refine Subgroup.finiteIndex_of_le
    (H := (compHom (M := M) (QuotientGroup.mk' (a.range ⊔ W))).ker) fun f hf ↦ ?_
  -- The values of `f` lie in a finitely generated subgroup `N`.
  obtain ⟨S, hS, hSM⟩ := Monoid.exists_finite_of_isMulFG M
  let N := Subgroup.closure (f '' S)
  have hN : N.FG := (Subgroup.fg_iff N).2 ⟨_, rfl, hS.image f⟩
  have hfN (x : M) : f x ∈ N := by
    have : (⊤ : Submonoid M) ≤ N.toSubmonoid.comap f := by
      rw [← hSM, Submonoid.closure_le]
      exact fun x hx ↦ Subgroup.subset_closure ⟨x, hx, rfl⟩
    exact this (Submonoid.mem_top x)
  have hNq : N ≤ a.range ⊔ W := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨x, _, rfl⟩
    have hx := DFunLike.congr_fun (mem_ker.1 hf) x
    rwa [compHom_apply_apply, comp_apply, QuotientGroup.mk'_apply, one_apply,
      QuotientGroup.eq_one_iff] at hx
  -- Modulo `W` the elements of `N` come from `P`, and the torsion of `N` lies in `W`, so the
  -- projection of `N` to `I ⧸ W` lifts to `P`.
  let s : P →* I ⧸ W := (QuotientGroup.mk' W).comp a
  have hs (x : N) : (QuotientGroup.mk' W).comp N.subtype x ∈ s.range := by
    obtain ⟨_, ⟨y, rfl⟩, w, hw, h⟩ := Subgroup.mem_sup.1 (hNq x.property)
    refine ⟨y, QuotientGroup.eq.2 ?_⟩
    rwa [Subgroup.subtype_apply, ← h, inv_mul_cancel_left]
  let t : N →* s.range := ((QuotientGroup.mk' W).comp N.subtype).codRestrict s.range hs
  have ht (x : N) (hx : IsOfFinOrder x) : t x = 1 := Subtype.ext <| by
    simpa [t] using hW _ (N.subtype.isOfFinOrder hx)
  obtain ⟨p, hp⟩ : ∃ p : N →* P, s.rangeRestrict.comp p = t := by
    have : Module.Finite ℤ (Additive N) :=
      Module.Finite.iff_addGroup_fg.2 <| GroupFG.iff_add_fg.1 <| (Group.fg_iff_subgroup_fg N).2 hN
    obtain ⟨p, hp⟩ := TauCeti.exists_comp_eq_of_torsion_le_ker
      (g := (toAdditive s.rangeRestrict).toIntLinearMap) s.rangeRestrict_surjective
      (φ := (toAdditive t).toIntLinearMap) fun x hx ↦ by
        induction x with | ofMul x =>
        rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, toAdditive_apply_apply, toMul_ofMul,
          ht x (isOfFinAddOrder_ofMul_iff.1 (TauCeti.mem_torsion_int_iff.1 hx)), ofMul_one]
    refine ⟨toAdditive.symm p.toAddMonoidHom, MonoidHom.ext fun x ↦ ?_⟩
    simpa using congrArg Additive.toMul (LinearMap.congr_fun hp (.ofMul x))
  let p' : M →* P := p.comp (f.codRestrict N hfN)
  have hw (x : M) : ((a.comp p')⁻¹ * f) x ∈ W := by
    have h := congrArg Subtype.val (DFunLike.congr_fun hp (f.codRestrict N hfN x))
    simpa [s, t, p', QuotientGroup.eq] using h
  exact Subgroup.mem_sup.2 ⟨a.comp p', ⟨p', rfl⟩, (a.comp p')⁻¹ * f,
    by simpa [Subgroup.mem_iInf] using hw, mul_inv_cancel_left _ _⟩

/-- Let `M` be a finitely generated monoid, `a : P → I` a homomorphism of commutative
groups and `W` a subgroup of `I` such that the intersection of `W` with the image of `a` is finitely
generated. Then the homomorphisms `M → I` that lift along `a` and have values in `W` form a finitely
generated group. -/
theorem isMulFG_range_compHom_inf (a : P →* I) (W : Subgroup I) [IsMulFG ↥(a.range ⊓ W)] :
    IsMulFG ↥((compHom (M := M) a).range ⊓ ⨅ x : M, W.comap (eval x)) := by
  -- Such a homomorphism is determined by its values on a finite set of generators of `M`.
  obtain ⟨S, hS, hSM⟩ := Monoid.exists_finite_of_isMulFG M
  have := hS.to_subtype
  have h (f : ↥((compHom (M := M) a).range ⊓ ⨅ x : M, W.comap (eval x))) (x : M) :
      (eval x).comp (Subgroup.subtype _) f ∈ a.range ⊓ W := by
    obtain ⟨_, ⟨p, rfl⟩, hw⟩ := f
    exact ⟨⟨p x, by simp⟩, Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hw x)⟩
  let r : ↥((compHom (M := M) a).range ⊓ ⨅ x : M, W.comap (eval x)) →* (S → ↥(a.range ⊓ W)) :=
    MonoidHom.pi fun x ↦ ((eval x.val).comp (Subgroup.subtype _)).codRestrict _ fun f ↦ h f x
  exact .of_injective r fun f g hfg ↦ Subtype.ext <|
    eq_of_eqOn_denseM hSM fun x hx ↦ by
      simpa [r] using congrArg Subtype.val (congrFun hfg ⟨x, hx⟩)

end MonoidHom
