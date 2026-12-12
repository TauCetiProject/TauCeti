/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.GroupTheory.TitsSystem.Coxeter
public import TauCeti.GroupTheory.TitsSystem.FixedPoints.Basic
public import TauCeti.GroupTheory.TitsSystem.Parabolic.DoubleCoset
public import TauCeti.GroupTheory.TitsSystem.Subgroup

/-!
# The Tits system on the fixed points of an endomorphism

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W` and simple reflections `S`, let
`F` be an endomorphism of `G` mapping `B` into `B` and `N` into `N`, and let `σ` be the induced
endomorphism of `W`. Write `G^F`, `B^F` and `N^F` for the fixed points. Suppose that the fixed
part of every Bruhat cell `B w B` with `σ w = w` is one double coset `B^F n B^F` of a fixed
representative `n` of `w`, as `TauCeti.TitsSystem.bruhatCell_inter_fixedSubgroup_eq_doubleCoset`
proves when the cells have a sharp normal form. Then `N^F / (B^F ∩ N^F)` is the group `W^σ` of
fixed points of `σ`, and `G^F = ⨆ w ∈ W^σ, B^F w B^F`.

This file makes `(B^F, N^F)` a Tits system on `G^F`. Its simple reflections are a set `R` of
generators of `W^σ` such that every `r ∈ R` lies in a parabolic subgroup `W_J`, for some `J ⊆ S`,
whose only elements fixed by `σ` are `1` and `r`. For such an `r`, with fixed representative `n`,
and a fixed element `m` of `N`,

```text
(B^F n B^F) (B^F m B^F) ⊆ (P_J m B)^F = ⨆ v ∈ W_J ∩ W^σ, (B v m B)^F = B^F m B^F ∪ B^F n m B^F,
```

which is the multiplication axiom of a Tits system. For a Steinberg endomorphism of a reductive
group, `σ` permutes `S`, and `R` consists of the longest elements of the finite groups `W_J` for
the orbits `J` of `σ` on `S` (Steinberg, Theorem 33; Carter, §13.5). When every simple reflection
has a fixed representative, `σ` is the identity and `R = S` with `J = {s}`: this case needs no
hypothesis on `W`, and its Weyl group is irreducible exactly when `W` is.

No finiteness, surjectivity or Lang-type hypothesis on `F` is used. The nondegeneracy axiom, that
no simple reflection normalizes `B^F`, is a hypothesis: it fails when `B^F` is too small, for
instance for the trivial endomorphism.

## Main declarations

* `TauCeti.TitsSystem.range_comapWeylGroupHom_subtype_fixedSubgroup`: the classes of the fixed
  elements of `N` are the Weyl elements fixed by the induced endomorphism.
* `TauCeti.TitsSystem.doubleCoset_mul_doubleCoset_inf_fixedSubgroup_subset`: the multiplication
  axiom for the double cosets of `B^F`.
* `TauCeti.TitsSystem.fixedPoints`: the Tits system `(B^F, N^F)` on the fixed points.
* `TauCeti.TitsSystem.fixedPointsWeylGroupMulEquiv`: its Weyl group is `W^σ`.
* `TauCeti.TitsSystem.fixedPoints_simple` and `TauCeti.TitsSystem.fixedPoints_bruhatCell`: its
  simple reflections are the elements of `R`, and its Bruhat cells are the fixed points of the
  Bruhat cells of `G`.
* `TauCeti.TitsSystem.closure_simple_eq_fixedSubgroup_weylMap`: the simple reflections generate
  the fixed Weyl elements when every simple reflection has a fixed representative. With
  `TauCeti.TitsSystem.exists_mem_closure_and_forall_eq_one_or_eq`, this gives the hypotheses on
  `R = S`.
* `TauCeti.TitsSystem.isIrreducible_fixedPoints_simple_iff`: in that case the Tits system on the
  fixed points is irreducible exactly when the original one is.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11, Theorem 33.
* R. W. Carter, *Simple Groups of Lie Type*, §13.5.
-/

public section

open scoped Pointwise
open DoubleCoset

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G) (F : G →* G)
  (hB : ∀ b ∈ T.subgroupB, F b ∈ T.subgroupB) (hN : ∀ n ∈ T.subgroupN, F n ∈ T.subgroupN)

/-! ### The Weyl quotient of the fixed points -/

/-- The class of a fixed element of `N` in the Weyl group is fixed by the induced endomorphism of
the Weyl group. -/
theorem range_comapWeylGroupHom_subtype_fixedSubgroup_le :
    (T.comapWeylGroupHom (fixedSubgroup F).subtype).range ≤
      fixedSubgroup (T.weylMap T F hB hN) := by
  intro w hw
  rw [T.mem_range_comapWeylGroupHom_iff, Subgroup.range_subtype] at hw
  obtain ⟨n, hn, rfl⟩ := hw
  exact T.weylMap_mk_of_map_eq F hB hN hn

/-- If every Weyl element fixed by the induced endomorphism has a fixed representative in `N`, then
the classes of the fixed elements of `N` are exactly the fixed Weyl elements. -/
theorem range_comapWeylGroupHom_subtype_fixedSubgroup
    (hrep : ∀ w ∈ fixedSubgroup (T.weylMap T F hB hN), ∃ n : T.subgroupN,
      QuotientGroup.mk n = w ∧ F n = n) :
    (T.comapWeylGroupHom (fixedSubgroup F).subtype).range =
      fixedSubgroup (T.weylMap T F hB hN) := by
  refine le_antisymm (T.range_comapWeylGroupHom_subtype_fixedSubgroup_le F hB hN) fun w hw ↦ ?_
  obtain ⟨n, rfl, hn⟩ := hrep w hw
  rw [T.mem_range_comapWeylGroupHom_iff, Subgroup.range_subtype]
  exact ⟨n, hn, rfl⟩

/-! ### The multiplication axiom -/

section Cell

variable (hcell : ∀ w ∈ fixedSubgroup (T.weylMap T F hB hN), ∃ n : T.subgroupN,
  QuotientGroup.mk n = w ∧ F n = n ∧ T.bruhatCell w ∩ (fixedSubgroup F : Set G) ⊆
    doubleCoset (n : G) (T.subgroupB ⊓ fixedSubgroup F : Subgroup G)
      (T.subgroupB ⊓ fixedSubgroup F : Subgroup G))

include hcell

/-- **The multiplication axiom on the fixed points.** Let `n` and `m` be fixed elements of `N`,
and suppose that the class of `n` lies in a parabolic subgroup `W_J` of the Weyl group whose only
elements fixed by the induced endomorphism are `1` and that class. If the fixed part of every cell
with fixed index is one double coset of the fixed points of `B`, then
`(B^F n B^F) (B^F m B^F) ⊆ B^F n m B^F ∪ B^F m B^F`. -/
theorem doubleCoset_mul_doubleCoset_inf_fixedSubgroup_subset {J : Set T.simple}
    {n m : T.subgroupN} (hn : F n = n) (hm : F m = m)
    (hnJ : QuotientGroup.mk n ∈ Subgroup.closure (Subtype.val '' J))
    (hJ : ∀ v ∈ Subgroup.closure (Subtype.val '' J), T.weylMap T F hB hN v = v →
      v = 1 ∨ v = QuotientGroup.mk n) :
    doubleCoset (n : G) (T.subgroupB ⊓ fixedSubgroup F : Subgroup G)
          (T.subgroupB ⊓ fixedSubgroup F : Subgroup G) *
        doubleCoset (m : G) (T.subgroupB ⊓ fixedSubgroup F : Subgroup G)
          (T.subgroupB ⊓ fixedSubgroup F : Subgroup G) ⊆
      doubleCoset ((n * m : T.subgroupN) : G) (T.subgroupB ⊓ fixedSubgroup F : Subgroup G)
          (T.subgroupB ⊓ fixedSubgroup F : Subgroup G) ∪
        doubleCoset (m : G) (T.subgroupB ⊓ fixedSubgroup F : Subgroup G)
          (T.subgroupB ⊓ fixedSubgroup F : Subgroup G) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨ha, haF⟩ := T.doubleCoset_inf_fixedSubgroup_subset F hn ha
  obtain ⟨hb, hbF⟩ := T.doubleCoset_inf_fixedSubgroup_subset F hm hb
  have habF : a * b ∈ fixedSubgroup F := mul_mem haF hbF
  -- The product lies in `P_J m B`, hence in the cell of `v m` for some `v ∈ W_J`.
  obtain ⟨v, hv, hab⟩ := (T.mem_standardParabolic_mul_bruhatCell_iff J _ _).mp
    (Set.mul_mem_mul (T.bruhatCell_subset_standardParabolic_of_mem_closure hnJ ha) hb)
  -- The cell of a fixed point has a fixed index, so `v` is fixed.
  have hv' : T.weylMap T F hB hN v = v := by
    have h := T.weylMap_eq_self_of_mem_bruhatCell F hB hN hab habF
    rwa [map_mul, T.weylMap_mk_of_map_eq F hB hN hm, mul_left_inj] at h
  have hnm : F (n * m : T.subgroupN) = (n * m : T.subgroupN) := by
    rw [Subgroup.coe_mul, map_mul, hn, hm]
  rcases hJ v hv hv' with rfl | rfl
  · rw [one_mul] at hab
    exact Or.inr ((T.bruhatCell_inter_fixedSubgroup_eq_doubleCoset_of_forall F hB hN hcell
      hm).subset ⟨hab, habF⟩)
  · rw [← QuotientGroup.mk_mul] at hab
    exact Or.inl ((T.bruhatCell_inter_fixedSubgroup_eq_doubleCoset_of_forall F hB hN hcell
      hnm).subset ⟨hab, habF⟩)

/-- If the fixed part of every cell with fixed index is one double coset of the fixed points of
`B`, represented by a fixed element of `N`, then the classes of the fixed elements of `N` are
exactly the fixed Weyl elements. -/
theorem range_comapWeylGroupHom_subtype_fixedSubgroup_of_forall :
    (T.comapWeylGroupHom (fixedSubgroup F).subtype).range = fixedSubgroup (T.weylMap T F hB hN) :=
  T.range_comapWeylGroupHom_subtype_fixedSubgroup F hB hN fun w hw ↦
    let ⟨n, hn, hFn, _⟩ := hcell w hw
    ⟨n, hn, hFn⟩

end Cell

/-! ### The Tits system -/

section TitsSystem

variable (R : Set T.WeylGroup)
  (hcell : ∀ w ∈ fixedSubgroup (T.weylMap T F hB hN), ∃ n : T.subgroupN,
    QuotientGroup.mk n = w ∧ F n = n ∧ T.bruhatCell w ∩ (fixedSubgroup F : Set G) ⊆
      doubleCoset (n : G) (T.subgroupB ⊓ fixedSubgroup F : Subgroup G)
        (T.subgroupB ⊓ fixedSubgroup F : Subgroup G))
  (hR : Subgroup.closure R = fixedSubgroup (T.weylMap T F hB hN))
  (hpar : ∀ r ∈ R, ∃ J : Set T.simple, r ∈ Subgroup.closure (Subtype.val '' J) ∧
    ∀ v ∈ Subgroup.closure (Subtype.val '' J), T.weylMap T F hB hN v = v → v = 1 ∨ v = r)
  (hconj : ∀ r ∈ R, ∃ n : T.subgroupN, QuotientGroup.mk n = r ∧ F n = n ∧
    ∃ b ∈ T.subgroupB ⊓ fixedSubgroup F, (n : G) * b * (n : G)⁻¹ ∉ T.subgroupB)

include hR hpar in
/-- A generator of the fixed Weyl elements that is the only nontrivial fixed element of a
parabolic subgroup is an involution or trivial. -/
private theorem mul_self_eq_one_of_mem {r : T.WeylGroup} (hr : r ∈ R) : r * r = 1 := by
  obtain ⟨J, hrJ, hJ⟩ := hpar r hr
  have hfix : T.weylMap T F hB hN r = r := by
    have h : r ∈ Subgroup.closure R := Subgroup.subset_closure hr
    rwa [hR] at h
  rcases hJ r⁻¹ (inv_mem hrJ) (by rw [map_inv, hfix]) with h | h
  · rw [inv_eq_one.mp h, one_mul]
  · exact (congrArg (· * r) h).symm.trans (inv_mul_cancel r)

include hcell hR in
/-- The classes of the fixed elements of `N` whose image in the Weyl group lies in the generating
set `R` generate the Weyl quotient of the fixed points. -/
private theorem closure_preimage_comapWeylGroupHom_subtype :
    Subgroup.closure (T.comapWeylGroupHom (fixedSubgroup F).subtype ⁻¹' R) = ⊤ := by
  have hrange := T.range_comapWeylGroupHom_subtype_fixedSubgroup_of_forall F hB hN hcell
  rw [MonoidHom.closure_preimage_eq_of_injective _ (T.comapWeylGroupHom_injective _)
    ((Subgroup.closure_le _).mp (hR.trans hrange.symm).le), hR, ← hrange]
  exact eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩

/-- **The Tits system on the fixed points of an endomorphism.** Let `F` be an endomorphism of a
group with a Tits system `(B, N)` mapping `B` into `B` and `N` into `N`, such that the fixed part
of every Bruhat cell with fixed index is one double coset of the fixed points of `B`, represented
by a fixed element of `N`. Let `R` be a set of generators of the group of Weyl elements fixed by
the induced endomorphism such that every `r ∈ R` is the only nontrivial fixed element of a
parabolic subgroup of the Weyl group, and has a fixed representative that does not normalize the
fixed points of `B`. Then the fixed points of `B` and of `N` form a Tits system on the fixed
points of `F`, whose simple reflections are the classes of the fixed elements of `N` whose class
in the Weyl group lies in `R`. -/
noncomputable def fixedPoints : TitsSystem (fixedSubgroup F) where
  -- These are `T.subgroupB.subgroupOf (fixedSubgroup F)` and
  -- `T.subgroupN.subgroupOf (fixedSubgroup F)`, written as preimages so that the Weyl quotient
  -- is the domain of `T.comapWeylGroupHom (fixedSubgroup F).subtype`.
  subgroupB := T.subgroupB.comap (fixedSubgroup F).subtype
  subgroupN := T.subgroupN.comap (fixedSubgroup F).subtype
  closure_subgroupB_union_subgroupN := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨n, hn, hz⟩ := T.exists_mem_doubleCoset_of_mem_fixedSubgroup F hB hN hcell z.property
    obtain ⟨b, hb, b', hb', he⟩ := mem_doubleCoset.mp hz
    have hz : (⟨b, hb.2⟩ * ⟨n, hn⟩ * ⟨b', hb'.2⟩ : fixedSubgroup F) = z := Subtype.ext he.symm
    rw [← hz]
    exact mul_mem (mul_mem (Subgroup.subset_closure (Or.inl hb.1))
      (Subgroup.subset_closure (Or.inr n.property))) (Subgroup.subset_closure (Or.inl hb'.1))
  intersection_normal := inferInstance
  simple := T.comapWeylGroupHom (fixedSubgroup F).subtype ⁻¹' R
  closure_simple := T.closure_preimage_comapWeylGroupHom_subtype F hB hN R hcell hR
  exists_simpleRep_mul_self_mem s hs := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective s
    refine ⟨r, rfl, (QuotientGroup.eq_one_iff (r * r)).mp ?_⟩
    apply T.comapWeylGroupHom_injective (fixedSubgroup F).subtype
    rw [QuotientGroup.mk_mul, map_mul, map_one]
    exact T.mul_self_eq_one_of_mem F hB hN R hR hpar hs
  mul_doubleCoset_subset s hs := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective s
    refine ⟨r, rfl, fun w ↦ ?_⟩
    obtain ⟨J, hrJ, hJ⟩ := hpar _ hs
    rw [comapWeylGroupHom_mk] at hrJ hJ
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Subgroup.comap_subtype] at ha hb ⊢
    rw [mem_doubleCoset_subgroupOf_iff] at ha hb
    have h := T.doubleCoset_mul_doubleCoset_inf_fixedSubgroup_subset F hB hN hcell
      (n := (fixedSubgroup F).subtype.subgroupComap T.subgroupN r)
      (m := (fixedSubgroup F).subtype.subgroupComap T.subgroupN w)
      r.val.property w.val.property hrJ hJ (Set.mul_mem_mul ha hb)
    rw [Set.mem_union, mem_doubleCoset_subgroupOf_iff, mem_doubleCoset_subgroupOf_iff]
    exact h
  exists_conj_not_mem s hs := by
    obtain ⟨n, hn, hFn, b, hb, hnb⟩ := hconj _ hs
    refine ⟨⟨⟨n, hFn⟩, n.property⟩, T.comapWeylGroupHom_injective (fixedSubgroup F).subtype ?_,
      ⟨⟨b, hb.2⟩, hb.1⟩, hnb⟩
    exact (T.comapWeylGroupHom_mk _ _).trans hn

/-- The subgroup `B` of the Tits system on the fixed points consists of the fixed points of
`B`. -/
@[simp]
theorem fixedPoints_subgroupB :
    (T.fixedPoints F hB hN R hcell hR hpar hconj).subgroupB =
      T.subgroupB.subgroupOf (fixedSubgroup F) :=
  (rfl)

/-- The subgroup `N` of the Tits system on the fixed points consists of the fixed points of
`N`. -/
@[simp]
theorem fixedPoints_subgroupN :
    (T.fixedPoints F hB hN R hcell hR hpar hconj).subgroupN =
      T.subgroupN.subgroupOf (fixedSubgroup F) :=
  (rfl)

/-- The Weyl group of the Tits system on the fixed points is the group of Weyl elements fixed by
the induced endomorphism of the Weyl group. -/
noncomputable def fixedPointsWeylGroupMulEquiv :
    (T.fixedPoints F hB hN R hcell hR hpar hconj).WeylGroup ≃*
      fixedSubgroup (T.weylMap T F hB hN) :=
  (MonoidHom.ofInjective (T.comapWeylGroupHom_injective (fixedSubgroup F).subtype)).trans
    (MulEquiv.subgroupCongr
      (T.range_comapWeylGroupHom_subtype_fixedSubgroup_of_forall F hB hN hcell))

/-- The identification of the Weyl group of the fixed points with the fixed Weyl elements is the
homomorphism of Weyl quotients induced by the inclusion of the fixed points, followed by the
inclusion of the fixed Weyl elements in the Weyl group. -/
private theorem coe_fixedPointsWeylGroupMulEquiv
    (w : (T.fixedPoints F hB hN R hcell hR hpar hconj).WeylGroup) :
    (T.fixedPointsWeylGroupMulEquiv F hB hN R hcell hR hpar hconj w : T.WeylGroup) =
      T.comapWeylGroupHom (fixedSubgroup F).subtype w := by
  rw [fixedPointsWeylGroupMulEquiv]
  -- The Weyl group of `T.fixedPoints` is the domain of
  -- `T.comapWeylGroupHom (fixedSubgroup F).subtype`.
  exact (MulEquiv.subgroupCongr_apply
    (T.range_comapWeylGroupHom_subtype_fixedSubgroup_of_forall F hB hN hcell) _).trans
    (MonoidHom.ofInjective_apply _)

/-- The identification of the Weyl group of the fixed points with the fixed Weyl elements sends
the class of a fixed element of `N` to its class in the Weyl group. -/
@[simp]
theorem coe_fixedPointsWeylGroupMulEquiv_mk
    (n : (T.fixedPoints F hB hN R hcell hR hpar hconj).subgroupN) :
    (T.fixedPointsWeylGroupMulEquiv F hB hN R hcell hR hpar hconj (QuotientGroup.mk n) :
        T.WeylGroup) =
      QuotientGroup.mk (⟨((n : fixedSubgroup F) : G), by
        simpa only [fixedPoints_subgroupN, Subgroup.mem_subgroupOf] using n.property⟩ :
        T.subgroupN) := by
  rw [coe_fixedPointsWeylGroupMulEquiv]
  -- The subgroup `N` of `T.fixedPoints` is `T.subgroupN.comap (fixedSubgroup F).subtype`.
  exact T.comapWeylGroupHom_mk (fixedSubgroup F).subtype n

/-- The simple reflections of the Tits system on the fixed points correspond to the chosen
generators `R` of the fixed Weyl elements. -/
theorem fixedPoints_simple :
    (T.fixedPoints F hB hN R hcell hR hpar hconj).simple =
      (fun w ↦ (T.fixedPointsWeylGroupMulEquiv F hB hN R hcell hR hpar hconj w : T.WeylGroup)) ⁻¹'
        R := by
  ext w
  rw [Set.mem_preimage, coe_fixedPointsWeylGroupMulEquiv]
  -- The simple reflections of `T.fixedPoints` are defined as the preimage of `R` under
  -- `T.comapWeylGroupHom (fixedSubgroup F).subtype`.
  exact Iff.rfl

/-- The Bruhat cells of the Tits system on the fixed points are the fixed points of the Bruhat
cells of the ambient group whose index is fixed by the induced endomorphism. -/
theorem fixedPoints_bruhatCell (w : (T.fixedPoints F hB hN R hcell hR hpar hconj).WeylGroup) :
    (T.fixedPoints F hB hN R hcell hR hpar hconj).bruhatCell w =
      (fixedSubgroup F).subtype ⁻¹' T.bruhatCell
        (T.fixedPointsWeylGroupMulEquiv F hB hN R hcell hR hpar hconj w : T.WeylGroup) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [coe_fixedPointsWeylGroupMulEquiv_mk, bruhatCell_mk, fixedPoints_subgroupB]
  ext z
  rw [mem_doubleCoset_subgroupOf_iff, Set.mem_preimage, Subgroup.coe_subtype]
  have h := T.bruhatCell_inter_fixedSubgroup_eq_doubleCoset_of_forall F hB hN hcell
    (n := ⟨((n : fixedSubgroup F) : G), n.property⟩) n.val.property
  exact ⟨fun hz ↦ (h.superset hz).1, fun hz ↦ h.subset ⟨hz, z.property⟩⟩

end TitsSystem

/-! ### Fixed representatives of the simple reflections -/

section Simple

/-- If every simple reflection has a fixed representative in `N`, then the simple reflections
generate the group of Weyl elements fixed by the induced endomorphism, which is the whole Weyl
group. -/
theorem closure_simple_eq_fixedSubgroup_weylMap
    (hS : ∀ s ∈ T.simple, ∃ n : T.subgroupN, QuotientGroup.mk n = s ∧ F n = n) :
    Subgroup.closure T.simple = fixedSubgroup (T.weylMap T F hB hN) := by
  rw [T.weylMap_eq_id F hB hN (T.exists_mk_eq_and_map_eq F hS), fixedSubgroup_eq_top_iff.mpr rfl]
  exact T.closure_simple

variable
  (hcell : ∀ w ∈ fixedSubgroup (T.weylMap T F hB hN), ∃ n : T.subgroupN,
    QuotientGroup.mk n = w ∧ F n = n ∧ T.bruhatCell w ∩ (fixedSubgroup F : Set G) ⊆
      doubleCoset (n : G) (T.subgroupB ⊓ fixedSubgroup F : Subgroup G)
        (T.subgroupB ⊓ fixedSubgroup F : Subgroup G))
  (hR : Subgroup.closure T.simple = fixedSubgroup (T.weylMap T F hB hN))
  (hpar : ∀ r ∈ T.simple, ∃ J : Set T.simple, r ∈ Subgroup.closure (Subtype.val '' J) ∧
    ∀ v ∈ Subgroup.closure (Subtype.val '' J), T.weylMap T F hB hN v = v → v = 1 ∨ v = r)
  (hconj : ∀ r ∈ T.simple, ∃ n : T.subgroupN, QuotientGroup.mk n = r ∧ F n = n ∧
    ∃ b ∈ T.subgroupB ⊓ fixedSubgroup F, (n : G) * b * (n : G)⁻¹ ∉ T.subgroupB)

/-- If the simple reflections of a Tits system are the simple reflections of the Tits system on
the fixed points of an endomorphism, then the Tits system on the fixed points is irreducible
exactly when the original one is. -/
theorem isIrreducible_fixedPoints_simple_iff :
    (T.fixedPoints F hB hN T.simple hcell hR hpar hconj).IsIrreducible ↔ T.IsIrreducible := by
  -- Every Weyl element is fixed, so the Weyl group of the fixed points is the whole Weyl group.
  have htop : fixedSubgroup (T.weylMap T F hB hN) = ⊤ := by rw [← hR, T.closure_simple]
  let e : (T.fixedPoints F hB hN T.simple hcell hR hpar hconj).WeylGroup ≃* T.WeylGroup :=
    (T.fixedPointsWeylGroupMulEquiv F hB hN T.simple hcell hR hpar hconj).trans
      ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
  have he : e ⁻¹' T.simple = (T.fixedPoints F hB hN T.simple hcell hR hpar hconj).simple := by
    ext w
    rw [fixedPoints_simple, Set.mem_preimage, Set.mem_preimage, MulEquiv.trans_apply,
      MulEquiv.trans_apply, Subgroup.topEquiv_apply, MulEquiv.subgroupCongr_apply]
  refine ⟨fun h ↦ h.of_mulEquiv e.symm ?_, fun h ↦ h.of_mulEquiv e he⟩
  rw [← he, ← Set.preimage_comp, MulEquiv.self_comp_symm, Set.preimage_id]

end Simple

end TauCeti.TitsSystem
