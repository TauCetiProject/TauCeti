/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Pi
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Rational
public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Coxeter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Basic
import TauCeti.GroupTheory.Coxeter.Length

/-!
# The affine Weyl group of a root datum as a product over the irreducible components

Let `P` be a finite root datum: a root pairing of finite free abelian groups `M` and `N`, with no
assumption that the roots span. Every cocharacter takes integer values on the roots, so the
coweight lattice is all of `N`, and the extended affine Weyl group
`RootPairing.extendedAffineWeylGroup` of `P` is the semidirect product `N ⋊ W` of the cocharacter
lattice and the Weyl group, acting on `N` by affine automorphisms
(`RootPairing.cocharacterSemidirectMulEquiv`). For the root datum of a split reductive group it is
the Iwahori–Weyl group. The affine Weyl group `RootPairing.affineWeylGroup` is its subgroup
`Q∨ ⋊ W`.

The root system of `P` is decomposed over `ℚ`, on the rational spans of the roots and coroots
(`RootPairing.rationalRootSystem`, from `TauCeti.LinearAlgebra.RootSystem.BaseChange.Rational`). A
cocharacter `x` has a projection `x_C` to the rational coroot space of each irreducible component
`C`, the vector on which the roots of `C` take the same values as on `x`
(`RootPairing.componentCoweight`). The action of `N ⋊ W` on `N` descends along this projection to
an action by the extended affine Weyl group of `C`
(`RootPairing.extendedAffineWeylGroupComponentHom`). The kernel of the product of these
homomorphisms contains the translations by the cocharacters that vanish on the roots, but on the
affine Weyl groups the product is an isomorphism `Q∨ ⋊ W ≃ ∏ C, Q∨_C ⋊ W_C`
(`RootPairing.affineWeylGroupComponentEquiv`). Consequently the affine Weyl group of a reduced
root datum is the product of the Coxeter systems of its irreducible components
(`RootPairing.Base.componentAffineWeylCoxeterSystem`). It is the trivial group when there are no
roots (`RootPairing.affineWeylGroup_eq_bot_of_isEmpty`).

## Main definitions

* `RootPairing.componentCoweight`: the projection of a cocharacter to the rational coroot space of
  an irreducible component.
* `RootPairing.extendedAffineWeylGroupComponentHom`: the homomorphism from the extended affine Weyl
  group of a root datum to that of an irreducible component.
* `RootPairing.affineWeylGroupComponentEquiv`: **the affine Weyl group of a root datum is the
  product of the affine Weyl groups of its irreducible components.**
* `RootPairing.Base.AffineDynkinNode` and `RootPairing.Base.finiteNodes`: the nodes of the affine
  Dynkin diagrams of the irreducible components, and those of the simple roots among them.
* `RootPairing.Base.componentAffineWeylCoxeterSystem`: **the affine Weyl group of a reduced root
  datum as a product of Coxeter systems.**

## Main results

* `RootPairing.Base.exists_affineCoreflection_of_isReflection`: the reflections of this Coxeter
  system are affine reflections `s_{αᵢ,k}`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 and §2.
* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
-/

public section

open Function Module Set TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-! ### The projections to the irreducible components -/

variable [Finite ι] [Free ℤ N] [Module.Finite ℤ N] (C : P.rationalRootSystem.Component)

/-- The **projection of a cocharacter to an irreducible component** `C` of the rational root system:
the vector of the coroot space of `C` on which the roots of `C` take the same values
(`RootPairing.eq_componentCoweight_iff`). -/
noncomputable def componentCoweight : N →ₗ[ℤ] P.rationalRootSystem.corootComponentSpace C :=
  ((P.rationalRootSystem.componentPairing C).flip.toPerfPair.symm.toLinearMap ∘ₗ
    LinearMap.lcomp ℚ ℚ (P.rationalRootSystem.componentSpace C).subtype ∘ₗ
      P.rationalRootSystem.toLinearMap.flip).restrictScalars ℤ ∘ₗ P.rationalCoweight

-- Not `@[simp]`: `root'` is an `abbrev`, so `simp` rewrites the left-hand side with
-- `componentPairing_toLinearMap_apply` before this lemma could fire. The simp lemma is
-- `toLinearMap_root_componentCoweight` below.
/-- The roots of `C` take the same values on a cocharacter and on its projection to `C`. -/
theorem root'_componentCoweight (j : C.supp) (x : N) :
    (P.rationalRootSystem.componentPairing C).root' j (P.componentCoweight C x) =
      P.root' (j : ι) x := by
  refine (LinearMap.congr_fun
    ((P.rationalRootSystem.componentPairing C).flip.toLinearMap.apply_symm_toPerfPair_self
      (LinearMap.lcomp ℚ ℚ (P.rationalRootSystem.componentSpace C).subtype
        (P.rationalRootSystem.toLinearMap.flip (P.rationalCoweight x))))
    ((P.rationalRootSystem.componentPairing C).root j)).trans ?_
  rw [LinearMap.lcomp_apply, Submodule.subtype_apply, coe_componentPairing_root]
  exact P.root'_rationalCoweight j x

/-- Evaluation on a projected cocharacter, in the ambient pairing's simp normal form. -/
@[simp]
theorem toLinearMap_root_componentCoweight (j : C.supp) (x : N) :
    P.rationalRootSystem.toLinearMap (P.rationalRootSystem.root j)
      (P.componentCoweight C x : P.RationalCorootSpace) = P.root' (j : ι) x := by
  simpa only [root', componentPairing_toLinearMap_apply, coe_componentPairing_root] using
    P.root'_componentCoweight C j x

/-- **The projection of a cocharacter to a component is determined by the values of the roots of
the component.** -/
theorem eq_componentCoweight_iff {y : P.rationalRootSystem.corootComponentSpace C} {x : N} :
    y = P.componentCoweight C x ↔
      ∀ j : C.supp, (P.rationalRootSystem.componentPairing C).root' j y = P.root' (j : ι) x := by
  refine ⟨fun h j ↦ by rw [h, root'_componentCoweight], fun h ↦ sub_eq_zero.mp ?_⟩
  refine (P.rationalRootSystem.componentPairing C).flip.eq_zero_iff_forall_coroot'_eq_zero.mpr
    fun j ↦ ?_
  rw [map_sub, sub_eq_zero]
  exact (h j).trans (P.root'_componentCoweight C j x).symm

/-- The projection of a coroot of `C` is that coroot of the component. -/
@[simp]
theorem componentCoweight_coroot (i : C.supp) :
    P.componentCoweight C (P.coroot i) = (P.rationalRootSystem.componentPairing C).coroot i :=
  ((P.eq_componentCoweight_iff C).mpr fun j ↦ by
    simp only [root'_coroot_eq_pairing, componentPairing_pairing, rationalRootSystem_pairing]).symm

/-- The projection of a coroot of another component vanishes. -/
theorem componentCoweight_coroot_of_notMem {i : ι} (hi : i ∉ C.supp) :
    P.componentCoweight C (P.coroot i) = 0 :=
  ((P.eq_componentCoweight_iff C).mpr fun j ↦ by
    have h := isOrthogonal_of_componentOf_ne (P := P.rationalRootSystem) (i := (j : ι)) (j := i)
      fun h ↦ hi (h.symm.trans j.property)
    rw [map_zero, root'_coroot_eq_pairing, ← rationalRootSystem_pairing, h.1]).symm

/-- The projection of a cocharacter is a coweight of the component. -/
theorem componentCoweight_mem_coweightLattice (x : N) :
    P.componentCoweight C x ∈ (P.rationalRootSystem.componentPairing C).coweightLattice :=
  (mem_coweightLattice _).mpr fun j ↦ ⟨P.root' (j : ι) x, P.root'_componentCoweight C j x⟩

/-! ### The extended affine Weyl groups of the components -/

/-- An affine automorphism of the coroot space of a component is determined by its values on the
projections of the cocharacters. -/
private theorem affineEquiv_eq_of_forall_componentCoweight
    {g g' : P.rationalRootSystem.corootComponentSpace C ≃ᵃ[ℚ]
      P.rationalRootSystem.corootComponentSpace C}
    (h : ∀ x, g (P.componentCoweight C x) = g' (P.componentCoweight C x)) : g = g' := by
  have h0 : g 0 = g' 0 := by simpa using h 0
  have hl : g.linear.toLinearMap = g'.linear.toLinearMap := by
    refine LinearMap.ext_on_range
      (IsRootSystem.span_coroot_eq_top (P := P.rationalRootSystem.componentPairing C)) fun i ↦ ?_
    have hi := h (P.coroot i)
    rw [AffineEquiv.apply_eq_linear_add g, AffineEquiv.apply_eq_linear_add g', h0] at hi
    simpa using hi
  ext1 y
  rw [AffineEquiv.apply_eq_linear_add g, AffineEquiv.apply_eq_linear_add g', h0]
  exact congrArg (· + g' 0) (LinearMap.congr_fun hl y)

private theorem exists_mem_extendedAffineWeylGroup_componentCoweight {f : N ≃ᵃ[ℤ] N}
    (hf : f ∈ P.extendedAffineWeylGroup) :
    ∃ g ∈ (P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup,
      ∀ x, g (P.componentCoweight C x) = P.componentCoweight C (f x) := by
  have key (w : N ≃ₗ[ℤ] N) (hw : w ∈ Subgroup.closure (range P.coreflection)) :
      ∃ g ∈ (P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup,
        ∀ x, g (P.componentCoweight C x) = P.componentCoweight C (w x) := by
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      by_cases hi : i ∈ C.supp
      · refine ⟨((P.rationalRootSystem.componentPairing C).coreflection ⟨i, hi⟩).toAffineEquiv,
          toAffineEquiv_mem_extendedAffineWeylGroup _ (Subgroup.subset_closure ⟨_, rfl⟩),
          fun x ↦ ?_⟩
        have hc := P.componentCoweight_coroot C ⟨i, hi⟩
        simp only [LinearEquiv.coe_toAffineEquiv, coreflection_apply, map_sub, map_zsmul,
          hc, root'_componentCoweight, Int.cast_smul_eq_zsmul]
      · refine ⟨1, one_mem _, fun x ↦ ?_⟩
        rw [coreflection_apply, map_sub, map_zsmul, P.componentCoweight_coroot_of_notMem C hi]
        simp
    | one => exact ⟨1, one_mem _, fun x ↦ by simp⟩
    | mul w w' _ _ h h' =>
      obtain ⟨g, hg, hgx⟩ := h
      obtain ⟨g', hg', hgx'⟩ := h'
      exact ⟨g * g', mul_mem hg hg', fun x ↦ by simp [hgx, hgx']⟩
    | inv w _ h =>
      obtain ⟨g, hg, hgx⟩ := h
      refine ⟨g⁻¹, inv_mem hg, fun x ↦ ?_⟩
      rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hgx]
      simp
  obtain ⟨g, hg, hgx⟩ := key f.linear (P.mem_extendedAffineWeylGroup_iff.mp hf).1
  refine ⟨AffineEquiv.constVAdd ℚ _ (P.componentCoweight C (f 0)) * g, mul_mem ?_ hg, fun x ↦ ?_⟩
  · exact (constVAdd_mem_extendedAffineWeylGroup_iff _).mpr
      (P.componentCoweight_mem_coweightLattice C _)
  · rw [AffineEquiv.coe_mul, comp_apply, hgx, AffineEquiv.constVAdd_apply, vadd_eq_add,
      AffineEquiv.apply_eq_linear_add f x, map_add, add_comm]

/-- **The homomorphism from the extended affine Weyl group of a root datum to that of an
irreducible component** `C`: the action on the rational coroot space of `C` induced along the
projection of the cocharacters (`RootPairing.extendedAffineWeylGroupComponentHom_apply`). -/
noncomputable def extendedAffineWeylGroupComponentHom :
    P.extendedAffineWeylGroup →*
      (P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup :=
  MonoidHom.mk'
    (fun f ↦
      ⟨_, (P.exists_mem_extendedAffineWeylGroup_componentCoweight C f.property).choose_spec.1⟩)
    fun f g ↦ Subtype.ext <| P.affineEquiv_eq_of_forall_componentCoweight C fun x ↦ by
      have h (f : P.extendedAffineWeylGroup) :=
        (P.exists_mem_extendedAffineWeylGroup_componentCoweight C f.property).choose_spec.2
      rw [h]
      simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, comp_apply, h]

/-- The projection to a component intertwines the action of an element of the extended affine Weyl
group with that of its image. -/
@[simp]
theorem extendedAffineWeylGroupComponentHom_apply (f : P.extendedAffineWeylGroup) (x : N) :
    (P.extendedAffineWeylGroupComponentHom C f).val (P.componentCoweight C x) =
      P.componentCoweight C (f.val x) :=
  (P.exists_mem_extendedAffineWeylGroup_componentCoweight C f.property).choose_spec.2 x

variable {P C} in
/-- The image of an element in the extended affine Weyl group of a component is the only
automorphism intertwined with it by the projection. -/
theorem extendedAffineWeylGroupComponentHom_eq_iff {f : P.extendedAffineWeylGroup}
    {g : (P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup} :
    P.extendedAffineWeylGroupComponentHom C f = g ↔
      ∀ x, g.val (P.componentCoweight C x) = P.componentCoweight C (f.val x) := by
  refine ⟨fun h x ↦ by rw [← h, extendedAffineWeylGroupComponentHom_apply], fun h ↦ ?_⟩
  exact Subtype.ext <| P.affineEquiv_eq_of_forall_componentCoweight C fun x ↦ by simp [h]

/-- The image of the translation by a cocharacter is the translation by its projection. -/
@[simp]
theorem coe_extendedAffineWeylGroupComponentHom_cocharacterTranslation (x : N) :
    (P.extendedAffineWeylGroupComponentHom C (P.cocharacterTranslation (.ofAdd x))).val =
      AffineEquiv.constVAdd ℚ _ (P.componentCoweight C x) := by
  have := (extendedAffineWeylGroupComponentHom_eq_iff
    (f := P.cocharacterTranslation (.ofAdd x)) (g := ⟨_,
      (constVAdd_mem_extendedAffineWeylGroup_iff _).mpr
        (P.componentCoweight_mem_coweightLattice C x)⟩)).mpr fun y ↦ by simp
  rw [this]

/-- The image of the affine reflection `s_{αᵢ,k}` of a root of `C` is the affine reflection
`s_{αᵢ,k}` of the component. -/
@[simp]
theorem coe_extendedAffineWeylGroupComponentHom_affineCoreflection (i : C.supp) (k : ℤ)
    (h : P.affineCoreflection i k ∈ P.extendedAffineWeylGroup) :
    (P.extendedAffineWeylGroupComponentHom C ⟨_, h⟩).val =
      (P.rationalRootSystem.componentPairing C).affineCoreflection i k := by
  have := (extendedAffineWeylGroupComponentHom_eq_iff (f := ⟨_, h⟩) (g := ⟨_,
    affineWeylGroup_le_extendedAffineWeylGroup _
      (affineCoreflection_mem_affineWeylGroup _ i k)⟩)).mpr fun y ↦ by
    simp only [affineCoreflection_apply_eq_sub, root'_componentCoweight, map_sub, map_zsmul,
      componentCoweight_coroot, ← Int.cast_sub, Int.cast_smul_eq_zsmul]
  rw [this]

/-- The image of the affine reflection of a root of another component is trivial. -/
theorem extendedAffineWeylGroupComponentHom_affineCoreflection_of_notMem {i : ι} (hi : i ∉ C.supp)
    (k : ℤ) (h : P.affineCoreflection i k ∈ P.extendedAffineWeylGroup) :
    P.extendedAffineWeylGroupComponentHom C ⟨_, h⟩ = 1 :=
  extendedAffineWeylGroupComponentHom_eq_iff.mpr fun y ↦ by
    simp [affineCoreflection_apply_eq_sub, P.componentCoweight_coroot_of_notMem C hi]

variable {P C} in
/-- **The image of an element in the extended affine Weyl group of a component permutes the affine
roots in the same way**: if `f` carries the root functional `αⱼ` of a root of `C` to `αⱼ' + m`, then
`αⱼ'` is a root of `C`, and the image of `f` also carries `αⱼ` to `αⱼ' + m`. -/
theorem exists_root'_extendedAffineWeylGroupComponentHom_apply_eq {f : P.extendedAffineWeylGroup}
    {j : C.supp} {j' : ι} {m : ℤ} (hf : ∀ x, P.root' (j : ι) (f.val x) = P.root' j' x + m) :
    ∃ h : j' ∈ C.supp, ∀ y, (P.rationalRootSystem.componentPairing C).root' j
        ((P.extendedAffineWeylGroupComponentHom C f).val y) =
      (P.rationalRootSystem.componentPairing C).root' ⟨j', h⟩ y + m := by
  obtain ⟨k, n, hk⟩ := exists_root'_apply_eq_add_intCast_of_mem_extendedAffineWeylGroup _
    (P.extendedAffineWeylGroupComponentHom C f).property j
  have h (x : N) : P.root' (j : ι) (f.val x) = P.root' (k : ι) x + n := by
    have := hk (P.componentCoweight C x)
    rw [extendedAffineWeylGroupComponentHom_apply, root'_componentCoweight,
      root'_componentCoweight] at this
    exact_mod_cast this
  obtain rfl : m = n := by simpa using (hf 0).symm.trans (h 0)
  obtain rfl : j' = k := P.root.injective <| P.toPerfPair.injective <| LinearMap.ext fun x ↦
    add_right_cancel ((hf x).symm.trans (h x))
  exact ⟨k.property, hk⟩

/-! ### The affine Weyl group is the product over the components -/

/-- The image of an element of the affine Weyl group lies in the affine Weyl group of the
component. -/
theorem extendedAffineWeylGroupComponentHom_mem_affineWeylGroup {f : P.extendedAffineWeylGroup}
    (hf : f.val ∈ P.affineWeylGroup) :
    (P.extendedAffineWeylGroupComponentHom C f).val ∈
      (P.rationalRootSystem.componentPairing C).affineWeylGroup := by
  let φ := ((P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup.subtype.comp
    (P.extendedAffineWeylGroupComponentHom C)).comp
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup)
  suffices ∀ g, φ g ∈ (P.rationalRootSystem.componentPairing C).affineWeylGroup from
    this ⟨f.val, hf⟩
  intro g
  induction g using P.affineWeylGroup_induction with
  | mem i k =>
    have hr := P.affineWeylGroup_le_extendedAffineWeylGroup
      (P.affineCoreflection_mem_affineWeylGroup i k)
    by_cases hi : i ∈ C.supp
    · simp only [φ, MonoidHom.comp_apply, Subgroup.subtype_apply, Subgroup.inclusion,
        MonoidHom.mk'_apply, Int.cast_id,
        P.coe_extendedAffineWeylGroupComponentHom_affineCoreflection C ⟨i, hi⟩ k hr,
        affineCoreflection_mem_affineWeylGroup]
    · simp only [φ, MonoidHom.comp_apply, Subgroup.subtype_apply, Subgroup.inclusion,
        MonoidHom.mk'_apply, Int.cast_id,
        P.extendedAffineWeylGroupComponentHom_affineCoreflection_of_notMem C hi k hr,
        Subgroup.coe_one, one_mem]
  | one => simpa only [map_one] using (one_mem _)
  | mul f g ihf ihg => simpa only [map_mul] using mul_mem ihf ihg

/-- The homomorphism from the affine Weyl group of a root datum to the product of the affine Weyl
groups of the components. -/
private noncomputable def affineWeylGroupToPi : P.affineWeylGroup →*
    ∀ C : P.rationalRootSystem.Component,
      (P.rationalRootSystem.componentPairing C).affineWeylGroup :=
  MonoidHom.pi fun C ↦ MonoidHom.codRestrict
    ((P.rationalRootSystem.componentPairing C).extendedAffineWeylGroup.subtype.comp
      ((P.extendedAffineWeylGroupComponentHom C).comp
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup))) _
    fun f ↦ P.extendedAffineWeylGroupComponentHom_mem_affineWeylGroup C f.property

private theorem coe_affineWeylGroupToPi (f : P.affineWeylGroup)
    (C : P.rationalRootSystem.Component) :
    (P.affineWeylGroupToPi f C).val = (P.extendedAffineWeylGroupComponentHom C
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup f)).val :=
  rfl

private theorem affineWeylGroupToPi_injective : Injective P.affineWeylGroupToPi := by
  refine (injective_iff_map_eq_one _).mpr fun f hf ↦ ?_
  -- Every root takes the same values at `x` and at `f x`.
  have hroot (j : ι) (x : N) : P.root' j (f.val x) = P.root' j x := by
    set C := P.rationalRootSystem.componentOf j
    have hC : (P.affineWeylGroupToPi f C).val = 1 := by simp [hf]
    rw [coe_affineWeylGroupToPi] at hC
    have h := P.extendedAffineWeylGroupComponentHom_apply C
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup f) x
    rw [hC, AffineEquiv.coe_one, id_eq, eq_componentCoweight_iff] at h
    have hj := h ⟨j, rfl⟩
    rw [root'_componentCoweight, Int.cast_inj] at hj
    exact hj.symm
  -- The translation part and the displacement by the linear part are in the coroot lattice.
  obtain ⟨hl, h0⟩ := P.mem_affineWeylGroup_iff.mp f.property
  refine Subtype.ext (AffineEquiv.ext fun x ↦ sub_eq_zero.mp ?_)
  refine P.eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two ?_ fun j ↦ by simp [hroot]
  have hx := P.sub_mem_corootSpan_of_mem_closure_range_coreflection hl (x := x) (by simp)
  rw [AffineEquiv.apply_eq_linear_add f.val x]
  simpa [add_sub_right_comm] using add_mem hx h0

private theorem affineWeylGroupToPi_affineCoreflection [DecidableEq P.rationalRootSystem.Component]
    (C : P.rationalRootSystem.Component) (i : C.supp) (k : ℤ) :
    P.affineWeylGroupToPi
        ⟨P.affineCoreflection i k, P.affineCoreflection_mem_affineWeylGroup i k⟩ =
      Pi.mulSingle C ⟨(P.rationalRootSystem.componentPairing C).affineCoreflection i k,
        affineCoreflection_mem_affineWeylGroup _ i k⟩ := by
  ext1 D
  refine Subtype.ext ((P.coe_affineWeylGroupToPi _ D).trans ?_)
  by_cases hD : D = C
  · subst hD
    rw [Pi.mulSingle_eq_same]
    exact P.coe_extendedAffineWeylGroupComponentHom_affineCoreflection D i k _
  · rw [Pi.mulSingle_eq_of_ne hD]
    refine congrArg Subtype.val
      (P.extendedAffineWeylGroupComponentHom_affineCoreflection_of_notMem D (fun hi ↦ hD ?_) k _)
    exact hi.symm.trans i.property

private theorem affineWeylGroupToPi_surjective : Surjective P.affineWeylGroupToPi := by
  classical
  exact surjective_of_mulSingle_affineCoreflection_mem_range fun C i k ↦
    ⟨_, P.affineWeylGroupToPi_affineCoreflection C i k⟩

/-- **The affine Weyl group of a root datum is the product of the affine Weyl groups of its
irreducible components.** -/
noncomputable def affineWeylGroupComponentEquiv : P.affineWeylGroup ≃*
    ∀ C : P.rationalRootSystem.Component,
      (P.rationalRootSystem.componentPairing C).affineWeylGroup :=
  MulEquiv.ofBijective P.affineWeylGroupToPi
    ⟨P.affineWeylGroupToPi_injective, P.affineWeylGroupToPi_surjective⟩

/-- The components of an element of the affine Weyl group are its images in the extended affine
Weyl groups of the components. -/
@[simp]
theorem coe_affineWeylGroupComponentEquiv_apply (f : P.affineWeylGroup)
    (C : P.rationalRootSystem.Component) :
    (P.affineWeylGroupComponentEquiv f C).val = (P.extendedAffineWeylGroupComponentHom C
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup f)).val :=
  P.coe_affineWeylGroupToPi f C

/-- The affine reflections of a component correspond to those of the root datum. -/
@[simp]
theorem affineWeylGroupComponentEquiv_symm_mulSingle_affineCoreflection
    [DecidableEq P.rationalRootSystem.Component] (C : P.rationalRootSystem.Component)
    (i : C.supp) (k : ℤ)
    (h : (P.rationalRootSystem.componentPairing C).affineCoreflection i k ∈
      (P.rationalRootSystem.componentPairing C).affineWeylGroup) :
    P.affineWeylGroupComponentEquiv.symm (Pi.mulSingle C ⟨_, h⟩) =
      ⟨P.affineCoreflection i k, P.affineCoreflection_mem_affineWeylGroup i k⟩ :=
  P.affineWeylGroupComponentEquiv.symm_apply_eq.mpr
    (P.affineWeylGroupToPi_affineCoreflection C i k).symm

/-! ### The Coxeter system -/

namespace Base

variable {P} (b : P.Base)

/-- The nodes of the affine Dynkin diagrams of the irreducible components of a reduced root datum.
They index the simple reflections of its affine Weyl group
(`RootPairing.Base.componentAffineWeylCoxeterSystem`): the node `⟨C, none⟩` is the affine node of
the component `C`, and `⟨C, some i⟩` is the node of the simple root `αᵢ` of `C`. -/
abbrev AffineDynkinNode : Type _ :=
  Σ C : P.rationalRootSystem.Component, Option (b.rationalBase.componentBase C).support

/-- The nodes of the simple roots, that is, all nodes of the affine Dynkin diagrams except the
affine ones. -/
def finiteNodes : Set b.AffineDynkinNode := {s | s.2 ≠ none}

variable {b} in
/-- The finite nodes are those of the form `⟨C, some i⟩`. -/
@[simp]
theorem mem_finiteNodes_iff {s : b.AffineDynkinNode} : s ∈ b.finiteNodes ↔ s.2 ≠ none :=
  Iff.rfl

variable [P.IsReduced] [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-- **The affine Weyl group of a reduced root datum is a Coxeter group**, the product of the Coxeter
systems `RootPairing.Base.affineWeylCoxeterSystem` of its irreducible components. Its simple
reflections are indexed by the nodes of the affine Dynkin diagrams of the components. -/
noncomputable def componentAffineWeylCoxeterSystem :
    CoxeterSystem (CoxeterMatrix.sigma fun C : P.rationalRootSystem.Component ↦
        TauCeti.coxeterMatrixOfGeneralizedCartanMatrix
          (b.rationalBase.componentBase C).affineCartanMatrix)
      P.affineWeylGroup :=
  (CoxeterSystem.pi fun C ↦ (b.rationalBase.componentBase C).affineWeylCoxeterSystem).map
    P.affineWeylGroupComponentEquiv.symm

/-- The simple reflection at the affine node of a component `C` is `s_{θ,1}`, with `θ` the highest
root of `C`. -/
@[simp]
theorem coe_componentAffineWeylCoxeterSystem_simple_none (C : P.rationalRootSystem.Component) :
    (b.componentAffineWeylCoxeterSystem.simple ⟨C, none⟩ : N ≃ᵃ[ℤ] N) =
      P.affineCoreflection (b.rationalBase.componentBase C).highestRoot 1 := by
  rw [componentAffineWeylCoxeterSystem, CoxeterSystem.map_simple, CoxeterSystem.pi_simple]
  have h : (b.rationalBase.componentBase C).affineWeylCoxeterSystem.simple none =
      ⟨(P.rationalRootSystem.componentPairing C).affineCoreflection
        (b.rationalBase.componentBase C).highestRoot (1 : ℤ),
        affineCoreflection_mem_affineWeylGroup _ _ 1⟩ := Subtype.ext (by simp)
  rw [h, affineWeylGroupComponentEquiv_symm_mulSingle_affineCoreflection]

/-- The simple reflection at the node of a simple root `αᵢ` is the coreflection `s_{αᵢ}`. -/
@[simp]
theorem coe_componentAffineWeylCoxeterSystem_simple_some (C : P.rationalRootSystem.Component)
    (i : (b.rationalBase.componentBase C).support) :
    (b.componentAffineWeylCoxeterSystem.simple ⟨C, some i⟩ : N ≃ᵃ[ℤ] N) =
      (P.coreflection (i : C.supp)).toAffineEquiv := by
  rw [componentAffineWeylCoxeterSystem, CoxeterSystem.map_simple, CoxeterSystem.pi_simple]
  have h : (b.rationalBase.componentBase C).affineWeylCoxeterSystem.simple (some i) =
      ⟨(P.rationalRootSystem.componentPairing C).affineCoreflection i (0 : ℤ),
        affineCoreflection_mem_affineWeylGroup _ _ 0⟩ := Subtype.ext (by simp)
  rw [h, affineWeylGroupComponentEquiv_symm_mulSingle_affineCoreflection]
  simp

/-- **The reflections of the Coxeter group `Q∨ ⋊ W` are affine reflections** `s_{αᵢ,k}`. -/
theorem exists_affineCoreflection_of_isReflection {t : P.affineWeylGroup}
    (ht : b.componentAffineWeylCoxeterSystem.IsReflection t) :
    ∃ (i : ι) (k : ℤ), (t : N ≃ᵃ[ℤ] N) = P.affineCoreflection i k := by
  obtain ⟨w, ⟨C, s⟩, rfl⟩ := ht
  have hs : ∃ (i : ι) (k : ℤ), (b.componentAffineWeylCoxeterSystem.simple ⟨C, s⟩ : N ≃ᵃ[ℤ] N) =
      P.affineCoreflection i k := by
    cases s with
    | none => exact ⟨_, 1, b.coe_componentAffineWeylCoxeterSystem_simple_none C⟩
    | some i => exact ⟨i, 0, by simp⟩
  obtain ⟨i, k, h⟩ := hs
  obtain ⟨j, m, hjm⟩ := P.exists_mul_affineCoreflection_mul_inv_eq
    (P.affineWeylGroup_le_extendedAffineWeylGroup w.property) i k
  rw [Int.cast_id, Int.cast_id, ← h] at hjm
  exact ⟨j, m, by simpa using hjm⟩

/-- **The length in the affine Weyl group is the sum of the lengths over the components.** -/
theorem componentAffineWeylCoxeterSystem_length (w : P.affineWeylGroup) :
    b.componentAffineWeylCoxeterSystem.length w =
      ∑ C, (b.rationalBase.componentBase C).affineWeylCoxeterSystem.length
        (P.affineWeylGroupComponentEquiv w C) := by
  rw [← CoxeterSystem.length_pi, componentAffineWeylCoxeterSystem]
  simpa using CoxeterSystem.length_map (CoxeterSystem.pi fun C : P.rationalRootSystem.Component ↦
    (b.rationalBase.componentBase C).affineWeylCoxeterSystem)
      P.affineWeylGroupComponentEquiv.symm (P.affineWeylGroupComponentEquiv w)

/-- **The Bruhat order of the affine Weyl group is the componentwise order.** -/
theorem componentAffineWeylCoxeterSystem_bruhatLE_iff {u w : P.affineWeylGroup} :
    b.componentAffineWeylCoxeterSystem.BruhatLE u w ↔
      ∀ C, (b.rationalBase.componentBase C).affineWeylCoxeterSystem.BruhatLE
        (P.affineWeylGroupComponentEquiv u C) (P.affineWeylGroupComponentEquiv w C) := by
  rw [← CoxeterSystem.bruhatLE_pi_iff, componentAffineWeylCoxeterSystem]
  simpa using CoxeterSystem.bruhatLE_map_iff
    (CoxeterSystem.pi fun C : P.rationalRootSystem.Component ↦
      (b.rationalBase.componentBase C).affineWeylCoxeterSystem)
    P.affineWeylGroupComponentEquiv.symm (u := P.affineWeylGroupComponentEquiv u)
    (w := P.affineWeylGroupComponentEquiv w)

end Base

end RootPairing
