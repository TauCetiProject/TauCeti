/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Classes
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Descent
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Frobenius

/-!
# Existence of straight elements in the cosets of the affine Weyl group

Let `P` be a reduced root datum with cocharacter lattice `N` and base `b`, and let `σ` be
conjugation by an automorphism `δ` of `P` of finite order which preserves `b`, on the Iwahori–Weyl
group `N ⋊ W`. This file proves that every coset `W_a w` of the affine Weyl group `W_a = ℤΦ^∨ ⋊ W`
contains a `σ`-straight element with the same dominant Newton point as `w`.

The elements of a coset of `W_a` have the same Kottwitz class. So every `σ`-conjugacy class has the
Newton point and the Kottwitz class of a straight class. This class is unique by
`RootPairing.Base.injOn_twistedConjClassesInvariants`. Hence the straight classes are in bijection
with the pairs of invariants which occur in `N ⋊ W`.

## The proof

Let `δ` also denote the action on `V = ℚ ⊗ N`, and let `ν` be the Newton point of `w`. There is a
point `p` with `w δ p = p + ν`. After a `σ`-conjugation by an element of `W_a`, the point `p` lies
in the closure of the fundamental alcove `A`. Now multiply `w` from the left by elements of `W_a`
which fix `p` and `p + ν`. This changes neither the equation for `p` nor the Newton point. Choose
the product `v` such that as few affine root hyperplanes as possible separate `A` from `v A`.

Suppose that `v` shifts `A` down along a root `αⱼ` with `αⱼ(ν) ≥ 0`. Then a hyperplane `αⱼ = k`
separates `A` from `v A`. Since `p` is in the closure of `A` and `p + ν` in the closure of `v A`,
we have `αⱼ(p) ≥ k ≥ αⱼ(p + ν)`, so `p` and `p + ν` lie on the hyperplane. The product of `v` with
the reflection in it contradicts the choice of `v`. So `v` is straight, by
`RootPairing.Base.isStraight_iff_forall_alcoveShift_nonneg`.

This argument treats all irreducible components of `P` at the same time, as `δ` may permute them.
It replaces the reduction to minimal length elements in the literature.

## Main results

* `RootPairing.Base.exists_isStraight_inclusion_affineWeylGroup_mul`: every coset of the affine Weyl
  group contains a straight element with the dominant Newton point of a given element.
* `RootPairing.Base.bijOn_twistedConjClassesInvariants`: the Newton point and the Kottwitz class
  give a bijection from the straight classes to the pairs which occur.
* `RootPairing.Base.existsUnique_isStraight_twistedConjClassesInvariants_eq`: every class has the
  invariants of a unique straight class.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §3 (straight classes and their invariants).
* X. He, S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §4.
-/

public section

open Function Module MonoidHom Set TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {δ : P.Aut} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N} {w : P.extendedAffineWeylGroup} {a q : ℚ ⊗[ℤ] N}

/-- An element of `W_a` times a `σ`-conjugate of `w` by an element of `W_a` lies in the coset
`W_a w`. -/
private theorem exists_inclusion_affineWeylGroup_mul_eq
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) {u g : P.extendedAffineWeylGroup}
    (hu : u.val ∈ P.affineWeylGroup) (hg : g.val ∈ P.affineWeylGroup)
    (w : P.extendedAffineWeylGroup) :
    ∃ u' : P.affineWeylGroup,
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u' * w =
        u * (g * w * (σ g)⁻¹) := by
  have key (x : P.extendedAffineWeylGroup) :
      x.val ∈ P.affineWeylGroup ↔ P.extendedAffineWeylGroupToQuotient x = 1 := by
    rw [← mem_ker, ker_extendedAffineWeylGroupToQuotient, Subgroup.mem_subgroupOf]
  have hσg : (σ g).val ∈ P.affineWeylGroup := by
    rw [hσ, coe_conjExtendedAffineWeylGroup_apply]
    exact (P.range_coweightAffineHom_le_normalizer_affineWeylGroup ⟨δ, rfl⟩ g.val).mp hg
  have h : (u * (g * w * (σ g)⁻¹) * w⁻¹).val ∈ P.affineWeylGroup := by
    rw [key] at hu hg hσg ⊢
    simp only [map_mul, map_inv, hu, hg, hσg, one_mul, inv_one, mul_one, mul_inv_cancel]
  exact ⟨⟨_, h⟩, eq_mul_inv_iff_mul_eq.mp (Subtype.ext (Subgroup.coe_inclusion _ _))⟩

/-- The base change of the affine map of a product is the composite of the base changes. -/
private theorem baseChange_mul_apply (f g : P.extendedAffineWeylGroup) (y : ℚ ⊗[ℤ] N) :
    (f * g).val.toAffineMap.baseChange ℚ y =
      f.val.toAffineMap.baseChange ℚ (g.val.toAffineMap.baseChange ℚ y) := by
  rw [Subgroup.coe_mul, AffineEquiv.baseChange_toAffineMap_mul, AffineMap.comp_apply]

/-- The base change of an affine map moves `y + z` by the linear part at `z`. -/
private theorem baseChange_apply_add (f : P.extendedAffineWeylGroup) (y z : ℚ ⊗[ℤ] N) :
    f.val.toAffineMap.baseChange ℚ (y + z) =
      f.val.toAffineMap.baseChange ℚ y + f.val.linear.toLinearMap.baseChange ℚ z := by
  simpa [add_comm] using (f.val.toAffineMap.baseChange ℚ).map_vadd y z

section Free

variable [Free ℤ M] [Module.Finite ℤ M]

/-! ### The choice of a straight element -/

/-- Suppose that `w F q = q + ν` for the Newton point `ν` of `w`. If `u` fixes `q` and `q + ν`, then
`u w` has the Newton point `ν`. -/
private theorem newtonPoint_mul_eq [Finite ι] (hF : P.IsInnerFrobenius δ σ F)
    (hw : w.val.toAffineMap.baseChange ℚ (F q) =
      q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w)
    {u : P.extendedAffineWeylGroup} (hu : u.val.toAffineMap.baseChange ℚ q = q)
    (hu' : u.val.toAffineMap.baseChange ℚ (q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w) =
      q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w) :
    P.extendedAffineWeylGroup.subtype.newtonPoint σ (u * w) =
      P.extendedAffineWeylGroup.subtype.newtonPoint σ w := by
  have hlin := ((hF.newtonPoint_eq_iff (hF.exists_isNormTranslation w)).mp rfl).1
  set ν := P.extendedAffineWeylGroup.subtype.newtonPoint σ w
  simp only [Subgroup.subtype_apply] at hlin
  -- The linear part of `u` fixes `ν`.
  have huν : u.val.linear.toLinearMap.baseChange ℚ ν = ν := by
    have h := baseChange_apply_add u q ν
    rw [hu', hu] at h
    exact (add_left_cancel h).symm
  -- The linear part of `u w` is the composite of the linear parts.
  have hmul (z) : (u * w).val.linear.toLinearMap.baseChange ℚ z =
      u.val.linear.toLinearMap.baseChange ℚ (w.val.linear.toLinearMap.baseChange ℚ z) := by
    have h := baseChange_apply_add (u * w) 0 z
    rw [baseChange_mul_apply, baseChange_mul_apply, baseChange_apply_add w,
      baseChange_apply_add u] at h
    exact (add_left_cancel h).symm
  refine (hF.newtonPoint_eq_iff (hF.exists_isNormTranslation _)).mpr ⟨?_, q, ?_⟩
  · rw [Subgroup.subtype_apply, hmul, hlin, huν]
  · rw [Subgroup.subtype_apply, baseChange_mul_apply, hw, hu']

/-- The equation `w F q = q + ν` for the Newton point `ν` of `w` is preserved by `σ`-conjugation:
the element `g w σ(g)⁻¹` satisfies it at the point `g q`. -/
private theorem mul_mul_inv_apply_eq (hF : P.IsInnerFrobenius δ σ F)
    (hw : w.val.toAffineMap.baseChange ℚ (F q) =
      q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w) (g : P.extendedAffineWeylGroup) :
    (g * w * (σ g)⁻¹).val.toAffineMap.baseChange ℚ (F (g.val.toAffineMap.baseChange ℚ q)) =
      g.val.toAffineMap.baseChange ℚ q +
        P.extendedAffineWeylGroup.subtype.newtonPoint σ (g * w * (σ g)⁻¹) := by
  have hFq : F (g.val.toAffineMap.baseChange ℚ q) =
      (σ g).val.toAffineMap.baseChange ℚ (F q) := (hF.map_apply g q).symm
  -- The factor `σ(g)⁻¹` cancels, and `g` moves `q + ν` by its linear part at `ν`.
  rw [hFq, ← baseChange_mul_apply, inv_mul_cancel_right, baseChange_mul_apply, hw,
    baseChange_apply_add, newtonPoint_mul_mul_inv _ _ (hF.mem_periodicPts g),
    Subgroup.subtype_apply]

end Free

/-- Let `q` lie in the closure of the alcove of `a`, and let `ν` be a vector with `αⱼ(ν) ≥ 0`. If
the hyperplane `αⱼ = k` separates `a` from `w F a`, and `w F q = q + ν`, then `q` and `q + ν` lie on
this hyperplane. -/
private theorem root'_eq_and_root'_add_eq
    [Free ℤ N] [Module.Finite ℤ N]
    (hFδ : ∀ i y, (P.baseChange ℚ).root' i (F y) = (P.baseChange ℚ).root' (δ.indexEquiv.symm i) y)
    (hq : (P.baseChange ℚ).separatingAffineRoots a q = ∅) {ν : ℚ ⊗[ℤ] N}
    (hw : w.val.toAffineMap.baseChange ℚ (F q) = q + ν) {j : ι} {k : ℤ}
    (hj : 0 ≤ (P.baseChange ℚ).root' j ν)
    (hk : (j, k) ∈ (P.baseChange ℚ).separatingAffineRoots a
      (w.val.toAffineMap.baseChange ℚ (F a))) :
    (P.baseChange ℚ).root' j q = k ∧ (P.baseChange ℚ).root' j (q + ν) = k := by
  obtain ⟨hka, hkw⟩ := (mem_separatingAffineRoots _).mp hk
  have hkq : k ≤ (P.baseChange ℚ).root' j q := not_lt.mp fun h ↦
    eq_empty_iff_forall_notMem.mp hq (j, k) ((mem_separatingAffineRoots _).mpr ⟨hka, h⟩)
  -- No affine root separates `w F a` from `w F q`, as none separates `a` from `q`.
  have hkq' : (P.baseChange ℚ).root' j (q + ν) ≤ k := by
    obtain ⟨i, m, him⟩ :=
      P.exists_root'_apply_eq_add_intCast_of_mem_extendedAffineWeylGroup w.property j
    have h (y) := P.root'_baseChange_apply_eq_add ℚ (f := w.val.toAffineMap) him (F y)
    simp only [hFδ, eq_intCast, Int.cast_id] at h
    rw [h] at hkw
    rw [← hw, h]
    by_contra! hlt
    refine eq_empty_iff_forall_notMem.mp hq (P.reflectionPerm (δ.indexEquiv.symm i)
      (δ.indexEquiv.symm i), m - k) ((mem_separatingAffineRoots _).mpr ?_)
    simp only [root'_baseChange_reflectionPerm_self, LinearMap.neg_apply]
    push_cast at hkw hlt ⊢
    constructor <;> linarith
  rw [map_add] at hkq' ⊢
  constructor <;> linarith

variable [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [Free ℤ M] [Module.Finite ℤ M] [P.IsReduced]
  [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component]

/-- If `w F q = q + ν` for the Newton point `ν` of `w` and a point `q` of the closure of the
fundamental alcove, then `u w` is straight with Newton point `ν` for some `u` in the affine Weyl
group. -/
private theorem exists_isStraight_mul_of_apply_eq (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (hF : P.IsInnerFrobenius δ σ F)
    (ha : ∀ i, b.IsPos i → (P.baseChange ℚ).root' i a ∈ Ioo 0 1)
    (hFδ : ∀ i y, (P.baseChange ℚ).root' i (F y) = (P.baseChange ℚ).root' (δ.indexEquiv.symm i) y)
    (hq : (P.baseChange ℚ).separatingAffineRoots a q = ∅)
    (hw : w.val.toAffineMap.baseChange ℚ (F q) =
      q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w) :
    ∃ u : P.extendedAffineWeylGroup, u.val ∈ P.affineWeylGroup ∧
      σ.IsStraight b.iwahoriWeylLength (u * w) ∧
      P.extendedAffineWeylGroup.subtype.newtonPoint σ (u * w) =
        P.extendedAffineWeylGroup.subtype.newtonPoint σ w := by
  have hpos := b.isPos_indexEquiv_iff (mem_basedAut_iff_forall_mem_support.mp hδ)
  have hFa (i) (hi : b.IsPos i) : (P.baseChange ℚ).root' i (F a) ∈ Ioo 0 1 := by
    rw [hFδ]
    exact ha _ ((hpos _).mp (by simpa using hi))
  -- Among the elements of the affine Weyl group which fix `q` and `q + ν`, choose one for which no
  -- reflection in this group brings the image of `w F a` closer to `a`.
  let G : Subgroup (ℚ ⊗[ℤ] N ≃ᵃ[ℚ] ℚ ⊗[ℤ] N) := (P.baseChange ℚ).affineWeylGroup ⊓
    (MulAction.stabilizer _ q ⊓
      MulAction.stabilizer _ (q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w))
  have hG (f) : f ∈ G ↔ f ∈ (P.baseChange ℚ).affineWeylGroup ∧ f q = q ∧
      f (q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w) =
        q + P.extendedAffineWeylGroup.subtype.newtonPoint σ w := by
    simp only [G, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, AffineEquiv.smul_def]
  obtain ⟨f, hf, hmin⟩ :=
    (P.baseChange ℚ).exists_mem_forall_affineCoreflection_notMem G (x := a)
      (y := w.val.toAffineMap.baseChange ℚ (F a))
      (finite_separatingAffineRoots (fun _ ↦ exists_int_gt _) fun _ ↦ exists_int_lt _)
  obtain ⟨hfW, hfq, hfν⟩ := (hG f).mp hf
  obtain ⟨g, hg, hgf⟩ := P.exists_mem_affineWeylGroup_baseChange_eq ℚ hfW
  let u : P.extendedAffineWeylGroup := ⟨g, P.affineWeylGroup_le_extendedAffineWeylGroup hg⟩
  have huf (y) : u.val.toAffineMap.baseChange ℚ y = f y := by
    simpa using congr($hgf y)
  have huw (y) : (u * w).val.toAffineMap.baseChange ℚ y =
      f (w.val.toAffineMap.baseChange ℚ y) := by
    rw [baseChange_mul_apply, huf]
  have hν := newtonPoint_mul_eq hF hw ((huf _).trans hfq) ((huf _).trans hfν)
  refine ⟨u, hg, ?_, hν⟩
  rw [isStraight_iff_forall_alcoveShift_nonneg hδ hσ (hF.mem_periodicPts _), hν]
  intro j hj
  by_contra! hneg
  obtain ⟨k, hk⟩ := (b.alcoveShift_neg_iff ha hFa (u * w) j).mp hneg
  obtain ⟨hkq, hkν⟩ := root'_eq_and_root'_add_eq hFδ hq
    ((huw _).trans ((congrArg f hw).trans hfν)) hj hk
  rw [huw] at hk
  exact hmin j k hk ((hG _).mpr ⟨affineCoreflection_mem_affineWeylGroup _ j k,
    affineCoreflection_apply_of_root'_eq _ hkq, affineCoreflection_apply_of_root'_eq _ hkν⟩)

/-! ### Existence and classification -/

/-- **The coset of `w` for the affine Weyl group contains a straight element with the dominant
Newton point of `w`.**
Let `σ` be conjugation by an automorphism of finite order which preserves the base. Then every
element `w` of the Iwahori–Weyl group can be multiplied from the left by an element of the affine
Weyl group so that the product is `σ`-straight and has the same dominant Newton point as `w`. -/
theorem exists_isStraight_inclusion_affineWeylGroup_mul
    (hδ : δ ∈ b.basedAut) (hfin : IsOfFinOrder δ)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (w : P.extendedAffineWeylGroup) :
    ∃ u : P.affineWeylGroup,
      σ.IsStraight b.iwahoriWeylLength
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u * w) ∧
      b.dominantNewtonPoint σ
        (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u * w) =
          b.dominantNewtonPoint σ w := by
  have hF := IsInnerFrobenius.of_eq_conjExtendedAffineWeylGroup hfin hσ
  set F := (DistribSMul.toLinearMap ℚ (ℚ ⊗[ℤ] N)
    (Equiv.baseChangeHom P.flip ℚ (Equiv.autFlip P δ))).toAffineMap
  have hFδ (i y) : (P.baseChange ℚ).root' i (F y) =
      (P.baseChange ℚ).root' (δ.indexEquiv.symm i) y := by
    rw [← Equiv.root'_baseChange_baseChangeHom_autFlip_smul]
    simp [F]
  obtain ⟨a, ha⟩ := (b.baseChange ℚ).exists_forall_isPos_root'_mem_Ioo
  replace ha i (hi : b.IsPos i) := ha i ((b.isPos_baseChange_iff ℚ i).mpr hi)
  -- Move a point `p` with `w F p = p + ν` into the closure of the fundamental alcove.
  obtain ⟨-, p, hp⟩ := (hF.newtonPoint_eq_iff (hF.exists_isNormTranslation w)).mp rfl
  obtain ⟨f, hf, hsep⟩ :=
    (P.baseChange ℚ).exists_mem_affineWeylGroup_separatingAffineRoots_eq_empty a p
  obtain ⟨g₀, hg₀, hgf⟩ := P.exists_mem_affineWeylGroup_baseChange_eq ℚ hf
  let g : P.extendedAffineWeylGroup := ⟨g₀, P.affineWeylGroup_le_extendedAffineWeylGroup hg₀⟩
  have hgp : g.val.toAffineMap.baseChange ℚ p = f p := by simpa using congr($hgf p)
  obtain ⟨u, hu, hs, hν⟩ := exists_isStraight_mul_of_apply_eq hδ hσ hF ha hFδ
    (hgp.symm ▸ hsep) (mul_mul_inv_apply_eq hF hp g)
  obtain ⟨u', hu'⟩ := exists_inclusion_affineWeylGroup_mul_eq hσ (g := g) hu hg₀ w
  refine ⟨u', by rwa [hu'], ?_⟩
  rw [hu', dominantNewtonPoint_def, hν, ← dominantNewtonPoint_def,
    b.dominantNewtonPoint_mul_mul_inv w (hF.mem_periodicPts g)]

variable {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut} {φ : Γ}

/-- **Classification of the straight classes.** Let `σ` be conjugation by an automorphism `μ φ` of
finite order which preserves the base, and let every `μ γ` be a power of `μ φ`. Then the dominant
Newton point and the Kottwitz class in the coinvariants of `π₁` give a bijection from the
`σ`-straight classes to the pairs of invariants of all `σ`-conjugacy classes of the Iwahori–Weyl
group. -/
theorem bijOn_twistedConjClassesInvariants
    (hb : μ φ ∈ b.basedAut) (hfin : IsOfFinOrder (μ φ))
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) :
    BijOn (b.twistedConjClassesInvariants (μ := μ)
        (fun f ↦ by rw [hσ, extendedAffineWeylGroupToCoinvariants_conj])
        (mem_periodicPts_of_eq_conjExtendedAffineWeylGroup hfin hσ))
      {c | c.IsStraight b.iwahoriWeylLength}
      (range (b.twistedConjClassesInvariants (μ := μ)
        (fun f ↦ by rw [hσ, extendedAffineWeylGroupToCoinvariants_conj])
        (mem_periodicPts_of_eq_conjExtendedAffineWeylGroup hfin hσ))) := by
  refine ⟨fun c _ ↦ mem_range_self c, injOn_twistedConjClassesInvariants hb hfin hφ hσ, ?_⟩
  rintro _ ⟨c, rfl⟩
  obtain ⟨w, rfl⟩ := TwistedConjClasses.mk_surjective σ c
  obtain ⟨u, hu, hν⟩ := exists_isStraight_inclusion_affineWeylGroup_mul hb hfin hσ w
  have hκ : P.extendedAffineWeylGroupToCoinvariants μ
      (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup u * w) =
        P.extendedAffineWeylGroupToCoinvariants μ w := by
    rw [map_mul, MonoidHom.mem_ker.mp
      (affineWeylGroup_subgroupOf_le_ker_extendedAffineWeylGroupToCoinvariants _ u.property),
      one_mul]
  refine ⟨.mk σ _, IsStraight.mk hu, Prod.ext (by simpa using hν) ?_⟩
  simpa using congrArg Multiplicative.toAdd hκ

/-- **Every `σ`-conjugacy class has the invariants of a unique straight class**: for every class `c`
there is exactly one `σ`-straight class with the dominant Newton point and the Kottwitz class of
`c`. -/
theorem existsUnique_isStraight_twistedConjClassesInvariants_eq (hb : μ φ ∈ b.basedAut)
    (hfin : IsOfFinOrder (μ φ)) (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) (c : σ.TwistedConjClasses) :
    ∃! d : σ.TwistedConjClasses, d.IsStraight b.iwahoriWeylLength ∧
      b.twistedConjClassesInvariants (μ := μ)
          (fun f ↦ by rw [hσ, extendedAffineWeylGroupToCoinvariants_conj])
          (mem_periodicPts_of_eq_conjExtendedAffineWeylGroup hfin hσ) d =
        b.twistedConjClassesInvariants (μ := μ)
          (fun f ↦ by rw [hσ, extendedAffineWeylGroupToCoinvariants_conj])
          (mem_periodicPts_of_eq_conjExtendedAffineWeylGroup hfin hσ) c := by
  have h := bijOn_twistedConjClassesInvariants hb hfin hφ hσ
  obtain ⟨d, hd, hdc⟩ := h.surjOn (mem_range_self c)
  exact ⟨d, ⟨hd, hdc⟩, fun d' ⟨hd', hdc'⟩ ↦ h.injOn hd' hd (hdc'.trans hdc.symm)⟩

end RootPairing.Base
