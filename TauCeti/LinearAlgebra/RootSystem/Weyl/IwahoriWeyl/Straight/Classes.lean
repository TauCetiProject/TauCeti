/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Pairing
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.BasicClass
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Basic
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Face
import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep

/-!
# Straight classes are determined by the Newton point and the Kottwitz class

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let `σ` be the action on the
Iwahori–Weyl group `N ⋊ W` of an automorphism `δ` of finite order which preserves the base, as for
the Frobenius of an unramified group. A `σ`-conjugacy class in `N ⋊ W` has a dominant Newton point
in `ℚ ⊗ N` and a Kottwitz class in the coinvariants `(N ⧸ ℤΦ^∨)_δ`. This file proves that **a
`σ`-straight class is determined by these two invariants**. The elements of the Kottwitz set `B(G)`
of an unramified group are determined by the same invariants, by a theorem of Kottwitz.

For the classes on whose Newton point all roots vanish, this is
`RootPairing.IsInnerFrobenius.bijOn_twistedConjClassesToCoinvariants`: they are the classes of the
length-zero elements, which the Kottwitz class classifies. The general case is reduced to this one
for the centralizer of the Newton point.

* Some twisted norm of a straight element `w` is the translation by a cocharacter `x`. Let `y` be
  the dominant element of the Weyl orbit of `x`, and let `J` be the set of simple roots vanishing on
  `y`. Then `w` is `σ`-conjugate to an element of the Iwahori–Weyl group `N ⋊ W_J` of the Levi
  subgroup `M_J`, of length zero for `M_J`. Here the conjugating element is the element `v` of `W`
  with `v x = y` which inverts no root vanishing on `x`, and the length is zero because a straight
  element does not shift the fundamental alcove along the roots vanishing on `x`.
* If two such elements have the same twisted norm, their Kottwitz classes for `M_J` agree as soon as
  those for `P` do (`RootPairing.Base.exists_sub_mem_span_coroot_of_hodgeSharp_eq`), because `δ`
  permutes the simple coroots. So they are `σ`-conjugate in `N ⋊ W_J`.

## Main results

* `RootPairing.Base.exists_leviInclusion_eq_of_isStraight`: the normal form of a straight element in
  the centralizer of its dominant Newton point.
* `RootPairing.Base.mk_leviInclusion_eq_mk_leviInclusion`: the conjugacy of two length-zero elements
  of a Levi subgroup with the same twisted norm and the same Kottwitz class.
* `RootPairing.Base.twistedConjClasses_mk_eq_mk_iff_of_isStraight`: **two straight elements are
  `σ`-conjugate exactly when they have the same dominant Newton point and the same Kottwitz class**.
* `RootPairing.Base.injOn_twistedConjClassesNewtonPoint_twistedConjClassesToCoinvariants`: the same
  statement as the injectivity of the pair of invariants on the straight classes.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §3 (straight conjugacy classes and their classification by the two invariants).
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927 (straight conjugacy classes).
* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §4 (the two
  invariants on `B(G)`).

The straightness criterion and the case of the basic classes are those of
`TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Basic` and
`TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.BasicClass`.
-/

public section

open Function Module MonoidHom Set TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {δ : P.Aut} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {w : P.extendedAffineWeylGroup} {n : ℕ} {x y : N}

/-! ### Normal forms in the centralizer of the dominant Newton point -/

variable [Finite ι] [Free ℤ N] [Module.Finite ℤ N]

omit [Free ℤ N] [Module.Finite ℤ N] in
/-- Let the `n`-th twisted norm of `w` be the translation by `x`, and let `v` be the element of `W`
whose inversions are the positive roots which are negative on `x`. Then `σⁿ` fixes `v`, because it
fixes the norm and `x` determines `v`. -/
private theorem isPeriodicPt_weylGroupToExtendedAffine (hδ : δ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) {v : P.weylGroup}
    (hv : inversions P b v = {i | b.IsPos i ∧ P.root' i x < 0}) :
    IsPeriodicPt σ n (P.weylGroupToExtendedAffine v) := by
  have hiter := iterate_eq_conjExtendedAffineWeylGroup_pow hσ n
  have hx : (δ ^ n).coweightEquiv.symm x = x := by
    have hnorm := σ.iterate_twistedNorm n n w
    rw [h.isPeriodicPt.eq, twistedNorm_eq_cocharacterTranslation h, hiter] at hnorm
    simpa using congr(($hnorm).val 0)
  let η : b.basedAut := ⟨δ ^ n, pow_mem hδ n⟩
  have hηv : b.conjWeylGroup η v = v := by
    refine (existsUnique_inversions_eq_setOf_isPos_and_root'_neg P b x).unique ?_ hv
    rw [inversions_conjWeylGroup, hv]
    ext i
    obtain ⟨i, rfl⟩ := (δ ^ n).indexEquiv.surjective i
    have hroot := Equiv.root'_coweightEquiv_symm_apply (δ ^ n) ((δ ^ n).indexEquiv i) x
    rw [hx, _root_.Equiv.symm_apply_apply] at hroot
    rw [(δ ^ n).indexEquiv.injective.mem_set_image, mem_ofPred, mem_ofPred, hroot,
      b.isPos_indexEquiv_iff (mem_basedAut_iff_forall_mem_support.mp η.property)]
  rw [IsPeriodicPt, IsFixedPt, hiter]
  exact (P.weylGroupToExtendedAffine_conjWeylGroup η v).symm.trans (congrArg _ hηv)

/-- **Normal form of a straight element.** Let `σ` be conjugation by the based automorphism `δ`, let
`w` be straight, and let its `n`-th twisted norm be the translation by `x`, with dominant
representative `y`. Then `w` is `σ`-conjugate to an element `f` of the Iwahori–Weyl group of the
centralizer of `y` which does not move the fundamental alcove of that Levi subgroup, and the `n`-th
twisted norm of `f` is the translation by `y`. -/
theorem exists_leviInclusion_eq_of_isStraight [P.IsReduced] [P.flip.IsReduced] [DecidableEq ι]
    [Fintype P.rationalRootSystem.Component] [DecidableEq P.rationalRootSystem.Component]
    (hδ : δ ∈ b.basedAut) (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f)
    (hs : σ.IsStraight b.iwahoriWeylLength w)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x)
    (hxy : y = P.flip.dominantRepresentative b.flip x) :
    ∃ (g : P.extendedAffineWeylGroup)
      (f : (b.leviPairing {j | P.root' j y = 0}).extendedAffineWeylGroup),
      b.leviInclusion _ f = g * w * (σ g)⁻¹ ∧ (∀ i, (b.leviBase _).alcoveShift f i = 0) ∧
        P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (b.leviInclusion _ f) n y := by
  have hy : y ∈ dominantChamber P.flip b.flip :=
    hxy ▸ P.flip.dominantRepresentative_mem_dominantChamber b.flip x
  obtain ⟨v, hv, -⟩ := existsUnique_inversions_eq_setOf_isPos_and_root'_neg P b x
  obtain ⟨hvdom, hvx⟩ := inversions_eq_setOf_isPos_and_root'_neg_iff.mp hv
  have hvy : (v : P.Aut).coweightEquiv.symm x = y := by
    rw [hxy]
    refine eq_dominantRepresentative_iff.mpr ⟨⟨P.weylGroupFlipEquiv v, ?_⟩, hvdom⟩
    exact weylGroupFlipEquiv_smul ..
  set g := P.weylGroupToExtendedAffine v
  have hf : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (g * w * (σ g)⁻¹) n y := by
    have h' := h.mul_mul_inv (isPeriodicPt_weylGroupToExtendedAffine hδ hσ h hv)
    rwa [show (P.extendedAffineWeylGroup.subtype g).linear x = y by simp [g, hvy]] at h'
  obtain ⟨hδy, hfy⟩ := hf.coweightEquiv_symm_eq_and_linear_eq hδ hσ hy
  obtain ⟨f, hfeq⟩ := mem_range_leviInclusion_iff.mpr <|
    (mem_extendedAffineWeylGroup_leviPairing_iff hy).mpr ⟨(g * w * (σ g)⁻¹).property, hfy⟩
  refine ⟨g, f, hfeq, fun i ↦ ?_, hfeq ▸ hf⟩
  have hw : ∀ j, P.root' j x = 0 → b.alcoveShift w j = 0 := fun j hj ↦
    ((isStraight_iff_alcoveShift hδ hσ h.mem_periodicPts).mp hs).1 j
      (by rw [root'_newtonPoint h, hj, Int.cast_zero, zero_div])
  -- `v` inverts no root vanishing on `x`, so it does not shift along the roots vanishing on `y`.
  have hg {j : ι} (hj : P.root' j y = 0) : b.alcoveShift g j = 0 := by
    obtain ⟨i, rfl⟩ := (P.weylGroupToPerm v).surjective j
    have hi : P.root' i x = 0 := by
      rw [← hvy, Equiv.root'_coweightEquiv_symm_apply] at hj
      simpa using hj
    exact (b.alcoveShift_weylGroupToExtendedAffine_eq_zero_iff v i).mpr
      (isPos_weylGroupToPerm_iff_of_forall_mem_inversions hvx hi)
  have hi : P.root' i y = 0 := (root'_eq_zero_iff_mem_leviRoots hy i).mpr i.property
  -- Compute the shift of `(g w σ(g)⁻¹) σ(g) = g w` in two ways.
  have hmul := b.alcoveShift_mul (g * w * (σ g)⁻¹) (σ g) i
  have hσg (j : ι) : b.alcoveShift (σ g) j = b.alcoveShift g (δ.indexEquiv.symm j) := by
    rw [hσ, b.alcoveShift_conjExtendedAffineWeylGroup hδ]
  rw [inv_mul_cancel_right, alcoveShift_mul, hg hi, hσg] at hmul
  rw [alcoveShift_leviBase, hfeq]
  have hroot (u : P.extendedAffineWeylGroup) (j : ι) : P.root' ((P.weylGroupToPerm
      (P.extendedAffineWeylGroupToWeylGroup u)).symm j) x = P.root' j (u.val.linear x) :=
    (P.root'_linear_extendedAffineWeylGroup u j x).symm
  have hi' : P.root' ((P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup g)).symm i) x =
      0 := by
    rw [hroot, show g.val.linear x = y by simp [g, hvy], hi]
  have hδi {j : ι} (hj : P.root' j y = 0) : P.root' (δ.indexEquiv.symm j) y = 0 := by
    rw [← Equiv.root'_coweightEquiv_symm_apply, hδy, hj]
  rw [hw _ hi', hg (hδi (by rw [← P.root'_linear_extendedAffineWeylGroup, hfy, hi]))] at hmul
  simpa using hmul.symm

/-! ### The classification -/

omit [Finite ι] [Free ℤ N] [Module.Finite ℤ N] in
/-- **The translation part of a twisted norm in a Levi subgroup.** Let `σ` be conjugation by `δ`,
which permutes the roots of the Levi subgroup of `J`. If the `n`-th twisted norm of an element `f`
of the Iwahori–Weyl group of this Levi subgroup is the translation by `x`, then `x` is the sum of
the translates `δⁱ (f 0)`, modulo the coroot lattice of the Levi subgroup. -/
theorem sub_sum_mem_corootSpan_leviPairing (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f)
    {J : Set b.support} (hJ : ∀ i, δ.indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
    {f : (b.leviPairing J).extendedAffineWeylGroup}
    (hf : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (b.leviInclusion J f) n x) :
    x - ∑ i ∈ Finset.range n, ((δ.coweightEquiv.symm : N →ₗ[ℤ] N) ^ i) (f.val 0) ∈
      (b.leviPairing J).corootSpan ℤ := by
  let τ := ((b.leviPairing J).conjExtendedAffineWeylGroup (leviAut hJ)).toMonoidHom
  have hτ (u) : τ u = (b.leviPairing J).conjExtendedAffineWeylGroup (leviAut hJ) u := rfl
  have h := twistedNorm_apply_zero_sub_sum_mem_corootSpan hτ f n
  have h0 : (τ.twistedNorm n f).val 0 = x := by
    rw [← coe_leviInclusion, map_twistedNorm (b.leviInclusion J) (τ' := σ) fun u ↦ by
      rw [hτ, hσ, leviInclusion_conjExtendedAffineWeylGroup],
      twistedNorm_eq_cocharacterTranslation hf]
    simp
  rwa [h0, coweightEquiv_leviAut] at h

omit [Free ℤ N] in
/-- **The conjugacy step in a Levi subgroup.** Let `σ` be conjugation by the based automorphism
`μ φ`, which permutes the roots of the Levi subgroup of `J`. Two elements of the Iwahori–Weyl group
of this Levi subgroup which do not move its fundamental alcove are `σ`-conjugate if a common twisted
norm of both is the same translation and they have the same Kottwitz class for the whole group. -/
theorem mk_leviInclusion_eq_mk_leviInclusion {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut} {φ : Γ}
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) {J : Set b.support}
    (hJ : ∀ i, (μ φ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
    {f g : (b.leviPairing J).extendedAffineWeylGroup}
    (hf : ∀ i, (b.leviBase J).alcoveShift f i = 0) (hg : ∀ i, (b.leviBase J).alcoveShift g i = 0)
    (hfn : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (b.leviInclusion J f) n x)
    (hgn : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (b.leviInclusion J g) n x)
    (h : P.hodgeSharp μ (f.val 0) = P.hodgeSharp μ (g.val 0)) :
    TwistedConjClasses.mk σ (b.leviInclusion J f) =
      TwistedConjClasses.mk σ (b.leviInclusion J g) := by
  classical
  have := b.isReduced
  have : IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : Free ℤ N := free_of_finite_type_torsion_free'
  -- The restriction `α` of `μ φ` to the centralizer, and its action `τ` on the Iwahori–Weyl group.
  set α := leviAut hJ
  let τ : (b.leviPairing J).extendedAffineWeylGroup →* (b.leviPairing J).extendedAffineWeylGroup :=
    ((b.leviPairing J).conjExtendedAffineWeylGroup α).toMonoidHom
  have hτ (u) : τ u = (b.leviPairing J).conjExtendedAffineWeylGroup α u := rfl
  have hincl (u) : b.leviInclusion J (τ u) = σ (b.leviInclusion J u) := by
    rw [hτ, hσ, leviInclusion_conjExtendedAffineWeylGroup]
  suffices hmk : TwistedConjClasses.mk τ f = TwistedConjClasses.mk τ g by
    obtain ⟨u, hu⟩ := TwistedConjClasses.mk_eq_mk_iff.mp hmk
    rw [← hu, map_mul, map_mul, map_inv, hincl, TwistedConjClasses.mk_mul_mul_inv]
  let := Fintype.ofFinite (b.leviPairing J).rationalRootSystem.Component
  have hΩ (u) : u.val ∈ (b.leviPairing J).componentAlcoveStabilizer (b.leviBase J) ↔
      ∀ i, (b.leviBase J).alcoveShift u i = 0 := by
    rw [← iwahoriWeylLength_eq_zero_iff, iwahoriWeylLength_eq_zero_iff_alcoveShift]
  let ψ : Multiplicative ℤ →* (b.leviPairing J).Aut := zpowersHom _ α
  have hψ : ψ (.ofAdd 1) = α := by simp [ψ]
  have hψz (γ) : ψ γ ∈ Subgroup.zpowers (ψ (.ofAdd 1)) := by
    rw [hψ]
    exact ⟨γ.toAdd, by simp [ψ]⟩
  refine ((b.leviBase J).twistedConjClasses_mk_eq_mk_iff_of_mem_componentAlcoveStabilizer
    (μ := ψ) (φ := .ofAdd 1) (fun u hu ↦ ?_) hψz (fun u ↦ ?_) ((hΩ f).mpr hf)
    ((hΩ g).mpr hg)).mpr ?_
  · rw [hΩ] at hu ⊢
    intro i
    rw [hτ, alcoveShift_conjExtendedAffineWeylGroup _ (leviAut_mem_basedAut hJ hb), hu]
  · rw [hτ, hψ, conjExtendedAffineWeylGroup_apply_zero, sub_self]
    exact zero_mem _
  · obtain ⟨z, hz⟩ := exists_sub_mem_span_coroot_of_hodgeSharp_eq hφ hb hfn.ne_zero (J := J) h <| by
        rw [← corootSpan_leviPairing]
        convert sub_mem (sub_sum_mem_corootSpan_leviPairing hσ hJ hgn)
          (sub_sum_mem_corootSpan_leviPairing hσ hJ hfn) using 1
        simp
    rw [← corootSpan_leviPairing] at hz
    refine ((b.leviPairing J).hodgeSharp_eq_hodgeSharp_iff_of_forall_mem_zpowers ψ hψz).mpr
      ⟨Submodule.Quotient.mk z, ?_⟩
    rw [fundamentalGroupRepresentation_mk, dualGaloisRepresentation_apply_eq_coweightEquiv_symm,
      hψ, coweightEquiv_leviAut, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, eq_comm,
      Submodule.Quotient.eq]
    exact hz

variable [P.IsReduced] [Free ℤ M] [Module.Finite ℤ M] [DecidableEq ι]
  [Fintype P.rationalRootSystem.Component] [DecidableEq P.rationalRootSystem.Component]
  {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut} {φ : Γ}

/-- **Two straight elements are `σ`-conjugate exactly when they have the same dominant Newton point
and the same Kottwitz class.** Here `σ` is conjugation by the based automorphism `μ φ` of finite
order, and `Γ` acts through its powers. -/
theorem twistedConjClasses_mk_eq_mk_iff_of_isStraight (hb : μ φ ∈ b.basedAut)
    (hfin : IsOfFinOrder (μ φ)) (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) {v w : P.extendedAffineWeylGroup}
    (hv : σ.IsStraight b.iwahoriWeylLength v) (hw : σ.IsStraight b.iwahoriWeylLength w) :
    TwistedConjClasses.mk σ v = TwistedConjClasses.mk σ w ↔
      b.dominantNewtonPoint σ v = b.dominantNewtonPoint σ w ∧
        P.hodgeSharp μ (v.val 0) = P.hodgeSharp μ (w.val 0) := by
  have hper := mem_periodicPts_of_eq_conjExtendedAffineWeylGroup hfin hσ
  have hκ (f) : P.extendedAffineWeylGroupToCoinvariants μ (σ f) =
      P.extendedAffineWeylGroupToCoinvariants μ f := by
    rw [hσ, extendedAffineWeylGroupToCoinvariants_conj]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hν, hκvw⟩ ↦ ?_⟩
  · simpa using congrArg (b.twistedConjClassesNewtonPoint hper) h
  · simpa using congrArg (twistedConjClassesToCoinvariants hκ) h
  have := b.flip.isReduced
  -- Some twisted norms of `v` and `w` are translations; pass to a common exponent.
  have := P.finite_weylGroup_of_base b
  obtain ⟨n₁, x₁, h₁⟩ := exists_isNormTranslation (hper v)
  obtain ⟨n₂, x₂, h₂⟩ := exists_isNormTranslation (hper w)
  have h₁' := h₁.mul_right h₂.ne_zero
  have h₂' := h₂.mul_right h₁.ne_zero
  rw [mul_comm n₂] at h₂'
  -- The translations have the same dominant representative `y`.
  have hy := (b.dominantNewtonPoint_eq_dominantNewtonPoint_iff h₁' h₂').mp hν
  set y := P.flip.dominantRepresentative b.flip (n₂ • x₁)
  have hdom : y ∈ dominantChamber P.flip b.flip :=
    P.flip.dominantRepresentative_mem_dominantChamber b.flip _
  obtain ⟨g₁, f₁, hf₁, hs₁, hn₁⟩ := exists_leviInclusion_eq_of_isStraight hb hσ hv h₁' rfl
  obtain ⟨g₂, f₂, hf₂, hs₂, hn₂⟩ := exists_leviInclusion_eq_of_isStraight hb hσ hw h₂' hy
  have hφy := (hn₁.coweightEquiv_symm_eq_and_linear_eq hb hσ hdom).1
  have hmk := mk_leviInclusion_eq_mk_leviInclusion hφ hb hσ
    (indexEquiv_mem_leviRoots_iff_of_coweightEquiv_symm_eq hdom hφy) hs₁ hs₂ hn₁ hn₂ <| by
      have key {f u g} (hf : b.leviInclusion {j | P.root' j y = 0} f = g * u * (σ g)⁻¹) :
          P.hodgeSharp μ (f.val 0) = P.hodgeSharp μ (u.val 0) := by
        have h := congrArg (P.extendedAffineWeylGroupToCoinvariants μ) hf
        rw [map_mul, map_mul, map_inv, hκ, mul_inv_cancel_comm] at h
        simpa using h
      rw [key hf₁, key hf₂, hκvw]
  rwa [hf₁, hf₂, TwistedConjClasses.mk_mul_mul_inv, TwistedConjClasses.mk_mul_mul_inv] at hmk

/-- **Straight classes are determined by the Newton point and the Kottwitz class.** -/
theorem injOn_twistedConjClassesNewtonPoint_twistedConjClassesToCoinvariants
    (hb : μ φ ∈ b.basedAut) (hfin : IsOfFinOrder (μ φ))
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) :
    InjOn (fun c : σ.TwistedConjClasses ↦
      (b.twistedConjClassesNewtonPoint
        (mem_periodicPts_of_eq_conjExtendedAffineWeylGroup hfin hσ) c,
        twistedConjClassesToCoinvariants (μ := μ)
          (fun f ↦ by rw [hσ, extendedAffineWeylGroupToCoinvariants_conj]) c))
      {c | c.IsStraight b.iwahoriWeylLength} := by
  intro c hc d hd hcd
  obtain ⟨v, rfl, hv⟩ := TwistedConjClasses.isStraight_iff.mp hc
  obtain ⟨w, rfl, hw⟩ := TwistedConjClasses.isStraight_iff.mp hd
  simp only [twistedConjClassesNewtonPoint_mk, twistedConjClassesToCoinvariants_mk,
    Prod.mk.injEq] at hcd
  exact (twistedConjClasses_mk_eq_mk_iff_of_isStraight hb hfin hφ hσ hv hw).mpr hcd

end RootPairing.Base
