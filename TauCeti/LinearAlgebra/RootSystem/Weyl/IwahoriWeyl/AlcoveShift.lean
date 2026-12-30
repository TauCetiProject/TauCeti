/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.LinearAlgebra.AffineSpace.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parity
import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length
import TauCeti.GroupTheory.Coxeter.StrongExchange
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.BaseChange

/-!
# The shift of the fundamental alcove along a root

Let `b` be a base of a root datum `P` with cocharacter lattice `N`, and let `A` be the fundamental
alcove, the set of the points of `ℝ ⊗ N` on which every positive root takes values in `(0, 1)`. An
element `f` of the Iwahori–Weyl group `N ⋊ W` carries `A` to an alcove `f(A)`. For a positive root
`αⱼ`, the shift `RootPairing.Base.alcoveShift f j` is the integer `s` for which `αⱼ` takes values in
`(s, s + 1)` on `f(A)`. For a negative root the intervals are `(-1, 0)` and `(s - 1, s)`. So `|s|`
is the number of hyperplanes `αⱼ = k` which separate `A` from `f(A)`.

The shift refines the length. The sum of the positive shifts over all roots, which is the sum of the
absolute values over the positive roots, is `ℓ(f)`. The advantage is that the shift is additive: it
satisfies the cocycle relation

`shift (f g) αⱼ = shift f αⱼ + shift g (w⁻¹ αⱼ)`, for the finite part `w` of `f`.

If `σ` is conjugation by an automorphism `δ` which preserves the base, the shift of the twisted norm
`w · σ w ⋯ σ^(n-1) w` along `αⱼ` is therefore the sum of the shifts of `w` along the `n` roots
`(w δ)⁻ⁱ αⱼ`.

For a split reductive group over a field of Laurent series in `ϖ`, on which `ϖ ^ x` acts by the
translation by `x`, let `I` be the Iwahori subgroup of the alcove `A`. It meets the root group
of `αⱼ` in `U_{αⱼ}(ϖ ^ k 𝒪)` with `k = 1` for a positive and `k = 0` for a negative root. The
conjugate of `I` by a lift of `f` meets it in `U_{αⱼ}(ϖ ^ (k + s) 𝒪)` for the shift `s` of `f`
along `αⱼ`. So the shift is nonnegative when this root group of `f I f⁻¹` lies in `I`, and it is
then the codimension.

## Main definitions

* `RootPairing.Base.alcoveShift`: the shift of the fundamental alcove along a root.

## Main results

* `RootPairing.Base.root'_baseChange_apply_mem_Ioo`: the values of a positive root on `f(A)`.
* `RootPairing.Base.alcoveShift_neg_iff`: the shift along `αⱼ` is negative exactly when an affine
  root `αⱼ - k` separates `A` from `f(A)`.
* `RootPairing.Base.alcoveShift_mul`: the cocycle relation.
* `RootPairing.Base.alcoveShift_weylGroupToExtendedAffine_eq_zero_iff`: the roots along which an
  element of the finite Weyl group does not shift the alcove.
* `RootPairing.Base.alcoveShift_reflectionPerm_self`: the shifts along opposite roots are opposite.
* `RootPairing.Base.iwahoriWeylLength_eq_sum_toNat_alcoveShift` and
  `RootPairing.Base.iwahoriWeylLength_eq_sum_natAbs_alcoveShift`: the length as a sum of shifts.
* `RootPairing.Base.iwahoriWeylLength_mul_eq_add_iff`: `ℓ(f g) = ℓ(f) + ℓ(g)` if and only if there
  is no root along which both `f⁻¹` and `g` have a negative shift.
* `RootPairing.Base.natCast_iwahoriWeylLength`: the parity of the length.
* `RootPairing.Base.iwahoriWeylLength_conjExtendedAffineWeylGroup`: an automorphism of `P`
  preserving the base preserves the length.
* `RootPairing.Base.exists_diagramAut_eq_conj`: for a based automorphism `σ` and an element `ω` of
  length zero, `Ad(ω) ∘ σ` acts on the affine Weyl group as a diagram automorphism.
* `RootPairing.Base.iwahoriWeylLength_ofIdx_mul` and
  `RootPairing.Base.iwahoriWeylLength_mul_ofIdx`: multiplication by a simple reflection of the
  finite Weyl group changes the length by `1`, with the sign given by a shift along the simple root.
* `RootPairing.Base.inclusion_simple_mul_eq_mul_inclusion_simple_of_iwahoriWeylLength_eq`: the
  exchange property `s f = f t` for two simple reflections `s` and `t` of the affine Weyl group.
* `RootPairing.Base.iwahoriWeylLength_lt_or_lt_or_inclusion_simple_mul_eq_mul_inclusion_simple`:
  if `ℓ(s f t) ≤ ℓ(f)`, then `s` or `t` lowers the length of `f`, or `s f = f t`.
* `RootPairing.Base.alcoveShift_twistedNorm`: the shift of a twisted norm.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open Function Set TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

open Classical in
/-- **The shift of the fundamental alcove along the root `αⱼ`** by an element `f` of `N ⋊ W` with
finite part `w`. Let `nᵢ` be `0` for a positive root `αᵢ` and `-1` for a negative one, so that `αᵢ`
takes values in `(nᵢ, nᵢ + 1)` on the fundamental alcove. Since `αⱼ ∘ f = αᵢ + αⱼ(f 0)` for the root
`αᵢ = w⁻¹ αⱼ`, the root `αⱼ` takes values in `(nⱼ + s, nⱼ + s + 1)` on the image of the alcove under
`f`, for the shift `s = αⱼ(f 0) + nᵢ - nⱼ`. -/
noncomputable def alcoveShift (f : P.extendedAffineWeylGroup) (j : ι) : ℤ :=
  P.root' j (f.val 0) +
    (if b.IsPos ((P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f)).symm j)
      then 0 else -1) - (if b.IsPos j then 0 else -1)

/-- The defining formula of the shift, for any decision procedure for positivity. -/
theorem alcoveShift_def [DecidablePred b.IsPos] (f : P.extendedAffineWeylGroup) (j : ι) :
    b.alcoveShift f j = P.root' j (f.val 0) +
      (if b.IsPos ((P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f)).symm j)
        then 0 else -1) - (if b.IsPos j then 0 else -1) := by
  rw [alcoveShift]
  congr!

/-- The identity does not move the alcove. -/
@[simp]
theorem alcoveShift_one (j : ι) : b.alcoveShift 1 j = 0 := by
  classical
  simp [alcoveShift_def]

/-- **The cocycle relation**: the product `f g` shifts the alcove along `αⱼ` by the shift of `f`
along `αⱼ` and the shift of `g` along `w⁻¹ αⱼ`, for the finite part `w` of `f`. -/
theorem alcoveShift_mul (f g : P.extendedAffineWeylGroup) (j : ι) :
    b.alcoveShift (f * g) j = b.alcoveShift f j +
      b.alcoveShift g ((P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f)).symm j) := by
  classical
  have h : P.root' j ((f * g).val 0) = P.root' j (f.val 0) +
      P.root' ((P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f)).symm j) (g.val 0) := by
    rw [← root'_linear_extendedAffineWeylGroup, ← map_add, add_comm,
      ← AffineEquiv.apply_eq_linear_add f.val]
    simp
  simp only [alcoveShift_def, h, map_mul, Equiv.Perm.mul_def, _root_.Equiv.symm_trans_apply]
  ring

/-- The inverse of `f` shifts the alcove along `αⱼ` by the opposite of the shift of `f` along
`w αⱼ`, for the finite part `w` of `f`. -/
theorem alcoveShift_inv (f : P.extendedAffineWeylGroup) (j : ι) :
    b.alcoveShift f⁻¹ j =
      -b.alcoveShift f (P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f) j) := by
  have h := b.alcoveShift_mul f⁻¹ f j
  rw [inv_mul_cancel, alcoveShift_one, map_inv, map_inv, Equiv.Perm.inv_def,
    _root_.Equiv.symm_symm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The translation by `x` shifts the alcove along `αⱼ` by `αⱼ(x)`. -/
@[simp]
theorem alcoveShift_cocharacterTranslation (x : Multiplicative N) (j : ι) :
    b.alcoveShift (P.cocharacterTranslation x) j = P.root' j x.toAdd := by
  classical
  simp [alcoveShift_def]

/-- **An element `v` of the finite Weyl group does not shift the alcove along `v αᵢ`** exactly when
`αᵢ` and `v αᵢ` have the same sign. -/
theorem alcoveShift_weylGroupToExtendedAffine_eq_zero_iff (v : P.weylGroup) (i : ι) :
    b.alcoveShift (P.weylGroupToExtendedAffine v) (P.weylGroupToPerm v i) = 0 ↔
      (b.IsPos (P.weylGroupToPerm v i) ↔ b.IsPos i) := by
  classical
  have h0 : (P.weylGroupToExtendedAffine v).val 0 = 0 := by simp
  rw [alcoveShift_def, extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine,
    _root_.Equiv.symm_apply_apply, h0, map_zero]
  split_ifs <;> simp_all

/-- A based automorphism `δ` carries the shift of `f` along `αⱼ` to the shift of `δ f δ⁻¹` along
`α_{δ j}`. -/
theorem alcoveShift_conjExtendedAffineWeylGroup {δ : P.Aut} (hδ : δ ∈ b.basedAut)
    (f : P.extendedAffineWeylGroup) (j : ι) :
    b.alcoveShift (P.conjExtendedAffineWeylGroup δ f) j =
      b.alcoveShift f (δ.indexEquiv.symm j) := by
  classical
  obtain ⟨j, rfl⟩ := δ.indexEquiv.surjective j
  have hpos := b.isPos_indexEquiv_iff (mem_basedAut_iff_forall_mem_support.mp hδ)
  have hperm (w : P.weylGroup) :
      (P.weylGroupToPerm (b.conjWeylGroup ⟨δ, hδ⟩ w)).symm (δ.indexEquiv j) =
        δ.indexEquiv ((P.weylGroupToPerm w).symm j) := by
    rw [_root_.Equiv.symm_apply_eq]
    simp
  have hfin := extendedAffineWeylGroupToWeylGroup_conjExtendedAffineWeylGroup P ⟨δ, hδ⟩ f
  dsimp only at hfin
  simp only [alcoveShift_def, conjExtendedAffineWeylGroup_apply_zero, hfin, hperm, hpos,
    Equiv.root'_coweightEquiv_symm_apply, _root_.Equiv.symm_apply_apply]

/-- The shift along the opposite root is the opposite of the shift. -/
@[simp]
theorem alcoveShift_reflectionPerm_self (f : P.extendedAffineWeylGroup) (j : ι) :
    b.alcoveShift f (P.reflectionPerm j j) = -b.alcoveShift f j := by
  classical
  let := P.indexNeg
  have hneg (w : P.weylGroup) :
      (P.weylGroupToPerm w).symm (-j) = -(P.weylGroupToPerm w).symm j := by
    rw [_root_.Equiv.symm_apply_eq, weylGroupToPerm_neg, _root_.Equiv.apply_symm_apply]
  rw [← P.indexNeg_neg]
  simp only [alcoveShift_def, hneg, IsPos.neg_iff_not]
  rw [P.indexNeg_neg, root'_reflectionPerm_self, LinearMap.neg_apply]
  split_ifs <;> omega

/-- **The image of the fundamental alcove.** If all positive roots take values in `(0, 1)` at `y`,
that is `y` is in the fundamental alcove of `K ⊗ N`, the value at `f y` of a positive root `αⱼ` is
in `(s, s + 1)`, for the shift `s` of the alcove by `f` along `αⱼ`. -/
theorem root'_baseChange_apply_mem_Ioo [Module.Free ℤ N] [Module.Finite ℤ N]
    {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {y : K ⊗[ℤ] N}
    (hy : ∀ i, b.IsPos i → (P.baseChange K).root' i y ∈ Ioo 0 1) (f : P.extendedAffineWeylGroup)
    {j : ι} (hj : b.IsPos j) :
    (P.baseChange K).root' j (f.val.toAffineMap.baseChange K y) ∈
      Ioo (b.alcoveShift f j : K) (b.alcoveShift f j + 1) := by
  classical
  let := P.indexNeg
  set i := (P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f)).symm j with hi
  have hf : (P.baseChange K).root' j (f.val.toAffineMap.baseChange K y) =
      (P.baseChange K).root' i y + P.root' j (f.val 0) := by
    refine (P.root'_baseChange_apply_eq_add K (f := f.val.toAffineMap) (fun x ↦ ?_) y).trans
      (by rw [eq_intCast])
    rw [AffineEquiv.coe_toAffineMap, f.val.apply_eq_linear_add, map_add,
      root'_linear_extendedAffineWeylGroup]
  rw [hf, alcoveShift_def, ← hi]
  by_cases h : b.IsPos i
  · obtain ⟨h0, h1⟩ := hy i h
    simp only [h, hj, ite_true, mem_Ioo]
    push_cast
    constructor <;> linarith
  · have h' := hy (-i) ((IsPos.neg_iff_not b i).mpr h)
    rw [P.indexNeg_neg, root'_baseChange_reflectionPerm_self, LinearMap.neg_apply, mem_Ioo] at h'
    simp only [h, hj, ite_true, ite_false, mem_Ioo]
    push_cast
    constructor <;> linarith [h'.1, h'.2]

/-- **Negative shifts and separating hyperplanes.** Let all positive roots take values in `(0, 1)`
at `y` and at `z`, that is, `y` and `z` are in the fundamental alcove of `K ⊗ N`. Then `f` has a
negative shift along `αⱼ` exactly when some affine root `αⱼ - k` separates `y` from `f z`. -/
theorem alcoveShift_neg_iff [Module.Free ℤ N] [Module.Finite ℤ N]
    {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {y z : K ⊗[ℤ] N}
    (hy : ∀ i, b.IsPos i → (P.baseChange K).root' i y ∈ Ioo 0 1)
    (hz : ∀ i, b.IsPos i → (P.baseChange K).root' i z ∈ Ioo 0 1) (f : P.extendedAffineWeylGroup)
    (j : ι) : b.alcoveShift f j < 0 ↔
      ∃ k, (j, k) ∈ (P.baseChange K).separatingAffineRoots y
        (f.val.toAffineMap.baseChange K z) := by
  simp only [mem_separatingAffineRoots]
  let := P.indexNeg
  by_cases hj : b.IsPos j
  · obtain ⟨h0, h1⟩ := hy j hj
    obtain ⟨h2, h3⟩ := b.root'_baseChange_apply_mem_Ioo hz f hj
    refine ⟨fun h ↦ ⟨0, by simpa using h0, h3.trans_le (by exact_mod_cast h)⟩,
      fun ⟨k, hk, hk'⟩ ↦ ?_⟩
    have : k < 1 := by exact_mod_cast hk.trans h1
    have : b.alcoveShift f j < k := by exact_mod_cast h2.trans hk'
    omega
  · have hj' := (IsPos.neg_iff_not b j).mpr hj
    rw [P.indexNeg_neg] at hj'
    have h := hy _ hj'
    have h' := b.root'_baseChange_apply_mem_Ioo hz f hj'
    rw [root'_baseChange_reflectionPerm_self, LinearMap.neg_apply, mem_Ioo] at h h'
    rw [alcoveShift_reflectionPerm_self] at h'
    push_cast at h'
    refine ⟨fun h0 ↦ ⟨-1, by push_cast; linarith, ?_⟩, fun ⟨k, hk, hk'⟩ ↦ ?_⟩
    · have : (b.alcoveShift f j : K) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      push_cast
      linarith
    · have : k < 0 := by exact_mod_cast hk.trans (neg_pos.mp h.1)
      have : (b.alcoveShift f j : K) - 1 < k := by linarith
      have : b.alcoveShift f j - 1 < k := by exact_mod_cast this
      omega

/-- The shift of `sᵢ f` along `αⱼ`, for the reflection `sᵢ` in the root `αᵢ`, is the shift of `sᵢ`
along `αⱼ` plus the shift of `f` along `sᵢ αⱼ`. -/
theorem alcoveShift_ofIdx_mul (i : ι) (f : P.extendedAffineWeylGroup) (j : ι) :
    b.alcoveShift (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i) * f) j =
      b.alcoveShift (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i)) j +
        b.alcoveShift f (P.reflectionPerm i j) := by
  rw [alcoveShift_mul, extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine,
    ← Equiv.Perm.inv_def, ← map_inv, weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply]

/-- Left multiplication by the reflection in a positive root changes the shift along that root from
`s` to `-s - 1`. -/
theorem alcoveShift_ofIdx_mul_self {i : ι} (hi : b.IsPos i) (f : P.extendedAffineWeylGroup) :
    b.alcoveShift (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i) * f) i =
      -b.alcoveShift f i - 1 := by
  classical
  let := P.indexNeg
  have hi' : ¬ b.IsPos (P.reflectionPerm i i) := (IsPos.neg_iff_not b i).not.mpr (not_not.mpr hi)
  have hs : b.alcoveShift (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i)) i = -1 := by
    have h0 : (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i)).val 0 = 0 := by simp
    rw [alcoveShift_def, h0, extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine,
      ← Equiv.Perm.inv_def, ← map_inv, weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply]
    simp [hi, hi']
  rw [alcoveShift_ofIdx_mul, hs, alcoveShift_reflectionPerm_self]
  ring

/-! ### The length -/

section Length

variable [Finite ι] [Module.Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] [DecidableEq ι]
  [Fintype P.rationalRootSystem.Component] [DecidableEq P.rationalRootSystem.Component]

/-- **The length is the sum of the positive shifts** over all roots. -/
theorem iwahoriWeylLength_eq_sum_toNat_alcoveShift [Fintype ι] (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f = ∑ j, (b.alcoveShift f j).toNat := by
  classical
  let := P.indexNeg
  rw [b.iwahoriWeylLength_eq_sum_toNat f (P.root'_linear_extendedAffineWeylGroup f),
    ← Equiv.sum_comp (_root_.Equiv.neg ι) fun j ↦ (b.alcoveShift f j).toNat]
  refine Fintype.sum_congr _ _ fun j ↦ congrArg Int.toNat ?_
  rw [_root_.Equiv.neg_apply, P.indexNeg_neg, alcoveShift_reflectionPerm_self, alcoveShift_def]
  ring

/-- **The length is the sum of the absolute values of the shifts** over the positive roots. -/
theorem iwahoriWeylLength_eq_sum_natAbs_alcoveShift (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f = ∑ j ∈ posRootsFinset P b, (b.alcoveShift f j).natAbs := by
  have := Fintype.ofFinite ι
  rw [iwahoriWeylLength_eq_sum_toNat_alcoveShift,
    sum_toNat_eq_sum_posRootsFinset_natAbs P b (b.alcoveShift_reflectionPerm_self f)]

/-- **The parity of the length** of an element `f` of `N ⋊ W` with finite part `w` is that of
`⟨2ρ, f 0⟩ + ℓ(w)`, for the sum `2ρ` of the positive roots. -/
theorem natCast_iwahoriWeylLength (f : P.extendedAffineWeylGroup) :
    (b.iwahoriWeylLength f : ZMod 2) = P.coweightParity b (f.val 0) +
      (inversions P b (P.extendedAffineWeylGroupToWeylGroup f)).ncard := by
  classical
  set u := P.extendedAffineWeylGroupToWeylGroup f with hu
  have hinv : inversionsFinset P b u⁻¹ =
      (posRootsFinset P b).filter fun j ↦ ¬ b.IsPos ((P.weylGroupToPerm u).symm j) := by
    ext j
    simp [mem_inversions, Equiv.Perm.inv_def]
  have hsum : ∑ j ∈ posRootsFinset P b, b.alcoveShift f j =
      P.toLinearMap (twoWeylVector P b) (f.val 0) - (inversions P b u).ncard := by
    rw [← ncard_inversions_inv, ← card_inversionsFinset, hinv, Finset.card_filter,
      twoWeylVector_def]
    push_cast [map_sum, LinearMap.sum_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : b.IsPos j := by simpa using hj
    rw [alcoveShift_def, ← hu]
    simp only [hj, ite_true, root']
    split_ifs <;> simp [sub_eq_add_neg]
  have hZ : P.toLinearMap (twoWeylVector P b) (f.val 0) =
      ∑ j ∈ posRootsFinset P b, b.alcoveShift f j + (inversions P b u).ncard := by
    rw [hsum, sub_add_cancel]
  -- A sum of absolute values has the parity of the sum, and the length of `w` occurs twice.
  rw [iwahoriWeylLength_eq_sum_natAbs_alcoveShift, coweightParity_apply, hZ]
  push_cast
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ ZMod.natAbs_mod_two _

/-- **The length is the sum of the negative parts of the shifts of the inverse** over all roots. -/
theorem iwahoriWeylLength_eq_sum_toNat_neg_alcoveShift_inv [Fintype ι]
    (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f = ∑ j, (-b.alcoveShift f⁻¹ j).toNat := by
  simp only [alcoveShift_inv, neg_neg]
  rw [Equiv.sum_comp (P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f))
    fun j ↦ (b.alcoveShift f j).toNat, iwahoriWeylLength_eq_sum_toNat_alcoveShift]

/-- **Lengths add up** in the product `f g` if and only if there is no root along which both `f⁻¹`
and `g` have a negative shift. Shifts along opposite roots are opposite, so this says that no affine
root hyperplane separates the fundamental alcove `A` both from `f⁻¹(A)` and from `g(A)`. -/
theorem iwahoriWeylLength_mul_eq_add_iff {f g : P.extendedAffineWeylGroup} :
    b.iwahoriWeylLength (f * g) = b.iwahoriWeylLength f + b.iwahoriWeylLength g ↔
      ∀ j, 0 ≤ b.alcoveShift f⁻¹ j ∨ 0 ≤ b.alcoveShift g j := by
  have := Fintype.ofFinite ι
  have hfg : b.iwahoriWeylLength (f * g) =
      ∑ j, (-b.alcoveShift f⁻¹ j + b.alcoveShift g j).toNat := by
    rw [iwahoriWeylLength_eq_sum_toNat_alcoveShift, ← Equiv.sum_comp
      (P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f))]
    simp [alcoveShift_mul, alcoveShift_inv]
  rw [hfg, b.iwahoriWeylLength_eq_sum_toNat_neg_alcoveShift_inv f,
    b.iwahoriWeylLength_eq_sum_toNat_alcoveShift g, ← Finset.sum_add_distrib,
    Finset.sum_eq_sum_iff_of_le fun _ _ ↦ by omega]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have := h j (Finset.mem_univ j)
    omega
  · -- At `j` both shifts may be positive, which the condition at the opposite root excludes.
    have h' := h (P.reflectionPerm j j)
    simp only [alcoveShift_reflectionPerm_self] at h'
    have := h j
    omega

/-- The inverse of an element of length one has a negative shift along at most one root. -/
theorem exists_forall_ne_alcoveShift_inv_nonneg {f : P.extendedAffineWeylGroup}
    (hf : b.iwahoriWeylLength f = 1) : ∃ j, ∀ k ≠ j, 0 ≤ b.alcoveShift f⁻¹ k := by
  have := Fintype.ofFinite ι
  rw [iwahoriWeylLength_eq_sum_toNat_neg_alcoveShift_inv] at hf
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hf.trans_ne one_ne_zero)
  refine ⟨j, fun k hk ↦ ?_⟩
  have := Finset.add_le_sum (fun i _ ↦ Nat.zero_le (-b.alcoveShift f⁻¹ i).toNat)
    (Finset.mem_univ j) (Finset.mem_univ k) hk.symm
  omega

/-- The elements of length zero are those that do not shift the alcove along any root. -/
theorem iwahoriWeylLength_eq_zero_iff_alcoveShift {f : P.extendedAffineWeylGroup} :
    b.iwahoriWeylLength f = 0 ↔ ∀ j, b.alcoveShift f j = 0 := by
  have := Fintype.ofFinite ι
  rw [iwahoriWeylLength_eq_sum_toNat_alcoveShift, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_imp_iff, Int.toNat_eq_zero]
  refine ⟨fun h j ↦ (h j).antisymm ?_, fun h j ↦ (h j).le⟩
  simpa using h (P.reflectionPerm j j)

/-- Conjugation by a based automorphism preserves the length. -/
@[simp]
theorem iwahoriWeylLength_conjExtendedAffineWeylGroup {δ : P.Aut} (hδ : δ ∈ b.basedAut)
    (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (P.conjExtendedAffineWeylGroup δ f) = b.iwahoriWeylLength f := by
  have := Fintype.ofFinite ι
  simp only [iwahoriWeylLength_eq_sum_toNat_alcoveShift,
    b.alcoveShift_conjExtendedAffineWeylGroup hδ]
  exact Equiv.sum_comp δ.indexEquiv.symm fun j ↦ (b.alcoveShift f j).toNat

variable {b} in
/-- **`Ad(ω) ∘ σ` is a diagram automorphism of the affine Weyl group**, for a based automorphism `σ`
and an element `ω` of the length-zero subgroup `Ω`. -/
theorem exists_diagramAut_eq_conj (σ : b.basedAut) (ω : P.componentAlcoveStabilizer b) :
    ∃ e he, ∀ x : P.affineWeylGroup,
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.diagramAut e he x) =
        Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω *
          P.conjExtendedAffineWeylGroup σ
            (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x) *
          (Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω)⁻¹ := by
  let ψ : P.affineWeylGroup ≃* P.affineWeylGroup := P.affineWeylGroup.normalizerMonoidHom
    ⟨ω * P.coweightAffineHom σ, mul_mem
      (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b ω.property)
      (P.range_coweightAffineHom_le_normalizer_affineWeylGroup ⟨_, rfl⟩)⟩
  have hψ (x : P.affineWeylGroup) :
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup (ψ x) =
        Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω *
          P.conjExtendedAffineWeylGroup σ
            (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x) *
          (Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω)⁻¹ :=
    Subtype.ext (by simp [ψ, mul_assoc])
  obtain ⟨e, he, h⟩ := b.componentAffineWeylCoxeterSystem.exists_eq_diagramAut_of_forall_length_eq
    ψ fun x ↦ by
      rw [← iwahoriWeylLength_inclusion_affineWeylGroup, hψ, ← map_inv,
        iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer,
        iwahoriWeylLength_inclusion_componentAlcoveStabilizer_mul,
        b.iwahoriWeylLength_conjExtendedAffineWeylGroup σ.property,
        iwahoriWeylLength_inclusion_affineWeylGroup]
  exact ⟨e, he, fun x ↦ by rw [← h, hψ]⟩

/-- **Left multiplication by a simple reflection changes the length by one.** For a simple root `αᵢ`
with reflection `s`, `ℓ(s f) = ℓ(f) + 1` if the shift of `f` along `αᵢ` is nonnegative, and
`ℓ(s f) = ℓ(f) - 1` otherwise. -/
theorem iwahoriWeylLength_ofIdx_mul {i : ι} (hi : i ∈ b.support) (f : P.extendedAffineWeylGroup) :
    (b.iwahoriWeylLength (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i) * f) : ℤ) =
      b.iwahoriWeylLength f + if 0 ≤ b.alcoveShift f i then 1 else -1 := by
  classical
  have := Fintype.ofFinite ι
  have hi' : i ∈ posRootsFinset P b := by simpa using b.isPos_of_mem_support hi
  -- The reflection permutes the positive roots other than `αᵢ`, and the shifts with them.
  have key : ∑ j ∈ (posRootsFinset P b).erase i,
      (b.alcoveShift (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i) * f) j).natAbs =
        ∑ j ∈ (posRootsFinset P b).erase i, (b.alcoveShift f j).natAbs := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (sum_posRootsFinset_erase_comp_reflectionPerm P b hi fun j ↦ (b.alcoveShift f j).natAbs)
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    have hj' : b.IsPos j := by simpa using hj
    have hs : b.alcoveShift (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i)) j = 0 := by
      have h := b.alcoveShift_weylGroupToExtendedAffine_eq_zero_iff (weylGroup.ofIdx P i)
        (P.reflectionPerm i j)
      rw [weylGroupToPerm_ofIdx_apply, P.reflectionPerm_self] at h
      exact h.2 (iff_of_true hj' (hj'.reflectionPerm hi hji))
    rw [alcoveShift_ofIdx_mul, hs, zero_add]
  rw [iwahoriWeylLength_eq_sum_natAbs_alcoveShift, iwahoriWeylLength_eq_sum_natAbs_alcoveShift,
    ← Finset.add_sum_erase _ _ hi', ← Finset.add_sum_erase _ _ hi', key,
    alcoveShift_ofIdx_mul_self b (b.isPos_of_mem_support hi)]
  split_ifs <;> omega

/-- **Right multiplication by a simple reflection changes the length by one.** For a simple root
`αᵢ` with reflection `s`, `ℓ(f s) = ℓ(f) + 1` if the shift of `f⁻¹` along `αᵢ` is nonnegative, and
`ℓ(f s) = ℓ(f) - 1` otherwise. -/
theorem iwahoriWeylLength_mul_ofIdx {i : ι} (hi : i ∈ b.support) (f : P.extendedAffineWeylGroup) :
    (b.iwahoriWeylLength (f * P.weylGroupToExtendedAffine (weylGroup.ofIdx P i)) : ℤ) =
      b.iwahoriWeylLength f + if 0 ≤ b.alcoveShift f⁻¹ i then 1 else -1 := by
  rw [← b.iwahoriWeylLength_inv (f * _), mul_inv_rev, ← map_inv, weylGroup.ofIdx_inv_eq,
    b.iwahoriWeylLength_ofIdx_mul hi, iwahoriWeylLength_inv]

/-- **The exchange property.** Let `s` and `t` be simple reflections of the affine Weyl group. If
`ℓ(s f t) = ℓ(f)` and `ℓ(s f) = ℓ(f t)`, then `s f = f t`. -/
theorem inclusion_simple_mul_eq_mul_inclusion_simple_of_iwahoriWeylLength_eq
    {s t : b.AffineDynkinNode} {f : P.extendedAffineWeylGroup}
    (h₁ : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f *
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t)) = b.iwahoriWeylLength f)
    (h₂ : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f) =
      b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t))) :
    Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f =
      f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t) := by
  obtain ⟨⟨x, ω⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective f
  obtain ⟨e, he, h⟩ := b.exists_diagramAut_eq_conj 1 ω
  have hx : P.componentAlcoveStabilizerMulEquiv b ⟨x, ω⟩ =
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x *
        Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω :=
    Subtype.ext (by simp)
  have hω : Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω *
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t) =
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple (e t)) *
        Subgroup.inclusion (componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω := by
    have h := h (b.componentAffineWeylCoxeterSystem.simple t)
    rw [CoxeterSystem.diagramAut_simple, eq_mul_inv_iff_mul_eq] at h
    rw [h]
    simp
  rw [hx] at h₁ h₂ ⊢
  simp only [mul_assoc, hω] at h₁ h₂ ⊢
  simp only [← mul_assoc, ← map_mul, iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer,
    iwahoriWeylLength_inclusion_affineWeylGroup] at h₁ h₂ ⊢
  rw [b.componentAffineWeylCoxeterSystem.simple_mul_eq_mul_simple_of_length_eq h₁ h₂]

/-- Let `s` and `t` be simple reflections of the affine Weyl group. If `ℓ(s f t) ≤ ℓ(f)`, then `s`
or `t` lowers the length of `f` from its side, or `s f = f t`. -/
theorem iwahoriWeylLength_lt_or_lt_or_inclusion_simple_mul_eq_mul_inclusion_simple
    {s t : b.AffineDynkinNode} {f : P.extendedAffineWeylGroup}
    (h : b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f *
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t)) ≤ b.iwahoriWeylLength f) :
    b.iwahoriWeylLength (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f) < b.iwahoriWeylLength f ∨
      b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t)) < b.iwahoriWeylLength f ∨
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple s) * f =
        f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.simple t) := by
  have hs := b.iwahoriWeylLength_inclusion_simple_mul s f
  have ht := b.iwahoriWeylLength_mul_inclusion_simple f t
  have hst := b.iwahoriWeylLength_mul_inclusion_simple (Subgroup.inclusion
    P.affineWeylGroup_le_extendedAffineWeylGroup
      (b.componentAffineWeylCoxeterSystem.simple s) * f) t
  by_cases hlt : b.iwahoriWeylLength (Subgroup.inclusion
      P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f) < b.iwahoriWeylLength f
  · exact .inl hlt
  replace h := h.antisymm (by omega)
  by_cases heq : b.iwahoriWeylLength (Subgroup.inclusion
      P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple s) * f) =
      b.iwahoriWeylLength (f * Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
        (b.componentAffineWeylCoxeterSystem.simple t))
  · exact .inr (.inr (b.inclusion_simple_mul_eq_mul_inclusion_simple_of_iwahoriWeylLength_eq h heq))
  · omega

end Length

/-! ### Twisted norms -/

/-- **The shift of a twisted norm.** If `σ` is conjugation by the based automorphism `δ`, the shift
of `w · σ w ⋯ σ^(n-1) w` along `αⱼ` is the sum of the shifts of `w` along the roots `(w δ)⁻ⁱ αⱼ` for
`i < n`. Here the finite part of `w` acts on the roots. -/
theorem alcoveShift_twistedNorm {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
    {δ : P.Aut} (hδ : δ ∈ b.basedAut) (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f)
    (w : P.extendedAffineWeylGroup) (n : ℕ) (j : ι) :
    b.alcoveShift (σ.twistedNorm n w) j = ∑ i ∈ Finset.range n, b.alcoveShift w
      ((P.extendedAffineWeylGroupToWeylGroup w * δ : P.Aut).indexEquiv.symm^[i] j) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ, alcoveShift_mul, hσ,
      b.alcoveShift_conjExtendedAffineWeylGroup hδ, ih, Finset.sum_range_succ', add_comm]
    simp [iterate_succ_apply]

end RootPairing.Base
