/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.FiniteFactor
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.Determinant.FiniteOrder.Basic
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.FixedRank

/-!
# The defect of an element of the Iwahori–Weyl group

Let `P` be a root datum with cocharacter lattice `N` and Weyl group `W`, and let `δ` be an
automorphism of `P`, for instance the action of Frobenius for an unramified group. An element `w`
of the Iwahori–Weyl group `N ⋊ W` with finite part `u` twists the action of `δ` on `N` to `u δ`. The
*defect* of `w` (`RootPairing.defect`) is

`rank N^δ - rank N^(u δ)`,

the number of split dimensions which are lost by the twist. It depends only on the `δ`-conjugacy
class of `w`, for `δ` acting on `N ⋊ W` by conjugation.

Let `δ` be the action of Frobenius `σ` on the cocharacters of a maximal torus `S` in a Borel
subgroup of an unramified group `G`. The `σ`-centralizer `J` of a lift of `w` contains the form of
`S` with Frobenius `u δ`. If `w` is `σ`-straight this torus contains a maximal split torus of `J`,
because `w` has length zero in the Iwahori–Weyl group of the centralizer of its Newton point. So the
defect of a straight element `w` is the defect `rank G - rank J` of the `σ`-conjugacy class of its
lifts, for the ranks of maximal split tori. This can fail for elements which are not straight: a
simple reflection `s` of the finite Weyl group has defect `1` for `δ = 1`, but its lifts in a
hyperspecial subgroup are `σ`-conjugate to `1`, which has `J = G`. This file is about the
combinatorial defect only.

## Main definitions

* `RootPairing.defect`: the defect of an element of `N ⋊ W`.

## Main results

* `RootPairing.defect_mul_mul_inv`: the defect is invariant under `δ`-conjugation.
* `RootPairing.Base.defect_nonneg`: **the defect is nonnegative** if `δ` preserves a base.
* `RootPairing.defect_le_length` and `RootPairing.neg_length_le_defect`: the absolute value of the
  defect is at most the length of every word for the finite part in the reflections of `P`.
* `RootPairing.Base.defect_le_ncard_inversions_finiteFactor`: the defect is at most the length of
  the finite factor `η_δ(w)`.
* `RootPairing.Base.negOnePow_defect`: **the parity of the defect** is given by the sign of the
  finite part; `RootPairing.Base.intCast_defect` is the version with values in `ZMod 2`.

## References

* R. Kottwitz, *Dimensions of Newton strata in the adjoint quotient of reductive groups*, Pure Appl.
  Math. Q. 2 (2006), 817–836, §1.9 (the defect of a `σ`-conjugacy class).
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §3 (straight elements and `σ`-conjugacy classes).
-/

public section

open Module Set TauCeti

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

variable (P) in
/-- **The defect** `rank N^δ - rank N^(u δ)` of an element `w` of the Iwahori–Weyl group `N ⋊ W`
with finite part `u`, for an automorphism `δ` of the root datum. The coweight map of `g` is the
inverse of the action of `g` on `N`, so it has the same fixed vectors.

For the action `δ` of Frobenius and a straight `w` this is the difference of the split ranks of the
group and of the `σ`-centralizer of a lift of `w`; for other elements it can be different. -/
noncomputable def defect (δ : P.Aut) (w : P.extendedAffineWeylGroup) : ℤ :=
  finrank ℤ (LinearMap.fixedSubmodule δ.coweightMap) - finrank ℤ (LinearMap.fixedSubmodule
    (P.extendedAffineWeylGroupToWeylGroup w * δ : P.Aut).coweightMap)

variable (δ : P.Aut) (w : P.extendedAffineWeylGroup)

/-- The defining formula of the defect. -/
theorem defect_def : P.defect δ w =
    finrank ℤ (LinearMap.fixedSubmodule δ.coweightMap) - finrank ℤ (LinearMap.fixedSubmodule
      (P.extendedAffineWeylGroupToWeylGroup w * δ : P.Aut).coweightMap) :=
  (rfl)

variable {w} in
/-- The defect depends only on the finite part. -/
theorem defect_congr {w' : P.extendedAffineWeylGroup}
    (h : P.extendedAffineWeylGroupToWeylGroup w = P.extendedAffineWeylGroupToWeylGroup w') :
    P.defect δ w = P.defect δ w' := by
  rw [defect_def, defect_def, h]

/-- The defect of `1` is zero. -/
@[simp]
theorem defect_one : P.defect δ 1 = 0 := by
  rw [defect_def, map_one, Subgroup.coe_one, one_mul, sub_self]

/-- The defect of a translation is zero. -/
@[simp]
theorem defect_cocharacterTranslation (x : Multiplicative N) :
    P.defect δ (P.cocharacterTranslation x) = 0 := by
  rw [defect_congr δ (w' := 1) (by simp), defect_one]

/-- Right multiplication by a translation does not change the defect. -/
@[simp]
theorem defect_mul_cocharacterTranslation (x : Multiplicative N) :
    P.defect δ (w * P.cocharacterTranslation x) = P.defect δ w :=
  defect_congr δ (by simp)

/-- Left multiplication by a translation does not change the defect. -/
@[simp]
theorem defect_cocharacterTranslation_mul (x : Multiplicative N) :
    P.defect δ (P.cocharacterTranslation x * w) = P.defect δ w :=
  defect_congr δ (by simp)

/-- **The defect is invariant under `δ`-conjugation** `w ↦ g w δ(g)⁻¹`. -/
@[simp]
theorem defect_mul_mul_inv (g : P.extendedAffineWeylGroup) :
    P.defect δ (g * w * (P.conjExtendedAffineWeylGroup δ g)⁻¹) = P.defect δ w := by
  -- The twist of `δ` by `g w δ(g)⁻¹` is conjugate to the twist by `w`.
  have h : (P.extendedAffineWeylGroupToWeylGroup
        (g * w * (P.conjExtendedAffineWeylGroup δ g)⁻¹) * δ : P.Aut) =
      P.extendedAffineWeylGroupToWeylGroup g * (P.extendedAffineWeylGroupToWeylGroup w * δ) *
        (P.extendedAffineWeylGroupToWeylGroup g : P.Aut)⁻¹ := by
    simp [-Equiv.mul_eq_comp, coe_extendedAffineWeylGroupToWeylGroup_conjExtendedAffineWeylGroup,
      mul_assoc]
  rw [defect_def, defect_def, h]
  generalize (P.extendedAffineWeylGroupToWeylGroup g : P.Aut) = x
  generalize (P.extendedAffineWeylGroupToWeylGroup w * δ : P.Aut) = y
  rw [(x.coweightEquiv.symm.fixedSubmoduleCongr (f := y.coweightMap)
    (g := (x * y * x⁻¹ : P.Aut).coweightMap) ?_).finrank_eq]
  ext z
  have hx (z : N) : (x⁻¹ : P.Aut).coweightMap z = x.coweightEquiv.symm z := by
    rw [← Equiv.coweightEquiv_apply, Equiv.coweightEquiv_inv, LinearEquiv.coe_inv]
  simp [hx]

/-- The finite factor `η_σ(w)`, as an element of the finite Weyl group, has the defect of `w`. -/
@[simp]
theorem Base.defect_weylGroupToExtendedAffine_finiteFactor [Finite ι] (b : P.Base)
    (σ : b.basedAut) (w : P.extendedAffineWeylGroup) :
    P.defect σ (P.weylGroupToExtendedAffine (b.finiteFactor σ w)) = P.defect σ w := by
  have hσ : P.conjExtendedAffineWeylGroup σ
      (P.weylGroupToExtendedAffine (b.conjWeylGroup σ⁻¹ (b.normalFormRight w))) =
        P.weylGroupToExtendedAffine (b.normalFormRight w) := by
    rw [← weylGroupToExtendedAffine_conjWeylGroup, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, MulAut.one_apply]
  rw [← defect_mul_cocharacterTranslation _ _ (.ofAdd (b.normalFormCocharacter w)),
    ← b.conjWeylGroup_normalFormRight_mul_mul_inv, ← hσ, defect_mul_mul_inv]

/-! ### Bounds -/

variable {w} in
/-- **The defect is at most the reflection length of the finite part**: it is at most the length of
every word for the finite part in the reflections of `P`. -/
theorem defect_le_length {l : List ι}
    (h : P.extendedAffineWeylGroupToWeylGroup w = (l.map (weylGroup.ofIdx P)).prod) :
    P.defect δ w ≤ l.length := by
  rw [defect_def, sub_le_iff_le_add, add_comm]
  exact_mod_cast finrank_fixedSubmodule_coweightMap_le_finrank_mul_add_length δ h

variable {w} in
/-- The defect is at least minus the length of every word for the finite part in the reflections of
`P`. It can be negative if `δ` does not preserve a base. -/
theorem neg_length_le_defect {l : List ι}
    (h : P.extendedAffineWeylGroupToWeylGroup w = (l.map (weylGroup.ofIdx P)).prod) :
    -(l.length : ℤ) ≤ P.defect δ w := by
  rw [defect_def, neg_le_sub_iff_le_add]
  exact_mod_cast finrank_fixedSubmodule_coweightMap_mul_le_finrank_add_length δ h

namespace Base

variable [Finite ι]

variable {b : P.Base} {δ} in
/-- **The defect is nonnegative** if `δ` preserves a base: twisting `δ` by an element of the Weyl
group does not increase the rank of the lattice of fixed vectors. -/
theorem defect_nonneg (hδ : δ ∈ b.basedAut) : 0 ≤ P.defect δ w := by
  rw [defect_def, sub_nonneg, Nat.cast_le]
  exact finrank_fixedSubmodule_coweightMap_mul_le hδ _

/-- **The defect is at most the length of the finite factor.** -/
theorem defect_le_ncard_inversions_finiteFactor (b : P.Base) (σ : b.basedAut)
    (w : P.extendedAffineWeylGroup) :
    P.defect σ w ≤ (inversions P b (b.finiteFactor σ w)).ncard := by
  have := b.isReduced
  obtain ⟨l, hl, hlen⟩ :=
    exists_wordProd_eq_and_length_eq_ncard_inversions P b (b.finiteFactor σ w)
  rw [← hlen, ← defect_weylGroupToExtendedAffine_finiteFactor,
    ← List.length_map (f := ((↑) : b.support → ι))]
  refine defect_le_length _ ?_
  rw [extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine, ← hl, b.wordProd_def,
    List.map_map, Function.comp_def]

/-- **The parity of the defect**: `(-1)` to the power of the defect of `w` is the sign of the finite
part of `w`. -/
theorem negOnePow_defect [P.IsReduced] [Module.Finite ℤ N] (b : P.Base) :
    (P.defect δ w).negOnePow = weylSign P b (P.extendedAffineWeylGroupToWeylGroup w) := by
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  set u := P.extendedAffineWeylGroupToWeylGroup w with hu
  -- Some power of `δ` permutes the roots trivially, and it is the same power of `u δ`.
  set n := Nat.card (Equiv.Perm ι)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hidx (g : P.Aut) : Equiv.indexHom P (g ^ n) = 1 := by rw [map_pow, pow_card_eq_one']
  have hpow : (u * δ : P.Aut) ^ n = δ ^ n := by
    have hmem : (u * δ : P.Aut) ^ n * (δ ^ n)⁻¹ ∈ P.weylGroup := by
      simp [-Equiv.mul_eq_comp, ← QuotientGroup.eq_one_iff,
        (QuotientGroup.eq_one_iff _).mpr u.property]
    have h1 : (⟨_, hmem⟩ : P.weylGroup) = 1 := eq_one_of_mapsTo_posRoots (b := b) fun i hi ↦ by
      rw [MonoidHom.domRestrict_apply, map_mul, map_inv, hidx, hidx]
      simpa using hi
    exact mul_inv_eq_one.mp (by simpa only [Subgroup.coe_one] using congr(($h1 : P.Aut)))
  have hcoweight : ((u : P.Aut) * δ).coweightMap = δ.coweightMap ∘ₗ (u : P.Aut).coweightMap := by
    rw [Equiv.toHom_mul, Hom.coweightMap_mul]
  have hdet := LinearMap.det_eq_neg_one_pow_of_comp_pow_eq_pow
    (f := δ.coweightMap) (u := (u : P.Aut).coweightMap) hn
    (by
      rw [← hcoweight, ← Hom.coweightMap_pow, ← Hom.coweightMap_pow, ← Equiv.toHom_pow,
        ← Equiv.toHom_pow, hpow]) ?_
  · rw [← hcoweight, ← Equiv.coe_coweightEquiv, det_coweightEquiv P b u] at hdet
    rw [defect_def, ← hu, Int.negOnePow_sub, Int.negOnePow_def, Int.negOnePow_def]
    ext
    simpa [pow_add] using hdet.symm
  · -- The Weyl group moves cocharacters by coroots, which are fixed by the common power.
    rintro _ ⟨x, rfl⟩
    have hx := P.sub_mem_corootSpan_of_mem_closure_range_coreflection
      (P.mem_closure_range_coreflection_iff.mpr ⟨_, inv_mem u.property, rfl⟩)
      (P.coweightLattice_eq_top ▸ Submodule.mem_top (x := x))
    rw [Equiv.inv_eq_symm, Equiv.coweightEquiv_symm, LinearEquiv.symm_symm,
      Equiv.coweightEquiv_apply] at hx
    rw [LinearMap.sub_apply, LinearMap.id_apply]
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_fixedSubmodule_iff, ← Hom.coweightMap_pow, ← Equiv.toHom_pow,
      Hom.coroot_coweightMap_apply]
    have hi : (δ ^ n : P.Aut).indexEquiv = 1 := by rw [← Equiv.indexHom_apply, hidx]
    rw [hi]
    simp [_root_.Equiv.symm_apply_eq]

/-- The parity of the defect is that of the length of the finite part. -/
theorem intCast_defect [Module.Finite ℤ N] (b : P.Base) :
    (P.defect δ w : ZMod 2) =
      (inversions P b (P.extendedAffineWeylGroupToWeylGroup w)).ncard := by
  have := b.isReduced
  have h := negOnePow_defect δ w b
  rw [weylSign_apply, ← zpow_natCast, ← Int.negOnePow_def, Int.negOnePow_eq_iff,
    even_iff_two_dvd] at h
  rw [← sub_eq_zero, ← Int.cast_natCast (R := ZMod 2), ← Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h

end Base

end RootPairing
