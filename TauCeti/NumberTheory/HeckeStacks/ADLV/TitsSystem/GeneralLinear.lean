/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
public import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.TitsSystem
import TauCeti.NumberTheory.HeckeStacks.ADLV.TitsSystem.LengthZero

/-!
# The Deligne–Lusztig reduction for `GL_n` at Iwahori level

Let `L` be a field with a valuation `v : L → ℤᵐ⁰` and a surjective endomorphism `σ` which preserves
`v` and fixes an element `u` of order one, and let `I` be the Iwahori subgroup of `GL_(n+1)(L)`. For
an element `w` of the Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` with lift `m_w`, let `B_w` be the
set of the `σ`-conjugacy classes which meet `I m_w I`, or equivalently of the classes `[b]` for
which the affine Deligne–Lusztig set `X_w(b)` is nonempty. For a simple reflection `t` of the affine
Weyl group, this file proves the reduction of Deligne and Lusztig:

* if `ℓ(t w t) = ℓ(w)`, then `B_w = B_(t w t)`;
* if `ℓ(t w t) = ℓ(w) - 2`, then `B_w = B_(t w) ∪ B_(t w t)`.

The simple reflection `t` may be the affine one, so that all steps of the reduction paths
`MonoidHom.HasReductionPath` in the Iwahori–Weyl group are covered. It follows that `B_x ⊆ B_w` if
there is a reduction path from `w` to `x`.

The proof uses the Tits system `Valuation.glAffineTitsSystem` for the affine Weyl group in the
subgroup of the matrices whose determinant is a unit. An element `w` is a product `y ω` with `y` in
the affine Weyl group and `ℓ(ω) = 0`. The lift of `ω` normalizes `I`, and conjugation by it,
composed with `σ`, is an automorphism of the Tits system.

## Main results

* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_mul_mul_of_length_eq`: conjugation by a simple
  reflection which preserves the length does not change the occurring classes.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_union_of_length_add_two`: the recursion for a
  conjugation which lowers the length by two.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_eq_of_twistedReduces`: the occurring classes do not
  change under reductions which preserve the length.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_subset_of_hasReductionPath`: the classes which
  occur for the end of a reduction path occur for its beginning.
* `TauCeti.ADLV.exists_hasReductionPath_mem_occurringClasses_of_not_isTwistedTerminal`: a class
  which occurs for `w` occurs for a shorter element at the end of a reduction path from `w`, unless
  no reduction of `w` is shorter than `w`.

## References

* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of Math.
  103 (1976), 103–161, Theorem 1.6.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §4.
-/

public section

open Equiv Function Matrix MonoidHom RootPairing TauCeti.GeneralLinear
open scoped WithZero

namespace TauCeti.ADLV

universe v

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-! ### The Tits system -/

section TitsSystem

variable {L : Type*} [Field L] {v : Valuation L ℤᵐ⁰} {σ : L →+* L} {u : Lˣ}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap v.valuationSubring L))
  (iwahori (Fin (n + 1)) v.valuationSubring)

/-- The matrices in `GL_(n+1)(L)` whose determinant is a unit. -/
local notation "G₁" => MonoidHom.ker (GeneralLinearGroup.kottwitzHom (ι := Fin (n + 1)) v)

/-- Conjugation by the lift of an element `ω` of length zero, composed with `σ`, is an automorphism
of the Tits system. -/
private theorem exists_mulEquiv_of_length_eq_zero (hσ : Surjective σ) (hv : ∀ x, v (σ x) = v x)
    (hvs : Surjective v) (hu : v.ord (u : L) = 1)
    {ω : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hω : (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ ω) = 0) :
    ∃ σ' : G₁ ≃* G₁,
      (v.glAffineTitsSystem hvs n).subgroupB.map (σ' : G₁ →* G₁) =
        (v.glAffineTitsSystem hvs n).subgroupB ∧
      (v.glAffineTitsSystem hvs n).subgroupN.map (σ' : G₁ →* G₁) =
        (v.glAffineTitsSystem hvs n).subgroupN ∧
      ∀ x, (G₁).subtype (σ' x) = iwahoriWeylLift u ω *
        GeneralLinearGroup.map σ ((G₁).subtype x) * (iwahoriWeylLift u ω)⁻¹ := by
  let g : monomialGL L (n + 1) := ⟨iwahoriWeylLift u ω, u.iwahoriWeylLift_mem_monomialGL ω⟩
  have hgω : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _
      (Valuation.monomialToIwahoriWeyl v g)) = 0 := by
    rw [Valuation.monomialToIwahoriWeyl_iwahoriWeylLift v u hu ω, hω]
  obtain ⟨F, hF⟩ : ∃ F : GL (Fin (n + 1)) L ≃* GL (Fin (n + 1)) L,
      (F : GL (Fin (n + 1)) L →* GL (Fin (n + 1)) L) = GeneralLinearGroup.map σ :=
    ⟨GeneralLinearGroup.mapEquiv _ (RingEquiv.ofBijective σ ⟨σ.injective, hσ⟩),
      GeneralLinearGroup.toMonoidHom_mapEquiv _ _⟩
  have hF' (x) : F x = GeneralLinearGroup.map σ x := DFunLike.congr_fun hF x
  have hG : (G₁).map (F : _ →* _) = G₁ :=
    Subgroup.map_equiv_eq_of_forall_mem_iff F fun x ↦ by
      rw [mem_ker, mem_ker, hF', GeneralLinearGroup.kottwitzHom_map hv]
  have hM : (monomialGL L (n + 1)).map (F : _ →* _) = monomialGL L (n + 1) :=
    Subgroup.map_equiv_eq_of_forall_mem_iff F fun x ↦ by
      rw [hF', map_mem_monomialGL_iff σ.injective]
  -- A subgroup which is stable under `σ` has a stable intersection with `G₁`.
  have key {A : Subgroup (GL (Fin (n + 1)) L)} (hA : A.map (F : _ →* _) = A) :
      (A.subgroupOf G₁).map (Subgroup.congrOfMapEq F hG : G₁ →* G₁) = A.subgroupOf G₁ := by
    apply Subgroup.map_injective (G₁).subtype_injective
    rw [Subgroup.map_map, Subgroup.subtype_comp_congrOfMapEq, ← Subgroup.map_map,
      Subgroup.subgroupOf_map_subtype, Subgroup.map_inf _ _ _ F.injective, hA, hG]
  refine ⟨(Subgroup.congrOfMapEq F hG).trans
    (MulAut.conjNormal (g : GL (Fin (n + 1)) L)), ?_, ?_, fun x ↦ by simp [g, hF']⟩
  · rw [MulEquiv.toMonoidHom_trans, ← Subgroup.map_map]
    refine .trans ?_ (v.map_conjNormal_glAffineTitsSystem_subgroupB hvs hgω)
    rw [v.glAffineTitsSystem_subgroupB hvs,
      key (hF ▸ map_map_algebraMap_iwahori_valuationSubring hσ hv)]
  · rw [MulEquiv.toMonoidHom_trans, ← Subgroup.map_map]
    refine .trans ?_ (v.map_conjNormal_glAffineTitsSystem_subgroupN hvs n g)
    rw [v.glAffineTitsSystem_subgroupN hvs, key hM]

/-- The lift of `w` is the product of an element `k` of the Tits system and a matrix `τ` which
normalizes the Iwahori subgroup. Conjugation by `τ`, composed with `σ`, is an automorphism `σ'` of
the Tits system, and the length of `t w t` is the length of `r k σ'(r)`, where `r` is the lift of
the simple reflection `t`. -/
private theorem exists_titsSystem (hσ : Surjective σ) (hv : ∀ x, v (σ x) = v x)
    (hu : v.ord (u : L) = 1) (hσu : σ u = u) (hn : n ≠ 0) (s : Option (Fin n))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ (T : TitsSystem G₁) (σ' : G₁ ≃* G₁) (hB : T.subgroupB.map (σ' : G₁ →* G₁) = T.subgroupB)
      (hN : T.subgroupN.map (σ' : G₁ →* G₁) = T.subgroupN) (τ : GL (Fin (n + 1)) L)
      (r k : T.subgroupN),
      T.subgroupB.map (G₁).subtype = I ∧
      (∀ g, (G₁).subtype (σ' g) = τ * GeneralLinearGroup.map σ ((G₁).subtype g) * τ⁻¹) ∧
      τ ∈ Subgroup.normalizer (T.subgroupB.map (G₁).subtype : Set (GL (Fin (n + 1)) L)) ∧
      QuotientGroup.mk r ∈ T.simple ∧
      (G₁).subtype r = iwahoriWeylLift u (affineSimpleReflection n s) ∧
      (G₁).subtype k * τ = iwahoriWeylLift u w ∧
      T.simpleGenerators.wordLength (QuotientGroup.mk k) =
        (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w) ∧
      T.simpleGenerators.wordLength (QuotientGroup.mk r * QuotientGroup.mk k *
        T.weylEquiv T σ' hB hN (QuotientGroup.mk r)) =
        (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _
          (affineSimpleReflection n s * w * affineSimpleReflection n s)) := by
  have hvs : Surjective v := v.surjective_iff_exists_ord_eq_one.2 ⟨u, hu⟩
  obtain ⟨y, ω, rfl, hy, hω, hℓ⟩ := exists_eq_mul_and_iwahoriWeylLength_eq_zero.{v} w
  obtain ⟨σ', hB, hN, hσ'⟩ := exists_mulEquiv_of_length_eq_zero hσ hv hvs hu hω
  have ht := sum_toAdd_affineSimpleReflection_left s
  have hTB : (v.glAffineTitsSystem hvs n).subgroupB.map (G₁).subtype = I := by
    rw [v.glAffineTitsSystem_subgroupB hvs]
    exact Subgroup.map_subgroupOf_eq_of_le (v.map_iwahori_le_ker_kottwitzHom _)
  refine ⟨v.glAffineTitsSystem hvs n, σ', hB, hN, iwahoriWeylLift u ω,
    v.glAffineTitsSystemLift hvs u _ ht, v.glAffineTitsSystemLift hvs u y hy, hTB, hσ', ?_,
    (v.mk_glAffineTitsSystemLift_mem_simple_iff hvs hu ht).2 ⟨hn, s, rfl⟩,
    v.coe_glAffineTitsSystemLift hvs u _ ht, ?_,
    (v.wordLength_glAffineTitsSystem_mk_glAffineTitsSystemLift hvs hu y hy).trans (hℓ y).symm, ?_⟩
  · rw [hTB]
    refine v.mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero
      (g := ⟨iwahoriWeylLift u ω, u.iwahoriWeylLift_mem_monomialGL ω⟩) ?_
    rw [Valuation.monomialToIwahoriWeyl_iwahoriWeylLift v u hu ω, hω]
  · rw [map_mul]
    exact congrArg (· * _) (v.coe_glAffineTitsSystemLift hvs u y hy)
  · rw [TitsSystem.weylEquiv_mk, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      v.wordLength_glAffineTitsSystem_mk hvs, ← inv_mul_cancel_right (_ * _ * _) ω, hℓ]
    congr 2
    refine .trans ?_ (v.monomialToIwahoriWeyl_iwahoriWeylLift u hu _)
    congr 1
    refine Subtype.ext ?_
    have := hσ' (v.glAffineTitsSystemLift hvs u _ ht)
    simp only [Subgroup.subtype_apply] at this
    simp [this, map_iwahoriWeylLift_of_apply_eq hσu, mul_assoc]

end TitsSystem

/-! ### The reduction -/

section Reduction

variable {O : Type*} [CommRing O] [IsLocalRing O] {L : Type*} [Field L]
  [Algebra O L] {v : Valuation L ℤᵐ⁰} {σ : L →+* L} {u : Lˣ} (hO : v.Integers O)
  (hσ : Surjective σ) (hv : ∀ x, v (σ x) = v x) (hu : v.ord (u : L) = 1) (hσu : σ u = u)
include hO hσ hv hu hσu

/-- **Conjugation by a simple reflection** `t` of the affine Weyl group which preserves the length
of `w` does not change the classes which occur for `w`. -/
theorem occurringClasses_iwahoriWeylLift_mul_mul_of_length_eq (s : Option (Fin n))
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _
        (affineSimpleReflection n s * w * affineSimpleReflection n s)) =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)) :
    occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u (affineSimpleReflection n s * w * affineSimpleReflection n s)) =
      occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u w) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨T, σ', hB, hN, τ, r, k, hTB, hσ', hτ, hr, hrt, hkw, hk, hrk⟩ :=
    exists_titsSystem.{v} hσ hv hu hσu hn s w
  ext c
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  have key := T.affineDeligneLusztigPoints_mul_nonempty_iff_of_wordLength_eq σ' hB hN hσ' hτ b
    hr ((hrk.trans hw).trans hk.symm)
  rw [hTB, hrt, hkw, map_iwahoriWeylLift_of_apply_eq hσu, ← map_mul, ← map_mul,
    hO.map_algebraMap_iwahori_valuationSubring] at key
  rw [mk_mem_occurringClasses_iff, mk_mem_occurringClasses_iff, key]

/-- **The Deligne–Lusztig reduction**: if conjugation by a simple reflection `t` of the affine Weyl
group lowers the length of `w` by two, then the classes which occur for `w` are those which occur
for `t w` or for `t w t`. -/
theorem occurringClasses_iwahoriWeylLift_eq_union_of_length_add_two (s : Option (Fin n))
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _
        (affineSimpleReflection n s * w * affineSimpleReflection n s)) + 2 =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)) :
    occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u w) =
      occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u (affineSimpleReflection n s * w)) ∪
      occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u (affineSimpleReflection n s * w * affineSimpleReflection n s)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hw
  obtain ⟨T, σ', hB, hN, τ, r, k, hTB, hσ', hτ, hr, hrt, hkw, hk, hrk⟩ :=
    exists_titsSystem.{v} hσ hv hu hσu hn s w
  ext c
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  have key := T.affineDeligneLusztigPoints_mul_nonempty_iff_of_wordLength_add_two σ' hB hN hσ' hτ b
    hr ((congrArg (· + 2) hrk).trans (hw.trans hk.symm))
  rw [hTB, hrt, hkw, map_iwahoriWeylLift_of_apply_eq hσu, ← map_mul, ← map_mul,
    hO.map_algebraMap_iwahori_valuationSubring] at key
  rw [Set.mem_union, mk_mem_occurringClasses_iff, mk_mem_occurringClasses_iff,
    mk_mem_occurringClasses_iff, key]

/-- **Reductions which preserve the length do not change the occurring classes.** -/
theorem occurringClasses_iwahoriWeylLift_eq_of_twistedReduces
    {w x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (h : (MonoidHom.id _).TwistedReduces (diagonalRootBase n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
      (diagonalExtendedAffineWeylGroupMulEquiv _ x))
    (hle : (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w) ≤
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x)) :
    occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u x) =
      occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u w) := by
  replace h :=
    ((h.hasReductionPath hle).of_forall_exists_eq
      exists_affineSimpleReflection_eq_inclusion_simple).twistedReduces
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at h
  generalize hf : diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w = f at h hle
  induction h using Relation.ReflTransGen.head_induction_on generalizing w with
  | refl => rw [(diagonalExtendedAffineWeylGroupMulEquiv _).injective hf]
  | head hstep h ih =>
    obtain ⟨t, rfl, hs⟩ := MonoidHom.twistedReductionStep_iff.mp hstep
    subst hf
    have hlen := hs.antisymm (hle.trans (MonoidHom.twistedReduces_iff_reflTransGen.mpr h).length_le)
    simp only [MonoidHom.id_apply, ← map_inv, inv_affineSimpleReflection, ← map_mul] at hlen ih
    exact (ih rfl (hlen.trans_le hle)).trans
      (occurringClasses_iwahoriWeylLift_mul_mul_of_length_eq hO hσ hv hu hσu t hlen)

/-- **Occurring classes along a reduction path**: if there is a reduction path from `w` to `x`, then
the classes which occur for `x` occur for `w`. -/
theorem occurringClasses_iwahoriWeylLift_subset_of_hasReductionPath
    {w x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {m : ℕ}
    (h : (MonoidHom.id _).HasReductionPath (diagonalRootBase n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
          ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s)) m
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
      (diagonalExtendedAffineWeylGroupMulEquiv _ x)) :
    occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u x) ⊆
      occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u w) := by
  replace h := h.of_forall_exists_eq (t := fun t ↦
    diagonalExtendedAffineWeylGroupMulEquiv.{v} _ (affineSimpleReflection n t))
    exists_affineSimpleReflection_eq_inclusion_simple
  generalize hf : diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w = f at h
  generalize hg : diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x = g at h
  induction h generalizing w with
  | refl f => rw [(diagonalExtendedAffineWeylGroupMulEquiv _).injective (hf.trans hg.symm)]
  | conj t hs _ ih =>
    subst hf
    simp only [MonoidHom.id_apply, ← map_inv, inv_affineSimpleReflection, ← map_mul] at hs ih
    exact (ih rfl hg).trans (occurringClasses_iwahoriWeylLift_mul_mul_of_length_eq hO hσ hv hu
      hσu t hs).subset
  | mul t hs hs' _ ih =>
    subst hf
    simp only [MonoidHom.id_apply, ← map_inv, inv_affineSimpleReflection, ← map_mul] at hs hs' ih
    rw [occurringClasses_iwahoriWeylLift_eq_union_of_length_add_two (w := w) hO hσ hv hu hσu t
      (by omega)]
    exact (ih rfl hg).trans Set.subset_union_left
  | conj_of_lt t hs hs' _ ih =>
    subst hf
    simp only [MonoidHom.id_apply, ← map_inv, inv_affineSimpleReflection, ← map_mul] at hs hs' ih
    rw [occurringClasses_iwahoriWeylLift_eq_union_of_length_add_two (w := w) hO hσ hv hu hσu t
      (by omega)]
    exact (ih rfl hg).trans Set.subset_union_right

/-- **The inductive step of the Deligne–Lusztig reduction**: if a class occurs for `w`, and some
reduction of `w` is shorter than `w`, then there is a reduction path from `w` to a shorter element
`x` for which the class occurs. -/
theorem exists_hasReductionPath_mem_occurringClasses_of_not_isTwistedTerminal
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {c : (GeneralLinearGroup.map (n := Fin (n + 1)) σ).TwistedConjClasses}
    (hc : c ∈ occurringClasses (GeneralLinearGroup.map σ)
      ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
      (iwahoriWeylLift u w))
    (hw : ¬(MonoidHom.id _).IsTwistedTerminal (diagonalRootBase n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)) :
    ∃ m x, (MonoidHom.id _).HasReductionPath (diagonalRootBase n).iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
          ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s)) m
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
        (diagonalExtendedAffineWeylGroupMulEquiv _ x) ∧
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x) <
        (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w) ∧
      c ∈ occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L)))
        (iwahoriWeylLift u x) := by
  obtain ⟨g, hwg, hlen, s, hs⟩ :=
    MonoidHom.exists_twistedReduces_length_lt_of_not_isTwistedTerminal hw
  obtain ⟨g, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv _).surjective g
  rw [← occurringClasses_iwahoriWeylLift_eq_of_twistedReduces hO hσ hv hu hσu hwg hlen.ge] at hc
  obtain ⟨t, ht⟩ := exists_affineSimpleReflection_eq_inclusion_simple s
  have hpath := hwg.hasReductionPath hlen.ge
  rw [MonoidHom.id_apply, Base.inv_inclusion_simple] at hs
  obtain ⟨h₁, h₂⟩ := (diagonalRootBase n).iwahoriWeylLength_add_one_eq_of_mul_mul_lt hs
  have hw₁ := hpath.trans
    (.mul s h₁ (by rwa [MonoidHom.id_apply, Base.inv_inclusion_simple]) (.refl _))
  have hw₂ := hpath.trans
    (.conj_of_lt s h₁ (by rwa [MonoidHom.id_apply, Base.inv_inclusion_simple]) (.refl _))
  rw [MonoidHom.id_apply, Base.inv_inclusion_simple] at hw₂
  simp only [← ht, ← map_mul] at h₁ h₂ hw₁ hw₂
  rw [occurringClasses_iwahoriWeylLift_eq_union_of_length_add_two (w := g) hO hσ hv hu hσu t
    (by omega)] at hc
  exact hc.elim (fun hc ↦ ⟨_, _, hw₁, by omega, hc⟩) fun hc ↦ ⟨_, _, hw₂, by omega, hc⟩

end Reduction

end TauCeti.ADLV
