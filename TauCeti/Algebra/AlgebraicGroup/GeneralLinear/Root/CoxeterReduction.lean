/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.Coxeter.TwistedCoxeterElement.Basic
public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Presentation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
import TauCeti.LinearAlgebra.RootSystem.Component.Base
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.TwistedCoxeter

/-!
# Reduction to a Coxeter element in the extended affine Weyl group of `GL_n`

Let `λ : ℤ ^ (n + 1)` be nonincreasing and not constant, and let `a` be a permutation which lies in
no proper standard parabolic subgroup of `S_(n+1)`. This file states the reduction of `a t_λ` to
`t_λ c`, for a Coxeter element `c`, in the coordinates `ℤ ^ (n + 1) ⋊ S_(n+1)`. The steps are
conjugations and left multiplications by adjacent transpositions, and the length is the
Iwahori–Matsumoto length for the diagonal root datum. The statement for a general root datum is
`RootPairing.Base.exists_hasReductionPath_isTwistedCoxeterElement`.

Its hypothesis on `λ` says here that `λ` is not constant, because the Dynkin diagram `A_n` is
connected.

## Main results

* `TauCeti.GeneralLinear.diagonalExtendedAffineWeylGroupMulEquiv_inr_typeAWeylGroupEquiv`: the
  labelled isomorphism of the finite Weyl group with `S_(n+1)` is compatible with the coordinates
  of the extended affine Weyl group.
* `TauCeti.GeneralLinear.exists_inclusion_simple_eq_permCoxeterSystem_simple`: the simple
  reflections of `S_(n+1)` are simple reflections of the affine Weyl group.
* `TauCeti.GeneralLinear.iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr` and
  `TauCeti.GeneralLinear.iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul`: the
  Iwahori–Matsumoto length of a permutation `s` is its Coxeter length, and the lengths add up in
  `s w` if `w` has minimal length in its coset for the finite Weyl group.
* `TauCeti.GeneralLinear.exists_hasReductionPath_isTwistedCoxeterElement`: the reduction path from
  `a t_λ` to `t_λ c`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Proposition 11.6.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.3.
-/

public section

open Equiv RootPairing SemidirectProduct

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- The isomorphism of the Weyl group of the diagonal root datum with `S_(n+1)` given by the
labelling of the simple roots is compatible with the coordinates of the extended affine Weyl
group. -/
theorem diagonalExtendedAffineWeylGroupMulEquiv_inr_typeAWeylGroupEquiv
    (w : (diagonalRootDatum.{u} (n + 1)).weylGroup) :
    diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr
      ((diagonalRootDatum (n + 1)).typeAWeylGroupEquiv (diagonalRootBase n)
        (diagonalSupportEquiv n) (cartanMatrix_diagonalRootBase n) w)) =
      (diagonalRootDatum (n + 1)).weylGroupToExtendedAffine w := by
  refine DFunLike.congr_fun (f := (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)).toMonoidHom.comp
    (inr.comp ((diagonalRootDatum (n + 1)).typeAWeylGroupEquiv (diagonalRootBase n)
      (diagonalSupportEquiv n) (cartanMatrix_diagonalRootBase n)).toMonoidHom))
    ((weylCoxeterSystem _ (diagonalRootBase n)).ext_simple fun i ↦ ?_) w
  obtain ⟨k, rfl⟩ := (diagonalSupportEquiv.{u} n).symm.surjective i
  rw [weylCoxeterSystem_simple, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, typeAWeylGroupEquiv_ofIdx,
    apply_symm_apply, diagonalExtendedAffineWeylGroupMulEquiv_inr_swap_castSucc_succ,
    coe_diagonalSupportEquiv_symm]

/-- The Iwahori–Weyl length of a permutation with zero translation is its finite Coxeter
length. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr (n : ℕ)
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (w : Perm (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr w)) =
      (permCoxeterSystem (n + 1)).length w := by
  let P := diagonalRootDatum.{u} (n + 1)
  let b := diagonalRootBase.{u} n
  let e := diagonalSupportEquiv.{u} n
  obtain ⟨v, rfl⟩ := (P.typeAWeylGroupEquiv b e (cartanMatrix_diagonalRootBase n)).surjective w
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inr_typeAWeylGroupEquiv,
    RootPairing.Base.iwahoriWeylLength_weylGroupToExtendedAffine,
    length_typeAWeylGroupEquiv, length_weylCoxeterSystem_eq]

/-- The simple reflections of the Coxeter system of `S_(n+1)` are simple reflections of the affine
Weyl group. -/
theorem exists_inclusion_simple_eq_permCoxeterSystem_simple
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] (i : Fin n) :
    ∃ s : (diagonalRootBase.{u} n).AffineDynkinNode,
      Subgroup.inclusion (diagonalRootDatum.{u} _).affineWeylGroup_le_extendedAffineWeylGroup
          ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s) =
        diagonalExtendedAffineWeylGroupMulEquiv.{u} _
          (.inr ((permCoxeterSystem (n + 1)).simple i)) := by
  obtain ⟨s, h⟩ :=
    exists_inclusion_simple_eq_affineSimpleReflection.{u} (Nat.ne_zero_of_lt i.isLt) (some i)
  exact ⟨s, by rw [h, affineSimpleReflection_some, permCoxeterSystem_simple,
    BraidGroup.transposition_eq_swap_castSucc_succ]⟩

/-- **Lengths add up in `s w`** for a permutation `s`, if `w` has minimal length in its coset for
the finite Weyl group. In coordinates this condition is
`TauCeti.GeneralLinear.isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_iff`. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase.{u} n).IsMinimalInFiniteCoset
      (diagonalExtendedAffineWeylGroupMulEquiv _ w)) (s : Perm (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr s * w)) =
      (permCoxeterSystem (n + 1)).length s +
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) := by
  rw [← iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr.{u}, map_mul,
    diagonalExtendedAffineWeylGroupMulEquiv_inr,
    hw.iwahoriWeylLength_weylGroupToExtendedAffine_mul,
    RootPairing.Base.iwahoriWeylLength_weylGroupToExtendedAffine]

/-- **Reduction of `a t_λ` to a Coxeter element in `ℤ ^ (n + 1) ⋊ S_(n+1)`.** Let `λ` be
nonincreasing and not constant, and let `a` be a permutation which lies in no proper standard
parabolic subgroup. Then there is a Coxeter element `c` of `S_(n+1)`, a product of all adjacent
transpositions in some order, and a reduction path from `a t_λ` to `t_λ c` which only uses the
adjacent transpositions. -/
theorem exists_hasReductionPath_isTwistedCoxeterElement
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam) (hne : ∃ i j, lam i ≠ lam j)
    {a : Perm (Fin (n + 1))}
    (ha : ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ) :
    ∃ c m, (permCoxeterSystem (n + 1)).IsTwistedCoxeterElement 1 c ∧
      (MonoidHom.id _).HasReductionPath
        (fun w ↦ (diagonalRootBase.{u} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
        (fun k : Fin n ↦ inr (swap k.castSucc k.succ)) m
        (inr a * inl fun i ↦ .ofAdd (lam i)) ((inl fun i ↦ .ofAdd (lam i)) * inr c) := by
  classical
  let P := diagonalRootDatum.{u} (n + 1)
  let b := diagonalRootBase.{u} n
  let e := diagonalSupportEquiv.{u} n
  let E := P.typeAWeylGroupEquiv b e (cartanMatrix_diagonalRootBase n)
  let ε := diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
  have hdom : (lam ·.down) ∈ dominantChamber P.flip b.flip := by
    refine (mem_dominantChamber _ _ _).2 fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := (mem_diagonalRootBase_support n i).1 hi
    rw [← flip_root', P.flip_flip, diagonalRootDatum_root'_apply]
    simpa using hlam k.castSucc_lt_succ.le
  have ha' (J : Set b.support) (hJ : E.symm a ∈ (weylCoxeterSystem P b).parabolic J) :
      J = Set.univ := by
    rw [← typeAWeylGroupEquiv_mem_parabolic_image_iff P b e (cartanMatrix_diagonalRootBase n),
      MulEquiv.apply_symm_apply] at hJ
    exact Set.image_injective.2 e.injective
      ((ha _ hJ).trans (Set.image_univ_of_surjective e.surjective).symm)
  have h0 : ∃ i, P.root' i (lam ·.down) ≠ 0 := by
    contrapose! hne
    exact fun i j ↦ mem_corootKer_flip_diagonalRootDatum_iff.1 (mem_corootKer.2 hne) ⟨i⟩ ⟨j⟩
  have hconn : (P.nonorthogonalGraph.comap ((↑) : b.support → _)).Preconnected :=
    b.diagramGraph_cartanMatrix_eq_comap ▸ preconnected_diagramGraph_cartanMatrix_diagonalRootBase n
  obtain ⟨c, m, hc, -, -, hpath⟩ := b.exists_hasReductionPath_isTwistedCoxeterElement 1 hdom
    (fun J ↦ b.exists_mem_root'_ne_zero_of_reachable (fun i k ↦ ⟨0, hconn _ k⟩) h0)
    (fun J _ ↦ ha' J)
  rw [map_one, CoxeterSystem.isTwistedCoxeterElement_one_iff] at hc
  obtain ⟨l, hl, hl', rfl⟩ := hc
  refine ⟨_, m, CoxeterSystem.isTwistedCoxeterElement_one_iff.2
    ⟨l.map e, hl.map e.injective, fun i ↦ List.mem_map.2 ⟨_, hl' _, e.apply_symm_apply i⟩, rfl⟩, ?_⟩
  have hε (w) : ε (inr (E w)) = P.weylGroupToExtendedAffine w :=
    diagonalExtendedAffineWeylGroupMulEquiv_inr_typeAWeylGroupEquiv w
  have hinl : ε (inl fun i ↦ .ofAdd (lam i)) = P.cocharacterTranslation (.ofAdd (lam ·.down)) :=
    diagonalExtendedAffineWeylGroupMulEquiv_inl _
  have hsource : P.weylGroupToExtendedAffine (E.symm a) *
      P.cocharacterTranslation (.ofAdd (lam ·.down)) =
        ε (inr a * inl fun i ↦ .ofAdd (lam i)) * 1 := by
    rw [mul_one, map_mul, hinl, ← hε, E.apply_symm_apply]
  have htarget : P.cocharacterTranslation (.ofAdd (lam ·.down)) *
      P.weylGroupToExtendedAffine ((weylCoxeterSystem P b).wordProd l) =
        ε ((inl fun i ↦ .ofAdd (lam i)) *
          inr ((permCoxeterSystem (n + 1)).wordProd (l.map e))) := by
    rw [weylCoxeterSystem_wordProd, map_mul, hinl,
      ← typeAWeylGroupEquiv_wordProd P b e (cartanMatrix_diagonalRootBase n) l, hε]
  rw [hsource, htarget] at hpath
  obtain ⟨y, hy, hpath⟩ := MonoidHom.HasReductionPath.exists_of_mul_right (ι := ε.toMonoidHom)
    (c := 1) (τ' := .id _) (t := fun i : b.support ↦ inr (E (weylGroup.ofIdx P i)))
    (ℓ' := fun w ↦ b.iwahoriWeylLength (ε w)) (fun x ↦ by simp) (fun x ↦ by simp)
    (fun k ↦ hε _) hpath
  obtain rfl := ε.injective ((mul_one _).symm.trans hy)
  exact hpath.of_forall_exists_eq fun k ↦ ⟨e k, by rw [typeAWeylGroupEquiv_ofIdx]⟩

end TauCeti.GeneralLinear
