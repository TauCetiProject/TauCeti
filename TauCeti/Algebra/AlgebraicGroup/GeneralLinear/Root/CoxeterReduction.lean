/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.Coxeter.TwistedCoxeterElement.Basic
public import TauCeti.GroupTheory.TwistedReduction
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.TwistedCoxeter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Presentation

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

/-- The diagram `A_n` is connected: if `λ` is not constant, a nonempty set of simple roots which is
orthogonal to its complement contains a simple root that does not vanish on `λ`. -/
private theorem exists_root'_ne_zero_of_isOrthogonal {lam : Fin (n + 1) → ℤ}
    (hne : ∃ i j, lam i ≠ lam j) {J : Set (diagonalRootBase.{u} n).support} (hJ : J.Nonempty)
    (h : ∀ i ∈ J, ∀ k ∉ J, (diagonalRootDatum.{u} (n + 1)).IsOrthogonal i k) :
    ∃ i ∈ J, (diagonalRootDatum.{u} (n + 1)).root' i (fun i ↦ lam i.down) ≠ 0 := by
  set e := (diagonalSupportEquiv.{u} n).symm
  have hadj (k l : Fin n) (hkl : (k : ℕ) + 1 = l ∨ (l : ℕ) + 1 = k) (hk : e k ∈ J) : e l ∈ J := by
    by_contra hl
    have h0 := (h _ hk _ hl).1
    rw [coe_diagonalSupportEquiv_symm, coe_diagonalSupportEquiv_symm,
      diagonalRootDatum_pairing_diagonalSimpleRootIndex] at h0
    have : k ≠ l := by rintro rfl; omega
    simp [CartanMatrix.A, this, hkl] at h0
  have hzero (m : ℕ) (hm : m < n) : e ⟨m, hm⟩ ∈ J ↔ e ⟨0, by omega⟩ ∈ J := by
    induction m with
    | zero => rfl
    | succ m ih => exact .trans ⟨hadj _ _ (.inr rfl), hadj _ _ (.inl rfl)⟩ (ih (by omega))
  by_contra! hlam
  obtain ⟨i, hi⟩ := hJ
  obtain ⟨k, rfl⟩ := e.surjective i
  have hconst (j : Fin (n + 1)) : lam j = lam 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ l ih =>
      have hl := hlam _ ((hzero l l.isLt).2 ((hzero k k.isLt).1 hi))
      rw [coe_diagonalSupportEquiv_symm, diagonalRootDatum_root'_apply] at hl
      rw [← ih]
      simpa [sub_eq_zero, eq_comm] using hl
  obtain ⟨i, j, hij⟩ := hne
  exact hij (by rw [hconst i, hconst j])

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
  have hE (i : b.support) : E (weylGroup.ofIdx P i) = swap (e i).castSucc (e i).succ :=
    typeAWeylGroupEquiv_ofIdx _ _ _ _ i
  have hdom : (fun i ↦ lam i.down) ∈ dominantChamber P.flip b.flip := by
    refine (mem_dominantChamber _ _ _).2 fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := (mem_diagonalRootBase_support n i).1 hi
    rw [← flip_root', P.flip_flip, diagonalRootDatum_root'_apply]
    simpa using hlam k.castSucc_lt_succ.le
  have ha' (J : Set b.support) (hJ : E.symm a ∈ (weylCoxeterSystem P b).parabolic J) :
      J = Set.univ := by
    rw [← typeAWeylGroupEquiv_mem_parabolic_image_iff P b e (cartanMatrix_diagonalRootBase n),
      MulEquiv.apply_symm_apply] at hJ
    have h := ha _ hJ
    exact Set.image_injective.2 e.injective
      (h.trans (Set.image_univ_of_surjective e.surjective).symm)
  obtain ⟨c, m, hc, -, -, hpath⟩ := b.exists_hasReductionPath_isTwistedCoxeterElement 1 hdom
    (fun J hJ _ h ↦ exists_root'_ne_zero_of_isOrthogonal hne hJ h) (fun J _ ↦ ha' J)
  rw [map_one, CoxeterSystem.isTwistedCoxeterElement_one_iff] at hc
  obtain ⟨l, hl, hl', rfl⟩ := hc
  refine ⟨_, m, CoxeterSystem.isTwistedCoxeterElement_one_iff.2
    ⟨l.map e, hl.map e.injective, fun i ↦ ?_, rfl⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective i
    exact List.mem_map_of_mem (hl' j)
  have hword : E ((weylCoxeterSystem P b).wordProd l) =
      (permCoxeterSystem (n + 1)).wordProd (l.map e) := typeAWeylGroupEquiv_wordProd _ _ _ _ l
  have hε (w) : ε (inr (E w)) = P.weylGroupToExtendedAffine w :=
    diagonalExtendedAffineWeylGroupMulEquiv_inr_typeAWeylGroupEquiv w
  have hinl : ε (inl fun i ↦ .ofAdd (lam i)) = P.cocharacterTranslation (.ofAdd (lam ·.down)) :=
    diagonalExtendedAffineWeylGroupMulEquiv_inl _
  rw [← hε, E.apply_symm_apply, ← hε, hword, ← hinl, ← map_mul, ← map_mul,
    ← mul_one (ε (inr a * _))] at hpath
  obtain ⟨y, hy, hpath⟩ := MonoidHom.HasReductionPath.exists_of_mul_right (ι := ε.toMonoidHom)
    (c := 1) (τ' := .id _) (t := fun i : b.support ↦ inr (E (weylGroup.ofIdx P i)))
    (ℓ' := fun w ↦ b.iwahoriWeylLength (ε w)) (fun x ↦ by simp) (fun x ↦ by simp)
    (fun k ↦ hε _) hpath
  rw [mul_one] at hy
  obtain rfl := ε.injective hy
  exact hpath.of_forall_exists_eq fun k ↦ ⟨e k, by rw [hE]⟩

end TauCeti.GeneralLinear
