/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Charpoly.ExteriorPower
import TauCeti.LinearAlgebra.ExteriorPower.GeneralLinearGroup
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Induction
import TauCeti.RepresentationTheory.Induction.VirtualCharacter

/-!
# The virtual-character subring of the Hall algebra of `GL_n(k)`

For a finite field `k`, the elements `F : TauCeti.HallAlgebra k` whose restriction
`(F.toClassFunction (Fin m)).val` lies in `TauCeti.virtualCharacters ℂ (GL (Fin m) k)` for every
`m : ℕ` form a subring `TauCeti.HallAlgebra.virtualCharSubring k` of `TauCeti.HallAlgebra k`.

## Main definitions

* `TauCeti.HallAlgebra.virtualCharSubring`: subring of virtual-character elements.

## Main results

* `TauCeti.HallAlgebra.toClassFunction_rankPart_mul_rankPart_mem_virtualCharacters`,
  `TauCeti.HallAlgebra.mem_virtualCharSubring_iff`,
  `TauCeti.HallAlgebra.toClassFunction_mem_virtualCharacters`,
  `TauCeti.HallAlgebra.rankPart_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.pointwiseMul_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.constOne_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.moebius_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.greenCuspidal_mem_virtualCharSubring_of_eigenvalueSum_mem`,
  `MulChar.detChar_mem_virtualCharSubring`,
  `MulChar.detTwist_mem_virtualCharSubring`,
  `MulChar.labelChar_mem_virtualCharSubring_of_greenTau_mem`: generators and closure properties.
* `TauCeti.HallAlgebra.characterPairing_toClassFunction_eq_rankInner`: the character pairing with
  a virtual character `F|_{GL n k}` is the inner product `rankInner`.
* `TauCeti.HallAlgebra.rankInner_self_of_mem_irreducibleCharacters`,
  `TauCeti.HallAlgebra.toClassFunction_eq_of_rankInner_ne_zero`: orthonormality of irreducible
  characters, in terms of `rankInner`.
* `MulChar.toClassFunction_greenCuspidal_fun_mul_moebius_mem_virtualCharacters`,
  `MulChar.greenCuspidal_fun_mul_moebius_mem_virtualCharSubring`: virtual-character membership for
  the pointwise product `C_θ · μ`.
* `MulChar.greenCuspidal_mem_virtualCharSubring`,
  `MulChar.eigenvalueSum_mem_virtualCharSubring`,
  `MulChar.greenTau_mem_virtualCharSubring`,
  `MulChar.labelChar_mem_virtualCharSubring`: unconditional virtual-character membership of
  `C_θ`, `β_θ`, `τ_P`, and `Ξ_c` over an algebraically closed extension `K / k`.
* `MulChar.sum_map_powersetCard_aroots_mem_virtualCharacters`: the sum of `θ` over the eigenvalues
  of `⋀ᵐ g`, that is over the products of `m` eigenvalues of `g`, is a virtual character.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Green/HallAlgebra.lean`,
  `src/Lib/LocalGL/Green/LabelCharacters.lean`, and
  `src/Lib/LocalGL/Shintani/CosetDescent.lean` (`New.exists_lift_brauerLift`) in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix TauCeti.SimilarityClass
open scoped BigOperators Polynomial

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k]

private theorem toClassFunction_mem_virtualCharacters_of_equiv {F : HallAlgebra k}
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m)
    (hF : (F.toClassFunction m).val ∈ virtualCharacters ℂ (GL m k)) :
    (F.toClassFunction n).val ∈ virtualCharacters ℂ (GL n k) := by
  have heq : (F.toClassFunction n).val = (F.toClassFunction m).val ∘ (e.reindexGL k).toMonoidHom :=
    funext fun g ↦ by
      rw [Function.comp_apply, MulEquiv.coe_toMonoidHom, toClassFunction_reindexGL F e]
  rw [heq]
  exact comp_mem_virtualCharacters (e.reindexGL k).toMonoidHom hF

variable [Finite k]

/-- If `F` restricts to a virtual character on `GL (Fin r) k` and `H` restricts to a virtual
character on `GL (Fin (m - r)) k`, then `rankPart r F * rankPart (m - r) H` restricts to a
virtual character on `GL (Fin m) k`. -/
theorem toClassFunction_rankPart_mul_rankPart_mem_virtualCharacters {F H : HallAlgebra k}
    {r m : ℕ}
    (hF : (F.toClassFunction (Fin r)).val ∈ virtualCharacters ℂ (GL (Fin r) k))
    (hH : (H.toClassFunction (Fin (m - r))).val ∈ virtualCharacters ℂ (GL (Fin (m - r)) k)) :
    ((rankPart r F * rankPart (m - r) H).toClassFunction (Fin m)).val ∈
      virtualCharacters ℂ (GL (Fin m) k) := by
  by_cases hrm : r ≤ m
  · classical
    let _ := Fintype.ofFinite k
    have hcard0 : Fintype.card {i : Fin m // twoBlockPartition m r i = 0} = r :=
      (card_twoBlockPartition_zero m r).trans (min_eq_right hrm)
    have hcard1 := card_twoBlockPartition_one m r
    have hind := toClassFunction_prod_rankPart_eq_indClassFun (twoBlockPartition m r) ![F, H]
      (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)
    simp only [Fin.prod_univ_two, hcard0, hcard1, Matrix.cons_val_zero, Matrix.cons_val_one] at hind
    rw [hind]
    refine Subgroup.indClassFun_mem_virtualCharacters (blockTriangularGroup k _) ?_
    exact mul_mem_virtualCharacters
      (comp_mem_virtualCharacters (BlockTriangularGroup.diagBlock (twoBlockPartition m r) 0)
        (toClassFunction_mem_virtualCharacters_of_equiv (Fintype.equivFinOfCardEq hcard0) hF))
      (comp_mem_virtualCharacters (BlockTriangularGroup.diagBlock (twoBlockPartition m r) 1)
        (toClassFunction_mem_virtualCharacters_of_equiv (Fintype.equivFinOfCardEq hcard1) hH))
  · rw [← rankPart_mul_rankPart r (m - r) F H,
      toClassFunction_rankPart_of_ne _ (Fin m) (by simp; omega), Submodule.coe_zero]
    exact zero_mem _

variable (k) in
/-- The subring of `HallAlgebra k` of elements restricting to virtual characters on `GL (Fin m) k`
for every `m : ℕ`. -/
noncomputable def virtualCharSubring : Subring (HallAlgebra k) where
  carrier := {F | ∀ m : ℕ, (F.toClassFunction (Fin m)).val ∈ virtualCharacters ℂ (GL (Fin m) k)}
  zero_mem' m := by
    rw [toClassFunction_zero, Submodule.coe_zero]
    exact zero_mem _
  add_mem' hF hH m := by
    rw [toClassFunction_add, Submodule.coe_add]
    exact add_mem (hF m) (hH m)
  neg_mem' hF m := by
    rw [toClassFunction_neg, Submodule.coe_neg]
    exact neg_mem (hF m)
  one_mem' m := by
    by_cases hm : m = 0
    · subst hm
      have h1 : ((1 : HallAlgebra k).toClassFunction (Fin 0)).val = 1 :=
        funext fun g ↦ by simp [toClassFunction_apply, one_apply]
      rw [h1]
      exact one_mem_virtualCharacters
    · have h0 : ((1 : HallAlgebra k).toClassFunction (Fin m)).val = 0 :=
        funext fun g ↦ by simp [toClassFunction_apply, one_apply, hm]
      rw [h0]
      exact zero_mem _
  mul_mem' {F H} hF hH m := by
    rw [← toClassFunction_rankPart (F * H) (Fin m), Fintype.card_fin, rankPart_mul,
      toClassFunction_sum, Submodule.coe_sum]
    exact AddSubgroup.sum_mem _ fun r _ ↦
      toClassFunction_rankPart_mul_rankPart_mem_virtualCharacters (hF r) (hH (m - r))

/-- Membership criterion for `virtualCharSubring k`. -/
theorem mem_virtualCharSubring_iff {F : HallAlgebra k} :
    F ∈ virtualCharSubring k ↔
      ∀ m : ℕ, (F.toClassFunction (Fin m)).val ∈ virtualCharacters ℂ (GL (Fin m) k) := Iff.rfl

/-- Elements of `virtualCharSubring k` restrict to virtual characters on `GL n k` for any finite
index type `n`. -/
theorem toClassFunction_mem_virtualCharacters {F : HallAlgebra k} (hF : F ∈ virtualCharSubring k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    (F.toClassFunction n).val ∈ virtualCharacters ℂ (GL n k) :=
  toClassFunction_mem_virtualCharacters_of_equiv (Fintype.equivFin n)
    (mem_virtualCharSubring_iff.mp hF _)

/-- If `F` restricts to a virtual character on `GL n k`, the character pairing of the restrictions
of `G` and `F` is the inner product `⟨F, G⟩` in rank `|n|`, because the value of a virtual character
at `g⁻¹` is the conjugate of its value at `g`. -/
theorem characterPairing_toClassFunction_eq_rankInner [Fintype k] [DecidableEq k]
    {n : Type*} [Fintype n] [DecidableEq n] {F : HallAlgebra k}
    (hF : (F.toClassFunction n).val ∈ virtualCharacters ℂ (GL n k)) (G : HallAlgebra k) :
    ClassFunction.characterPairing (G.toClassFunction n) (F.toClassFunction n) =
      rankInner (Fintype.card n) F G := by
  rw [ClassFunction.characterPairing_apply, ← expect_toClassFunction_eq_rankInner n,
    Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.card_univ, Fintype.card_eq_nat_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← conj_apply_of_mem_virtualCharacters hF g, mul_comm]

/-- If `F` restricts to an irreducible character of `GL n k`, then `F` has norm `1` for the inner
product in rank `|n|`. -/
theorem rankInner_self_of_mem_irreducibleCharacters [Fintype k] [DecidableEq k]
    {n : Type*} [Fintype n] [DecidableEq n] {F : HallAlgebra k}
    (hF : (F.toClassFunction n).val ∈ irreducibleCharacters ℂ (GL n k)) :
    rankInner (Fintype.card n) F F = 1 := by
  rw [← characterPairing_toClassFunction_eq_rankInner
    (irreducibleCharacters_subset_virtualCharacters hF)]
  exact characterPairing_self_of_mem_irreducibleCharacters hF (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- If `F` and `G` restrict to irreducible characters of `GL n k` that are not orthogonal for the
inner product in rank `|n|`, then the two restrictions are equal. -/
theorem toClassFunction_eq_of_rankInner_ne_zero [Fintype k] [DecidableEq k]
    {n : Type*} [Fintype n] [DecidableEq n] {F G : HallAlgebra k}
    (hF : (F.toClassFunction n).val ∈ irreducibleCharacters ℂ (GL n k))
    (hG : (G.toClassFunction n).val ∈ irreducibleCharacters ℂ (GL n k))
    (h : rankInner (Fintype.card n) F G ≠ 0) : F.toClassFunction n = G.toClassFunction n := by
  classical
  contrapose! h
  rw [← characterPairing_toClassFunction_eq_rankInner
      (irreducibleCharacters_subset_virtualCharacters hF),
    ClassFunction.characterPairing_apply, sum_mul_inv_of_mem_irreducibleCharacters hG hF,
    ite_eq_right fun h' ↦ h (Subtype.ext h'.symm), mul_zero]

/-- The rank projection `rankPart d` preserves `virtualCharSubring k`. -/
theorem rankPart_mem_virtualCharSubring {F : HallAlgebra k} (hF : F ∈ virtualCharSubring k)
    (d : ℕ) : rankPart d F ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  intro m
  by_cases hmd : d = m
  · subst hmd
    have h := toClassFunction_rankPart F (Fin d)
    rw [Fintype.card_fin] at h
    rw [h]
    exact mem_virtualCharSubring_iff.mp hF d
  · rw [toClassFunction_rankPart_of_ne F (Fin m) (by simpa using hmd), Submodule.coe_zero]
    exact zero_mem _

/-- The pointwise (tensor) product preserves `virtualCharSubring k`. -/
theorem pointwiseMul_mem_virtualCharSubring {F H : HallAlgebra k}
    (hF : F ∈ virtualCharSubring k) (hH : H ∈ virtualCharSubring k) :
    (fun c : SimilarityClass k ↦ F c * H c : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  intro m
  have heq : (toClassFunction (fun c : SimilarityClass k ↦ F c * H c) (Fin m)).val =
      (F.toClassFunction (Fin m)).val * (H.toClassFunction (Fin m)).val :=
    funext fun g ↦ by simp [toClassFunction_apply]
  rw [heq]
  exact mul_mem_virtualCharacters (mem_virtualCharSubring_iff.mp hF m)
    (mem_virtualCharSubring_iff.mp hH m)

/-- The constant function `constOne` lies in `virtualCharSubring k`. -/
@[simp]
theorem constOne_mem_virtualCharSubring : (constOne : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  intro m
  rw [toClassFunction_constOne]
  exact one_mem_virtualCharacters

/-- The Möbius function `moebius = constOne⁻¹` lies in `virtualCharSubring k`. -/
@[simp]
theorem moebius_mem_virtualCharSubring : (moebius : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  intro m
  have hS : (∑ i ∈ Finset.range (m + 1), (1 - constOne : HallAlgebra k) ^ i) ∈
      virtualCharSubring k :=
    sum_mem fun _ _ ↦ pow_mem (sub_mem (one_mem _) constOne_mem_virtualCharSubring) _
  have heq : ((moebius : HallAlgebra k).toClassFunction (Fin m)).val =
      ((∑ i ∈ Finset.range (m + 1), (1 - constOne : HallAlgebra k) ^ i).toClassFunction
        (Fin m)).val := by
    funext g
    rw [toClassFunction_apply, toClassFunction_apply, moebius_apply_eq_sum, finset_sum_apply,
      dim_ofEnd, Module.finrank_fin_fun]
  rw [heq]
  exact mem_virtualCharSubring_iff.mp hS m

/-- If `eigenvalueSum K η` lies in `virtualCharSubring k`, then so does `greenCuspidal K η`. -/
theorem greenCuspidal_mem_virtualCharSubring_of_eigenvalueSum_mem {K : Type*} [Field K]
    [Algebra k K] {η : K → ℂ} (hη : (eigenvalueSum K η : HallAlgebra k) ∈ virtualCharSubring k) :
    (greenCuspidal K η : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [greenCuspidal_eq_mul_constOne K η (F := fun c ↦ eigenvalueSum K η c * moebius c)
    (fun _ ↦ rfl)]
  exact mul_mem (pointwiseMul_mem_virtualCharSubring hη moebius_mem_virtualCharSubring)
    constOne_mem_virtualCharSubring

end TauCeti.HallAlgebra

namespace MulChar

open TauCeti TauCeti.HallAlgebra
open scoped Polynomial

variable {k : Type*} [Field k] [Finite k]

/-- Every determinant character `χ.detChar` lies in `virtualCharSubring k`. -/
@[simp]
theorem detChar_mem_virtualCharSubring (χ : MulChar k ℂ) : χ.detChar ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  intro m
  have heq : (χ.detChar.toClassFunction (Fin m)).val =
      (FDRep.ofLinearCharacter
        (χ.toUnitHom.comp (Matrix.GeneralLinearGroup.det (n := Fin m)))).character := by
    funext g
    rw [MulChar.toClassFunction_detChar]
    simp
  rw [heq]
  exact TauCeti.character_mem_virtualCharacters _

/-- Determinant twisting `χ.detTwist` preserves `virtualCharSubring k`. -/
theorem detTwist_mem_virtualCharSubring (χ : MulChar k ℂ) {F : HallAlgebra k}
    (hF : F ∈ virtualCharSubring k) : χ.detTwist F ∈ virtualCharSubring k := by
  have heq : χ.detTwist F = (fun c ↦ χ.detChar c * F c) := funext fun c ↦ χ.detTwist_apply F c
  exact heq ▸ pointwiseMul_mem_virtualCharSubring χ.detChar_mem_virtualCharSubring hF

/-- If `greenTau T P ∈ virtualCharSubring k` for every monic irreducible `P : k[X]`, then
`labelChar T c ∈ virtualCharSubring k` for every `c : k[X]`. -/
theorem labelChar_mem_virtualCharSubring_of_greenTau_mem {K : Type*} [Field K] [Algebra k K]
    (T : MulChar K ℂ)
    (hT : ∀ P : k[X], P.Monic → Irreducible P → greenTau T P ∈ virtualCharSubring k)
    (c : k[X]) : labelChar T c ∈ virtualCharSubring k := by
  classical
  by_cases hc : c = 0
  · rw [hc, labelChar_zero]; exact zero_mem _
  · rw [labelChar_apply_of_ne_zero T hc]
    refine multiset_prod_mem _ fun F hF ↦ ?_
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hF
    obtain ⟨hP_irred, hP_monic, -⟩ := (Polynomial.mem_normalizedFactors_iff hc).mp hP
    exact hT P hP_monic hP_irred

section TorusVirtualCharacters

open Module

variable {K : Type*} [Field K] [Algebra k K]

/-- For a finite field extension `L / k` of degree `m` with a `k`-algebra map `φ : L →ₐ[k] K` and
a multiplicative character `θ : MulChar K ℂ`, the restriction of `C_θ · μ` to `GL_m(k)` is a
virtual character (it agrees with a character induced from the nonsplit torus `Lˣ ↪ GL_m(k)`). -/
theorem toClassFunction_greenCuspidal_fun_mul_moebius_mem_virtualCharacters {L : Type*} [Field L]
    [Algebra k L] [Finite L] {m : ℕ} (hrank : finrank k L = m) (φ : L →ₐ[k] K)
    (θ : MulChar K ℂ) :
    (toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin m)).val ∈
      virtualCharacters ℂ (GL (Fin m) k) := by
  rw [toClassFunction_greenCuspidal_fun_mul_moebius_eq_character_indFDRep
    (finBasisOfFinrankEq k L hrank) φ θ]
  exact character_mem_virtualCharacters _

variable [IsAlgClosed K]

/-- For a multiplicative character `θ : MulChar K ℂ` of an algebraically closed extension `K / k`,
the pointwise product `C_θ · μ` lies in `virtualCharSubring k`. -/
theorem greenCuspidal_fun_mul_moebius_mem_virtualCharSubring (θ : MulChar K ℂ) :
    (fun c ↦ greenCuspidal K θ c * moebius c : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  rintro (_ | m)
  · suffices (toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin 0)).val = 0 by
      rw [this]; exact zero_mem _
    funext g; simp [toClassFunction_apply, greenCuspidal_eq_zero_of_dim_eq_zero K θ]
  · have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    exact θ.toClassFunction_greenCuspidal_fun_mul_moebius_mem_virtualCharacters
      (FiniteField.finrank_extension k (ringChar k) (m + 1)) IsAlgClosed.lift

/-- Green's cuspidal function `C_θ` of a multiplicative character `θ : MulChar K ℂ` lies in
`virtualCharSubring k`. -/
theorem greenCuspidal_mem_virtualCharSubring (θ : MulChar K ℂ) :
    (greenCuspidal K θ : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  intro m
  obtain ⟨J, hJ, hJ0⟩ := exists_mem_add_apply_eq_zero_of_dim_lt (virtualCharSubring k)
    constOne_mem_virtualCharSubring
    (fun _ hG ↦ pointwiseMul_mem_virtualCharSubring hG moebius_mem_virtualCharSubring)
    (greenCuspidal_mul_constOne K θ) (fun _ ↦ rfl)
    (greenCuspidal_eq_mul_constOne K θ fun _ ↦ rfl)
    (θ.greenCuspidal_fun_mul_moebius_mem_virtualCharSubring (k := k)) (m + 1)
  rw [congrArg Subtype.val (toClassFunction_eq_neg_of_add_apply_eq_zero hJ0)]
  exact mem_virtualCharSubring_iff.mp (neg_mem hJ) m

/-- **Eigenvalue sums are virtual characters:** for a multiplicative character `θ : MulChar K ℂ`,
`eigenvalueSum K θ ∈ virtualCharSubring k`. -/
theorem eigenvalueSum_mem_virtualCharSubring (θ : MulChar K ℂ) :
    (eigenvalueSum K θ : HallAlgebra k) ∈ virtualCharSubring k := by
  have h : (eigenvalueSum K θ : HallAlgebra k) = -(greenCuspidal K θ * constOne) := by
    rw [greenCuspidal_mul_constOne, neg_neg]
  rw [h]
  exact neg_mem (mul_mem θ.greenCuspidal_mem_virtualCharSubring constOne_mem_virtualCharSubring)

/-- **Eigenvalue sums on exterior powers are virtual characters**: for a multiplicative character
`θ : MulChar K ℂ`, the function sending `g ∈ GL_n(k)` to the sum of `θ` over the eigenvalues of
`⋀ᵐ g`, which are the products of `m` eigenvalues of `g`, is a virtual character. It is the
pullback of the eigenvalue sum of `θ` along `GL(k^n) → GL(⋀ᵐ k^n)`. -/
theorem sum_map_powersetCard_aroots_mem_virtualCharacters (θ : MulChar K ℂ) (m : ℕ)
    (n : Type*) [Fintype n] [DecidableEq n] :
    (fun g : GL n k ↦ ((((g : Matrix n n k).charpoly.aroots K).powersetCard m).map
      fun s ↦ θ s.prod).sum) ∈ virtualCharacters ℂ (GL n k) := by
  let b := finBasis k (⋀[k]^m (n → k))
  let ψ : GL n k →* GL (Fin (finrank k (⋀[k]^m (n → k)))) k :=
    (Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp
      ((LinearMap.GeneralLinearGroup.exteriorPowerHom k (n → k) m).comp
        Matrix.GeneralLinearGroup.toLin.toMonoidHom)
  -- In the coordinates of the basis `b`, the matrix `ψ g` acts as `⋀ᵐ g`.
  have hψ (g : GL n k) : ofEnd (Matrix.toLin' (ψ g).val) =
      ofEnd (exteriorPower.map m (g : Matrix n n k).mulVecLin) := by
    refine ofEnd_eq_of_apply_eq b.equivFun.symm fun v ↦ ?_
    have h := Matrix.GeneralLinearGroup.toLin'_apply b (ψ g) (b.equivFun.symm v)
    have hv : (b.repr (b.equivFun.symm v) : _ → k) = v := by
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [hv, Fintype.linearCombination_apply, ← b.equivFun_symm_apply] at h
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← h]
    simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    rw [LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
      LinearMap.GeneralLinearGroup.coe_exteriorPowerHom, Matrix.GeneralLinearGroup.coe_toLin]
  convert comp_mem_virtualCharacters ψ (toClassFunction_mem_virtualCharacters
    (θ.eigenvalueSum_mem_virtualCharSubring (k := k)) (Fin _)) using 1
  funext g
  rw [Function.comp_apply, toClassFunction_apply, hψ, eigenvalueSum_ofEnd,
    LinearMap.aroots_charpoly_exteriorPower_map (IsAlgClosed.splits _), Matrix.charpoly_mulVecLin,
    Multiset.map_map]
  simp only [Function.comp_apply]

/-- Green's cuspidal function `τ_P = greenTau T P` of an irreducible polynomial `P` lies in
`virtualCharSubring k`. -/
theorem greenTau_mem_virtualCharSubring (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P) :
    greenTau T P ∈ virtualCharSubring k := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne'
  have h_pow : (((-1 : ℤ) ^ P.natDegree : ℤ) : ℂ) = (-1 : ℂ) ^ P.natDegree := by push_cast; rfl
  rw [greenTau_eq T hP hx, ← h_pow, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (rankPart_mem_virtualCharSubring
    (T.thetaChar _ _).greenCuspidal_mem_virtualCharSubring P.natDegree) _

/-- Green's class function `Ξ_c = labelChar T c` lies in `virtualCharSubring k`. -/
theorem labelChar_mem_virtualCharSubring (T : MulChar K ℂ) (c : k[X]) :
    labelChar T c ∈ virtualCharSubring k :=
  T.labelChar_mem_virtualCharSubring_of_greenTau_mem
    (fun _ _ hP ↦ T.greenTau_mem_virtualCharSubring hP) c

end TorusVirtualCharacters

end MulChar
