/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
import TauCeti.RepresentationTheory.Induction.VirtualCharacter
import TauCeti.RepresentationTheory.LinearCharacter.Basic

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
  `TauCeti.HallAlgebra.greenCuspidal_mem_virtualCharSubring`,
  `MulChar.detChar_mem_virtualCharSubring`,
  `MulChar.detTwist_mem_virtualCharSubring`,
  `MulChar.labelChar_mem_virtualCharSubring`: generators and closure properties.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Green/HallAlgebra.lean` and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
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
    let b : Fin m → Fin 2 := fun i ↦ if i.val < r then 0 else 1
    have hcard0 : Fintype.card {i : Fin m // b i = 0} = r := by
      simp [b, Fintype.card_subtype, Fin.card_filter_val_lt, hrm]
    have hcard1 : Fintype.card {i : Fin m // b i = 1} = m - r := by
      have hpred : ∀ i : Fin m, (b i = 1) ↔ ¬ b i = 0 := fun i ↦ by
        dsimp only [b]; split_ifs <;> simp
      simp [hpred, Fintype.card_subtype_compl, hcard0]
    have hind := toClassFunction_prod_rankPart_eq_indClassFun b ![F, H]
      (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)
    simp only [Fin.prod_univ_two, hcard0, hcard1, Matrix.cons_val_zero, Matrix.cons_val_one] at hind
    rw [hind]
    refine Subgroup.indClassFun_mem_virtualCharacters (blockTriangularGroup k b) ?_
    exact mul_mem_virtualCharacters
      (comp_mem_virtualCharacters (BlockTriangularGroup.diagBlock b 0)
        (toClassFunction_mem_virtualCharacters_of_equiv (Fintype.equivFinOfCardEq hcard0) hF))
      (comp_mem_virtualCharacters (BlockTriangularGroup.diagBlock b 1)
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
theorem greenCuspidal_mem_virtualCharSubring {K : Type*} [Field K] [Algebra k K] {η : K → ℂ}
    (hη : (eigenvalueSum K η : HallAlgebra k) ∈ virtualCharSubring k) :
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
theorem labelChar_mem_virtualCharSubring {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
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

end MulChar
