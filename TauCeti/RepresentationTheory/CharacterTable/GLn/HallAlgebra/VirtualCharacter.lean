/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.ParabolicInduction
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

* `TauCeti.HallAlgebra.toClassFunction_reindexGL`, `TauCeti.HallAlgebra.rankPart_mul`,
  `TauCeti.HallAlgebra.moebius_apply_eq_sum`: reindexing, graded product, and Möbius series.
* `TauCeti.HallAlgebra.mem_virtualCharSubring_iff`,
  `TauCeti.HallAlgebra.toClassFunction_mem_virtualCharacters`,
  `TauCeti.HallAlgebra.rankPart_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.pointwiseMul_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.constOne_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.moebius_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.detChar_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.detTwist_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.greenCuspidal_mem_virtualCharSubring`,
  `TauCeti.HallAlgebra.labelChar_mem_virtualCharSubring`: generators and closure properties.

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

/-- Reindexing along `e : n ≃ m` identifies the class functions of `F` on `GL n k` and `GL m k`. -/
theorem toClassFunction_reindexGL (F : HallAlgebra k) {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) (g : GL n k) :
    (F.toClassFunction n).val g = (F.toClassFunction m).val (e.reindexGL k g) := by
  rw [toClassFunction_apply, toClassFunction_apply, Equiv.coe_reindexGL,
    ofEnd_toLin'_submatrix e.symm (g : Matrix n n k)]

variable [Finite k]

/-- The rank-`m` part of a Hall-algebra product decomposes over complementary rank parts. -/
theorem rankPart_mul (m : ℕ) (F H : HallAlgebra k) :
    rankPart m (F * H) = ∑ r ∈ Finset.range (m + 1), rankPart r F * rankPart (m - r) H := by
  classical
  let _ := Fintype.ofFinite k
  refine ext_ofEnd fun n g ↦ ?_
  rw [rankPart_apply, dim_ofEnd, Module.finrank_fin_fun, finset_sum_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte, mul_ofEnd_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    have hadd := Submodule.finrank_quotient_add_finrank (W : Submodule k (Fin n → k))
    rw [Module.finrank_fin_fun] at hadd
    have hquot : Module.finrank k ((Fin n → k) ⧸ (W : Submodule k (Fin n → k))) =
        n - Module.finrank k W := by omega
    rw [Finset.sum_eq_single (Module.finrank k (W : Submodule k (Fin n → k)))]
    · simp only [rankPart_apply, dim_ofEnd, ↓reduceIte, hquot]
    · intro r _ hr; simp [rankPart_apply, dim_ofEnd, Ne.symm hr]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hnm, ↓reduceIte]
    refine (Finset.sum_eq_zero fun r hr ↦ ?_).symm
    have hsupp := rankPart_mul_rankPart r (m - r) F H
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))] at hsupp
    rw [← hsupp, rankPart_apply, dim_ofEnd, Module.finrank_fin_fun]; simp [hnm]

/-- Finite geometric-series formula for `moebius = constOne⁻¹` at a similarity class `c`. -/
theorem moebius_apply_eq_sum (c : SimilarityClass k) :
    moebius c = ∑ i ∈ Finset.range (c.dim + 1), ((1 - constOne : HallAlgebra k) ^ i) c := by
  let E : HallAlgebra k := 1 - constOne
  let S : HallAlgebra k := ∑ i ∈ Finset.range (c.dim + 1), E ^ i
  have hS : S = moebius - moebius * E ^ (c.dim + 1) := by
    have h1 : (constOne : HallAlgebra k) = 1 - E := by simp [E]
    calc S = moebius * (constOne * S) := by rw [← mul_assoc, moebius_mul_constOne, one_mul]
      _ = moebius * (1 - E ^ (c.dim + 1)) := by rw [h1, mul_neg_geom_sum]
      _ = moebius - moebius * E ^ (c.dim + 1) := by rw [mul_sub, mul_one]
  have hzero : ((moebius : HallAlgebra k) * E ^ (c.dim + 1)) c = 0 :=
    mul_apply_eq_zero_of_dim_lt (m := 0) (n := c.dim + 1) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      (fun c' hc' ↦ one_sub_constOne_pow_apply_eq_zero (c.dim + 1) c' hc') c (by omega)
  have hval := congrArg (fun X : HallAlgebra k ↦ X c) hS
  dsimp only [S] at hval; rw [finset_sum_apply, sub_apply, hzero, sub_zero] at hval; exact hval.symm

variable (k) in
/-- The subring of `HallAlgebra k` of elements restricting to virtual characters on `GL (Fin m) k`
for every `m : ℕ`. -/
noncomputable def virtualCharSubring : Subring (HallAlgebra k) where
  carrier := {F | ∀ m : ℕ, (F.toClassFunction (Fin m)).val ∈ virtualCharacters ℂ (GL (Fin m) k)}
  zero_mem' m := by
    convert (virtualCharacters ℂ (GL (Fin m) k)).zero_mem using 1
    funext g; simp [toClassFunction_apply]
  add_mem' hF hH m := by
    convert (virtualCharacters ℂ (GL (Fin m) k)).add_mem (hF m) (hH m) using 1
    funext g; simp [toClassFunction_apply]
  neg_mem' hF m := by
    convert (virtualCharacters ℂ (GL (Fin m) k)).neg_mem (hF m) using 1
    funext g; simp [toClassFunction_apply]
  one_mem' m := by
    by_cases hm : m = 0
    · subst hm; convert one_mem_virtualCharacters (k := ℂ) (G := GL (Fin 0) k) using 1
      funext g; simp [toClassFunction_apply, one_apply]
    · convert (virtualCharacters ℂ (GL (Fin m) k)).zero_mem using 1
      funext g; simp [toClassFunction_apply, one_apply, hm]
  mul_mem' {F H} hF hH m := by
    classical
    let _ := Fintype.ofFinite k
    have hfun : ((F * H).toClassFunction (Fin m)).val = ∑ r ∈ Finset.range (m + 1),
        ((rankPart r F * rankPart (m - r) H).toClassFunction (Fin m)).val := by
      funext g
      rw [← toClassFunction_rankPart (F * H) (Fin m), Fintype.card_fin, rankPart_mul,
        toClassFunction_apply, finset_sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ (toClassFunction_apply _ g).symm
    rw [hfun]
    refine AddSubgroup.sum_mem _ fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    let b : Fin m → Fin 2 := fun i ↦ if i.val < r then 0 else 1
    have hcard0 : Fintype.card {i : Fin m // b i = 0} = r :=
      (Fintype.card_congr ⟨fun i ↦ ⟨i.val.val, by simpa [b] using i.property⟩,
        fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hrm⟩, by simp [b, j.isLt]⟩,
        fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩).trans (Fintype.card_fin r)
    have hcard1 : Fintype.card {i : Fin m // b i = 1} = m - r :=
      (Fintype.card_congr ⟨fun i ↦ ⟨i.val.val - r, by
          have hi : ¬ i.val.val < r := by simpa [b] using i.property
          omega⟩,
        fun j ↦ ⟨⟨r + j.val, by omega⟩, by simp [b]⟩,
        fun i ↦ Subtype.ext (Fin.ext (Nat.add_sub_of_le
          (Nat.not_lt.mp (by simpa [b] using i.property)))),
        fun j ↦ Fin.ext (Nat.add_sub_cancel_left r j.val)⟩).trans (Fintype.card_fin _)
    have hind := toClassFunction_prod_rankPart_eq_indClassFun b
      (fun a : Fin 2 ↦ if a = 0 then F else H) (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)
    simp only [Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      hcard0, hcard1] at hind
    rw [hind]
    refine Subgroup.indClassFun_mem_virtualCharacters (blockTriangularGroup k b) ?_
    exact mul_mem_virtualCharacters
      (comp_mem_virtualCharacters (BlockTriangularGroup.diagBlock b 0)
        ((funext (toClassFunction_reindexGL F (Fintype.equivFin {i : Fin m // b i = 0}))) ▸
          comp_mem_virtualCharacters
            ((Fintype.equivFin {i : Fin m // b i = 0}).reindexGL k).toMonoidHom (hF _)))
      (comp_mem_virtualCharacters (BlockTriangularGroup.diagBlock b 1)
        ((funext (toClassFunction_reindexGL H (Fintype.equivFin {i : Fin m // b i = 1}))) ▸
          comp_mem_virtualCharacters
            ((Fintype.equivFin {i : Fin m // b i = 1}).reindexGL k).toMonoidHom (hH _)))

/-- Membership criterion for `virtualCharSubring k`. -/
theorem mem_virtualCharSubring_iff {F : HallAlgebra k} :
    F ∈ virtualCharSubring k ↔
      ∀ m : ℕ, (F.toClassFunction (Fin m)).val ∈ virtualCharacters ℂ (GL (Fin m) k) := Iff.rfl

/-- Elements of `virtualCharSubring k` restrict to virtual characters on `GL n k` for any finite
index type `n`. -/
theorem toClassFunction_mem_virtualCharacters {F : HallAlgebra k} (hF : F ∈ virtualCharSubring k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    (F.toClassFunction n).val ∈ virtualCharacters ℂ (GL n k) :=
  (funext (toClassFunction_reindexGL F (Fintype.equivFin n))) ▸
    comp_mem_virtualCharacters ((Fintype.equivFin n).reindexGL k).toMonoidHom (hF _)

/-- The rank projection `rankPart d` preserves `virtualCharSubring k`. -/
theorem rankPart_mem_virtualCharSubring {F : HallAlgebra k} (hF : F ∈ virtualCharSubring k)
    (d : ℕ) : rankPart d F ∈ virtualCharSubring k := by
  intro m; by_cases hmd : m = d
  · subst hmd; convert hF m using 1; funext g; simp [toClassFunction_apply, rankPart_apply]
  · convert (virtualCharacters ℂ (GL (Fin m) k)).zero_mem using 1
    funext g; simp [toClassFunction_apply, rankPart_apply, hmd]

/-- The pointwise (tensor) product preserves `virtualCharSubring k`. -/
theorem pointwiseMul_mem_virtualCharSubring {F H : HallAlgebra k}
    (hF : F ∈ virtualCharSubring k) (hH : H ∈ virtualCharSubring k) :
    (fun c : SimilarityClass k ↦ F c * H c : HallAlgebra k) ∈ virtualCharSubring k := by
  intro m; convert mul_mem_virtualCharacters (hF m) (hH m) using 1
  funext g; simp [toClassFunction_apply]

/-- The constant function `constOne` lies in `virtualCharSubring k`. -/
theorem constOne_mem_virtualCharSubring : (constOne : HallAlgebra k) ∈ virtualCharSubring k := by
  intro m; convert one_mem_virtualCharacters (k := ℂ) (G := GL (Fin m) k) using 1
  funext g; simp [toClassFunction_apply, constOne_apply]

/-- The Möbius function `moebius = constOne⁻¹` lies in `virtualCharSubring k`. -/
theorem moebius_mem_virtualCharSubring : (moebius : HallAlgebra k) ∈ virtualCharSubring k := by
  intro m
  have hS : (∑ i ∈ Finset.range (m + 1), (1 - constOne : HallAlgebra k) ^ i) ∈
      virtualCharSubring k :=
    sum_mem fun _ _ ↦ pow_mem (sub_mem (one_mem _) constOne_mem_virtualCharSubring) _
  convert hS m using 1; funext g
  rw [toClassFunction_apply, toClassFunction_apply, moebius_apply_eq_sum, finset_sum_apply,
    dim_ofEnd, Module.finrank_fin_fun]

/-- Every determinant character `χ.detChar` lies in `virtualCharSubring k`. -/
theorem detChar_mem_virtualCharSubring (χ : MulChar k ℂ) : χ.detChar ∈ virtualCharSubring k := by
  intro m
  convert character_mem_virtualCharacters
    (FDRep.ofLinearCharacter (χ.toUnitHom.comp (Matrix.GeneralLinearGroup.det (n := Fin m))))
    using 1
  funext g
  rw [MulChar.toClassFunction_detChar, FDRep.char_ofLinearCharacter, MonoidHom.comp_apply,
    MulChar.coe_toUnitHom, Matrix.GeneralLinearGroup.val_det_apply]

/-- Determinant twisting `χ.detTwist` preserves `virtualCharSubring k`. -/
theorem detTwist_mem_virtualCharSubring (χ : MulChar k ℂ) {F : HallAlgebra k}
    (hF : F ∈ virtualCharSubring k) : χ.detTwist F ∈ virtualCharSubring k := by
  have heq : χ.detTwist F = (fun c ↦ χ.detChar c * F c) := funext fun c ↦ χ.detTwist_apply F c
  exact heq ▸ pointwiseMul_mem_virtualCharSubring (detChar_mem_virtualCharSubring χ) hF

/-- If `eigenvalueSum K η` lies in `virtualCharSubring k`, then so does `greenCuspidal K η`. -/
theorem greenCuspidal_mem_virtualCharSubring {K : Type*} [Field K] [Algebra k K] {η : K → ℂ}
    (hη : (eigenvalueSum K η : HallAlgebra k) ∈ virtualCharSubring k) :
    (greenCuspidal K η : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [greenCuspidal_eq_mul_constOne K η (F := fun c ↦ eigenvalueSum K η c * moebius c)
    (fun _ ↦ rfl)]
  exact mul_mem (pointwiseMul_mem_virtualCharSubring hη moebius_mem_virtualCharSubring)
    constOne_mem_virtualCharSubring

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

end TauCeti.HallAlgebra
