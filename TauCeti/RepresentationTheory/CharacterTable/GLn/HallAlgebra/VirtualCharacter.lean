/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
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

private theorem toClassFunction_mem_virtualCharacters_of_fin {F : HallAlgebra k}
    (hF : ∀ m : ℕ, (F.toClassFunction (Fin m)).val ∈ virtualCharacters ℂ (GL (Fin m) k))
    (n : Type*) [Fintype n] [DecidableEq n] :
    (F.toClassFunction n).val ∈ virtualCharacters ℂ (GL n k) := by
  convert comp_mem_virtualCharacters ((Fintype.equivFin n).reindexGL k).toMonoidHom (hF _) using 1
  exact funext (toClassFunction_reindexGL F (Fintype.equivFin n))

variable [Finite k]

/-- If `F` and `H` restrict to virtual characters on `GL (Fin d) k` for every `d`, then
`rankPart r F * rankPart (m - r) H` restricts to a virtual character on `GL (Fin m) k`. -/
theorem toClassFunction_rankPart_mul_rankPart_mem_virtualCharacters {F H : HallAlgebra k}
    (hF : ∀ d : ℕ, (F.toClassFunction (Fin d)).val ∈ virtualCharacters ℂ (GL (Fin d) k))
    (hH : ∀ d : ℕ, (H.toClassFunction (Fin d)).val ∈ virtualCharacters ℂ (GL (Fin d) k))
    (r m : ℕ) :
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
        (toClassFunction_mem_virtualCharacters_of_fin hF _))
      (comp_mem_virtualCharacters (BlockTriangularGroup.diagBlock b 1)
        (toClassFunction_mem_virtualCharacters_of_fin hH _))
  · convert (virtualCharacters ℂ (GL (Fin m) k)).zero_mem using 1
    funext g
    rw [toClassFunction_apply]
    exact mul_apply_eq_zero_of_dim_lt (m := r) (n := 0)
      (fun c hc ↦ by simp [rankPart_apply, hc.ne])
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) _ (by rw [dim_ofEnd, Module.finrank_fin_fun]; omega)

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
    have hfun : ((F * H).toClassFunction (Fin m)).val = ∑ r ∈ Finset.range (m + 1),
        ((rankPart r F * rankPart (m - r) H).toClassFunction (Fin m)).val := by
      funext g
      rw [← toClassFunction_rankPart (F * H) (Fin m), Fintype.card_fin, rankPart_mul,
        toClassFunction_apply, finset_sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ (toClassFunction_apply _ g).symm
    rw [hfun]
    exact AddSubgroup.sum_mem _ fun r _ ↦
      toClassFunction_rankPart_mul_rankPart_mem_virtualCharacters hF hH r m

/-- Membership criterion for `virtualCharSubring k`. -/
theorem mem_virtualCharSubring_iff {F : HallAlgebra k} :
    F ∈ virtualCharSubring k ↔
      ∀ m : ℕ, (F.toClassFunction (Fin m)).val ∈ virtualCharacters ℂ (GL (Fin m) k) := Iff.rfl

/-- Elements of `virtualCharSubring k` restrict to virtual characters on `GL n k` for any finite
index type `n`. -/
theorem toClassFunction_mem_virtualCharacters {F : HallAlgebra k} (hF : F ∈ virtualCharSubring k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    (F.toClassFunction n).val ∈ virtualCharacters ℂ (GL n k) :=
  toClassFunction_mem_virtualCharacters_of_fin hF n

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
@[simp]
theorem constOne_mem_virtualCharSubring : (constOne : HallAlgebra k) ∈ virtualCharSubring k := by
  intro m; convert one_mem_virtualCharacters (k := ℂ) (G := GL (Fin m) k) using 1
  funext g; simp [toClassFunction_apply, constOne_apply]

/-- The Möbius function `moebius = constOne⁻¹` lies in `virtualCharSubring k`. -/
@[simp]
theorem moebius_mem_virtualCharSubring : (moebius : HallAlgebra k) ∈ virtualCharSubring k := by
  intro m
  have hS : (∑ i ∈ Finset.range (m + 1), (1 - constOne : HallAlgebra k) ^ i) ∈
      virtualCharSubring k :=
    sum_mem fun _ _ ↦ pow_mem (sub_mem (one_mem _) constOne_mem_virtualCharSubring) _
  convert hS m using 1; funext g
  rw [toClassFunction_apply, toClassFunction_apply, moebius_apply_eq_sum, finset_sum_apply,
    dim_ofEnd, Module.finrank_fin_fun]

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
  intro m
  convert TauCeti.character_mem_virtualCharacters
    (FDRep.ofLinearCharacter (χ.toUnitHom.comp (Matrix.GeneralLinearGroup.det (n := Fin m))))
    using 1
  funext g
  rw [MulChar.toClassFunction_detChar, FDRep.char_ofLinearCharacter, MonoidHom.comp_apply,
    MulChar.coe_toUnitHom, Matrix.GeneralLinearGroup.val_det_apply]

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
