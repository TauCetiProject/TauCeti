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
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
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
  `TauCeti.HallAlgebra.greenCuspidal_mem_virtualCharSubring_of_eigenvalueSum_mem`,
  `MulChar.detChar_mem_virtualCharSubring`,
  `MulChar.detTwist_mem_virtualCharSubring`,
  `MulChar.labelChar_mem_virtualCharSubring_of_greenTau_mem`: generators and closure properties.
* `MulChar.characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius`,
  `MulChar.toClassFunction_greenCuspidal_fun_mul_moebius_mem_virtualCharacters`,
  `MulChar.greenCuspidal_fun_mul_moebius_mem_virtualCharSubring`: torus induction and
  virtual-character membership for the pointwise product `C_θ · μ`.
* `MulChar.greenCuspidal_mem_virtualCharSubring`,
  `MulChar.eigenvalueSum_mem_virtualCharSubring`,
  `MulChar.greenTau_mem_virtualCharSubring`,
  `MulChar.labelChar_mem_virtualCharSubring`: unconditional virtual-character membership of
  `C_θ`, `β_θ`, `τ_P`, and `Ξ_c` over an algebraically closed extension `K / k`.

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

open Module ComplexConjugate

variable {K : Type*} [Field K] [Algebra k K]

/-- Pairing `(C_θ · μ)|_{GL_m(k)}` against any class function `h` on `GL_m(k)` reduces via the
torus identity to the mean over `Lˣ` along any embedding `j : Lˣ → GL_m(k)` realizing
left multiplication on a degree-`m` extension `L / k`. -/
theorem characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius {L : Type*} [Field L]
    [Algebra k L] [Finite L] [Fintype Lˣ] {m : ℕ} (hrank : finrank k L = m) (φ : L →ₐ[k] K)
    (θ : MulChar K ℂ) {j : Lˣ → GL (Fin m) k}
    (hj : ∀ z : Lˣ, ofEnd (Matrix.toLin' (j z : Matrix (Fin m) (Fin m) k)) =
      ofEnd (Algebra.lmul k L (z : L)))
    [Fintype (GL (Fin m) k)] (h : ClassFunction ℂ (GL (Fin m) k)) :
    ClassFunction.characterPairing
        (toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin m)) h =
      (Nat.card Lˣ : ℂ)⁻¹ * ∑ z : Lˣ, θ (φ z) * h.val (j z)⁻¹ := by
  classical
  let _ := Fintype.ofFinite k
  obtain ⟨B, hB⟩ := exists_toClassFunction_eq (k := k) (Fin m)
    (ClassFunction.map (starRingEnd ℂ) (ClassFunction.invMap h))
  have hBval (g : GL (Fin m) k) :
      conj (B (ofEnd (Matrix.toLin' (g : Matrix (Fin m) (Fin m) k)))) = h.val g⁻¹ := by
    simpa [toClassFunction_apply, ClassFunction.map_apply, ClassFunction.invMap_apply,
      starRingEnd_self_apply] using
      congrArg (fun f : ClassFunction ℂ _ ↦ conj (f.val g)) hB
  have htorus := congrArg conj (rankInner_greenCuspidal_fun_mul_moebius (K := K) (η := θ) φ B)
  have h_exp := expect_toClassFunction_eq_rankInner (Fin m) (greenCuspidal K θ)
    (fun c ↦ B c * moebius c)
  rw [Fintype.card_fin] at h_exp
  rw [hrank, ← h_exp] at htorus
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_eq_nat_card,
    map_inv₀, map_sum, map_mul, map_natCast, starRingEnd_self_apply, toClassFunction_apply,
    conj_moebius, div_eq_inv_mul] at htorus
  rw [ClassFunction.characterPairing_apply]
  refine Eq.trans ?_ (htorus.trans ?_)
  · congr! 2 with g
    · ext; simp
    · simp only [toClassFunction_apply, hBval]
      ring
  · congr! 2 with z
    · ext; simp
    · rw [← hj z, hBval (j z)]

/-- For a finite field extension `L / k` of degree `m` with a `k`-algebra map `φ : L →ₐ[k] K` and
a multiplicative character `θ : MulChar K ℂ`, the restriction of `C_θ · μ` to `GL_m(k)` is a
virtual character (it agrees with a character induced from the nonsplit torus `Lˣ ↪ GL_m(k)`). -/
theorem toClassFunction_greenCuspidal_fun_mul_moebius_mem_virtualCharacters {L : Type*} [Field L]
    [Algebra k L] [Finite L] {m : ℕ} (hrank : finrank k L = m) (φ : L →ₐ[k] K)
    (θ : MulChar K ℂ) :
    (toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin m)).val ∈
      virtualCharacters ℂ (GL (Fin m) k) := by
  classical
  let _ := Fintype.ofFinite k; let _ : Fintype Lˣ := Fintype.ofFinite Lˣ
  let b : (Fin m → k) ≃ₗ[k] L := (finBasisOfFinrankEq k L hrank).equivFun.symm
  let e : GL (Fin m) k ≃* (Module.End k L)ˣ :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.congrLinearEquiv b)
  let j : Lˣ →* GL (Fin m) k := e.symm.toMonoidHom.comp (Units.map (Algebra.lmul k L).toMonoidHom)
  have hj : Function.Injective j :=
    e.symm.injective.comp (Units.map_injective fun _ _ hxy ↦ by simpa using congrArg (· 1) hxy)
  have hj_cls (z : Lˣ) : ofEnd (Matrix.toLin' (j z : Matrix (Fin m) (Fin m) k)) =
      ofEnd (Algebra.lmul k L (z : L)) :=
    ofEnd_eq_of_apply_eq (g' := Algebra.lmul k L (z : L)) b fun x ↦ by
      have h1 : (e (j z) : Module.End k L) (b x) =
          b (Matrix.toLin' (j z : Matrix (Fin m) (Fin m) k) x) := by simp [e]
      have h2 : e (j z) = Units.map (Algebra.lmul k L).toMonoidHom z := e.apply_symm_apply _
      rw [← h1, h2, Units.coe_map]
      simp
  let H : Subgroup (GL (Fin m) k) := j.range
  let eH : Lˣ ≃* H := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let ψ : H →* ℂˣ := (θ.toUnitHom.comp (Units.map φ.toMonoidHom)).comp eH.symm.toMonoidHom
  let indF := H.indClassFunction (ClassFunction.ofCharacter (FDRep.ofLinearCharacter ψ).ρ)
  let lhsF : ClassFunction ℂ (GL (Fin m) k) :=
    toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin m)
  have hind_val :
      indF.val = H.indClassFun (ClassFunction.ofCharacter (FDRep.ofLinearCharacter ψ).ρ).val :=
    funext fun g ↦ Subgroup.indClassFunction_apply H _ g
  suffices h_eq : lhsF = indF by
    rw [congrArg Subtype.val h_eq, hind_val]
    exact H.indClassFun_mem_virtualCharacters (ClassFunction.ofCharacter_mem_virtualCharacters _)
  let : Invertible (Nat.card (GL (Fin m) k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine sub_eq_zero.mp (ClassFunction.characterPairing_nondegenerate.left (lhsF - indF) fun h ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
    θ.characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius hrank φ hj_cls h,
    ClassFunction.characterPairing_apply, hind_val,
    frobenius_reciprocity_classFunction (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr
      Nat.card_pos.ne')) (ClassFunction.ofCharacter (FDRep.ofLinearCharacter ψ).ρ) h,
    Nat.card_congr eH.symm.toEquiv]
  congr 1
  refine (Fintype.sum_equiv eH.toEquiv _ _ fun z ↦ ?_).trans (by congr!)
  rw [ClassFunction.ofCharacter_apply]
  have heHz : (eH.toEquiv z : GL (Fin m) k) = j z :=
    (congrArg Subtype.val (MulEquiv.ofBijective_apply (f := j.rangeRestrict) _ z)).trans
      (MonoidHom.coe_rangeRestrict j z)
  -- `FDRep.character` is definitionally `Representation.character` of the underlying `.ρ`.
  have hchar : Representation.character (FDRep.ofLinearCharacter ψ).ρ =
      (FDRep.ofLinearCharacter ψ).character := rfl
  rw [hchar, heHz]; simp [ψ, eH]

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
  have hI := θ.greenCuspidal_fun_mul_moebius_mem_virtualCharSubring (k := k)
  have h_approx (N : ℕ) : ∃ J ∈ virtualCharSubring k,
      ∀ c : SimilarityClass k, c.dim < N → (greenCuspidal K θ + J : HallAlgebra k) c = 0 := by
    induction N with
    | zero => exact ⟨constOne, constOne_mem_virtualCharSubring, nofun⟩
    | succ N ih =>
      obtain ⟨J, hJ, hJ_vanish⟩ := ih
      let A : HallAlgebra k := fun c ↦ greenCuspidal K θ c * moebius c
      let B : HallAlgebra k := fun c ↦ (J * constOne - J : HallAlgebra k) c * moebius c
      let E : HallAlgebra k := fun c ↦ eigenvalueSum K θ c * moebius c
      refine ⟨(A - B) * constOne, mul_mem (sub_mem hI (pointwiseMul_mem_virtualCharSubring
        (sub_mem (mul_mem hJ constOne_mem_virtualCharSubring) hJ)
        moebius_mem_virtualCharSubring)) constOne_mem_virtualCharSubring, fun c hc ↦ ?_⟩
      have h_add : greenCuspidal K θ + (A - B) * constOne = (E + (A - B)) * constOne := by
        rw [add_mul, ← greenCuspidal_eq_mul_constOne K θ (F := E) (fun _ ↦ rfl)]
      rw [h_add]
      refine mul_apply_eq_zero_of_dim_lt (m := N + 1) (n := 0) (fun a ha ↦ ?_) nofun c hc
      have h0 : ((greenCuspidal K θ + J) * (1 - constOne) ^ 1 : HallAlgebra k) a = 0 :=
        mul_apply_eq_zero_of_dim_lt hJ_vanish (one_sub_constOne_pow_apply_eq_zero 1) a ha
      rw [pow_one, mul_sub, mul_one, add_mul, greenCuspidal_mul_constOne] at h0
      simp only [sub_eq_add_neg, HallAlgebra.add_apply, HallAlgebra.neg_apply, A, B, E] at h0 ⊢
      linear_combination moebius a * h0
  rw [mem_virtualCharSubring_iff]
  intro m
  obtain ⟨J, hJ, hJ0⟩ := h_approx (m + 1)
  have heq : ((greenCuspidal K θ : HallAlgebra k).toClassFunction (Fin m)).val =
      ((-J).toClassFunction (Fin m)).val := by
    funext g
    have h0 := hJ0 (ofEnd (Matrix.toLin' (g : Matrix (Fin m) (Fin m) k))) (by simp)
    simp only [toClassFunction_apply, HallAlgebra.add_apply, HallAlgebra.neg_apply] at h0 ⊢
    linear_combination h0
  rw [heq]
  exact mem_virtualCharSubring_iff.mp (neg_mem hJ) m

/-- **Eigenvalue sums are virtual characters:** for a multiplicative character `θ : MulChar K ℂ`,
`eigenvalueSum K θ ∈ virtualCharSubring k`. -/
theorem eigenvalueSum_mem_virtualCharSubring (θ : MulChar K ℂ) :
    (eigenvalueSum K θ : HallAlgebra k) ∈ virtualCharSubring k := by
  have h : (eigenvalueSum K θ : HallAlgebra k) = -(greenCuspidal K θ * constOne) := by
    rw [greenCuspidal_mul_constOne, neg_neg]
  rw [h]
  exact neg_mem (mul_mem θ.greenCuspidal_mem_virtualCharSubring constOne_mem_virtualCharSubring)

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
