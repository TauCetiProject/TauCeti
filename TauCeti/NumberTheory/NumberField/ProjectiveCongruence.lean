/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ComplexTrace
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Torsion in projective principal congruence subgroups

If an integral matrix `A` of determinant one reduces to the identity modulo `I`, then
`det (1 - A) = 2 - tr A` lies in `I²`. If its projective class is nontrivial of finite order,
every complex embedding sends this determinant into the open real interval `(0, 4)`.
The determinant bound `Matrix.det_mem_pow_card` and the strict conjugate norm bound
`NumberField.RingOfIntegers.abs_norm_mem_Ioo_pow` then give `0 < N(I) < 2 ^ [K : ℚ]`.

Over a quadratic field this leaves only the ideal norms `1`, `2`, and `3`. Since the absolute
norm of an ideal belongs to the ideal, the image of the principal congruence subgroup in
`PSL(2, 𝓞 K)` is torsion-free whenever the level contains neither `2` nor `3`. The same holds
for its complex projective image under any embedding of `K` into `ℂ`.
-/

public section

open NumberField TauCeti.SpecialLinear
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {K : Type*} [Field K] [NumberField K]

/-- All complex embeddings send the trace defect `2 - tr A` of a lift of nontrivial projective
torsion into `(0, 4)`. Its absolute field norm is consequently positive and less than
`4 ^ [K : ℚ]`. -/
theorem natAbs_norm_two_sub_trace_mem_Ioo_of_isOfFinOrder_mk (A : SL(2, 𝓞 K))
    (hfin : IsOfFinOrder (A : PSL(2, 𝓞 K))) (hne : (A : PSL(2, 𝓞 K)) ≠ 1) :
    (Algebra.norm ℤ (2 - A.val.trace)).natAbs ∈ Set.Ioo 0 (4 ^ Module.finrank ℚ K) := by
  let x : 𝓞 K := 2 - A.val.trace
  have hx (σ : K →+* ℂ) : ‖σ (x : K)‖ ∈ Set.Ioo 0 4 := by
    let f := σ.comp (algebraMap (𝓞 K) K)
    have hf := projectiveMap_injective 2 (f := f) (σ.injective.comp RingOfIntegers.coe_injective)
    have hσ := (projectiveMap 2 f).isOfFinOrder hfin
    have hσ' := (map_ne_one_iff (projectiveMap 2 f) hf).2 hne
    rw [projectiveMap_mk] at hσ hσ'
    obtain ⟨t, ht, he⟩ := hσ.trace_mem_image_ofReal_Ioo hσ'
    rw [map_apply_coe, ← AddMonoidHom.map_trace] at he
    have he' : σ (x : K) = ((2 - t : ℝ) : ℂ) := by
      simp only [f, RingHom.comp_apply] at he
      rw [RingOfIntegers.coe_eq_algebraMap]
      simp only [x, map_sub, map_ofNat, Complex.ofReal_sub, Complex.ofReal_ofNat]
      exact congrArg ((2 : ℂ) - ·) he.symm
    have ht' : 2 - t ∈ Set.Ioo 0 4 := by
      rw [Set.sub_mem_Ioo_iff_right]
      norm_num at ht ⊢
      exact ht
    rwa [he', Complex.norm_of_nonneg ht'.1.le]
  have hnorm := RingOfIntegers.abs_norm_mem_Ioo_pow x hx
  rw [Set.mem_Ioo, ← Int.cast_abs, Int.abs_eq_natAbs] at hnorm
  exact ⟨by exact_mod_cast hnorm.1, by exact_mod_cast hnorm.2⟩

end Matrix.SpecialLinearGroup

namespace Ideal

open Matrix.SpecialLinearGroup

variable {K : Type*} [Field K] [NumberField K]

/-- A nonidentity torsion class represented by a matrix congruent to the identity modulo `I`
forces the absolute ideal norm of `I` to lie strictly between zero and `2 ^ [K : ℚ]`. -/
theorem absNorm_mem_Ioo_of_isOfFinOrder_mk (I : Ideal (𝓞 K)) {A : SL(2, 𝓞 K)}
    (hA : A ∈ (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker)
    (hfin : IsOfFinOrder (A : PSL(2, 𝓞 K)))
    (hne : (A : PSL(2, 𝓞 K)) ≠ 1) :
    I.absNorm ∈ Set.Ioo 0 (2 ^ Module.finrank ℚ K) := by
  have hentries (i j : Fin 2) : (1 - A.val) i j ∈ I := by
    rw [Matrix.sub_apply, ← neg_sub]
    exact I.neg_mem (mem_ker_map_quotientMk_iff.mp hA i j)
  have hdet := (1 - A.val).det_mem_pow_card hentries
  simp only [Matrix.det_one_sub_eq_two_sub_trace_of_det_eq_one A.det_coe, Fintype.card_fin] at hdet
  have hd := Ideal.absNorm_dvd_norm_of_mem hdet
  rw [map_pow] at hd
  have hd' := Int.natCast_dvd.mp hd
  have ht := A.natAbs_norm_two_sub_trace_mem_Ioo_of_isOfFinOrder_mk hfin hne
  refine ⟨Nat.pos_of_dvd_of_pos ((dvd_pow_self _ two_ne_zero).trans hd') ht.1, ?_⟩
  have hlt := (Nat.le_of_dvd ht.1 hd').trans_lt ht.2
  apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
  simpa only [pow_right_comm (2 : ℕ) _ 2, Nat.reducePow] using hlt

end Ideal

namespace TauCeti.SpecialLinearGroup

open Matrix.SpecialLinearGroup

variable {K : Type*} [Field K] [NumberField K]

/-- The integral projective image of the principal congruence subgroup is torsion-free at
level zero or when the absolute level norm is at least `2 ^ [K : ℚ]`. -/
theorem isMulTorsionFree_projectiveImage_principalCongruence_of_absNorm
    {I : Ideal (𝓞 K)} (hI : I.absNorm = 0 ∨ 2 ^ Module.finrank ℚ K ≤ I.absNorm) :
    IsMulTorsionFree ((map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map
      (QuotientGroup.mk' (Subgroup.center SL(2, 𝓞 K)))) := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  rintro ⟨g, hg⟩ hne hfin
  have ht : IsOfFinOrder g := Submonoid.isOfFinOrder_coe.2 hfin
  have hg' : g ≠ 1 := OneMemClass.coe_eq_one.not.mpr hne
  obtain ⟨A, hA, rfl⟩ := hg
  simp only [QuotientGroup.mk'_apply] at ht hg'
  obtain ⟨hpos, hlt⟩ := I.absNorm_mem_Ioo_of_isOfFinOrder_mk hA ht hg'
  exact hI.elim hpos.ne' (not_le.mpr hlt)

private theorem absNorm_eq_zero_or_pow_finrank_le_of_finrank_le_two
    (hK : Module.finrank ℚ K ≤ 2) {I : Ideal (𝓞 K)} (h₂ : (2 : 𝓞 K) ∉ I) (h₃ : (3 : 𝓞 K) ∉ I) :
    I.absNorm = 0 ∨ 2 ^ Module.finrank ℚ K ≤ I.absNorm := by
  by_cases hzero : I.absNorm = 0
  · exact Or.inl hzero
  right
  by_contra! hlt
  have hpos := Nat.pos_of_ne_zero hzero
  have hb : I.absNorm < 4 := hlt.trans_le (Nat.pow_le_pow_right (by decide) hK)
  have hm := I.absNorm_mem
  interval_cases h : I.absNorm
  · exact h₂ (by simp [Ideal.absNorm_eq_one_iff.mp h])
  · exact h₂ (by simpa [h] using hm)
  · exact h₃ (by simpa [h] using hm)

/-- Over any number field of degree at most two, the integral projective image of the principal
congruence subgroup is torsion-free if the level contains neither `2` nor `3`. -/
theorem isMulTorsionFree_projectiveImage_principalCongruence_of_finrank_le_two
    (hK : Module.finrank ℚ K ≤ 2) {I : Ideal (𝓞 K)} (h₂ : (2 : 𝓞 K) ∉ I) (h₃ : (3 : 𝓞 K) ∉ I) :
    IsMulTorsionFree ((map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map
      (QuotientGroup.mk' (Subgroup.center SL(2, 𝓞 K)))) :=
  isMulTorsionFree_projectiveImage_principalCongruence_of_absNorm
    (absNorm_eq_zero_or_pow_finrank_le_of_finrank_le_two hK h₂ h₃)

/-- The complex projective image of the principal congruence subgroup is torsion-free at
level zero or when the absolute level norm is at least `2 ^ [K : ℚ]`. -/
theorem isMulTorsionFree_complexProjectiveImage_principalCongruence_of_absNorm (ι : K →+* ℂ)
    {I : Ideal (𝓞 K)} (hI : I.absNorm = 0 ∨ 2 ^ Module.finrank ℚ K ≤ I.absNorm) :
    IsMulTorsionFree (((map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map
      (QuotientGroup.mk' (Subgroup.center SL(2, 𝓞 K)))).map
        (projectiveMap 2 (ι.comp (algebraMap (𝓞 K) K)))) := by
  have := isMulTorsionFree_projectiveImage_principalCongruence_of_absNorm hI
  have hf := projectiveMap_injective 2 (f := ι.comp (algebraMap (𝓞 K) K))
    (ι.injective.comp RingOfIntegers.coe_injective)
  let e := Subgroup.equivMapOfInjective ((map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map
    (QuotientGroup.mk' (Subgroup.center SL(2, 𝓞 K)))) _ hf
  exact e.symm.injective.isMulTorsionFree e.symm.toMonoidHom

/-- Over any number field of degree at most two, the complex projective image of the principal
congruence subgroup is torsion-free if the level contains neither `2` nor `3`. -/
theorem isMulTorsionFree_complexProjectiveImage_principalCongruence_of_finrank_le_two (ι : K →+* ℂ)
    (hK : Module.finrank ℚ K ≤ 2) {I : Ideal (𝓞 K)} (h₂ : (2 : 𝓞 K) ∉ I) (h₃ : (3 : 𝓞 K) ∉ I) :
    IsMulTorsionFree (((map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map
      (QuotientGroup.mk' (Subgroup.center SL(2, 𝓞 K)))).map
        (projectiveMap 2 (ι.comp (algebraMap (𝓞 K) K)))) :=
  isMulTorsionFree_complexProjectiveImage_principalCongruence_of_absNorm ι
    (absNorm_eq_zero_or_pow_finrank_le_of_finrank_le_two hK h₂ h₃)

end TauCeti.SpecialLinearGroup
