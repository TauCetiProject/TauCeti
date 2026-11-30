/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Subspace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace

/-!
# Rational frequencies on adelic subspace quotients

The standard adelic character applied to a rational linear functional descends to the adelic
points of a rational subspace modulo its rational points. Two frequencies give the same
character exactly when their restrictions to the rational subspace agree. Thus averaging a
character expansion against the inverse of a prescribed character keeps just the terms with
that restricted frequency, even when it occurs infinitely often.

This is the orthogonality step of the Fourier expansion along the centre of a unipotent radical:
the matrix trace pairing labels theta terms by their Gram matrices. See P. Walls,
*The theta correspondence, periods of automorphic forms and special values of standard
L-functions*, Proposition 2.1.1, and `New.Space.Splitting.centreCoeff_integral_eq_tsum`
in `grh/src/Lib/Weil/Periods/DescentVanishing.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open NumberField MeasureTheory TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace Submodule

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- A frequency `a` defines the character `x ↦ ψ(∑ i, a i * x i)` on the adelic quotient of
`Z`. The coefficients are rational over `K`, so diagonal rational points map to `1`. -/
noncomputable def adelicQuotientAddChar (Z : Submodule K (ι → K)) :
    (ι → K) →+ AddChar (Z.adelicPoints ⧸ Z.rationalPoints) Circle where
  toFun a := AddChar.toAddMonoidHomEquiv.symm <|
    QuotientAddGroup.lift Z.rationalPoints
      ((adeleAddChar K).toAddMonoidHom.comp
        ((dotProductBilin 𝔸[K] 𝔸[K] (fun i ↦ algebraMap K 𝔸[K] (a i))).toAddMonoidHom.comp
          Z.adelicPoints.subtype.toAddMonoidHom)) (by
      intro x hx
      obtain ⟨z, _, hz⟩ := mem_rationalPoints_iff.mp hx
      -- The additive homomorphism takes its values in `Additive Circle`.
      change Additive.ofMul (adeleAddChar K (dotProduct _ x.val)) = Additive.ofMul 1
      rw [← hz]
      exact (congrArg (Additive.ofMul ∘ adeleAddChar K)
        (RingHom.map_dotProduct (algebraMap K 𝔸[K]) a z).symm).trans
          (congrArg Additive.ofMul (adeleAddChar_algebraMap _)))
  map_zero' := by
    apply AddChar.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective Z.rationalPoints q
    simp [dotProduct]
  map_add' a b := by
    apply AddChar.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective Z.rationalPoints q
    simp [dotProduct, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- On representatives, the descended character is the standard character of the dot product. -/
@[simp]
theorem adelicQuotientAddChar_mk (Z : Submodule K (ι → K)) (a : ι → K) (x : Z.adelicPoints) :
    Z.adelicQuotientAddChar a (x : Z.adelicPoints ⧸ Z.rationalPoints) =
      adeleAddChar K (dotProduct (fun i ↦ algebraMap K 𝔸[K] (a i)) x.val) := (rfl)

/-- The descended character is continuous. -/
@[fun_prop]
theorem continuous_adelicQuotientAddChar (Z : Submodule K (ι → K)) (a : ι → K) :
    Continuous (Z.adelicQuotientAddChar a) := by
  apply (QuotientAddGroup.isQuotientMap_mk Z.rationalPoints).continuous_iff.mpr
  simp only [Function.comp_def, adelicQuotientAddChar_mk]
  exact continuous_adeleAddChar.comp <| continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal)

/-- The character is trivial precisely when its rational frequency annihilates `Z`. -/
theorem adelicQuotientAddChar_eq_zero_iff (Z : Submodule K (ι → K)) (a : ι → K) :
    Z.adelicQuotientAddChar a = 0 ↔ ∀ z ∈ Z, dotProduct a z = 0 := by
  rw [AddChar.eq_zero_iff]
  let L := dotProductBilin 𝔸[K] 𝔸[K] (fun i ↦ algebraMap K 𝔸[K] (a i))
  constructor
  · intro h z hz
    by_contra hne
    let v : ι → 𝔸[K] := fun i ↦ algebraMap K 𝔸[K] (z i)
    have hv : v ∈ Z.adelicPoints := algebraMap_comp_mem_adelicPoints hz
    have hL : L v = algebraMap K 𝔸[K] (dotProduct a z) :=
      (RingHom.map_dotProduct (algebraMap K 𝔸[K]) a z).symm
    have hne' : L v ≠ 0 := by
      rw [hL]
      exact (map_ne_zero_iff _ (AdeleRing.algebraMap_injective (𝓞 K) K)).2 hne
    refine (isPrimitive_adeleAddChar hne') (AddChar.eq_one_iff.mpr fun y ↦ ?_)
    let x : Z.adelicPoints := ⟨y • v, Z.adelicPoints.smul_mem y hv⟩
    rw [AddChar.mulShift_apply, mul_comm, ← smul_eq_mul, ← map_smul]
    exact h (QuotientAddGroup.mk' _ x)
  · intro h q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective Z.rationalPoints q
    have hL : Z.adelicPoints ≤ L.ker := adelicPoints_le_iff.mpr fun z hz ↦
      LinearMap.mem_ker.mpr ((RingHom.map_dotProduct (algebraMap K 𝔸[K]) a z).symm.trans
        (by rw [h z hz, map_zero]))
    rw [QuotientAddGroup.mk'_apply, adelicQuotientAddChar_mk]
    exact (congrArg (adeleAddChar K) (LinearMap.mem_ker.mp (hL x.property))).trans
      (AddChar.map_zero_eq_one _)

section Integration

variable (Z : Submodule K (ι → K))
variable [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]

open Classical in
/-- The mean of a rational-frequency character against a translation-invariant probability
measure is `1` if the frequency vanishes on `Z`, and `0` otherwise. -/
theorem integral_adelicQuotientAddChar [MeasurableAdd (Z.adelicPoints ⧸ Z.rationalPoints)]
    (μ : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (a : ι → K) :
    ∫ x, (Z.adelicQuotientAddChar a x : ℂ) ∂μ =
      if ∀ z ∈ Z, dotProduct a z = 0 then 1 else 0 := by
  classical
  by_cases h : ∀ z ∈ Z, dotProduct a z = 0
  · rw [ite_eq_left h, (Z.adelicQuotientAddChar_eq_zero_iff a).mpr h]
    simp
  · rw [ite_eq_right h]
    obtain ⟨y, hy⟩ := AddChar.ne_zero_iff.mp
      (mt (Z.adelicQuotientAddChar_eq_zero_iff a).mp h)
    exact TauCeti.integral_eq_zero_of_add_left_eq_smul (μ := μ)
      (c := (Z.adelicQuotientAddChar a y : ℂ)) (fun he ↦ hy (Subtype.ext he))
      (fun x ↦ by rw [smul_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul])

variable [BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints)]

/-- Averaging a character expansion against the conjugate of the character at frequency `a`
retains precisely the terms whose frequencies agree with `a` on `Z`. Absolute summability of
the coefficients allows the various terms at one frequency to be summed without any requirement
that the frequency map be injective. -/
theorem integral_tsum_adelicQuotientAddChar_mul_conj
    (μ : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] {I : Type*} [Countable I] (freq : I → ι → K) (a : ι → K)
    (c : I → ℂ) (hc : Summable fun i ↦ ‖c i‖) :
    ∫ x, (∑' i, c i * (Z.adelicQuotientAddChar (freq i) x : ℂ)) *
        star (Z.adelicQuotientAddChar a x : ℂ) ∂μ =
      ∑' i : {i // ∀ z ∈ Z, dotProduct (freq i) z = dotProduct a z}, c i := by
  classical
  let g (i : I) (x : Z.adelicPoints ⧸ Z.rationalPoints) :=
    c i * (Z.adelicQuotientAddChar (freq i - a) x : ℂ)
  have hnorm (i : I) (x : Z.adelicPoints ⧸ Z.rationalPoints) : ‖g i x‖ = ‖c i‖ := by
    simp [g]
  have hg (i : I) : Integrable (g i) μ := by
    have hcont : Continuous (g i) := continuous_const.mul (continuous_subtypeVal.comp
      (Z.continuous_adelicQuotientAddChar (freq i - a)))
    exact Integrable.of_bound hcont.aestronglyMeasurable ‖c i‖
      (Filter.Eventually.of_forall fun x ↦ (hnorm i x).le)
  have hsum : Summable fun i ↦ ∫ x, ‖g i x‖ ∂μ := by simp [hnorm, hc]
  have hpoint (x : Z.adelicPoints ⧸ Z.rationalPoints) :
      (∑' i, c i * (Z.adelicQuotientAddChar (freq i) x : ℂ)) *
        star (Z.adelicQuotientAddChar a x : ℂ) = ∑' i, g i x := by
    rw [← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    simp only [g, map_sub, AddChar.sub_apply, AddChar.map_neg_eq_inv, Circle.coe_mul,
      Circle.coe_inv_eq_conj, mul_assoc]
    rfl
  simp_rw [hpoint]
  let s : Set I := {i | ∀ z ∈ Z, dotProduct (freq i) z = dotProduct a z}
  rw [← integral_tsum_of_summable_integral_norm hg hsum]
  refine (tsum_congr fun i ↦ ?_).trans (tsum_subtype s c).symm
  dsimp only [g]
  rw [integral_const_mul, Z.integral_adelicQuotientAddChar]
  have hi : (∀ z ∈ Z, dotProduct (freq i - a) z = 0) ↔ i ∈ s := by
    simp [s, sub_eq_zero]
  by_cases h : i ∈ s
  · rw [ite_eq_left (hi.mpr h), mul_one, Set.indicator_of_mem h]
  · rw [ite_eq_right (mt hi.mp h), mul_zero, Set.indicator_of_notMem h]

end Integration

end Submodule
