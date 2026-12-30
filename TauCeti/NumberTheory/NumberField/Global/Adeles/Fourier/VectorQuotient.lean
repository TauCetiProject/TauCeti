/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Vector
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Analysis.Fourier.CompactAbelian

/-!
# Fourier analysis on adelic vectors modulo rational vectors

Let `K` be a number field with adeles `𝔸` and `ι` a finite type. This file proves Fourier uniqueness
on the compact group `𝔸^ι / K^ι`: for a nontrivial continuous character `ψ` of `𝔸` trivial on `K`, a
continuous function on `𝔸^ι / K^ι` with vanishing Fourier coefficients against all the characters
`x ↦ ψ(ξ ⬝ᵥ x)`, `ξ ∈ K^ι`, is zero.

`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient` has the corresponding
uniqueness statement for the standard character and matrices written by their archimedean and
finite components.

## Main results

* `TauCeti.GlobalNumberFields.eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero`:
  Fourier uniqueness.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §4.1.
-/

public section

open Matrix NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

private theorem addChar_dotProduct_eq_one {ψ : AddChar 𝔸[K] Circle}
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (ξ : ι → K) {x : ι → 𝔸[K]}
    (hx : x ∈ principalVectorSubgroup K ι) : ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) = 1 := by
  obtain ⟨η, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
  rw [← RingHom.map_dotProduct, hK]

/-- The characters `x ↦ ψ (ξ ⬝ᵥ x)` of the compact group `𝔸^ι / K^ι`, indexed by the vectors `ξ`
over `K`. -/
private noncomputable def vectorQuotientChar (ψ : AddChar 𝔸[K] Circle)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    AddChar (ι → K) (AddChar ((ι → 𝔸[K]) ⧸ principalVectorSubgroup K ι) Circle) where
  toFun ξ := (ψ.compAddMonoidHom
    (dotProductBilin 𝔸[K] 𝔸[K] (algebraMap K 𝔸[K] ∘ ξ)).toAddMonoidHom).quotientLift _
      fun _ ↦ addChar_dotProduct_eq_one hK ξ
  map_zero_eq_one' := by
    refine DFunLike.ext _ _ fun q ↦ ?_
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    simp [AddChar.quotientLift_mk, Function.comp_def]
  map_add_eq_mul' ξ η := by
    refine DFunLike.ext _ _ fun q ↦ ?_
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    simp [AddChar.quotientLift_mk, Function.comp_def, dotProduct, add_mul,
      Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem vectorQuotientChar_mk (ψ : AddChar 𝔸[K] Circle)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (ξ : ι → K) (x : ι → 𝔸[K]) :
    vectorQuotientChar ψ hK ξ (x : _ ⧸ principalVectorSubgroup K ι) =
      ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) :=
  AddChar.quotientLift_mk _ _ (fun _ ↦ addChar_dotProduct_eq_one hK ξ) x

/-- **Fourier uniqueness on `𝔸^ι / K^ι`.** Let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`. A continuous function `F` on `𝔸^ι` invariant under `K^ι`, all of whose Fourier
coefficients `mean over x of ψ(ξ ⬝ᵥ x)⁻¹ F(x)`, for `ξ ∈ K^ι`, vanish, is zero. -/
theorem eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {F : (ι → 𝔸[K]) → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ principalVectorSubgroup K ι, F (x + h) = F x)
    (hmean : ∀ ξ : ι → K, (principalVectorSubgroup K ι).quotientMean
      (fun x ↦ (ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) : ℂ)⁻¹ • F x) = 0) : F = 0 := by
  set H := principalVectorSubgroup K ι
  let : MeasurableSpace (_ ⧸ H) := borel _
  have : BorelSpace (_ ⧸ H) := ⟨rfl⟩
  let χ := vectorQuotientChar (ι := ι) ψ hK
  have hχ : ∀ ξ (x : ι → 𝔸[K]), χ ξ (x : _ ⧸ H) = ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) :=
    vectorQuotientChar_mk ψ hK
  have hχc (ξ : ι → K) : Continuous (χ ξ) := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp ?_
    simp only [Function.comp_def, hχ]
    exact hψ.comp (continuous_const.dotProduct continuous_id)
  have hsep (q : _ ⧸ H) (hq : ∀ ξ, χ ξ q = 1) : q = 0 := by
    classical
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    refine (QuotientAddGroup.eq_zero_iff x).mpr fun i _ ↦
      (forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one hψ h1 hK (x i)).1 fun ξ ↦ ?_
    have h := hq (Pi.single i ξ)
    rwa [hχ, Function.comp_def, funext (Pi.apply_single (fun _ ↦ algebraMap K 𝔸[K])
      (fun _ ↦ map_zero _) i ξ), single_dotProduct] at h
  have hzero : QuotientAddGroup.liftPeriodic H F hper = 0 :=
    AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero χ (addHaarMeasure ⊤) hχc hsep
      (QuotientAddGroup.continuous_liftPeriodic hF hper) fun ξ _ ↦ by
      rw [← hmean (-ξ), AddSubgroup.quotientMean_eq_integral_lift H (addHaarMeasure ⊤)]
      · congr with q
        induction q using QuotientAddGroup.induction_on with | H x => ?_
        rw [hχ, QuotientAddGroup.liftPeriodic_mk, QuotientAddGroup.liftPeriodic_mk]
        simp [dotProduct, AddChar.map_neg_eq_inv]
      · intro x h hh
        rw [dotProduct_add, AddChar.map_add_eq_mul, addChar_dotProduct_eq_one hK _ hh, mul_one,
          hper x h hh]
  funext x
  simpa using congrFun hzero (x : _ ⧸ H)

end TauCeti.GlobalNumberFields
