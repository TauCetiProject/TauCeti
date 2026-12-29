/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Analysis.Fourier.CompactAbelian
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini

/-!
# Fourier analysis on adelic vectors modulo rational vectors

Let `K` be a number field with adeles `𝔸` and `ι` a finite type. The quotient `𝔸^ι / K^ι` is a
compact group. This file computes means over it as averages over the fundamental domain
`(F × Ô)^ι`, shows that they are unchanged by a linear change of variables in `GL_ι(K)`, and proves
Fourier uniqueness: for a nontrivial continuous character `ψ` of `𝔸` trivial on `K`, a continuous
function on `𝔸^ι / K^ι` with vanishing Fourier coefficients against all the characters
`x ↦ ψ(ξ ⬝ᵥ x)`, `ξ ∈ K^ι`, is zero.

`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient` has the corresponding
uniqueness statement for the standard character and matrices written by their archimedean and
finite components.

## Main definitions

* `TauCeti.GlobalNumberFields.principalVectorSubgroup`: the subgroup `K^ι` of `𝔸^ι`.

## Main results

* `TauCeti.GlobalNumberFields.compactSpace_quotient_principalVectorSubgroup`: `𝔸^ι / K^ι` is
  compact.
* `TauCeti.GlobalNumberFields.quotientMean_principalVectorSubgroup_eq_setAverage`: means over
  `𝔸^ι / K^ι` are averages over `(F × Ô)^ι`.
* `TauCeti.GlobalNumberFields.quotientMean_comp_map_mulVec`: change of variables by `GL_ι(K)`.
* `TauCeti.GlobalNumberFields.eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero`:
  Fourier uniqueness.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §4.1.
-/

public section

open Matrix NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (ι : Type*)

/-- The vectors `K^ι` over `K` as an additive subgroup of the adelic vectors `𝔸^ι`. -/
noncomputable abbrev principalVectorSubgroup : AddSubgroup (ι → 𝔸[K]) :=
  AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K

/-- The quotient of the adelic vectors by the vectors over `K` is compact. -/
instance compactSpace_quotient_principalVectorSubgroup :
    CompactSpace ((ι → 𝔸[K]) ⧸ principalVectorSubgroup K ι) := by
  refine QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ
    (isCompact_univ_pi fun _ : ι ↦ isCompact_closure_adeleFundamentalDomain K)
    (Set.eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨ξ, hξ, -⟩ := existsUnique_sub_algebraMap_mem_pi_adeleFundamentalDomain K x
  exact Set.mem_add.mpr ⟨_, fun i hi ↦ subset_closure (hξ i hi), _,
    (mem_pi_principalSubgroup_iff K).2 ⟨ξ, rfl⟩, funext fun i ↦ sub_add_cancel _ _⟩

variable {K ι}

/-- The mean over `𝔸^ι / K^ι` of a continuous function invariant under `K^ι` is its average over the
fundamental domain `(F × Ô)^ι`, for any Haar measure. -/
theorem quotientMean_principalVectorSubgroup_eq_setAverage [Finite ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (ι → 𝔸[K])) [μ.IsAddHaarMeasure]
    {F : (ι → 𝔸[K]) → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ principalVectorSubgroup K ι, F (x + h) = F x) :
    (principalVectorSubgroup K ι).quotientMean F =
      ⨍ x in Set.univ.pi fun _ ↦ adeleFundamentalDomain K, F x ∂μ :=
  AddSubgroup.quotientMean_eq_setAverage _ μ
    (isAddFundamentalDomain_pi_adeleFundamentalDomain K μ) hper hF

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E]

/-- **Change of variables by a rational matrix.** For `γ ∈ GL_ι(K)` and a function `F` on `𝔸^ι`
invariant under `K^ι`, the mean over `𝔸^ι / K^ι` of `x ↦ F (γ x)` is the mean of `F`. -/
theorem quotientMean_comp_map_mulVec [NormedSpace ℝ E] [DecidableEq ι] (γ : GL ι K)
    {F : (ι → 𝔸[K]) → E} (hper : ∀ x, ∀ h ∈ principalVectorSubgroup K ι, F (x + h) = F x) :
    (principalVectorSubgroup K ι).quotientMean
        (fun x ↦ F ((γ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x)) =
      (principalVectorSubgroup K ι).quotientMean F := by
  have hmem (δ : GL ι K) {x : ι → 𝔸[K]} (hx : x ∈ principalVectorSubgroup K ι) :
      (δ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x ∈ principalVectorSubgroup K ι := by
    obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
    exact (mem_pi_principalSubgroup_iff K).2
      ⟨(δ : Matrix ι ι K) *ᵥ ξ, funext fun i ↦ RingHom.map_mulVec (algebraMap K 𝔸[K]) _ _ i⟩
  let e : (ι → 𝔸[K]) ≃ₜ+ (ι → 𝔸[K]) :=
    { toFun x := (γ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x
      invFun x := ((γ⁻¹ : GL ι K) : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x
      left_inv x := by simp [mulVec_mulVec, ← Matrix.map_mul]
      right_inv x := by simp [mulVec_mulVec, ← Matrix.map_mul]
      map_add' := mulVec_add _
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  refine AddSubgroup.quotientMean_comp_continuousAddEquiv _ _ e (le_antisymm ?_ fun x hx ↦ ?_) hper
  · rintro _ ⟨x, hx, rfl⟩
    exact hmem γ hx
  · exact ⟨e.symm x, hmem γ⁻¹ hx, e.apply_symm_apply x⟩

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
theorem eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero [NormedSpace ℂ E]
    [CompleteSpace E] {ψ : AddChar 𝔸[K] Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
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
