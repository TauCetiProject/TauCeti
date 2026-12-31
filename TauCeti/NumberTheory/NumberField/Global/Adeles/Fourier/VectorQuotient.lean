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
and Fourier inversion on the compact group `𝔸^ι / K^ι`: for a nontrivial continuous character `ψ` of
`𝔸` trivial on `K`, a continuous function on `𝔸^ι / K^ι` with vanishing Fourier coefficients against
all the characters `x ↦ ψ(ξ ⬝ᵥ x)`, `ξ ∈ K^ι`, is zero, and one with summable Fourier coefficients
is the sum of its Fourier series.

`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient` has the corresponding
uniqueness statement for the standard character and matrices written by their archimedean and
finite components.

## Main definitions

* `TauCeti.GlobalNumberFields.vectorQuotientChar`: the characters `x ↦ ψ(ξ ⬝ᵥ x)` of `𝔸^ι / K^ι`.

## Main results

* `TauCeti.GlobalNumberFields.continuous_vectorQuotientChar`: these characters are continuous.
* `TauCeti.GlobalNumberFields.eq_zero_of_forall_vectorQuotientChar_eq_one`,
  `TauCeti.GlobalNumberFields.vectorQuotientChar_injective`: they separate the points of
  `𝔸^ι / K^ι`, and distinct vectors `ξ` give distinct characters.
* `TauCeti.GlobalNumberFields.eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero`:
  Fourier uniqueness.
* `TauCeti.GlobalNumberFields.hasSum_quotientMean_addChar_dotProduct_mul`: Fourier inversion.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §4.1.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

private theorem addChar_dotProduct_eq_one {ψ : AddChar 𝔸[K] Circle}
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (ξ : ι → K) {x : ι → 𝔸[K]}
    (hx : x ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
    ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) = 1 := by
  obtain ⟨η, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
  rw [← RingHom.map_dotProduct, hK]

/-- The characters `x ↦ ψ (ξ ⬝ᵥ x)` of the compact group `𝔸^ι / K^ι`, indexed by the vectors `ξ`
over `K`. -/
noncomputable def vectorQuotientChar (ψ : AddChar 𝔸[K] Circle)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    AddChar (ι → K) (AddChar ((ι → 𝔸[K]) ⧸
      AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) Circle) where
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

/-- The value of `vectorQuotientChar` at the class of a vector. -/
@[simp]
theorem vectorQuotientChar_mk (ψ : AddChar 𝔸[K] Circle)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (ξ : ι → K) (x : ι → 𝔸[K]) :
    vectorQuotientChar ψ hK ξ
        (x : _ ⧸ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) =
      ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) :=
  AddChar.quotientLift_mk _ _ (fun _ ↦ addChar_dotProduct_eq_one hK ξ) x

/-- The character of `𝔸^ι / K^ι` attached to `-ξ` is `x ↦ ψ (ξ ⬝ᵥ x)⁻¹`. -/
theorem vectorQuotientChar_neg_mk (ψ : AddChar 𝔸[K] Circle)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (ξ : ι → K) (x : ι → 𝔸[K]) :
    (vectorQuotientChar ψ hK (-ξ) (x : _ ⧸ AddSubgroup.pi Set.univ fun _ : ι ↦
      AdeleRing.principalSubgroup (𝓞 K) K) : ℂ) = (ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) : ℂ)⁻¹ := by
  rw [vectorQuotientChar_mk]
  simp [dotProduct, AddChar.map_neg_eq_inv]

/-- The characters `x ↦ ψ (ξ ⬝ᵥ x)` of `𝔸^ι / K^ι` are continuous when `ψ` is. -/
theorem continuous_vectorQuotientChar {ψ : AddChar 𝔸[K] Circle} (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (ξ : ι → K) :
    Continuous (vectorQuotientChar ψ hK ξ) := by
  refine QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp ?_
  simp only [Function.comp_def, vectorQuotientChar_mk]
  exact hψ.comp (continuous_const.dotProduct continuous_id)

/-- **The characters `x ↦ ψ (ξ ⬝ᵥ x)` separate the points of `𝔸^ι / K^ι`**, for a nontrivial
continuous character `ψ` of `𝔸` trivial on `K`. -/
theorem eq_zero_of_forall_vectorQuotientChar_eq_one {ψ : AddChar 𝔸[K] Circle} (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {q : (ι → 𝔸[K]) ⧸ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K}
    (hq : ∀ ξ, vectorQuotientChar ψ hK ξ q = 1) : q = 0 := by
  classical
  induction q using QuotientAddGroup.induction_on with | H x => ?_
  have hx (i : ι) : x i ∈ Set.range (algebraMap K 𝔸[K]) := by
    refine (forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one hψ h1 hK _).1 fun ξ ↦ ?_
    have h := hq (Pi.single i ξ)
    rwa [vectorQuotientChar_mk, Function.comp_def, funext (Pi.apply_single
      (fun _ ↦ algebraMap K 𝔸[K]) (fun _ ↦ map_zero _) i ξ), single_dotProduct] at h
  choose η hη using hx
  exact (QuotientAddGroup.eq_zero_iff x).2 ((mem_pi_principalSubgroup_iff K).2 ⟨η, funext hη⟩)

/-- For a nontrivial character `ψ` of `𝔸` trivial on `K`, distinct vectors `ξ` over `K` give
distinct characters `x ↦ ψ (ξ ⬝ᵥ x)` of `𝔸^ι / K^ι`. -/
theorem vectorQuotientChar_injective {ψ : AddChar 𝔸[K] Circle} (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    Function.Injective (vectorQuotientChar (ι := ι) ψ hK) := by
  classical
  -- `AddChar.injective_iff` does not apply: its monoid structure on the characters fails to unify
  suffices ∀ ξ, vectorQuotientChar ψ hK ξ = 1 → ξ = 0 from fun ξ η h ↦ sub_eq_zero.1 <| this _ <| by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, h, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  refine fun ξ h ↦ funext fun i ↦ by_contra fun hi ↦ h1 ?_
  ext a
  -- the value at the class of the vector with the single entry `(ξ i)⁻¹ a` is `ψ a`
  have ha := vectorQuotientChar_mk ψ hK ξ (Pi.single i (algebraMap K 𝔸[K] (ξ i)⁻¹ * a))
  rw [h, dotProduct_single, Function.comp_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hi] at ha
  simp [show ψ a = 1 by simpa using ha.symm]

/-- **Fourier uniqueness on `𝔸^ι / K^ι`.** Let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`. A continuous function `F` on `𝔸^ι` invariant under `K^ι`, all of whose Fourier
coefficients `mean over x of ψ(ξ ⬝ᵥ x)⁻¹ F(x)`, for `ξ ∈ K^ι`, vanish, is zero. -/
theorem eq_zero_of_forall_quotientMean_addChar_dotProduct_smul_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {F : (ι → 𝔸[K]) → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K,
      F (x + h) = F x)
    (hmean : ∀ ξ : ι → K,
      (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean
        (fun x ↦ (ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) : ℂ)⁻¹ • F x) = 0) : F = 0 := by
  refine (vectorQuotientChar ψ hK).eq_zero_of_forall_quotientMean_addChar_smul_eq_zero
    (continuous_vectorQuotientChar hψ hK)
    (fun q hq ↦ eq_zero_of_forall_vectorQuotientChar_eq_one hψ h1 hK hq) hF hper fun ξ ↦ ?_
  rw [← hmean (-ξ)]
  congr with x
  rw [← vectorQuotientChar_neg_mk ψ hK, neg_neg]

/-- **Fourier inversion on `𝔸^ι / K^ι`.** Let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`. A continuous function `F` on `𝔸^ι` invariant under `K^ι`, whose Fourier coefficients
`mean over x of ψ(ξ ⬝ᵥ x)⁻¹ F(x)`, for `ξ ∈ K^ι`, are summable, is the sum of its Fourier series. -/
theorem hasSum_quotientMean_addChar_dotProduct_mul {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {F : (ι → 𝔸[K]) → ℂ} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K,
      F (x + h) = F x)
    (hs : Summable fun ξ : ι → K ↦
      (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean
        fun x ↦ (ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) : ℂ)⁻¹ * F x) (x : ι → 𝔸[K]) :
    HasSum (fun ξ : ι → K ↦ (ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) : ℂ) *
      (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean
        fun y ↦ (ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ y) : ℂ)⁻¹ * F y) (F x) := by
  have := (vectorQuotientChar ψ hK).hasSum_addChar_mul_quotientMean
    (continuous_vectorQuotientChar hψ hK) (vectorQuotientChar_injective h1 hK)
    (fun q hq ↦ eq_zero_of_forall_vectorQuotientChar_eq_one hψ h1 hK hq) hF hper
    (by simpa only [vectorQuotientChar_neg_mk] using hs) x
  simp only [vectorQuotientChar_neg_mk] at this
  simpa only [vectorQuotientChar_mk] using this

end TauCeti.GlobalNumberFields
