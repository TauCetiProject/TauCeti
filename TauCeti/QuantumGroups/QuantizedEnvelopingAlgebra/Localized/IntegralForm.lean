/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing.Laurent
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.Triangular
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ScalarExtension
public import TauCeti.Algebra.TensorProduct.Subalgebra
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Group.Units.Hom

/-!
# Localization of Lusztig's integral form

Inside the quantized enveloping algebra over a field under
`R = ℤ[v, v⁻¹, (vⁿ − 1)⁻¹ : n > 0]`, compare two subalgebras.
Lusztig's form over `A = ℤ[v, v⁻¹]` includes divided powers and two families of toral
binomials among its generators. The form over `R` uses only `Eᵢ`, `Fᵢ` and `K_y`.

The inclusion of the former into the latter induces `integralFormLocalizationEquiv`,
an isomorphism of the scalar extension of the first form with the second. In particular,
over the rational function field this identifies the localization of the integral form
used for arbitrary specializations with the form whose triangular decomposition is
available over `R`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*,
  arXiv:1506.00826, §3, for the localized coefficient ring and integral form.
-/

public section

noncomputable section

open LaurentPolynomial TensorProduct TauCeti.SerreCoefficientRing

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (K : Type*) [Field K]

local notation "𝓐" => ℤ[T;T⁻¹]
local notation "𝓡" => SerreCoefficientRing
local notation "v" => algebraMap SerreCoefficientRing K (parameter : SerreCoefficientRing)

section Denominators

variable [Algebra 𝓡 K]

/-- The toral part over the localized coefficient ring contains all binomials taken at
natural powers of `v`, for every torus index and integral shift. -/
theorem toralBinomial_mem_localizedFormTorus (d : ℕ) (y : Y) (c : ℤ) (n : ℕ) :
    toralBinomial D v (v ^ d) y c n ∈ localizedFormTorus D K := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain rfl | hd := Nat.eq_zero_or_pos d
    · rw [toralBinomial_eq_zero_of_lt D _ n.succ_pos (by simp)]
      exact zero_mem _
    have hnum (a : ℤ) (z : Y) : (v ^ d) ^ a • k D v z ∈ localizedFormTorus D K := by
      rw [← zpow_natCast, ← zpow_mul, ← map_units_zpow, algebraMap_smul]
      exact Subalgebra.smul_mem _ (k_mem_localizedFormTorus D K z) _
    have hden : ((v ^ d) ^ ((n : ℤ) + 1) - (v ^ d) ^ (-((n : ℤ) + 1)))⁻¹ =
        algebraMap 𝓡 K
          ((isUnit_parameter_pow_sub_inv (Nat.mul_pos hd (Nat.succ_pos n))).unit⁻¹ : 𝓡ˣ) := by
      rw [algebraMap_inv_parameter_pow_sub_inv (Nat.mul_pos hd (Nat.succ_pos n)),
        zpow_neg, ← Nat.cast_succ, zpow_natCast, pow_mul]
    rw [toralBinomial_succ, hden, algebraMap_smul]
    exact Subalgebra.mul_mem _ ih (Subalgebra.smul_mem _
      (Subalgebra.sub_mem _ (hnum _ _) (hnum _ _)) _)

end Denominators

variable [Algebra 𝓐 K] [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K]

local notation "φ" => mapAlg (D := D) (K := K) (L := K) (q := laurentParameter K)
  (Eq.symm (algebraMap_parameter_eq_laurentParameter K))

/-- The Serre and Laurent actions on the ambient algebra agree through the field. -/
instance (q : K) : IsScalarTower 𝓐 𝓡 (QuantizedEnvelopingAlgebra D q) :=
  IsScalarTower.to₁₂₄ 𝓐 𝓡 K _

/-- Every element of the integral form belongs to the localized form under the
identification of the two parameters. -/
theorem mapAlg_mem_localizedForm {x : QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : x ∈ integralForm D K) : φ x ∈ localizedForm D K := by
  have ht (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
      φ (toralBinomial D (laurentParameter K) (laurentParameter K ^ d) y c m) ∈
        localizedForm D K := by
    rw [mapAlg_apply, mapRingHom_toralBinomial, Algebra.algebraMap_self_apply,
      ← algebraMap_parameter_eq_laurentParameter K]
    exact localizedFormTorus_le_localizedForm D K
      (toralBinomial_mem_localizedFormTorus D K d y c m)
  refine integralForm_le D K
    (S := ((localizedForm D K).restrictScalars 𝓐).comap ((φ).restrictScalars 𝓐))
    ((integralFormGenerators_subset_iff D K).mpr ?_) hx
  simp only [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
    AlgHom.restrictScalars_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i m
    rw [mapAlg_apply, mapRingHom_quantumDividedPower, Algebra.algebraMap_self_apply,
      mapRingHom_e, ← algebraMap_parameter_eq_laurentParameter K]
    exact ((localizedForm D K).toSubmodule.quantumDividedPower_mem_iff
      (K := K) (D.symmetrizer_pos i) _ m).mpr (pow_mem (e_mem_localizedForm D K i) m)
  · intro i m
    rw [mapAlg_apply, mapRingHom_quantumDividedPower, Algebra.algebraMap_self_apply,
      mapRingHom_f, ← algebraMap_parameter_eq_laurentParameter K]
    exact ((localizedForm D K).toSubmodule.quantumDividedPower_mem_iff
      (K := K) (D.symmetrizer_pos i) _ m).mpr (pow_mem (f_mem_localizedForm D K i) m)
  · intro y; simp
  · intro i m
    rw [simpleToralBinomial_def]
    exact ht (D.symmetrizer i) _ _ _
  · intro y c m; simpa only [pow_one] using ht 1 y c m

/-! ### The inclusion and its scalar extension -/

/-- The inclusion of Lusztig's integral form into the localized form, over the Laurent ring. -/
def integralFormToLocalizedForm : integralForm D K →ₐ[𝓐] localizedForm D K :=
  (((φ).restrictScalars 𝓐).comp (integralForm D K).val).codRestrict
    ((localizedForm D K).restrictScalars 𝓐) fun x => mapAlg_mem_localizedForm D K x.property

@[simp]
theorem coe_integralFormToLocalizedForm (x : integralForm D K) :
    (integralFormToLocalizedForm D K x : QuantizedEnvelopingAlgebra D v) = φ x := (rfl)

@[simp]
theorem integralFormToLocalizedForm_quantumDividedPower_e_one (i : ι) :
    integralFormToLocalizedForm D K ⟨_, quantumDividedPower_e_mem_integralForm i 1⟩ =
      ⟨_, e_mem_localizedForm D K i⟩ := by
  apply Subtype.ext
  have hq := (isGenericQuantumParameter_laurentParameter_of_tower K).pow (D.symmetrizer_pos i)
  simp [quantumDividedPower_one hq.sub_inv_ne_zero]

@[simp]
theorem integralFormToLocalizedForm_quantumDividedPower_f_one (i : ι) :
    integralFormToLocalizedForm D K ⟨_, quantumDividedPower_f_mem_integralForm i 1⟩ =
      ⟨_, f_mem_localizedForm D K i⟩ := by
  apply Subtype.ext
  have hq := (isGenericQuantumParameter_laurentParameter_of_tower K).pow (D.symmetrizer_pos i)
  simp [quantumDividedPower_one hq.sub_inv_ne_zero]

@[simp]
theorem integralFormToLocalizedForm_k (y : Y) :
    integralFormToLocalizedForm D K ⟨_, k_mem_integralForm y⟩ =
      ⟨_, k_mem_localizedForm D K y⟩ := Subtype.ext (by simp)

theorem integralFormToLocalizedForm_injective :
    Function.Injective (integralFormToLocalizedForm D K) := by
  intro x y h
  apply Subtype.ext
  apply (algebraMap K K).quantizedEnvelopingAlgebraMapRingHom_injective
    (q := laurentParameter K) (algebraMap_parameter_eq_laurentParameter K).symm
  simpa only [coe_integralFormToLocalizedForm, mapAlg_apply] using congrArg Subtype.val h

/-- The ordinary generators of the localized form already lie in the integral form. -/
theorem generator_mem_range_integralFormToLocalizedForm (g : Generator ι Y) :
    (⟨generator D v g, generator_mem_localizedForm D K g⟩ : localizedForm D K) ∈
      (integralFormToLocalizedForm D K).range := by
  rw [AlgHom.mem_range]
  cases g with
  | e i => exact ⟨⟨_, quantumDividedPower_e_mem_integralForm i 1⟩, by simp⟩
  | f i => exact ⟨⟨_, quantumDividedPower_f_mem_integralForm i 1⟩, by simp⟩
  | k y => exact ⟨⟨_, k_mem_integralForm y⟩, by simp⟩

/-- The localized form is the scalar extension of the actual integral subalgebra. -/
theorem isBaseChange_integralFormToLocalizedForm :
    IsBaseChange 𝓡 (integralFormToLocalizedForm D K).toLinearMap := by
  let j := integralFormToLocalizedForm D K
  let g : Generator ι Y → localizedForm D K :=
    fun a => ⟨generator D v a, generator_mem_localizedForm D K a⟩
  have hg : Algebra.adjoin 𝓡 (Set.range g) = ⊤ :=
    Algebra.adjoin_range_eq_top_of_adjoin_range_coe_eq g (localizedForm_def D K).symm
  have hspan : Submodule.span 𝓡 (j.range : Set (localizedForm D K)) = ⊤ := by
    rw [← Algebra.adjoin_coe_eq_span]
    have h : Algebra.adjoin 𝓡 (j.range : Set (localizedForm D K)) = ⊤ := by
      refine eq_top_iff.mpr (hg.ge.trans (Algebra.adjoin_mono ?_))
      exact Set.range_subset_iff.mpr (generator_mem_range_integralFormToLocalizedForm D K)
    rw [h, Algebra.top_toSubmodule]
  let e := LinearEquiv.ofInjective j.toLinearMap (integralFormToLocalizedForm_injective D K)
  exact IsBaseChange.comp_equiv e j.range.val.toLinearMap
    (j.range.isBaseChange_val (Algebra.algebraMapSubmonoid 𝓐 serreCoefficientDenominators) hspan)

/-- Localization of the integral form at the Serre denominators, as an algebra isomorphism. -/
def integralFormLocalizationEquiv : 𝓡 ⊗[𝓐] integralForm D K ≃ₐ[𝓡] localizedForm D K :=
  (isBaseChange_integralFormToLocalizedForm D K).algEquiv

@[simp]
theorem integralFormLocalizationEquiv_tmul (r : 𝓡) (x : integralForm D K) :
    integralFormLocalizationEquiv D K (r ⊗ₜ x) = r • integralFormToLocalizedForm D K x :=
  IsBaseChange.algEquiv_tmul _ _ _

@[simp]
theorem integralFormLocalizationEquiv_symm_integralFormToLocalizedForm (x : integralForm D K) :
    (integralFormLocalizationEquiv D K).symm (integralFormToLocalizedForm D K x) = 1 ⊗ₜ x :=
  IsBaseChange.algEquiv_symm_apply _ _

@[simp]
theorem integralFormLocalizationEquiv_symm_e (i : ι) :
    (integralFormLocalizationEquiv D K).symm ⟨_, e_mem_localizedForm D K i⟩ =
      1 ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralForm i 1⟩ :=
  (AlgEquiv.symm_apply_eq _).2 (by simp)

@[simp]
theorem integralFormLocalizationEquiv_symm_f (i : ι) :
    (integralFormLocalizationEquiv D K).symm ⟨_, f_mem_localizedForm D K i⟩ =
      1 ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralForm i 1⟩ :=
  (AlgEquiv.symm_apply_eq _).2 (by simp)

@[simp]
theorem integralFormLocalizationEquiv_symm_k (y : Y) :
    (integralFormLocalizationEquiv D K).symm ⟨_, k_mem_localizedForm D K y⟩ =
      1 ⊗ₜ ⟨_, k_mem_integralForm y⟩ :=
  (AlgEquiv.symm_apply_eq _).2 (by simp)

end TauCeti.QuantizedEnvelopingAlgebra
