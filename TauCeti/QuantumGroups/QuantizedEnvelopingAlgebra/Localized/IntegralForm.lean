/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing.Laurent
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.Triangular
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Parameter
public import TauCeti.Algebra.TensorProduct.Subalgebra
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Localized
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

/-- The localized form is closed under divided powers at each simple-root parameter. -/
theorem quantumDividedPower_mem_localizedForm (i : ι)
    {x : QuantizedEnvelopingAlgebra D v} (hx : x ∈ localizedForm D K) (n : ℕ) :
    quantumDividedPower (v ^ D.symmetrizer i) x n ∈ localizedForm D K := by
  rw [quantumDividedPower_def, ← serreCoefficients, ← algebraMap_serreCoefficients D,
    algebraMap_smul]
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx n) _

/-- The toral part over the localized coefficient ring contains all binomials taken at
positive powers of `v`, for every torus index and integral shift. -/
theorem toralBinomial_mem_localizedFormTorus {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ) (n : ℕ) :
    toralBinomial D v (v ^ d) y c n ∈ localizedFormTorus D K := by
  induction n with
  | zero => simp
  | succ n ih =>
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

local notation "φ" => parameterCongr D (Eq.symm (algebraMap_parameter_eq_laurentParameter K))

/-- Every element of the integral form belongs to the localized form under the
identification of the two parameters. -/
theorem parameterCongr_mem_localizedForm {x : QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : x ∈ integralForm D K) : φ x ∈ localizedForm D K := by
  have ht (d : ℕ) (hd : 0 < d) (y : Y) (c : ℤ) (m : ℕ) :
      φ (toralBinomial D (laurentParameter K) (laurentParameter K ^ d) y c m) ∈
        localizedForm D K := by
    rw [← AlgEquiv.toAlgHom_apply, map_toralBinomial_of_map_k (φ).toAlgHom
      (y := y) (y' := y) (D' := D) (q' := v) (by simp),
      ← algebraMap_parameter_eq_laurentParameter K]
    exact localizedFormTorus_le_localizedForm D K
      (toralBinomial_mem_localizedFormTorus D K hd y c m)
  refine integralForm_induction (P := fun z => φ z ∈ localizedForm D K)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro i m
    rw [map_quantumDividedPower, parameterCongr_e, ← algebraMap_parameter_eq_laurentParameter K]
    exact quantumDividedPower_mem_localizedForm D K i
      (e_mem_localizedForm D K i) m
  · intro i m
    rw [map_quantumDividedPower, parameterCongr_f, ← algebraMap_parameter_eq_laurentParameter K]
    exact quantumDividedPower_mem_localizedForm D K i
      (f_mem_localizedForm D K i) m
  · intro y; simp
  · intro i m
    rw [simpleToralBinomial_def]
    exact ht _ (D.symmetrizer_pos i) _ _ _
  · intro y c m; simpa only [pow_one] using ht 1 one_pos y c m
  · intro a
    rw [IsScalarTower.algebraMap_apply 𝓐 K, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply 𝓐 𝓡 K, ← IsScalarTower.algebraMap_apply 𝓡 K]
    exact Subalgebra.algebraMap_mem _ _
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro _ _ ha hb; rw [map_mul]; exact mul_mem ha hb

/-! ### The inclusion and its scalar extension -/

/-- The Serre and Laurent actions on the ambient algebra agree through the field. -/
instance (q : K) : IsScalarTower 𝓐 𝓡 (QuantizedEnvelopingAlgebra D q) :=
  IsScalarTower.to₁₂₄ 𝓐 𝓡 K _

/-- The inclusion of Lusztig's integral form into the localized form, over the Laurent ring. -/
def integralFormToLocalizedForm : integralForm D K →ₐ[𝓐] localizedForm D K :=
  (((φ).toAlgHom.restrictScalars 𝓐).comp (integralForm D K).val).codRestrict
    ((localizedForm D K).restrictScalars 𝓐) fun x => parameterCongr_mem_localizedForm D K x.property

@[simp]
theorem coe_integralFormToLocalizedForm (x : integralForm D K) :
    (integralFormToLocalizedForm D K x : QuantizedEnvelopingAlgebra D v) = φ x := (rfl)

theorem integralFormToLocalizedForm_injective :
    Function.Injective (integralFormToLocalizedForm D K) := by
  intro x y h
  apply Subtype.ext
  apply (φ).injective
  simpa only [coe_integralFormToLocalizedForm] using congrArg Subtype.val h

/-- The ordinary generators of the localized form already lie in the integral form. -/
theorem generator_mem_range_integralFormToLocalizedForm (g : Generator ι Y) :
    (⟨generator D v g, generator_mem_localizedForm D K g⟩ : localizedForm D K) ∈
      (integralFormToLocalizedForm D K).range := by
  have hv : IsGenericQuantumParameter (laurentParameter K) := by
    rw [← algebraMap_parameter_eq_laurentParameter K]
    exact isGenericQuantumParameter_apply_parameter _
  have hg : generator D (laurentParameter K) g ∈ integralForm D K := by
    cases g with
    | e i =>
      rw [generator_e]
      exact e_mem_integralForm (hv.pow (D.symmetrizer_pos i)).sub_inv_ne_zero
    | f i =>
      rw [generator_f]
      exact f_mem_integralForm (hv.pow (D.symmetrizer_pos i)).sub_inv_ne_zero
    | k y =>
      rw [generator_k]
      exact k_mem_integralForm y
  exact ⟨⟨_, hg⟩, Subtype.ext (by simp)⟩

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
  let e := AlgEquiv.ofInjective j (integralFormToLocalizedForm_injective D K)
  have he : j.toLinearMap = j.range.val.toLinearMap.comp e.toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    simp [e]
  rw [he]
  exact IsBaseChange.comp_equiv e.toLinearEquiv j.range.val.toLinearMap (j.range.isBaseChange_val
    (Algebra.algebraMapSubmonoid 𝓐 serreCoefficientDenominators) hspan)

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

end TauCeti.QuantizedEnvelopingAlgebra
