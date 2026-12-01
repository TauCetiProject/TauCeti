/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Area
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Examples: the Wirtinger inequality and the energy–area chain on the complex line

For a compatible pair `(ω, J)` with metric `g = ω(·, J ·)`, the partial derivatives of a map `u`
from the standard complex line satisfy the pointwise chain

`½ |du|² ≥ |∂ₛu ∧ ∂ₜu|_g ≥ ω(∂ₛu, ∂ₜu)`

(`TauCeti.SymplecticForm.two_mul_wedgeNorm_le_stdComplexLineEnergyDensity`,
`TauCeti.SymplecticForm.Compatible.apply_le_wedgeNorm`). The first inequality is an equality exactly
when `du` is conformal, the second exactly when `du` has rank at most one or its image plane is a
`J`-complex line with its complex orientation, and both together exactly when `∂ₜu = J ∂ₛu`. This
file tests these statements and their equality cases on explicit vectors and maps into `ℂ`, with
the standard area form `ω = dx ∧ dy` (`TauCeti.stdComplexSymplecticForm`), `J = i` and the
Euclidean metric. The energy density `TauCeti.SymplecticForm.stdComplexLineEnergyDensity` is the
full `|du|²`, so `½ |du|²` is half of it. On `ℂ` the metric area is `|ω|`
(`TauCeti.stdComplexSymplecticForm_wedgeNorm`).

* **Witnesses for the Wirtinger equality case.** For `v = 1` the vector `w = i` gives the equality
  `ω(v, w) = 1 = |v ∧ w|`, with `w = 0 v + 1 J v` (`stdComplexSymplecticForm_one_I`). The vector
  `w = -i` gives `ω(v, w) = -1 < 1 = |v ∧ w|` (`stdComplexSymplecticForm_one_neg_I`), although
  `-i = 0 v + 1 (-J) v`: the equality planes of `-J` are not those of `J`. The vector `w = 1 + i`
  gives the equality `ω(v, w) = 1 = |v ∧ w|`, with `w = v + J v`, although `g(v, w) = 1 ≠ 0`
  (`stdComplexSymplecticForm_one_one_add_I`): equality does not force `w ⊥ v`.
* **The map `u(s, t) = s`.** Its energy density is `1`, so `½ |du|² = 1 / 2`, while its metric and
  symplectic areas are `0` (`fderiv_ofReal_fst_densities`). The second inequality is an equality
  at rank one while the first is strict, and `∂ₜu = 0 ≠ i = J ∂ₛu`
  (`not_isComplexLinearMap_fderiv_ofReal_fst`).
* **Constant maps.** All three densities vanish and the differential is complex linear
  (`fderiv_const_densities`).
* **The map `z ↦ z²`.** Here `∂ₛu = 2 z` and `∂ₜu = 2 i z`, and
  `½ |du|² = |∂ₛu ∧ ∂ₜu| = ω(∂ₛu, ∂ₜu) = 4 |z|²` at every point (`fderiv_sq_densities`).
* **The map `z ↦ conj z`.** Here `∂ₛu = 1` and `∂ₜu = -i = -J ∂ₛu`, so
  `½ |du|² = |∂ₛu ∧ ∂ₜu| = 1` but `ω(∂ₛu, ∂ₜu) = -1` (`fderiv_conj_densities`): the image
  planes are complex lines with the opposite orientation. Integrated over any measure `μ`, energy
  and metric area both equal the mass of `μ`, while the positive part of `u^*ω` integrates to zero
  (`stdComplexLineEnergy_fderiv_conj`, `stdComplexLineArea_fderiv_conj`,
  `lintegral_symplecticForm_fderiv_conj`). The orientation clause of the Wirtinger equality case
  is what separates `conj z` from `z`.
* **The map `x + i y ↦ x + 2 i y`.** Here `∂ₛu = 1` and `∂ₜu = 2 i = 2 J ∂ₛu`, so
  `|∂ₛu ∧ ∂ₜu| = 2 = ω(∂ₛu, ∂ₜu)`, the image planes being `J`-complex with their complex
  orientation, but `½ |du|² = 5 / 2 > 2` (`fderiv_stretch_densities`), and `u` is not
  `J`-holomorphic (`not_isComplexLinearMap_fderiv_stretch`). So the two equality cases are
  distinct: area equality without energy equality.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Lemma 2.2.1.
-/

public section

namespace TauCeti

open Complex MeasureTheory SymplecticForm
open scoped ComplexConjugate

/-! ### Densities on the complex line -/

/-- On `ℂ`, the energy density of a real-linear map out of the standard complex line is
`|∂ₛu|² + |∂ₜu|²`. -/
private lemma stdComplexLineEnergyDensity_eq_sq_norm_add_sq_norm (F : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ) F =
      ‖F stdComplexLineReal‖ ^ 2 + ‖F stdComplexLineImag‖ ^ 2 := by
  rw [stdComplexLineEnergyDensity_def, stdComplexSymplecticForm_associatedBilinForm,
    stdComplexSymplecticForm_associatedBilinForm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]

/-! ### Witnesses for the equality case of the Wirtinger inequality -/

/-- For `v = 1` and `w = i` the Wirtinger inequality is the equality `ω(v, w) = 1 = |v ∧ w|`, and
`w = 0 v + 1 J v`. -/
theorem stdComplexSymplecticForm_one_I :
    stdComplexSymplecticForm 1 I = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 I = 1 ∧
      I = (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • AlmostComplexStructure.ofComplexModule ℂ 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [stdComplexSymplecticForm_wedgeNorm]
  · simp [AlmostComplexStructure.ofComplexModule_apply]

/-- For `v = 1` and `w = -i` the Wirtinger inequality is strict, `ω(v, w) = -1 < 1 = |v ∧ w|`,
although `w = 0 v + 1 (-J) v`: the equality planes `(v, -J v)` of `-J` are not equality planes
for `J`. -/
theorem stdComplexSymplecticForm_one_neg_I :
    stdComplexSymplecticForm 1 (-I) = -1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 (-I) = 1 ∧
      -I = (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • (-AlmostComplexStructure.ofComplexModule ℂ) 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [stdComplexSymplecticForm_wedgeNorm]
  · simp [AlmostComplexStructure.ofComplexModule_apply]

/-- For `v = 1` the Wirtinger inequality is not an equality at `w = -i`. -/
theorem stdComplexSymplecticForm_one_neg_I_lt_wedgeNorm :
    stdComplexSymplecticForm 1 (-I) <
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 (-I) := by
  obtain ⟨h₁, h₂, -⟩ := stdComplexSymplecticForm_one_neg_I
  rw [h₁, h₂]
  norm_num

/-- For `v = 1` and `w = 1 + i` the Wirtinger inequality is the equality
`ω(v, w) = 1 = |v ∧ w|`, with `w = 1 v + 1 J v`, although `g(v, w) = 1`: the equality case does
not force `w` to be orthogonal to `v`. -/
theorem stdComplexSymplecticForm_one_one_add_I :
    stdComplexSymplecticForm 1 (1 + I) = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ) 1 (1 + I) =
        1 ∧
      stdComplexSymplecticForm.associatedBilinForm (AlmostComplexStructure.ofComplexModule ℂ) 1
        (1 + I) = 1 ∧
      1 + I = (1 : ℝ) • (1 : ℂ) + (1 : ℝ) • AlmostComplexStructure.ofComplexModule ℂ 1 := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp [stdComplexSymplecticForm_wedgeNorm]
  · simp
  · simp [AlmostComplexStructure.ofComplexModule_apply]

/-! ### The map `u(s, t) = s` -/

/-- The partial derivatives of `u(s, t) = s` are `∂ₛu = 1` and `∂ₜu = 0`. -/
private lemma fderiv_ofReal_fst_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineReal = 1 ∧
      fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineImag = 0 := by
  have h : fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p =
      ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).fderiv
  simp [h, stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- For `u(s, t) = s` the energy density `|du|²` is `1`, so `½ |du|² = 1 / 2`, while the metric
area `|∂ₛu ∧ ∂ₜu|` and the symplectic area `ω(∂ₛu, ∂ₜu)` are `0`: the second inequality of the
chain is an equality at rank one, the first is strict. -/
theorem fderiv_ofReal_fst_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p).toLinearMap = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineImag) = 0 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p stdComplexLineImag) = 0 := by
  obtain ⟨hs, ht⟩ := fderiv_ofReal_fst_apply p
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexLineEnergyDensity_eq_sq_norm_add_sq_norm]
    simp [hs, ht]
  · simp [hs, ht]
  · simp [hs, ht]

/-- The differential of `u(s, t) = s` is not complex linear: `∂ₜu = 0 ≠ i = J ∂ₛu`. -/
theorem not_isComplexLinearMap_fderiv_ofReal_fst (p : ℝ × ℝ) :
    ¬ IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule ℂ)
      (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p).toLinearMap := by
  obtain ⟨hs, ht⟩ := fderiv_ofReal_fst_apply p
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, hs, ht, AlmostComplexStructure.ofComplexModule_apply,
    smul_eq_mul, mul_one]
  exact Complex.I_ne_zero.symm

/-! ### Constant maps -/

/-- For a constant map all three densities vanish, and its differential is complex linear: the
combined equality case `∂ₜu = J ∂ₛu` includes rank zero. -/
theorem fderiv_const_densities (c : ℂ) (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p).toLinearMap = 0 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineReal)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineImag) = 0 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineReal)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p stdComplexLineImag) = 0 ∧
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun _ : ℝ × ℝ => c) p).toLinearMap := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · rw [stdComplexLineEnergyDensity_eq_sq_norm_add_sq_norm]
    simp
  · rw [isComplexLinearMap_stdComplexLine_iff]
    simp

/-! ### The map `z ↦ z²` -/

/-- The partial derivatives of `z ↦ z²`, with `z = s + i t`, are `∂ₛu = 2 z` and `∂ₜu = 2 i z`. -/
private lemma fderiv_sq_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineReal =
        2 * equivRealProdCLM.symm p ∧
      fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineImag =
        2 * I * equivRealProdCLM.symm p := by
  have h := ((hasDerivAt_pow 2 (equivRealProdCLM.symm p)).hasFDerivAt.restrictScalars ℝ).comp p
    equivRealProdCLM.symm.hasFDerivAt
  -- The map is the composite of `z ↦ z ^ 2` with the coordinate equivalence.
  rw [show (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) =
    (fun z : ℂ => z ^ 2) ∘ equivRealProdCLM.symm from rfl, h.fderiv]
  constructor
  · simp
  · simp
    ring

/-- For the holomorphic map `z ↦ z²` the whole chain is an equality,
`½ |du|² = |∂ₛu ∧ ∂ₜu| = ω(∂ₛu, ∂ₜu) = 4 |z|²`, at every point `z = s + i t`. -/
theorem fderiv_sq_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p).toLinearMap / 2 =
        4 * ‖equivRealProdCLM.symm p‖ ^ 2 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineImag) =
        4 * ‖equivRealProdCLM.symm p‖ ^ 2 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => equivRealProdCLM.symm q ^ 2) p stdComplexLineImag) =
        4 * ‖equivRealProdCLM.symm p‖ ^ 2 := by
  obtain ⟨hs, ht⟩ := fderiv_sq_apply p
  set z := equivRealProdCLM.symm p
  have hω : stdComplexSymplecticForm (2 * z) (2 * I * z) = 4 * ‖z‖ ^ 2 := by
    simp only [stdComplexSymplecticForm_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexLineEnergyDensity_eq_sq_norm_add_sq_norm]
    simp only [ContinuousLinearMap.coe_coe, hs, ht, norm_mul, Complex.norm_I, Complex.norm_ofNat]
    ring
  · rw [hs, ht, stdComplexSymplecticForm_wedgeNorm, hω, abs_of_nonneg (by positivity)]
  · rw [hs, ht, hω]

/-! ### The map `z ↦ conj z` -/

/-- The partial derivatives of `z ↦ conj z` are `∂ₛu = 1` and `∂ₜu = -i`. -/
private lemma fderiv_conj_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal = 1 ∧
      fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag = -I := by
  have h : fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p =
      (conjCLE : ℂ →L[ℝ] ℂ).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
    ((conjCLE : ℂ →L[ℝ] ℂ).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).fderiv
  simp [h]

/-- For the antiholomorphic map `z ↦ conj z`, `½ |du|² = |∂ₛu ∧ ∂ₜu| = 1` but `ω(∂ₛu, ∂ₜu) = -1`:
the first inequality of the chain is an equality and the second is not. -/
theorem fderiv_conj_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p).toLinearMap / 2 = 1 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag) = 1 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag) =
        -1 := by
  obtain ⟨hs, ht⟩ := fderiv_conj_apply p
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexLineEnergyDensity_eq_sq_norm_add_sq_norm]
    simp only [ContinuousLinearMap.coe_coe, hs, ht]
    norm_num
  · simp [hs, ht, stdComplexSymplecticForm_wedgeNorm]
  · simp [hs, ht]

/-- The image planes of `z ↦ conj z` are complex lines with the opposite orientation:
`∂ₜu = -J ∂ₛu`. -/
theorem fderiv_conj_apply_stdComplexLineImag (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineImag =
      -AlmostComplexStructure.ofComplexModule ℂ
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) p stdComplexLineReal) := by
  obtain ⟨hs, ht⟩ := fderiv_conj_apply p
  simp [hs, ht, AlmostComplexStructure.ofComplexModule_apply]

/-- The energy of `z ↦ conj z` over a measure `μ` is the mass of `μ`. -/
theorem stdComplexLineEnergy_fderiv_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergy (AlmostComplexStructure.ofComplexModule ℂ)
      (fun a => (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a)).toLinearMap)
      μ = μ Set.univ := by
  rw [stdComplexLineEnergy_def]
  simp_rw [(fderiv_conj_densities _).1]
  simp

/-- The metric area of `z ↦ conj z` over a measure `μ` is the mass of `μ`, its energy. -/
theorem stdComplexLineArea_fderiv_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineArea (AlmostComplexStructure.ofComplexModule ℂ)
      (fun a => (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a)).toLinearMap)
      μ = μ Set.univ := by
  rw [stdComplexLineArea_def]
  simp_rw [ContinuousLinearMap.coe_coe, (fderiv_conj_densities _).2.1]
  simp

/-- The symplectic area density of `z ↦ conj z` is `-1` everywhere, so its positive part integrates
to zero over every measure, while the energy and the metric area are the mass of the measure. -/
theorem lintegral_symplecticForm_fderiv_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ × ℝ) :
    ∫⁻ a, ENNReal.ofReal (stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a) stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => conj (equivRealProdCLM.symm q)) (x a) stdComplexLineImag))
      ∂μ = 0 := by
  simp_rw [(fderiv_conj_densities _).2.2]
  simp

/-! ### The map `x + i y ↦ x + 2 i y` -/

/-- The partial derivatives of `x + i y ↦ x + 2 i y` are `∂ₛu = 1` and `∂ₜu = 2 i`. -/
private lemma fderiv_stretch_apply (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal = 1 ∧
      fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag = 2 * I := by
  set L : ℝ × ℝ →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (2 * I)
  have hL : (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) = L := by
    ext q
    simp [L]
    ring
  rw [hL, L.fderiv]
  simp [L, stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- For the stretch `x + i y ↦ x + 2 i y`, `|∂ₛu ∧ ∂ₜu| = 2 = ω(∂ₛu, ∂ₜu)` but `½ |du|² = 5 / 2`:
the second inequality of the chain is an equality and the first is not. -/
theorem fderiv_stretch_densities (p : ℝ × ℝ) :
    stdComplexSymplecticForm.stdComplexLineEnergyDensity
        (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p).toLinearMap / 2 = 5 / 2 ∧
      stdComplexSymplecticForm.wedgeNorm (AlmostComplexStructure.ofComplexModule ℂ)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag) = 2 ∧
      stdComplexSymplecticForm
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal)
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag) = 2 := by
  obtain ⟨hs, ht⟩ := fderiv_stretch_apply p
  refine ⟨?_, ?_, ?_⟩
  · rw [stdComplexLineEnergyDensity_eq_sq_norm_add_sq_norm]
    simp only [ContinuousLinearMap.coe_coe, hs, ht, norm_mul, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  · simp [hs, ht, stdComplexSymplecticForm_wedgeNorm]
  · simp [hs, ht]

/-- The image planes of the stretch `x + i y ↦ x + 2 i y` are `J`-complex lines with their
complex orientation: `∂ₜu = 0 ∂ₛu + 2 J ∂ₛu`, which is the equality case of the Wirtinger
inequality (`TauCeti.SymplecticForm.Compatible.apply_eq_wedgeNorm_iff_of_linearIndependent`). -/
theorem fderiv_stretch_apply_stdComplexLineImag (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineImag =
      (0 : ℝ) • fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal +
        (2 : ℝ) • AlmostComplexStructure.ofComplexModule ℂ
          (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p stdComplexLineReal) := by
  obtain ⟨hs, ht⟩ := fderiv_stretch_apply p
  simp [hs, ht, AlmostComplexStructure.ofComplexModule_apply]

/-- The stretch `x + i y ↦ x + 2 i y` is not `J`-holomorphic: `∂ₜu = 2 i ≠ i = J ∂ₛu`. -/
theorem not_isComplexLinearMap_fderiv_stretch (p : ℝ × ℝ) :
    ¬ IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule ℂ)
      (fderiv ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + 2 * q.2 * I) p).toLinearMap := by
  obtain ⟨hs, ht⟩ := fderiv_stretch_apply p
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, hs, ht, AlmostComplexStructure.ofComplexModule_apply,
    smul_eq_mul, mul_one]
  intro h
  have := congrArg Complex.im h
  norm_num at this

end TauCeti
