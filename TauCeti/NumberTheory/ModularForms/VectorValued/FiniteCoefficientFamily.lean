/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite coefficient reconstruction for vector-valued modular functions

A finite-dimensional family with finitely many coordinates and meromorphic cusp gauges
is determined by finitely many Laurent coefficients. The selected
coefficients may be chosen as a nonsingular square minor, and hence recover every member of the
family exactly. The period `w` is a positive cusp width, not the modular weight.
The hypotheses require holomorphy on the upper half-plane and meromorphy of the shifted
gauges at the cusp. Periodicity is unnecessary for this finite-family reconstruction: local
inversion of the `q`-parameter and holomorphic continuation give coefficient uniqueness.
No modular transformation law
is assumed, and the chosen upper coefficient bound depends on the actual family.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  [arXiv:1310.4458v1](https://arxiv.org/abs/1310.4458v1), §2.2, printed pp. 5–6,
  Definition 2.2 and equation (12), for the convention `X = q^λ ∑ X(n) q^n` and the
  periodic gauge `q^(-λ) X`. The generic hypotheses below do not require that periodicity.
  The finite-family separation and inverse-matrix reconstruction
  below are proved independently; they do not assert the full admissible-multiplier theory.
* Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*,
  version 1.10 (November 5, 2026), §2.4.4i, printed pp. 49–50, Theorem 2.4.7,
  for identity on a connected domain from equality on a nonempty open subset.

This contribution was aided by Muse Spark and Codex.
-/

public noncomputable section

open UpperHalfPlane Filter Function Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.UpperHalfPlane

variable {I : Type*}

/-- The scalar gauge attached to coordinate `i` and shift `r i`. -/
def shiftedGauge (w : ℝ) (r : I → ℂ) (F : ℍ → I → ℂ) (i : I) : ℍ → ℂ :=
  fun τ ↦ Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * r i / (w : ℂ)) * (τ : ℂ)) * F τ i

@[simp]
theorem shiftedGauge_apply (w : ℝ) (r : I → ℂ) (F : ℍ → I → ℂ) (i : I) (τ : ℍ) :
    shiftedGauge w r F i τ =
      Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * r i / (w : ℂ)) * (τ : ℂ)) * F τ i :=
  by simp only [shiftedGauge]

@[simp]
theorem shiftedGauge_zero (w : ℝ) (r : I → ℂ) (i : I) :
    shiftedGauge w r (0 : ℍ → I → ℂ) i = 0 := by
  ext τ
  simp [shiftedGauge]

@[simp]
theorem shiftedGauge_add (w : ℝ) (r : I → ℂ) (F G : ℍ → I → ℂ) (i : I) :
    shiftedGauge w r (F + G) i = shiftedGauge w r F i + shiftedGauge w r G i := by
  ext τ
  simp only [shiftedGauge, Pi.add_apply]
  ring

@[simp]
theorem shiftedGauge_smul (w : ℝ) (r : I → ℂ) (c : ℂ) (F : ℍ → I → ℂ) (i : I) :
    shiftedGauge w r (c • F) i = c • shiftedGauge w r F i := by
  ext τ
  simp only [shiftedGauge, Pi.smul_apply, smul_eq_mul]
  ring

/-- Analytic hypotheses on a space of vector-valued functions: positive width, holomorphy
on the upper half-plane, and meromorphy of the shifted gauges at the cusp. -/
structure IsShiftedMeromorphicFamily (w : ℝ) (r : I → ℂ)
    (E : Submodule ℂ (ℍ → I → ℂ)) : Prop where
  width_pos : 0 < w
  holomorphic : ∀ F : E, ∀ i, MDiff fun τ ↦ F.val τ i
  meromorphic : ∀ F : E, ∀ i, MeromorphicAt (cuspFunction w (shiftedGauge w r F.val i)) 0

variable {w : ℝ} {r : I → ℂ} {E : Submodule ℂ (ℍ → I → ℂ)}

/-- The Laurent coefficient at coordinate `i` and exponent `n`. -/
def familyCoefficient (w : ℝ) (r : I → ℂ) (F : E) (i : I) (n : ℤ) : ℂ :=
  (laurentQExpansion w (shiftedGauge w r F.val i)).coeff n

/-- The actual Laurent coefficient represented by the family coefficient API. -/
theorem familyCoefficient_def (w : ℝ) (r : I → ℂ) (F : E) (i : I) (n : ℤ) :
    familyCoefficient w r F i n =
      (laurentQExpansion w (shiftedGauge w r F.val i)).coeff n := by
  simp only [familyCoefficient]

/-- Coefficient extraction is complex-linear on the actual family. -/
def familyCoefficientLinearMap (H : IsShiftedMeromorphicFamily w r E) (i : I) (n : ℤ) :
    E →ₗ[ℂ] ℂ where
  toFun F := familyCoefficient w r F i n
  map_add' F G := by
    simpa only [familyCoefficient, Submodule.coe_add, shiftedGauge_add, HahnSeries.coeff_add]
      using congrArg (fun q : LaurentSeries ℂ ↦ q.coeff n)
        (laurentQExpansion_add (H.meromorphic F i) (H.meromorphic G i))
  map_smul' c F := by
    simpa only [familyCoefficient, Submodule.coe_smul, shiftedGauge_smul,
      HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
      using congrArg (fun q : LaurentSeries ℂ ↦ q.coeff n)
        (laurentQExpansion_smul (H.meromorphic F i) c)

@[simp]
theorem familyCoefficientLinearMap_apply (H : IsShiftedMeromorphicFamily w r E)
    (F : E) (i : I) (n : ℤ) :
    familyCoefficientLinearMap H i n F = familyCoefficient w r F i n := by
  simp [familyCoefficientLinearMap]

/-- All coordinate coefficients, as one linear map. -/
def allFamilyCoefficients (H : IsShiftedMeromorphicFamily w r E) : E →ₗ[ℂ] I × ℤ → ℂ :=
  LinearMap.pi fun p ↦ familyCoefficientLinearMap H p.1 p.2

@[simp]
theorem allFamilyCoefficients_apply (H : IsShiftedMeromorphicFamily w r E)
    (F : E) (p : I × ℤ) :
    allFamilyCoefficients H F p = familyCoefficient w r F p.1 p.2 := by
  simp [allFamilyCoefficients]

/-- A shifted coordinate gauge is holomorphic whenever the original coordinate is holomorphic. -/
theorem mdifferentiable_shiftedGauge (F : ℍ → I → ℂ) (i : I)
    (hF : MDiff fun τ ↦ F τ i) : MDiff (shiftedGauge w r F i) := by
  have hlin : Differentiable ℂ
      (fun z : ℂ ↦ (-2 * (Real.pi : ℂ) * Complex.I * r i / (w : ℂ)) * z) :=
    differentiable_id.const_mul _
  exact (hlin.cexp.mdifferentiable.comp mdifferentiable_coe).mul hF

private theorem invQParam_qParam_local {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz₁ : -Real.pi < (2 * Real.pi * Complex.I * z / (h : ℂ)).im)
    (hz₂ : (2 * Real.pi * Complex.I * z / (h : ℂ)).im ≤ Real.pi) :
    Periodic.invQParam h (Periodic.qParam h z) = z := by
  rw [Periodic.invQParam, Periodic.qParam, Complex.log_exp hz₁ hz₂]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

private theorem local_zero_of_zero_cusp_germ {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hf : ∀ᶠ q in 𝓝[≠] 0, cuspFunction h f q = 0) :
    ∃ z₀ : ℂ, 0 < z₀.im ∧ f ∘ ofComplex =ᶠ[𝓝 z₀] 0 := by
  have ht : Tendsto (fun τ : ℍ ↦ Periodic.qParam h τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty hh,
      .of_forall fun τ ↦ Periodic.qParam_ne_zero _⟩
  have high := ht.eventually hf
  change {τ : ℍ | cuspFunction h f (Periodic.qParam h τ) = 0} ∈ atImInfty at high
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp high
  let B := max A 0
  let z₀ : ℂ := Complex.I * (B + 1)
  have hz₀ : z₀.im = B + 1 := by simp [z₀]
  have hB : 0 ≤ B := le_max_right _ _
  have hc : Continuous (fun z : ℂ ↦ (2 * Real.pi * Complex.I * z / (h : ℂ)).im) := by
    fun_prop
  have hlin : (2 * Real.pi * Complex.I * z₀ / (h : ℂ)).im = 0 := by
    simp [z₀, Complex.div_ofReal_im, Complex.mul_im, Complex.mul_re]
  have hheight : ∀ᶠ z in 𝓝 z₀, B < z.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by change B < z₀.im; rw [hz₀]; linarith)
  have hlo : ∀ᶠ z in 𝓝 z₀, -Real.pi < (2 * Real.pi * Complex.I * z / (h : ℂ)).im :=
    (isOpen_lt continuous_const hc).mem_nhds (by
      change -Real.pi < (2 * Real.pi * Complex.I * z₀ / (h : ℂ)).im
      rw [hlin]
      linarith [Real.pi_pos])
  have hhi : ∀ᶠ z in 𝓝 z₀, (2 * Real.pi * Complex.I * z / (h : ℂ)).im < Real.pi :=
    (isOpen_lt hc continuous_const).mem_nhds (by
      change (2 * Real.pi * Complex.I * z₀ / (h : ℂ)).im < Real.pi
      rw [hlin]
      exact Real.pi_pos)
  refine ⟨z₀, by rw [hz₀]; linarith, ?_⟩
  filter_upwards [hheight, hlo, hhi] with z hz hzl hzh
  let τ : ℍ := ⟨z, lt_of_le_of_lt hB hz⟩
  have hv := hA τ (le_trans (le_max_left A 0) hz.le)
  change cuspFunction h f (Periodic.qParam h z) = 0 at hv
  rw [cuspFunction_of_ne_zero (Periodic.qParam_ne_zero (h := h) z),
    invQParam_qParam_local hh hzl hzh.le] at hv
  exact hv

/-- At positive width, the full Laurent series detects a globally holomorphic function,
provided its native cusp germ is meromorphic; no periodicity assumption is required. -/
private theorem eq_zero_without_periodicity {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (hhol : MDiff f)
    (hz : laurentQExpansion h f = 0) : f = 0 := by
  obtain ⟨z₀, hz₀, hlocal⟩ := local_zero_of_zero_cusp_germ hh
    ((laurentQExpansion_eq_zero_iff hf).mp hz)
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp hhol).analyticOnNhd isOpen_upperHalfPlaneSet
  have he := han.eqOn_of_preconnected_of_eventuallyEq (g := (0 : ℂ → ℂ)) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ hlocal
  funext τ
  simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using he τ.im_pos


/-- If every coefficient of a family member vanishes, then the actual vector-valued function is
zero on the whole upper half-plane. -/
theorem eq_zero_of_forall_familyCoefficient_eq_zero
    (H : IsShiftedMeromorphicFamily w r E) (F : E)
    (hF : ∀ i n, familyCoefficient w r F i n = 0) : F = 0 := by
  apply Subtype.ext
  funext τ i
  have hseries : laurentQExpansion w (shiftedGauge w r F.val i) = 0 := by
    ext n
    simpa [familyCoefficient] using hF i n
  have hg := eq_zero_without_periodicity H.width_pos (H.meromorphic F i)
    (mdifferentiable_shiftedGauge F.val i (H.holomorphic F i)) hseries
  have hvalue := congrFun hg τ
  simp only [shiftedGauge] at hvalue
  exact (mul_eq_zero.mp hvalue).resolve_left (Complex.exp_ne_zero _)

/-- The complete coefficient map determines every member of the family. -/
theorem allFamilyCoefficients_injective (H : IsShiftedMeromorphicFamily w r E) :
    Function.Injective (allFamilyCoefficients H) := by
  rw [← LinearMap.ker_eq_bot]
  ext F
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hF
    apply eq_zero_of_forall_familyCoefficient_eq_zero H F
    intro i n
    have := congrFun hF (i, n)
    simpa using this
  · rintro rfl
    simp

/-- The linear map recording exactly the selected family coefficients. -/
def selectedFamilyCoefficients (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ) :
    E →ₗ[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
  LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2

/-- Evaluation of the selected coefficient linear map. -/
@[simp]
theorem selectedFamilyCoefficients_apply (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ) (F : E) :
    selectedFamilyCoefficients H p F =
      fun j ↦ familyCoefficient w r F (p j).1 (p j).2 := by
  ext j
  simp only [selectedFamilyCoefficients, LinearMap.pi_apply, familyCoefficientLinearMap_apply]

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- A finite-dimensional family with finitely many coordinates has a common integral lower
bound for all coordinate Laurent coefficients. -/
theorem exists_common_familyCoefficient_lowerBound [Finite I]
    (H : IsShiftedMeromorphicFamily w r E) :
    ∃ L : ℤ, L ≤ 0 ∧
      ∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0 := by
  let := Fintype.ofFinite I
  let D := Module.finrank ℂ E
  let b : Module.Basis (Fin D) ℂ E := Module.finBasis ℂ E
  choose k hk using fun p : Fin D × I ↦
    exists_neg_le_meromorphicOrderAt_cuspFunction w (shiftedGauge w r (b p.1).val p.2)
  let K : ℕ := Finset.univ.sup k
  refine ⟨-(K : ℤ), neg_nonpos.mpr (by positivity), fun F i n hn ↦ ?_⟩
  rw [← familyCoefficientLinearMap_apply H F i n]
  rw [← b.sum_repr F, map_sum]
  apply Finset.sum_eq_zero
  intro j _hj
  rw [map_smul, smul_eq_mul]
  suffices familyCoefficient w r (b j) i n = 0 by
    rw [familyCoefficientLinearMap_apply, this, mul_zero]
  apply laurentQExpansion_coeff_eq_zero_of_lt_neg (k := K)
  · have hle : k (j, i) ≤ K := by
      exact Finset.le_sup (s := Finset.univ) (f := k) (by simp)
    have hz : -(K : ℤ) ≤ -(k (j, i) : ℤ) := neg_le_neg (by exact_mod_cast hle)
    exact (WithTop.coe_le_coe.mpr hz).trans (hk (j, i))
  · exact hn

/-- A coefficient with exponent at least `L`, as a linear functional on the family. -/
def familyCoefficientDualOfLE (H : IsShiftedMeromorphicFamily w r E) (L : ℤ)
    (p : {p : I × ℤ // L ≤ p.2}) : Module.Dual ℂ E :=
  familyCoefficientLinearMap H p.val.1 p.val.2

omit [FiniteDimensional ℂ E] in
/-- Evaluation of the coefficient functional at a position above the lower bound. -/
@[simp]
theorem familyCoefficientDualOfLE_apply (H : IsShiftedMeromorphicFamily w r E) (L : ℤ)
    (p : {p : I × ℤ // L ≤ p.2}) (F : E) :
    familyCoefficientDualOfLE H L p F = familyCoefficient w r F p.val.1 p.val.2 := by
  simp only [familyCoefficientDualOfLE, familyCoefficientLinearMap_apply]

omit [FiniteDimensional ℂ E] in
/-- Coefficients above a common lower bound have no common kernel other than zero. -/
theorem iInf_ker_familyCoefficientDualOfLE (H : IsShiftedMeromorphicFamily w r E) (L : ℤ)
    (hL : ∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0) :
    (⨅ p, LinearMap.ker (familyCoefficientDualOfLE H L p)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro F hF
  rw [Submodule.mem_bot]
  apply eq_zero_of_forall_familyCoefficient_eq_zero H F
  intro i n
  by_cases hn : L ≤ n
  · have hmem : F ∈ LinearMap.ker (familyCoefficientDualOfLE H L ⟨(i, n), hn⟩) :=
      (Submodule.mem_iInf _).mp hF ⟨(i, n), hn⟩
    simpa only [familyCoefficientDualOfLE_apply] using LinearMap.mem_ker.mp hmem
  · exact hL F i n (lt_of_not_ge hn)

/-- Exactly `finrank ℂ E` distinct positions above the lower bound determine every member. -/
theorem exists_injective_familyCoefficient_positions
    (H : IsShiftedMeromorphicFamily w r E)
    (L : ℤ)
    (hL : ∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0) :
    ∃ p : Fin (Module.finrank ℂ E) → I × ℤ,
      Function.Injective p ∧ (∀ j, L ≤ (p j).2) ∧
        Function.Injective (selectedFamilyCoefficients H p) := by
  classical
  obtain ⟨c, hcinj, hc⟩ := Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot
    (familyCoefficientDualOfLE H L) (iInf_ker_familyCoefficientDualOfLE H L hL)
  refine ⟨fun j ↦ (c j).val, Subtype.val_injective.comp hcinj,
    fun j ↦ (c j).property, ?_⟩
  intro F G hFG
  apply hc.injective
  ext j
  simpa only [selectedFamilyCoefficients_apply, LinearMap.pi_apply, Function.comp_apply,
    familyCoefficientDualOfLE_apply,
    familyCoefficientLinearMap_apply] using congrFun hFG j

end FiniteDimensional

/-- The selected coefficients form a linear equivalence when they separate the family. -/
def familyCoefficientLinearEquiv (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) :
    E ≃ₗ[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
  let φ := selectedFamilyCoefficients H p
  let _ : FiniteDimensional ℂ E := FiniteDimensional.of_injective φ hp
  φ.linearEquivOfInjective hp (by simp)

/-- Evaluation of the selected coefficient equivalence. -/
@[simp]
theorem familyCoefficientLinearEquiv_apply (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) (F : E) :
    familyCoefficientLinearEquiv H p hp F =
      fun j ↦ familyCoefficient w r F (p j).1 (p j).2 := by
  ext j
  simp only [familyCoefficientLinearEquiv, LinearMap.linearEquivOfInjective_apply,
    selectedFamilyCoefficients_apply]

/-- The underlying linear map of the selected coefficient equivalence. -/
@[simp]
theorem familyCoefficientLinearEquiv_toLinearMap
    (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) :
    (familyCoefficientLinearEquiv H p hp).toLinearMap =
      selectedFamilyCoefficients H p := by
  ext F j
  simp only [LinearEquiv.coe_toLinearMap, familyCoefficientLinearEquiv_apply,
    selectedFamilyCoefficients_apply]

/-- The representing matrix of the selected coefficient linear map in a family basis. -/
def familyCoefficientMatrix (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ) :
    Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
  LinearMap.toMatrix b (Pi.basisFun ℂ _)
    (selectedFamilyCoefficients H p)

/-- Entrywise evaluation of the selected coefficient matrix. -/
@[simp]
theorem familyCoefficientMatrix_apply (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (j k : Fin (Module.finrank ℂ E)) :
    familyCoefficientMatrix H b p j k = familyCoefficient w r (b k) (p j).1 (p j).2 := by
  simp only [familyCoefficientMatrix, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    selectedFamilyCoefficients_apply]

/-- The coefficient matrix of a separating selection has nonzero determinant. -/
theorem familyCoefficientMatrix_det_ne_zero (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) :
    (familyCoefficientMatrix H b p).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [familyCoefficientMatrix, LinearMap.isUnit_det_toMatrix_iff_bijective]
  simpa only [← LinearEquiv.coe_toLinearMap, familyCoefficientLinearEquiv_toLinearMap]
    using (familyCoefficientLinearEquiv H p hp).bijective

/-- Reconstruction from the selected coefficients by the inverse linear equivalence. -/
def reconstructFamilyMember (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) :
    (Fin (Module.finrank ℂ E) → ℂ) →ₗ[ℂ] E :=
  (familyCoefficientLinearEquiv H p hp).symm.toLinearMap

/-- The defining inverse-equivalence formula for reconstruction. -/
theorem reconstructFamilyMember_def (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p))
    (v : Fin (Module.finrank ℂ E) → ℂ) :
    reconstructFamilyMember H p hp v = (familyCoefficientLinearEquiv H p hp).symm v := by
  rfl

/-- Reconstruction from selected coefficients recovers the whole family member. -/
@[simp]
theorem reconstructFamilyMember_familyCoefficient (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) (F : E) :
    reconstructFamilyMember H p hp (fun j ↦ familyCoefficient w r F (p j).1 (p j).2) = F := by
  rw [reconstructFamilyMember_def, ← familyCoefficientLinearEquiv_apply H p hp F]
  exact (familyCoefficientLinearEquiv H p hp).symm_apply_apply F

/-- Reconstructing a selected coefficient vector returns each of its coordinates. -/
@[simp]
theorem familyCoefficient_reconstructFamilyMember (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p))
    (v : Fin (Module.finrank ℂ E) → ℂ) (j : Fin (Module.finrank ℂ E)) :
    familyCoefficient w r (reconstructFamilyMember H p hp v) (p j).1 (p j).2 = v j := by
  have h := (familyCoefficientLinearEquiv H p hp).apply_symm_apply v
  rw [familyCoefficientLinearEquiv_apply, ← reconstructFamilyMember_def] at h
  exact congrFun h j

/-- The inverse-equivalence reconstruction is also the inverse-matrix formula in every basis. -/
theorem reconstructFamilyMember_eq_sum (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p))
    (v : Fin (Module.finrank ℂ E) → ℂ) :
    reconstructFamilyMember H p hp v =
      ∑ k, ((familyCoefficientMatrix H b p)⁻¹).mulVec v k • b k := by
  rw [reconstructFamilyMember_def]
  simpa only [familyCoefficientMatrix, familyCoefficientLinearEquiv_toLinearMap] using
    LinearEquiv.symm_apply_eq_sum_inv_toMatrix_mulVec_smul b
      (familyCoefficientLinearEquiv H p hp) v

/-- Coordinate-exponent pairs in the complete finite coefficient window `[L, U]`. -/
abbrev FiniteCoefficientWindow (I : Type*) (L U : ℤ) :=
  {p : I × ℤ // L ≤ p.2 ∧ p.2 ≤ U}

/-- The complete finite-window coefficient key of a family member. -/
def familyCoefficientWindowLinearMap (H : IsShiftedMeromorphicFamily w r E) (L U : ℤ) :
    E →ₗ[ℂ] FiniteCoefficientWindow I L U → ℂ :=
  LinearMap.pi fun p ↦ familyCoefficientLinearMap H p.val.1 p.val.2

/-- Evaluation of the complete finite-window coefficient key. -/
@[simp]
theorem familyCoefficientWindowLinearMap_apply (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (F : E) (p : FiniteCoefficientWindow I L U) :
    familyCoefficientWindowLinearMap H L U F p = familyCoefficient w r F p.val.1 p.val.2 := by
  simp only [familyCoefficientWindowLinearMap, LinearMap.pi_apply, familyCoefficientLinearMap_apply]

/-- A full coefficient window containing separating positions determines every member. -/
theorem familyCoefficientWindowLinearMap_injective (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) :
    Function.Injective (familyCoefficientWindowLinearMap H L U) := by
  intro F G hFG
  apply hp
  funext j
  have hj := congrFun hFG ⟨p j, hpBounds j⟩
  simpa only [familyCoefficientWindowLinearMap_apply, selectedFamilyCoefficients_apply] using hj

/-- Reconstruction reads the selected coefficients from a full window. -/
def reconstructFamilyMemberFromWindow (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) :
    (FiniteCoefficientWindow I L U → ℂ) →ₗ[ℂ] E :=
  reconstructFamilyMember H p hp ∘ₗ
    LinearMap.pi fun j ↦ LinearMap.proj ⟨p j, hpBounds j⟩

/-- Reconstruction from a full window uses exactly its selected positions. -/
@[simp]
theorem reconstructFamilyMemberFromWindow_def (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective (selectedFamilyCoefficients H p))
    (v : FiniteCoefficientWindow I L U → ℂ) :
    reconstructFamilyMemberFromWindow H L U p hpBounds hp v =
      reconstructFamilyMember H p hp (fun j ↦ v ⟨p j, hpBounds j⟩) := by
  rfl

/-- Reconstruction from the complete coefficient key recovers the family member. -/
theorem reconstructFamilyMemberFromWindow_familyCoefficientWindowLinearMap
    (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) (F : E) :
    reconstructFamilyMemberFromWindow H L U p hpBounds hp
      (familyCoefficientWindowLinearMap H L U F) = F := by
  simp only [reconstructFamilyMemberFromWindow_def, familyCoefficientWindowLinearMap_apply,
    reconstructFamilyMember_familyCoefficient]

/-- Reconstruction is a right inverse on the image of the full coefficient key. -/
theorem familyCoefficientWindowLinearMap_reconstructFamilyMemberFromWindow_of_mem_range
    (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective (selectedFamilyCoefficients H p))
    (v : FiniteCoefficientWindow I L U → ℂ)
    (hv : v ∈ Set.range (familyCoefficientWindowLinearMap H L U)) :
    familyCoefficientWindowLinearMap H L U
      (reconstructFamilyMemberFromWindow H L U p hpBounds hp v) = v := by
  obtain ⟨F, rfl⟩ := hv
  rw [reconstructFamilyMemberFromWindow_familyCoefficientWindowLinearMap H L U p hpBounds hp F]

/-- Every finite-dimensional family with finitely many coordinates admits a finite coefficient
window and exact reconstruction, including dimension zero and empty coordinate types. -/
theorem exists_finite_familyCoefficient_reconstruction [Finite I]
    (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    ∃ (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ),
      L ≤ 0 ∧ L ≤ U ∧
      (∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0) ∧
      ∃ hp : Function.Injective
        (selectedFamilyCoefficients H p),
      Function.Injective p ∧ (∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U) ∧
      Function.Injective (familyCoefficientWindowLinearMap H L U) ∧
      (familyCoefficientMatrix H b p).det ≠ 0 ∧
      (∀ F : E,
        reconstructFamilyMember H p hp (fun j ↦ familyCoefficient w r F (p j).1 (p j).2) = F) ∧
      (∀ v : Fin (Module.finrank ℂ E) → ℂ,
        (fun j ↦ familyCoefficient w r
          (reconstructFamilyMember H p hp v) (p j).1 (p j).2) = v) := by
  let _ : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  obtain ⟨L, hL0, hL⟩ := exists_common_familyCoefficient_lowerBound H
  obtain ⟨p, hp, hpL, hpinj⟩ := exists_injective_familyCoefficient_positions H L hL
  obtain ⟨M, hM⟩ := Finite.exists_le fun j ↦ (p j).2
  let U := max L M
  have hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U := fun j ↦
    ⟨hpL j, (hM j).trans (le_max_right L M)⟩
  exact ⟨L, U, p, hL0, le_max_left L M, hL, hpinj, hp, hpBounds,
    familyCoefficientWindowLinearMap_injective H L U p hpBounds hpinj,
    familyCoefficientMatrix_det_ne_zero H b p hpinj,
    fun F ↦ reconstructFamilyMember_familyCoefficient H p hpinj F,
    fun v ↦ funext (familyCoefficient_reconstructFamilyMember H p hpinj v)⟩

end TauCeti.UpperHalfPlane

