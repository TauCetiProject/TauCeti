/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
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

/-- Analytic hypotheses on a space of vector-valued functions: positive width, holomorphy
on the upper half-plane, and meromorphy of the shifted gauges at the cusp. -/
structure IsShiftedMeromorphicFamily (w : ℝ) (r : I → ℂ)
    (E : Submodule ℂ (ℍ → I → ℂ)) : Prop where
  width_pos : 0 < w
  holomorphic : ∀ F : E, ∀ i, MDiff fun τ ↦ F.val τ i
  meromorphic : ∀ F : E, ∀ i,
    MeromorphicAt (cuspFunction w (gaugeComponent w r F.val i)) 0

variable {w : ℝ} {r : I → ℂ} {E : Submodule ℂ (ℍ → I → ℂ)}

/-- Coefficient extraction is complex-linear on the actual family. -/
def familyCoefficientLinearMap (H : IsShiftedMeromorphicFamily w r E) (i : I) (n : ℤ) :
    E →ₗ[ℂ] ℂ where
  toFun F := gaugeCoeff w r F.val i n
  map_add' F G := by
    simp only [Submodule.coe_add]
    exact gaugeCoeff_add (H.meromorphic F i) (H.meromorphic G i) n
  map_smul' c F := by
    simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
    exact gaugeCoeff_smul (H.meromorphic F i) c n

@[simp]
theorem familyCoefficientLinearMap_apply (H : IsShiftedMeromorphicFamily w r E)
    (F : E) (i : I) (n : ℤ) :
    familyCoefficientLinearMap H i n F = gaugeCoeff w r F.val i n := by
  simp [familyCoefficientLinearMap]

/-- The linear map recording exactly the family coefficients at an indexed selection of
coordinate-exponent pairs. -/
def selectedFamilyCoefficients {κ : Type*} (H : IsShiftedMeromorphicFamily w r E)
    (p : κ → I × ℤ) : E →ₗ[ℂ] κ → ℂ :=
  LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2

/-- Evaluation of the selected coefficient linear map. -/
@[simp]
theorem selectedFamilyCoefficients_apply {κ : Type*} (H : IsShiftedMeromorphicFamily w r E)
    (p : κ → I × ℤ) (F : E) :
    selectedFamilyCoefficients H p F =
      fun j ↦ gaugeCoeff w r F.val (p j).1 (p j).2 := by
  ext j
  simp only [selectedFamilyCoefficients, LinearMap.pi_apply, familyCoefficientLinearMap_apply]

/-- All coordinate coefficients, as one linear map. -/
def allFamilyCoefficients (H : IsShiftedMeromorphicFamily w r E) : E →ₗ[ℂ] I × ℤ → ℂ :=
  selectedFamilyCoefficients H id

@[simp]
theorem allFamilyCoefficients_apply (H : IsShiftedMeromorphicFamily w r E)
    (F : E) (p : I × ℤ) :
    allFamilyCoefficients H F p = gaugeCoeff w r F.val p.1 p.2 := by
  simp only [allFamilyCoefficients, selectedFamilyCoefficients_apply, id_eq]

/-- If every coefficient of a family member vanishes, then the actual vector-valued function is
zero on the whole upper half-plane. -/
theorem eq_zero_of_forall_gaugeCoeff_eq_zero
    (H : IsShiftedMeromorphicFamily w r E) (F : E)
    (hF : ∀ i n, gaugeCoeff w r F.val i n = 0) : F = 0 := by
  apply Subtype.ext
  funext τ i
  rw [Submodule.coe_zero, Pi.zero_apply, Pi.zero_apply]
  have hseries : laurentQExpansion w (gaugeComponent w r F.val i) = 0 := by
    ext n
    simpa only [gaugeCoeff_def, HahnSeries.coeff_zero] using hF i n
  have hg : gaugeComponent w r F.val i = (0 : ℍ → ℂ) :=
    eq_of_laurentQExpansion_eq H.width_pos
      (by
        rw [gaugeComponent_def]
        exact mdifferentiable_exponentGauge (H.holomorphic F i))
      (by simpa only [Pi.zero_def] using (mdifferentiable_const (c := (0 : ℂ))))
      (H.meromorphic F i)
      (by simpa only [Pi.zero_def] using (meromorphicAt_cuspFunction_const (h := w) 0))
      (hseries.trans (laurentQExpansion_zero w).symm)
  have hvalue := exp_mul_exponentGauge w (r i) (fun z ↦ F.val z i) τ
  rw [← gaugeComponent_def, hg] at hvalue
  simpa only [Pi.zero_apply, mul_zero] using hvalue.symm

/-- The complete coefficient map determines every member of the family. -/
theorem allFamilyCoefficients_injective (H : IsShiftedMeromorphicFamily w r E) :
    Function.Injective (allFamilyCoefficients H) := by
  rw [← LinearMap.ker_eq_bot]
  ext F
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hF
    apply eq_zero_of_forall_gaugeCoeff_eq_zero H F
    intro i n
    have := congrFun hF (i, n)
    simpa using this
  · rintro rfl
    simp

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- A finite-dimensional family with finitely many coordinates has a common integral lower
bound for all coordinate Laurent coefficients. -/
theorem exists_forall_gaugeCoeff_eq_zero_of_lt [Finite I]
    (H : IsShiftedMeromorphicFamily w r E) :
    ∃ L : ℤ, L ≤ 0 ∧
      ∀ (F : E) (i : I) (n : ℤ), n < L → gaugeCoeff w r F.val i n = 0 := by
  let := Fintype.ofFinite I
  let D := Module.finrank ℂ E
  let b : Module.Basis (Fin D) ℂ E := Module.finBasis ℂ E
  choose k hk using fun p : Fin D × I ↦
    exists_neg_le_meromorphicOrderAt_cuspFunction w
      (gaugeComponent w r (b p.1).val p.2)
  let K : ℕ := Finset.univ.sup k
  refine ⟨-(K : ℤ), neg_nonpos.mpr (by positivity), fun F i n hn ↦ ?_⟩
  rw [← familyCoefficientLinearMap_apply H F i n]
  rw [← b.sum_repr F, map_sum]
  apply Finset.sum_eq_zero
  intro j _hj
  rw [map_smul, smul_eq_mul]
  suffices gaugeCoeff w r (b j).val i n = 0 by
    rw [familyCoefficientLinearMap_apply, this, mul_zero]
  rw [gaugeCoeff_def]
  apply laurentQExpansion_coeff_eq_zero_of_lt_neg (k := K)
  · have hle : k (j, i) ≤ K := by
      exact Finset.le_sup (s := Finset.univ) (f := k) (by simp)
    have hz : -(K : ℤ) ≤ -(k (j, i) : ℤ) := neg_le_neg (by exact_mod_cast hle)
    exact (WithTop.coe_le_coe.mpr hz).trans (hk (j, i))
  · exact hn

omit [FiniteDimensional ℂ E] in
/-- Coefficients above a common lower bound have no common kernel other than zero. -/
theorem iInf_ker_familyCoefficientLinearMap_eq_bot
    (H : IsShiftedMeromorphicFamily w r E) (L : ℤ)
    (hL : ∀ (F : E) (i : I) (n : ℤ), n < L → gaugeCoeff w r F.val i n = 0) :
    (⨅ p : {p : I × ℤ // L ≤ p.2},
      LinearMap.ker (familyCoefficientLinearMap H p.val.1 p.val.2)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro F hF
  rw [Submodule.mem_bot]
  apply eq_zero_of_forall_gaugeCoeff_eq_zero H F
  intro i n
  by_cases hn : L ≤ n
  · have hmem : F ∈ LinearMap.ker (familyCoefficientLinearMap H i n) :=
      (Submodule.mem_iInf _).mp hF ⟨(i, n), hn⟩
    simpa only [familyCoefficientLinearMap_apply] using LinearMap.mem_ker.mp hmem
  · exact hL F i n (lt_of_not_ge hn)

/-- Exactly `finrank ℂ E` distinct positions above the lower bound determine every member. -/
theorem exists_injective_selectedFamilyCoefficients
    (H : IsShiftedMeromorphicFamily w r E)
    (L : ℤ)
    (hL : ∀ (F : E) (i : I) (n : ℤ), n < L → gaugeCoeff w r F.val i n = 0) :
    ∃ p : Fin (Module.finrank ℂ E) → I × ℤ,
      Function.Injective p ∧ (∀ j, L ≤ (p j).2) ∧
        Function.Injective (selectedFamilyCoefficients H p) := by
  classical
  obtain ⟨c, hcinj, hc⟩ := Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot
    (K := ℂ) (V := E) (ι := {p : I × ℤ // L ≤ p.2})
    (fun p ↦ familyCoefficientLinearMap H p.val.1 p.val.2)
    (iInf_ker_familyCoefficientLinearMap_eq_bot H L hL)
  refine ⟨fun j ↦ (c j).val, Subtype.val_injective.comp hcinj,
    fun j ↦ (c j).property, ?_⟩
  intro F G hFG
  apply hc.injective
  ext j
  simpa only [selectedFamilyCoefficients_apply, LinearMap.pi_apply, Function.comp_apply,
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
      fun j ↦ gaugeCoeff w r F.val (p j).1 (p j).2 := by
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
def familyCoefficientMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (H : IsShiftedMeromorphicFamily w r E) (b : Module.Basis ι ℂ E)
    (p : κ → I × ℤ) : Matrix κ ι ℂ :=
  LinearMap.toMatrix b (Pi.basisFun ℂ _)
    (selectedFamilyCoefficients H p)

/-- The coefficient matrix is the matrix of the selected-coefficient map in the supplied source
basis and the standard function-space basis. -/
theorem familyCoefficientMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (H : IsShiftedMeromorphicFamily w r E) (b : Module.Basis ι ℂ E)
    (p : κ → I × ℤ) :
    familyCoefficientMatrix H b p =
      LinearMap.toMatrix b (Pi.basisFun ℂ κ) (selectedFamilyCoefficients H p) :=
  by simp only [familyCoefficientMatrix]

/-- The possibly rectangular coefficient matrix sends basis coordinates to the selected
coefficients. -/
theorem familyCoefficientMatrix_mulVec_repr {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Finite κ]
    (H : IsShiftedMeromorphicFamily w r E) (b : Module.Basis ι ℂ E)
    (p : κ → I × ℤ) (F : E) :
    (familyCoefficientMatrix H b p).mulVec (b.repr F) = selectedFamilyCoefficients H p F := by
  rw [familyCoefficientMatrix_def, LinearMap.toMatrix_mulVec_repr]
  exact funext (Pi.basisFun_repr ℂ κ (selectedFamilyCoefficients H p F))

/-- Entrywise evaluation of the selected coefficient matrix. -/
@[simp]
theorem familyCoefficientMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (H : IsShiftedMeromorphicFamily w r E) (b : Module.Basis ι ℂ E)
    (p : κ → I × ℤ) (j : κ) (k : ι) :
    familyCoefficientMatrix H b p j k = gaugeCoeff w r (b k).val (p j).1 (p j).2 := by
  simp only [familyCoefficientMatrix_def, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    selectedFamilyCoefficients_apply]

/-- The coefficient matrix of a separating selection has nonzero determinant. -/
theorem familyCoefficientMatrix_det_ne_zero (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) :
    (familyCoefficientMatrix H b p).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [familyCoefficientMatrix_def, LinearMap.isUnit_det_toMatrix_iff_bijective]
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
theorem reconstructFamilyMember_gaugeCoeff (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p)) (F : E) :
    reconstructFamilyMember H p hp (fun j ↦ gaugeCoeff w r F.val (p j).1 (p j).2) = F := by
  rw [reconstructFamilyMember_def, ← familyCoefficientLinearEquiv_apply H p hp F]
  exact (familyCoefficientLinearEquiv H p hp).symm_apply_apply F

/-- Reconstructing a selected coefficient vector returns each of its coordinates. -/
@[simp]
theorem gaugeCoeff_reconstructFamilyMember (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective (selectedFamilyCoefficients H p))
    (v : Fin (Module.finrank ℂ E) → ℂ) (j : Fin (Module.finrank ℂ E)) :
    gaugeCoeff w r (reconstructFamilyMember H p hp v).val (p j).1 (p j).2 = v j := by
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
  have h := LinearEquiv.symm_apply_eq_sum_inv_toMatrix_mulVec_smul b (Pi.basisFun ℂ _)
    (familyCoefficientLinearEquiv H p hp) v
  rw [show ⇑((Pi.basisFun ℂ _).repr v) = v from funext (Pi.basisFun_repr ℂ _ v)] at h
  simpa only [familyCoefficientMatrix_def, familyCoefficientLinearEquiv_toLinearMap] using h

/-- Coordinate-exponent pairs in the complete finite coefficient window `[L, U]`. -/
abbrev FiniteCoefficientWindow (I : Type*) (L U : ℤ) :=
  {p : I × ℤ // L ≤ p.2 ∧ p.2 ≤ U}

instance [Finite I] : Finite (FiniteCoefficientWindow I L U) :=
  Finite.of_injective
    (fun p : FiniteCoefficientWindow I L U ↦
      ((p.val.1, ⟨p.val.2, p.property⟩) : I × Set.Icc L U))
    (fun _p _q h ↦ Subtype.ext (Prod.ext (congrArg (fun x : I × Set.Icc L U ↦ x.1) h)
      (congrArg (fun x : I × Set.Icc L U ↦ x.2.val) h)))

/-- The complete finite-window coefficient key of a family member. -/
def familyCoefficientWindowLinearMap (H : IsShiftedMeromorphicFamily w r E) (L U : ℤ) :
    E →ₗ[ℂ] FiniteCoefficientWindow I L U → ℂ :=
  selectedFamilyCoefficients H Subtype.val

/-- Evaluation of the complete finite-window coefficient key. -/
@[simp]
theorem familyCoefficientWindowLinearMap_apply (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (F : E) (p : FiniteCoefficientWindow I L U) :
    familyCoefficientWindowLinearMap H L U F p = gaugeCoeff w r F.val p.val.1 p.val.2 := by
  simp only [familyCoefficientWindowLinearMap, selectedFamilyCoefficients_apply]

/-- A full coefficient window containing separating positions determines every member. -/
theorem familyCoefficientWindowLinearMap_injective {κ : Type*}
    (H : IsShiftedMeromorphicFamily w r E) (L U : ℤ) (p : κ → I × ℤ)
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
    reconstructFamilyMember_gaugeCoeff]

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
theorem exists_finite_gaugeCoeff_reconstruction [Finite I]
    (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    ∃ (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ),
      L ≤ 0 ∧ L ≤ U ∧
      (∀ (F : E) (i : I) (n : ℤ), n < L → gaugeCoeff w r F.val i n = 0) ∧
      ∃ hp : Function.Injective
        (selectedFamilyCoefficients H p),
      Function.Injective p ∧ (∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U) ∧
      Function.Injective (familyCoefficientWindowLinearMap H L U) ∧
      (familyCoefficientMatrix H b p).det ≠ 0 ∧
      (∀ F : E,
        reconstructFamilyMember H p hp (fun j ↦ gaugeCoeff w r F.val (p j).1 (p j).2) = F) ∧
      (∀ v : Fin (Module.finrank ℂ E) → ℂ,
        (fun j ↦ gaugeCoeff w r
          (reconstructFamilyMember H p hp v : ℍ → I → ℂ) (p j).1 (p j).2) = v) := by
  let _ : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  obtain ⟨L, hL0, hL⟩ := exists_forall_gaugeCoeff_eq_zero_of_lt H
  obtain ⟨p, hp, hpL, hpinj⟩ := exists_injective_selectedFamilyCoefficients H L hL
  obtain ⟨M, hM⟩ := Finite.exists_le fun j ↦ (p j).2
  let U := max L M
  have hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U := fun j ↦
    ⟨hpL j, (hM j).trans (le_max_right L M)⟩
  exact ⟨L, U, p, hL0, le_max_left L M, hL, hpinj, hp, hpBounds,
    familyCoefficientWindowLinearMap_injective H L U p hpBounds hpinj,
    familyCoefficientMatrix_det_ne_zero H b p hpinj,
    fun F ↦ reconstructFamilyMember_gaugeCoeff H p hpinj F,
    fun v ↦ funext (gaugeCoeff_reconstructFamilyMember H p hpinj v)⟩

end TauCeti.UpperHalfPlane
