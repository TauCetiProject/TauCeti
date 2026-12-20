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

A finite-dimensional family of holomorphic vector-valued functions with fixed periodic
meromorphic gauges is determined by finitely many Laurent coefficients.  The selected
coefficients may be chosen as a nonsingular square minor, and hence recover every member of the
family exactly. The period `w` is a positive cusp width, not the modular weight.
The hypotheses require holomorphy on the upper half-plane, periodicity after removing each
coordinate shift, and meromorphy of those gauges at the cusp. No modular transformation law
is assumed, and the chosen upper coefficient bound depends on the actual family.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  [arXiv:1310.4458v1](https://arxiv.org/abs/1310.4458v1), §2.2, printed pp. 5–6,
  Definition 2.2 and equation (12), for the convention `X = q^λ ∑ X(n) q^n` and the
  periodic gauge `q^(-λ) X`. The finite-family separation and inverse-matrix reconstruction
  below are proved independently; they do not assert the full admissible-multiplier theory.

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

/-- Analytic hypotheses on a space of vector-valued functions: positive period, holomorphy,
periodicity of the shifted gauges, and meromorphy at the cusp. -/
structure IsShiftedMeromorphicFamily (w : ℝ) (r : I → ℂ)
    (E : Submodule ℂ (ℍ → I → ℂ)) : Prop where
  width_pos : 0 < w
  holomorphic : ∀ F : E, ∀ i, MDiff fun τ ↦ F.val τ i
  periodic : ∀ F : E, ∀ i, Periodic (shiftedGauge w r F.val i ∘ ofComplex) w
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

private theorem mdifferentiable_shiftedGauge (H : IsShiftedMeromorphicFamily w r E)
    (F : E) (i : I) : MDiff (shiftedGauge w r F.val i) := by
  have hlin : Differentiable ℂ
      (fun z : ℂ ↦ (-2 * (Real.pi : ℂ) * Complex.I * r i / (w : ℂ)) * z) :=
    differentiable_id.const_mul _
  exact (hlin.cexp.mdifferentiable.comp mdifferentiable_coe).mul (H.holomorphic F i)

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
  have hg := eq_of_laurentQExpansion_eq H.width_pos (H.periodic F i)
    (by intro z; rfl) (H.meromorphic F i) (meromorphicAt_cuspFunction_const (h := w) 0)
    (mdifferentiable_shiftedGauge H F i) mdifferentiable_const (by simpa using hseries)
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

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- A finite-dimensional family has a common integral lower bound for all coordinate Laurent
coefficients. -/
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
        Function.Injective (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2) := by
  classical
  obtain ⟨c, hc⟩ := Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot
    (familyCoefficientDualOfLE H L) (iInf_ker_familyCoefficientDualOfLE H L hL)
  refine ⟨fun j ↦ (c j).val, ?_, fun j ↦ (c j).property, ?_⟩
  · intro a b hab
    by_contra hne
    obtain ⟨F, hF⟩ := hc.surjective ((Pi.single a (1 : ℂ) : Fin (Module.finrank ℂ E) → ℂ))
    have ha : familyCoefficientDualOfLE H L (c a) F =
        (Pi.single a (1 : ℂ) : Fin (Module.finrank ℂ E) → ℂ) a := by
      simpa only [LinearMap.pi_apply, Function.comp_apply] using congrFun hF a
    have hb : familyCoefficientDualOfLE H L (c b) F =
        (Pi.single a (1 : ℂ) : Fin (Module.finrank ℂ E) → ℂ) b := by
      simpa only [LinearMap.pi_apply, Function.comp_apply] using congrFun hF b
    have heq := congrArg (fun p ↦ familyCoefficientDualOfLE H L p F) (Subtype.ext hab)
    rw [ha, hb] at heq
    simp [Ne.symm hne] at heq
  · intro F G hFG
    apply hc.injective
    ext j
    change familyCoefficientLinearMap H (c j).val.1 (c j).val.2 F =
      familyCoefficientLinearMap H (c j).val.1 (c j).val.2 G
    exact congrFun hFG j

end FiniteDimensional

/-- The selected coefficients form a linear equivalence when they separate the family. -/
def familyCoefficientLinearEquiv (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) :
    E ≃ₗ[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
  let φ := LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2
  let _ : FiniteDimensional ℂ E := FiniteDimensional.of_injective φ hp
  φ.linearEquivOfInjective hp (by simp)

/-- The underlying linear map of the selected coefficient equivalence. -/
@[simp]
theorem familyCoefficientLinearEquiv_toLinearMap
    (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) :
    (familyCoefficientLinearEquiv H p hp).toLinearMap =
      LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2 := by
  apply LinearMap.ext
  intro F
  change familyCoefficientLinearEquiv H p hp F =
    (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2) F
  simp only [familyCoefficientLinearEquiv, LinearMap.linearEquivOfInjective_apply]

/-- Evaluation of the selected coefficient equivalence. -/
@[simp]
theorem familyCoefficientLinearEquiv_apply (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) (F : E) :
    familyCoefficientLinearEquiv H p hp F =
      fun j ↦ familyCoefficient w r F (p j).1 (p j).2 := by
  ext j
  simp only [familyCoefficientLinearEquiv, LinearMap.linearEquivOfInjective_apply,
    LinearMap.pi_apply, familyCoefficientLinearMap_apply]

/-- The representing matrix of the selected coefficient linear map in a family basis. -/
def familyCoefficientMatrix (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ) :
    Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
  LinearMap.toMatrix b (Pi.basisFun ℂ _)
    (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)

/-- Entrywise evaluation of the selected coefficient matrix. -/
@[simp]
theorem familyCoefficientMatrix_apply (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (j k : Fin (Module.finrank ℂ E)) :
    familyCoefficientMatrix H b p j k = familyCoefficient w r (b k) (p j).1 (p j).2 := by
  simp only [familyCoefficientMatrix, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    LinearMap.pi_apply, familyCoefficientLinearMap_apply]

/-- The coefficient matrix of a separating selection has nonzero determinant. -/
theorem familyCoefficientMatrix_det_ne_zero (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) :
    (familyCoefficientMatrix H b p).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [familyCoefficientMatrix, LinearMap.isUnit_det_toMatrix_iff_bijective]
  simpa only [← LinearEquiv.coe_toLinearMap, familyCoefficientLinearEquiv_toLinearMap]
    using (familyCoefficientLinearEquiv H p hp).bijective

/-- Reconstruction from the selected coefficients by the inverse linear equivalence. -/
def reconstructFamilyMember (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : Fin (Module.finrank ℂ E) → ℂ) : E :=
  (familyCoefficientLinearEquiv H p hp).symm v

/-- The defining inverse-equivalence formula for reconstruction. -/
theorem reconstructFamilyMember_def (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : Fin (Module.finrank ℂ E) → ℂ) :
    reconstructFamilyMember H p hp v = (familyCoefficientLinearEquiv H p hp).symm v := by
  simp only [reconstructFamilyMember]

/-- Reconstruction from selected coefficients recovers the whole family member. -/
theorem reconstructFamilyMember_familyCoefficient (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) (F : E) :
    reconstructFamilyMember H p hp (fun j ↦ familyCoefficient w r F (p j).1 (p j).2) = F := by
  rw [reconstructFamilyMember_def, ← familyCoefficientLinearEquiv_apply H p hp F]
  exact (familyCoefficientLinearEquiv H p hp).symm_apply_apply F

/-- Reconstructing any selected coefficient vector returns exactly those coefficients. -/
theorem familyCoefficient_reconstructFamilyMember (H : IsShiftedMeromorphicFamily w r E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : Fin (Module.finrank ℂ E) → ℂ) :
    (fun j ↦ familyCoefficient w r (reconstructFamilyMember H p hp v) (p j).1 (p j).2) = v := by
  rw [← familyCoefficientLinearEquiv_apply, reconstructFamilyMember_def]
  exact (familyCoefficientLinearEquiv H p hp).apply_symm_apply v

/-- The inverse-equivalence reconstruction is also the inverse-matrix formula in every basis. -/
theorem reconstructFamilyMember_eq_sum (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : Fin (Module.finrank ℂ E) → ℂ) :
    reconstructFamilyMember H p hp v =
      ∑ k, ((familyCoefficientMatrix H b p)⁻¹).mulVec v k • b k := by
  let A := familyCoefficientMatrix H b p
  let F := reconstructFamilyMember H p hp v
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (familyCoefficientMatrix_det_ne_zero H b p hp)
  have hmatrix : A.mulVec (b.repr F) = v := by
    let φ := LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2
    have h := φ.toMatrix_mulVec_repr b (Pi.basisFun ℂ _) F
    change A.mulVec (b.repr F) =
      (fun j ↦ familyCoefficient w r F (p j).1 (p j).2) at h
    exact h.trans (familyCoefficient_reconstructFamilyMember H p hp v)
  have hcoords : b.repr F = (A⁻¹).mulVec v := by
    rw [← hmatrix, Matrix.mulVec_mulVec, A.nonsing_inv_mul hunit, Matrix.one_mulVec]
  change F = ∑ k, (A⁻¹).mulVec v k • b k
  rw [← hcoords]
  exact (b.sum_repr F).symm

/-- Coordinate-exponent pairs in the complete finite coefficient window `[L, U]`. -/
abbrev finiteCoefficientWindow (I : Type*) (L U : ℤ) :=
  {p : I × ℤ // L ≤ p.2 ∧ p.2 ≤ U}

/-- The complete finite-window coefficient key of a family member. -/
def familyCoefficientWindowLinearMap (H : IsShiftedMeromorphicFamily w r E) (L U : ℤ) :
    E →ₗ[ℂ] finiteCoefficientWindow I L U → ℂ :=
  LinearMap.pi fun p ↦ familyCoefficientLinearMap H p.val.1 p.val.2

/-- Evaluation of the complete finite-window coefficient key. -/
@[simp]
theorem familyCoefficientWindowLinearMap_apply (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (F : E) (p : finiteCoefficientWindow I L U) :
    familyCoefficientWindowLinearMap H L U F p = familyCoefficient w r F p.val.1 p.val.2 := by
  simp only [familyCoefficientWindowLinearMap, LinearMap.pi_apply, familyCoefficientLinearMap_apply]

/-- A full coefficient window containing separating positions determines every member. -/
theorem familyCoefficientWindowLinearMap_injective (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) :
    Function.Injective (familyCoefficientWindowLinearMap H L U) := by
  intro F G hFG
  apply hp
  funext j
  have hj := congrFun hFG ⟨p j, hpBounds j⟩
  simpa only [familyCoefficientWindowLinearMap_apply, LinearMap.pi_apply,
    familyCoefficientLinearMap_apply] using hj

/-- Reconstruction reads the selected coefficients from a full window. -/
def reconstructFamilyMemberFromWindow (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : finiteCoefficientWindow I L U → ℂ) : E :=
  reconstructFamilyMember H p hp fun j ↦ v ⟨p j, hpBounds j⟩

/-- Reconstruction from a full window uses exactly its selected positions. -/
@[simp]
theorem reconstructFamilyMemberFromWindow_def (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : finiteCoefficientWindow I L U → ℂ) :
    reconstructFamilyMemberFromWindow H L U p hpBounds hp v =
      reconstructFamilyMember H p hp (fun j ↦ v ⟨p j, hpBounds j⟩) := by
  simp only [reconstructFamilyMemberFromWindow]

/-- Reconstruction from the complete coefficient key recovers the family member. -/
theorem reconstructFamilyMemberFromWindow_familyCoefficientWindowLinearMap
    (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) (F : E) :
    reconstructFamilyMemberFromWindow H L U p hpBounds hp
      (familyCoefficientWindowLinearMap H L U F) = F := by
  simp only [reconstructFamilyMemberFromWindow_def, familyCoefficientWindowLinearMap_apply,
    reconstructFamilyMember_familyCoefficient]

/-- Reconstruction is a right inverse on the image of the full coefficient key. -/
theorem familyCoefficientWindowLinearMap_reconstructFamilyMemberFromWindow_of_mem_range
    (H : IsShiftedMeromorphicFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : finiteCoefficientWindow I L U → ℂ)
    (hv : v ∈ Set.range (familyCoefficientWindowLinearMap H L U)) :
    familyCoefficientWindowLinearMap H L U
      (reconstructFamilyMemberFromWindow H L U p hpBounds hp v) = v := by
  obtain ⟨F, rfl⟩ := hv
  rw [reconstructFamilyMemberFromWindow_familyCoefficientWindowLinearMap H L U p hpBounds hp F]

/-- Every finite-dimensional family admits a finite coefficient window and exact reconstruction,
including dimension zero and empty coordinate types. -/
theorem exists_finite_familyCoefficient_reconstruction [Finite I]
    (H : IsShiftedMeromorphicFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    ∃ (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ),
      L ≤ 0 ∧ L ≤ U ∧
      (∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0) ∧
      ∃ hp : Function.Injective
        (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2),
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
    fun v ↦ familyCoefficient_reconstructFamilyMember H p hpinj v⟩

end TauCeti.UpperHalfPlane

