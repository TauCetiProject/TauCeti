/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.Polynomial
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Exponentials of bounded operators

This file records facts about the exponential of a continuous linear endomorphism of a normed
space. The norm bounds for exponentials in a general normed algebra live in
`TauCeti/Analysis/Normed/Algebra/Exponential.lean`.

## Main results

* `ContinuousLinearMap.restrictScalars_exp`: scalar restriction commutes with the exponential.

* `ContinuousLinearMap.exp_add_smul`, `ContinuousLinearMap.exp_add_smul_apply`: exponentials of
  scalar multiples of a bounded operator compose additively.
* `ContinuousLinearMap.hasDerivAt_exp_smul_apply`, `ContinuousLinearMap.apply_exp_smul_apply`: the
  orbit `t ↦ exp (t • A) z` has derivative `exp (t • A) (A z)`, and `A` commutes with `exp (t • A)`.
* `ContinuousLinearMap.expEquiv`: the exponential of a bounded operator as a continuous linear
  automorphism with inverse `exp (-B)`, with `ContinuousLinearMap.coe_expEquiv` and
  `ContinuousLinearMap.coe_expEquiv_symm` identifying it and its inverse with `exp B` and
  `exp (-B)`.
* `ContinuousLinearMap.exp_apply_of_apply_eq_smul` and
  `ContinuousLinearMap.exp_apply_of_apply_eq_smul_of_finiteDimensional`: the exponential of an
  operator acts on an eigenvector by the scalar exponential of the eigenvalue, in a Banach space
  and in a finite-dimensional Hausdorff topological vector space.
* `ContinuousLinearMap.exp_apply_eq_cos_smul_add_sin_smul`: the exponential of a real operator
  acting on a pair of vectors `x, y` by `x ↦ a y`, `y ↦ -a x` rotates `x` by the angle `a`.
* `ContinuousLinearMap.exp_apply_of_apply_eq_zero`: the exponential of an operator fixes its kernel.
* `ContinuousLinearMap.exp_apply_eq_self_iff`: if `‖B‖ < log 2`, the fixed vectors of `exp B` are
  the kernel of `B`.
* `ContinuousLinearMap.spectrum_exp`: in finite dimension, the spectrum of `exp N` is the image of
  the spectrum of `N` under the exponential.
* `ContinuousLinearMap.toMatrix_exp`: in a basis of a finite-dimensional space, the matrix of
  `exp L` is the matrix exponential of the matrix of `L`.
* `ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral`: the Duhamel identity
  `exp (t • B) x - x = ∫₀ᵗ exp (u • B) (B x) du` for the orbits of a real bounded operator.
* `ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt`: a continuous function on `[0, ∞)`
  with right derivative `A (z t)` is the linear flow `t ↦ exp (t • A) (z 0)` of its initial value.
* `NormedSpace.exp_conj_continuousLinearEquiv` and
  `NormedSpace.exp_conj_continuousLinearEquiv_of_finiteDimensional`: the operator exponential
  commutes with conjugation by a continuous linear equivalence into a topological vector space
  whose endomorphism ring carries a Hausdorff topological-ring topology.
-/

public section

open NormedSpace

namespace ContinuousLinearMap

section Operator

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- Restricting a bounded operator to real scalars commutes with the exponential. -/
theorem restrictScalars_exp [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] (A : X →L[𝕜] X) :
    (exp A).restrictScalars ℝ = exp (A.restrictScalars ℝ) := by
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  let φ : (X →L[𝕜] X) →+* (X →L[ℝ] X) :=
    { toFun := restrictScalars ℝ
      map_one' := by
        ext x
        simp only [coe_restrictScalars', one_apply_eq_self]
      map_mul' := by
        intro B C
        ext x
        simp only [coe_restrictScalars', mul_apply_eq_comp]
      map_zero' := restrictScalars_zero
      map_add' := restrictScalars_add }
  have hφ : Continuous φ := by
    -- The local rational normed algebras carry the operator norm topologies. Expose the
    -- underlying restriction map in those topologies to apply the restriction isometry.
    change Continuous (fun B : X →L[𝕜] X => B.restrictScalars ℝ)
    exact (restrictScalarsIsometry 𝕜 X X ℝ ℝ).continuous
  exact NormedSpace.map_exp φ hφ A

/-- Exponentials of scalar multiples of the same bounded operator split over addition. -/
theorem exp_add_smul (A : X →L[𝕜] X) (s t : 𝕜) :
    exp ((s + t) • A) = (exp (s • A)).comp (exp (t • A)) := by
  exact (NormedSpace.exp_add_smul A s t).trans (ContinuousLinearMap.mul_def _ _)

/-- Pointwise form of `ContinuousLinearMap.exp_add_smul`:
`exp ((s + t) • A) x = exp (s • A) (exp (t • A) x)`. -/
theorem exp_add_smul_apply (A : X →L[𝕜] X) (s t : 𝕜) (x : X) :
    exp ((s + t) • A) x = exp (s • A) (exp (t • A) x) := by
  rw [ContinuousLinearMap.exp_add_smul, ContinuousLinearMap.comp_apply]

/-- The orbit `t ↦ exp (t • A) z` of a bounded operator has derivative `exp (t • A) (A z)`. -/
theorem hasDerivAt_exp_smul_apply (A : X →L[𝕜] X) (t : 𝕜) (z : X) :
    HasDerivAt (fun s : 𝕜 ↦ exp (s • A) z) (exp (t • A) (A z)) t := by
  simpa [mul_apply_eq_comp] using
    (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const t z)

omit [CompleteSpace X] in
/-- A bounded operator commutes with the exponentials of its scalar multiples:
`A (exp (t • A) z) = exp (t • A) (A z)`. -/
theorem apply_exp_smul_apply (A : X →L[𝕜] X) (t : 𝕜) (z : X) :
    A (exp (t • A) z) = exp (t • A) (A z) := by
  simpa [mul_apply_eq_comp] using congr($(((Commute.refl A).smul_right t).exp_right) z)

/-- The exponential `exp B` of a continuous endomorphism of a Banach space, as a continuous linear
automorphism with inverse `exp (-B)`. -/
noncomputable def expEquiv (B : X →L[𝕜] X) : X ≃L[𝕜] X :=
  .ofContinuousLinearMap (exp B) (exp (-B))
    (by
      let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
      rw [← ContinuousLinearMap.mul_def, ← exp_add_of_commute (Commute.refl B).neg_right,
        add_neg_cancel, exp_zero, ContinuousLinearMap.one_def])
    (by
      let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
      rw [← ContinuousLinearMap.mul_def, ← exp_add_of_commute (Commute.refl B).neg_left,
        neg_add_cancel, exp_zero, ContinuousLinearMap.one_def])

@[simp]
theorem expEquiv_apply (B : X →L[𝕜] X) (x : X) :
    B.expEquiv x = exp B x :=
  (rfl)

@[simp]
theorem expEquiv_symm_apply (B : X →L[𝕜] X) (x : X) :
    B.expEquiv.symm x = exp (-B) x :=
  (rfl)

@[simp]
theorem coe_expEquiv (B : X →L[𝕜] X) :
    (B.expEquiv : X →L[𝕜] X) = exp B :=
  ContinuousLinearMap.ext B.expEquiv_apply

@[simp]
theorem coe_expEquiv_symm (B : X →L[𝕜] X) :
    (B.expEquiv.symm : X →L[𝕜] X) = exp (-B) :=
  ContinuousLinearMap.ext B.expEquiv_symm_apply

/-- **The exponential of an operator acts exponentially on an eigenvector.** If `B x = μ • x`,
then `exp B x = exp μ • x`. The statement also covers `x = 0`, without requiring a bundled
`Module.End.HasEigenvector` witness. -/
theorem exp_apply_of_apply_eq_smul (B : X →L[𝕜] X) {x : X} {μ : 𝕜}
    (hx : B x = μ • x) : exp B x = exp μ • x := by
  have hpow (n : ℕ) : (B ^ n) x = μ ^ n • x := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, hn, smul_smul, ← pow_succ']
  have hop := (exp_series_hasSum_exp' (𝕂 := 𝕜) B).mapL (ContinuousLinearMap.apply 𝕜 X x)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow, smul_smul] at hop
  have hscalar := (exp_series_hasSum_exp' (𝕂 := 𝕜) μ).smul_const x
  simp only [smul_eq_mul] at hscalar
  exact hop.unique hscalar

/-- The exponential of an operator fixes every vector in its kernel: if `B x = 0`, then
`exp B x = x`. -/
theorem _root_.ContinuousLinearMap.exp_apply_of_apply_eq_zero {B : X →L[𝕜] X} {x : X}
    (hx : B x = 0) : exp B x = x := by
  simpa using B.exp_apply_of_apply_eq_smul (μ := 0) (by rw [hx, zero_smul])

/-- **The fixed vectors of a small exponential are the kernel.** If `‖B‖ < log 2`, then `exp B`
fixes `x` exactly when `B x = 0`. The bound is needed: for `B = 2π J`, the generator of the
rotations of the plane, `exp B = 1` fixes every vector while `B` has trivial kernel. -/
theorem _root_.ContinuousLinearMap.exp_apply_eq_self_iff {B : X →L[𝕜] X} (hB : ‖B‖ < Real.log 2)
    {x : X} : exp B x = x ↔ B x = 0 := by
  refine ⟨fun h ↦ ?_, ContinuousLinearMap.exp_apply_of_apply_eq_zero⟩
  -- Factor `exp B - 1` as `φ(-B) * B`, where `φ(a) = (1 - exp (-a)) / a` is the series
  -- `oneSubExpNegDivSelf`, which is invertible in this range.
  obtain ⟨u, hu⟩ := isUnit_oneSubExpNegDivSelf (𝕂 := 𝕜) (a := -B) (by rwa [norm_neg])
  have hfac : (u : X →L[𝕜] X) * B = exp B - 1 := by
    have h := oneSubExpNegDivSelf_mul (𝕂 := 𝕜) (-B)
    rw [neg_neg, mul_neg] at h
    rw [hu, ← neg_sub, ← h, neg_neg]
  have hux : (u : X →L[𝕜] X) (B x) = 0 := by
    rw [← mul_apply_eq_comp, hfac, sub_apply, h, one_apply_eq_self, sub_self]
  have h' := congrArg (↑u⁻¹ : X →L[𝕜] X) hux
  rwa [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self, map_zero] at h'

end Operator

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

open Polynomial in
/-- **Spectral mapping for the exponential in finite dimension.** For an operator `N` on a
finite-dimensional complex normed space, the spectrum of `exp N` is the image of the spectrum of
`N` under the exponential. -/
theorem spectrum_exp (N : V →L[ℂ] V) :
    spectrum ℂ (exp N) = exp '' spectrum ℂ N := by
  have := FiniteDimensional.completeSpace ℂ V
  -- The inclusion `⊇` is `exp_mem_spectrum_exp`. For `⊆`, `exp N` is a polynomial `P (N)`, so its
  -- spectrum consists of the values `P (μ)` at the eigenvalues `μ` of `N`, and an eigenvector for
  -- `μ` shows `P (μ) = exp μ`.
  refine subset_antisymm (fun z hz ↦ ?_)
    (Set.image_subset_iff.mpr fun μ hμ ↦ exp_mem_spectrum_exp N hμ)
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [spectrum.of_subsingleton] at hz
  obtain ⟨P, hP⟩ := TauCeti.exists_aeval_eq_exp (𝕜 := ℂ) N
  rw [← hP, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty N)] at hz
  obtain ⟨μ, hμ, rfl⟩ := hz
  refine ⟨μ, hμ, ?_⟩
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  -- `P (N)` acts on the eigenvector `v` by `P (μ)`, and `exp N` by `exp μ`.
  have h := Module.End.aeval_apply_of_hasEigenvector (p := P) hv
  rw [← ContinuousLinearMap.toLinearMap_aeval, ContinuousLinearMap.coe_coe, hP,
    ContinuousLinearMap.exp_apply_of_apply_eq_smul N (Module.End.mem_eigenspace_iff.mp hv.1)] at h
  exact smul_left_injective ℂ hv.2 h

end FiniteDimensional

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
/-- In a basis of a finite-dimensional space, the matrix of the exponential of an operator is the
matrix exponential of its matrix: taking matrices is a continuous ring homomorphism. -/
theorem toMatrix_exp (b : Module.Basis ι 𝕜 X) (L : X →L[𝕜] X) :
    LinearMap.toMatrix b b (exp L : X →L[𝕜] X) = exp (LinearMap.toMatrix b b L) := by
  let f : (X →L[𝕜] X) →+* Matrix ι ι 𝕜 :=
    (LinearMap.toMatrixAlgEquiv b).toRingHom.comp ContinuousLinearMap.toLinearMapRingHom
  have hfg (L : X →L[𝕜] X) : f L = LinearMap.toMatrix b b L := by
    ext i j
    simp [f, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  have hf : Continuous f :=
    (ContinuousLinearMap.toMatrixCLM b).continuous.congr fun L ↦ by simp [hfg]
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
  rw [← hfg, NormedSpace.map_exp f hf, hfg]

end Matrix

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **The exponential of an operator rotating a pair of vectors.** If `B x = a • y` and
`B y = -(a • x)`, so that `B` acts on the span of `x` and `y` as `a` times a quarter turn, then
`exp B x = cos a • x + sin a • y`. -/
theorem exp_apply_eq_cos_smul_add_sin_smul (B : X →L[ℝ] X) {x y : X} {a : ℝ}
    (hx : B x = a • y) (hy : B y = -(a • x)) :
    exp B x = Real.cos a • x + Real.sin a • y := by
  -- The real-linear map `z ↦ re z • x + im z • y` intertwines multiplication by `a i` with `B`.
  let Φ : ℂ →L[ℝ] X := Complex.reCLM.smulRight x + Complex.imCLM.smulRight y
  have hΦ (z : ℂ) : B (Φ z) = Φ (a * Complex.I * z) := by
    simp only [Φ, add_apply, smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, map_add,
      map_smul, hx, hy, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    module
  have hpow (n : ℕ) : (B ^ n) x = Φ ((a * Complex.I) ^ n) := by
    induction n with
    | zero => simp [Φ]
    | succ n hn => rw [pow_succ', mul_apply_eq_comp, hn, hΦ, ← pow_succ']
  have hop := (exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL (ContinuousLinearMap.apply ℝ X x)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow] at hop
  have hscalar := (exp_series_hasSum_exp' (𝕂 := ℝ) ((a : ℂ) * Complex.I)).mapL Φ
  simp only [map_smul] at hscalar
  rw [hop.unique hscalar, ← Complex.exp_eq_exp_ℂ]
  simp [Φ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **The Duhamel identity for the exponential of a bounded operator.** For `B : X →L[ℝ] X`,
`exp (t B) x - x = ∫₀ᵗ exp (u B) (B x) du`.

This is the fundamental theorem of calculus applied to the differentiable orbit
`u ↦ exp (u B) x`, whose derivative is the continuous function `u ↦ exp (u B) (B x)`. -/
theorem exp_smul_apply_sub_eq_intervalIntegral
    (B : X →L[ℝ] X) (t : ℝ) (x : X) :
    exp (t • B) x - x = ∫ u in (0 : ℝ)..t, exp (u • B) (B x) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => exp (v • B) x) (exp (u • B) (B x)) u := by
    intro u
    simpa [mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const B u).clm_apply (hasDerivAt_const u x)
  have hcont : Continuous fun u : ℝ => exp (u • B) (B x) :=
    (differentiable_exp_smul_const ℝ B).continuous.clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable 0 t)]
  simp

/-- A continuous function on `[0, ∞)` with right derivative `A (z t)` at every `t ≥ 0` is the linear
flow `t ↦ exp (t • A) (z 0)` of its initial value, by uniqueness for the linear equation. -/
theorem eq_exp_smul_apply_of_hasDerivWithinAt {A : X →L[ℝ] X}
    {z : ℝ → X} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hz : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (A (z t)) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = exp (t • A) (z 0) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ x ↦ A x) (s := fun _ ↦ Set.univ)
    (K := ‖A‖₊) (fun _ _ ↦ A.lipschitzWith.lipschitzOnWith)
    (hz_cont.mono Set.Icc_subset_Ici_self) (fun t ht ↦ hz t ht.1) (fun _ _ ↦ Set.mem_univ _)
    (((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const).continuousOn)
    (fun t _ ↦ ((hasDerivAt_exp_smul_const' A t).clm_apply
      (hasDerivAt_const t (z 0))).hasDerivWithinAt.congr_deriv (by simp [mul_apply_eq_comp]))
    (fun _ _ ↦ Set.mem_univ _) (by simp) ⟨ht, le_rfl⟩

end Real

end ContinuousLinearMap

namespace NormedSpace

/-- **Conjugation invariance of the operator exponential**: if conjugation by a continuous linear
equivalence `e : E ≃L[𝕜] F` from a Banach space `E` to a topological vector space `F` is continuous
when `F →L[𝕜] F` is a Hausdorff topological ring, then `NormedSpace.exp` commutes with conjugation
by `e`. -/
theorem exp_conj_continuousLinearEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [ContinuousSMul ℚ 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F]
    [IsTopologicalRing (F →L[𝕜] F)] [T2Space (F →L[𝕜] F)]
    (e : E ≃L[𝕜] F)
    (hcont : Continuous fun S : E →L[𝕜] E ↦
      e.toContinuousLinearMap.comp (S.comp e.symm.toContinuousLinearMap))
    (B : E →L[𝕜] E) :
    exp (e.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)) =
      e.toContinuousLinearMap.comp ((exp B).comp e.symm.toContinuousLinearMap) := by
  simpa only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply] using
    (map_exp_of_isTopologicalRing (𝕜 := 𝕜) e.conjContinuousAlgEquiv hcont B).symm

/-- **Conjugation invariance of the operator exponential in finite dimension**: for a continuous
linear equivalence `e : E ≃L[𝕜] F` from a finite-dimensional normed space `E` over a complete
nontrivially normed field `𝕜` of characteristic zero to a topological vector space `F`,
`NormedSpace.exp` commutes with conjugation by `e` whenever `F →L[𝕜] F` is a Hausdorff
topological ring and topological `𝕜`-module. -/
theorem exp_conj_continuousLinearEquiv_of_finiteDimensional {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [ContinuousSMul ℚ 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F]
    [IsTopologicalRing (F →L[𝕜] F)]
    [ContinuousSMul 𝕜 (F →L[𝕜] F)] [T2Space (F →L[𝕜] F)]
    (e : E ≃L[𝕜] F) (B : E →L[𝕜] E) :
    exp (e.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)) =
      e.toContinuousLinearMap.comp ((exp B).comp e.symm.toContinuousLinearMap) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  exact exp_conj_continuousLinearEquiv e
    (e.conjContinuousAlgEquiv.toLinearEquiv :
      (E →L[𝕜] E) →ₗ[𝕜] (F →L[𝕜] F)).continuous_of_finiteDimensional B

end NormedSpace

namespace ContinuousLinearMap

/-- **Eigenvectors of the operator exponential in a finite-dimensional TVS.** For a continuous
endomorphism `A` of a finite-dimensional Hausdorff topological vector space `F` over `ℝ` or `ℂ`
whose endomorphism ring is a topological ring, if `A w = μ • w` then `exp A w = exp μ • w`. -/
theorem exp_apply_of_apply_eq_smul_of_finiteDimensional {𝕜 F : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
    [IsTopologicalRing (F →L[𝕜] F)]
    (A : F →L[𝕜] F) {w : F} {μ : 𝕜} (hw : A w = μ • w) :
    exp A w = exp μ • w := by
  let e : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 F)) ≃L[𝕜] F :=
    ((EuclideanSpace.basisFun (Fin (Module.finrank 𝕜 F)) 𝕜).toBasis.equiv
      (Module.finBasis 𝕜 F) (Equiv.refl _)).toContinuousLinearEquiv
  let B : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 F)) →L[𝕜]
      EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 F)) :=
    e.symm.conjContinuousAlgEquiv A
  have hexpA : exp A = e.conjContinuousAlgEquiv (exp B) := by
    have hconj_B : e.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap) = A := by
      ext x
      simp [B]
    rw [← hconj_B]
    exact exp_conj_continuousLinearEquiv_of_finiteDimensional e B
  have hBw : B (e.symm w) = μ • e.symm w := by
    simp [B, hw]
  have : CompleteSpace (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 F))) :=
    FiniteDimensional.completeSpace 𝕜 _
  have h1 : exp B (e.symm w) = exp μ • e.symm w := B.exp_apply_of_apply_eq_smul hBw
  rw [hexpA, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, h1, map_smul,
    e.apply_symm_apply]

end ContinuousLinearMap

end
