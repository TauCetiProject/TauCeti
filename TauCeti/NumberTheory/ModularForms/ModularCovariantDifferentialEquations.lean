/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.ODE.Complex.Wronskian
public import TauCeti.RingTheory.Derivation.Wronskian.Monic

/-!
# Modular covariant differential equations

Changing-weight Serre iterates define modular Wronskians and their cofactor differential
operators.  The Wronskian transforms by the determinant character and is not identically zero
for a linearly independent analytic family.

The cofactor construction gives a modular linear differential operator whose solution space
contains the components of a vector-valued modular form; its leading coefficient is the modular
Wronskian, and dividing by it gives the monic operator where the Wronskian is nonzero.

## References

T. Gannon, _The theory of vector-valued modular forms for the modular group_, arXiv:1310.4458,
Lemma 2.2(a)--(b) and equation (16).  Our last-row cofactor convention is `(-1)^s` times
Gannon's first-row convention.
-/

public section
noncomputable section

open scoped BigOperators
open UpperHalfPlane Derivative
open scoped MatrixGroups Manifold ModularForm
open TauCeti.Analysis.ODE.Complex Derivation

namespace TauCeti.ModularCovariantDifferentialEquations

/-! Concrete application to MDifferentiable functions on the upper half-plane. -/
private def mdiffFunctions : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  algebraMap_mem' c := by
    -- The Pi algebra map coerces to the constant function; this also unfolds set membership.
    change MDiff (fun _ : ℍ => c)
    exact mdifferentiable_const
private def normalizedDerivation : Derivation ℂ mdiffFunctions mdiffFunctions where
  toLinearMap :=
    { toFun := fun f => ⟨D (f : ℍ → ℂ),
        normalizedDerivOfComplex_mdifferentiable f.property⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        exact normalizedDerivOfComplex_add f g f.property g.property
      map_smul' := by
        intro c f
        apply Subtype.ext
        exact normalizedDerivOfComplex_smul c f f.property }
  map_one_eq_zero' := by
    apply Subtype.ext
    exact normalizedDerivOfComplex_const 1
  leibniz' := by
    intro f g
    apply Subtype.ext
    -- Subtype.ext leaves bundled multiplication and scalar action; expose their Pi operations.
    change D ((f : ℍ → ℂ) * (g : ℍ → ℂ)) =
      (f : ℍ → ℂ) * D (g : ℍ → ℂ) + (g : ℍ → ℂ) * D (f : ℍ → ℂ)
    rw [normalizedDerivOfComplex_mul f g f.property g.property]
    ring
private def mdiffE2 : mdiffFunctions :=
  ⟨EisensteinSeries.E2, E2_mdifferentiable⟩
private def serreStepCoeff (k : ℤ) (n : ℕ) : mdiffFunctions :=
  -algebraMap ℂ mdiffFunctions (((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * mdiffE2

@[simp] private theorem normalizedDerivation_apply_val (f : mdiffFunctions) :
    (normalizedDerivation f).val = D f.val := (rfl)

@[simp] private theorem mdiffE2_val : mdiffE2.val = EisensteinSeries.E2 := (rfl)

@[simp] private theorem serreStepCoeff_val (k : ℤ) (n : ℕ) :
    (serreStepCoeff k n).val =
      fun τ => -(((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * EisensteinSeries.E2 τ := by
  rfl

/-- The native scalar Serre derivative iterated with changing integral weight. -/
public def serreIter (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | j + 1, f =>
      Derivative.serreDerivative ((k + 2 * (j : ℤ) : ℤ) : ℂ) (serreIter k j f)

@[simp] theorem serreIter_zero (k : ℤ) (f : ℍ → ℂ) : serreIter k 0 f = f := (rfl)

@[simp] theorem serreIter_succ (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k (j + 1) f =
      serreDerivative ((k + 2 * (j : ℤ) : ℤ) : ℂ) (serreIter k j f) := (rfl)

/-- Changing-weight Serre iteration preserves modular differentiability. -/
theorem serreIter_mdifferentiable (k : ℤ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (serreIter k n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      exact serreDerivative_mdifferentiable ((k + 2 * (n : ℤ) : ℤ) : ℂ) ih
private lemma serreIter_eq_monic (k : ℤ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    (⟨serreIter k n f, serreIter_mdifferentiable k n hf⟩ : mdiffFunctions) =
      monicDifferentialIter normalizedDerivation (serreStepCoeff k) n ⟨f, hf⟩ := by
  induction n with
  | zero => simp only [serreIter_zero, monicDifferentialIter_zero]
  | succ n ih =>
      rw [monicDifferentialIter_succ, ← ih]
      apply Subtype.ext
      ext τ
      simp only [serreIter_succ, Derivative.serreDerivative_apply,
        normalizedDerivation_apply_val, serreStepCoeff_val, Subalgebra.coe_add,
        Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply]
      ring_nf

/-- Expansion of a changing-weight Serre iterate in normalized derivatives of order at most `n`. -/
private theorem serreIter_eq_normalizedDeriv_sum_subtype (k : ℤ) (n : ℕ)
    {f : ℍ → ℂ} (hf : MDiff f) :
    (⟨serreIter k n f, serreIter_mdifferentiable k n hf⟩ : mdiffFunctions) =
      ∑ i ∈ Finset.range (n + 1),
        monicDifferentialCoeff normalizedDerivation (serreStepCoeff k) n i *
          (normalizedDerivation^[i]) ⟨f, hf⟩ := by
  rw [serreIter_eq_monic]
  exact monicDifferentialIter_eq_sum normalizedDerivation (serreStepCoeff k) n ⟨f, hf⟩

/-- The coefficient of the `i`-th normalized derivative in a changing-weight Serre iterate. -/
def serreIterCoeff (k : ℤ) (n i : ℕ) : ℍ → ℂ :=
  (monicDifferentialCoeff normalizedDerivation (serreStepCoeff k) n i).val

@[simp] theorem serreIterCoeff_self (k : ℤ) (n : ℕ) : serreIterCoeff k n n = 1 := by
  simp [serreIterCoeff]

theorem serreIterCoeff_of_lt (k : ℤ) {n i : ℕ} (h : n < i) :
    serreIterCoeff k n i = 0 := by
  simp [serreIterCoeff, monicDifferentialCoeff_of_lt _ _ h]

private theorem normalizedDerivation_iterate_val (f : ℍ → ℂ) (hf : MDiff f) :
    ∀ n, ((normalizedDerivation^[n]) ⟨f, hf⟩).val = (D^[n]) f := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [normalizedDerivation_apply_val]
      rw [ih]

/-- Expansion of a changing-weight Serre iterate in normalized derivatives. -/
theorem serreIter_eq_normalizedDeriv_sum (k : ℤ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    serreIter k n f = fun τ => ∑ i ∈ Finset.range (n + 1),
      serreIterCoeff k n i τ * (D^[i]) f τ := by
  have h := congrArg Subtype.val (serreIter_eq_normalizedDeriv_sum_subtype k n hf)
  funext τ
  have hτ := congrFun h τ
  simpa [serreIterCoeff, normalizedDerivation_iterate_val] using hτ

/-- Arbitrary-size determinant transfer from changing-weight Serre columns to
normalized ordinary derivative columns. -/
private theorem serreIter_det_eq_normalizedIter_det {s : ℕ} (k : ℤ)
    (F : Fin s → ℍ → ℂ) (hF : ∀ i, MDiff (F i)) :
    Matrix.det (fun i j : Fin s =>
      (⟨serreIter k j.val (F i), serreIter_mdifferentiable k j.val (hF i)⟩ :
        mdiffFunctions)) =
    normalizedDerivation.wronskian (fun i => ⟨F i, hF i⟩) := by
  let X : Fin s → mdiffFunctions := fun i => ⟨F i, hF i⟩
  let L : Matrix (Fin s) (Fin s) mdiffFunctions := fun i j =>
    ⟨serreIter k j.val (F i), serreIter_mdifferentiable k j.val (hF i)⟩
  -- Fold only the local matrices and family; their entries stay unchanged.
  change Matrix.det L = normalizedDerivation.wronskian X
  rw [← Matrix.det_transpose]
  have hmatrix :
      L.transpose =
        fun i j : Fin s =>
          monicDifferentialIter normalizedDerivation (serreStepCoeff k) i.val (X j) := by
    funext i j
    exact serreIter_eq_monic k i.val (hF j)
  rw [hmatrix]
  exact monicDifferentialIter_det normalizedDerivation (serreStepCoeff k) s X

/-- The determinant of changing-weight Serre iterates of a finite family. -/
public def wronskian {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) : ℍ → ℂ :=
  fun τ => Matrix.det (fun i j : Fin s => serreIter k j.val (F i) τ)

@[simp] theorem wronskian_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) (τ : ℍ) :
    wronskian k F τ = Matrix.det (fun i j : Fin s => serreIter k j.val (F i) τ) := (rfl)

private def mdiffEval (τ : ℍ) : mdiffFunctions →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp mdiffFunctions.val.toRingHom

@[simp] private theorem mdiffEval_apply (τ : ℍ) (f : mdiffFunctions) :
    mdiffEval τ f = f.val τ := (rfl)

/-- The modular Wronskian equals the determinant of normalized derivative iterates. -/
private theorem wronskian_eq_det_normalizedDeriv_subtype {s : ℕ} (k : ℤ)
    (F : Fin s → ℍ → ℂ) (hF : ∀ i, MDiff (F i)) (τ : ℍ) :
    wronskian k F τ =
      Matrix.det (fun i j : Fin s =>
        ((normalizedDerivation^[i.val]) ⟨F j, hF j⟩).val τ) := by
  let X : Fin s → mdiffFunctions := fun i => ⟨F i, hF i⟩
  let L : Matrix (Fin s) (Fin s) mdiffFunctions := fun i j =>
    ⟨serreIter k j.val (F i), serreIter_mdifferentiable k j.val (hF i)⟩
  let R : Matrix (Fin s) (Fin s) mdiffFunctions := fun i j =>
    (normalizedDerivation^[i.val]) (X j)
  have hLR : Matrix.det L = normalizedDerivation.wronskian X := by
    exact serreIter_det_eq_normalizedIter_det k F hF
  calc
    wronskian k F τ = Matrix.det ((mdiffEval τ).mapMatrix L) := by
      apply congrArg Matrix.det
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, mdiffEval_apply]
    _ = mdiffEval τ (Matrix.det L) := ((mdiffEval τ).map_det L).symm
    _ = mdiffEval τ (normalizedDerivation.wronskian X) := congrArg (mdiffEval τ) hLR
    _ = mdiffEval τ (Matrix.det R) := by
      apply congrArg (mdiffEval τ)
      rw [wronskian_def]
      apply congrArg Matrix.det
      ext i j
      rfl
    _ = Matrix.det ((mdiffEval τ).mapMatrix R) := (mdiffEval τ).map_det R
    _ = Matrix.det (fun i j : Fin s =>
        ((normalizedDerivation^[i.val]) ⟨F j, hF j⟩).val τ) := by
      apply congrArg Matrix.det
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, mdiffEval_apply]

/-- The modular Wronskian is the determinant of normalized derivative iterates. -/
theorem wronskian_eq_det_normalizedDeriv {s : ℕ} (k : ℤ)
    (F : Fin s → ℍ → ℂ) (hF : ∀ i, MDiff (F i)) (τ : ℍ) :
    wronskian k F τ = Matrix.det (fun i j : Fin s => (D^[j.val]) (F i) τ) := by
  rw [wronskian_eq_det_normalizedDeriv_subtype k F hF τ]
  let N : Matrix (Fin s) (Fin s) ℂ := fun i j =>
    ((normalizedDerivation^[i.val]) ⟨F j, hF j⟩).val τ
  -- Fold the left matrix into N before applying determinant transpose.
  change Matrix.det N = Matrix.det (fun i j : Fin s => (D^[j.val]) (F i) τ)
  calc
    Matrix.det N = Matrix.det N.transpose := (Matrix.det_transpose N).symm
    _ = Matrix.det (fun i j : Fin s => (D^[j.val]) (F i) τ) := by
      apply congrArg Matrix.det
      ext i j
      exact congrFun (normalizedDerivation_iterate_val (F i) (hF i) j.val) τ

end TauCeti.ModularCovariantDifferentialEquations



namespace TauCeti.ModularCovariantDifferentialEquations

private lemma normalizedDerivation_iterate_apply (f : ℍ → ℂ) (hf : MDiff f) :
    ∀ n (w : ℂ) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet),
      ((normalizedDerivation^[n]) ⟨f, hf⟩).val ⟨w, hw⟩ =
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ n *
          iteratedDeriv n (f ∘ UpperHalfPlane.ofComplex) w := by
  intro n
  induction n with
  | zero =>
      intro w hw
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply']
      rw [normalizedDerivation_apply_val]
      simp only [Derivative.normalizedDerivOfComplex]
      have heq : (((normalizedDerivation^[n]) ⟨f, hf⟩).val ∘
          UpperHalfPlane.ofComplex) =ᶠ[nhds w]
          fun x => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ n *
            iteratedDeriv n (f ∘ UpperHalfPlane.ofComplex) x := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx
        simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx] using ih x hx
      rw [heq.deriv_eq, deriv_const_mul_field, iteratedDeriv_succ]
      ring
private lemma normalizedIter_det_ne_zero {s : ℕ} (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDiff (F i)) (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hOW : ordinaryWronskian (fun i => F i ∘ UpperHalfPlane.ofComplex) z ≠ 0) :
    Matrix.det (fun i j : Fin s =>
      ((normalizedDerivation^[j.val]) ⟨F i, hF i⟩).val ⟨z, hz⟩) ≠ 0 := by
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hc : c ≠ 0 := by simp [c]
  let O : Matrix (Fin s) (Fin s) ℂ := fun i j =>
    iteratedDeriv j.val (F i ∘ UpperHalfPlane.ofComplex) z
  let N : Matrix (Fin s) (Fin s) ℂ := fun i j =>
    ((normalizedDerivation^[j.val]) ⟨F i, hF i⟩).val ⟨z, hz⟩
  have hNO : N = O * Matrix.diagonal (fun j : Fin s => c ^ j.val) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rw [show N i j = c ^ j.val * O i j by
      simpa [N, O, c] using normalizedDerivation_iterate_apply (F i) (hF i) j.val z hz]
    ring
  have hdetO : Matrix.det O ≠ 0 := by simpa [ordinaryWronskian_apply, O] using hOW
  have hdetN : Matrix.det N ≠ 0 := by
    rw [hNO, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hdetO (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hc))
  simpa only [N] using hdetN

/-- A linearly independent analytic family has a Wronskian that is not identically zero. -/
theorem wronskian_ne_zero {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) : wronskian k F ≠ 0 := by
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
  let Fc : Fin s → ℂ → ℂ := fun i => F i ∘ UpperHalfPlane.ofComplex
  have hUopen : IsOpen U := by
    simpa [U] using UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hUconn : IsPreconnected U := by
    simpa [U] using (convex_halfSpace_im_gt 0).isPreconnected
  have hUne : U.Nonempty := by
    refine ⟨Complex.I, ?_⟩
    simp [U, UpperHalfPlane.upperHalfPlaneSet]
  have hFc : ∀ i, DifferentiableOn ℂ (Fc i) U := by
    intro i
    simpa [Fc, U] using UpperHalfPlane.mdifferentiable_iff.mp (hF i)
  have hliC : LinearIndependent ℂ (fun i => fun z : U => Fc i z) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli c
    funext τ
    have hh := congrFun hc ⟨(τ : ℂ), τ.im_pos⟩
    simpa [Fc, U, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hh
  obtain ⟨z, hzU, hOW⟩ :=
    exists_ordinaryWronskian_ne_zero s U hUopen hUconn hUne Fc hFc hliC
  let τ : ℍ := ⟨z, hzU⟩
  intro hW
  have hτ : wronskian k F τ = 0 := by
    simpa only [Pi.zero_apply] using congrFun hW τ
  rw [wronskian_eq_det_normalizedDeriv k F hF τ] at hτ
  apply normalizedIter_det_ne_zero F hF z hzU hOW
  simpa only [τ, normalizedDerivation_iterate_val] using hτ

end TauCeti.ModularCovariantDifferentialEquations

namespace TauCeti.ModularCovariantDifferentialEquations

/-- Component rows followed by the test-function row, with all covariant columns. -/
public def cofactorMatrix {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  fun i j => Fin.lastCases (serreIter k j.val y τ)
    (fun r : Fin s => serreIter k j.val (F r) τ) i

/-- The last-row determinant differential operator. -/
public def cofactorOperator {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) : ℍ → ℂ :=
  fun τ => Matrix.det (cofactorMatrix k F y τ)

/-- The last-row cofactor of a column, independent of the test function. -/
public def cofactorCoeff {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (j : Fin (s + 1)) : ℍ → ℂ :=
  fun τ => (-1 : ℂ) ^ (s + j.val) *
    Matrix.det (fun i t : Fin s => serreIter k (Fin.succAbove j t).val (F i) τ)

@[simp] theorem cofactorMatrix_last {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) (j : Fin (s + 1)) :
    cofactorMatrix k F y τ (Fin.last s) j = serreIter k j.val y τ := by
  simp [cofactorMatrix]

@[simp] theorem cofactorMatrix_castSucc {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) (r : Fin s) (j : Fin (s + 1)) :
    cofactorMatrix k F y τ r.castSucc j = serreIter k j.val (F r) τ := by
  simp [cofactorMatrix]

@[simp] theorem cofactorOperator_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) :
    cofactorOperator k F y τ = Matrix.det (cofactorMatrix k F y τ) := (rfl)

@[simp] theorem cofactorCoeff_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (j : Fin (s + 1)) (τ : ℍ) :
    cofactorCoeff k F j τ = (-1 : ℂ) ^ (s + j.val) *
      Matrix.det (fun i t : Fin s => serreIter k (Fin.succAbove j t).val (F i) τ) := (rfl)

/-- Laplace expansion of the cofactor operator along its last row. -/
theorem cofactorOperator_eq_sum {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) :
    cofactorOperator k F y =
      fun τ => ∑ j : Fin (s + 1), cofactorCoeff k F j τ * serreIter k j.val y τ := by
  funext τ
  rw [cofactorOperator, Matrix.det_succ_row _ (Fin.last s)]
  apply Finset.sum_congr rfl
  intro j _
  have hminor :
      (cofactorMatrix k F y τ).submatrix (Fin.last s).succAbove j.succAbove =
        fun i t : Fin s => serreIter k (j.succAbove t).val (F i) τ := by
    ext i t
    simp [cofactorMatrix]
  rw [hminor]
  simp only [cofactorMatrix, Fin.val_last, Fin.lastCases_last, cofactorCoeff]
  ring

/-- The last cofactor is exactly the modular Wronskian. -/
theorem cofactorCoeff_last {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) :
    cofactorCoeff k F (Fin.last s) = wronskian k F := by
  funext τ
  simp only [cofactorCoeff, Fin.val_last, Fin.succAbove_last, Fin.val_castSucc,
    wronskian]
  rw [show s + s = 2 * s by omega, pow_mul]
  norm_num

/-- Every component row is annihilated by its cofactor operator. -/
theorem cofactorOperator_component {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (i : Fin s) : cofactorOperator k F (F i) = 0 := by
  funext τ
  unfold cofactorOperator
  apply Matrix.det_zero_of_row_eq (i := Fin.last s) (j := i.castSucc)
    (Fin.castSucc_ne_last i).symm
  funext j
  simp [cofactorMatrix]
/-- The Serre derivative commutes with finite complex linear combinations. -/
theorem serreDerivative_sum {ι : Type*} (w : ℂ) (t : Finset ι) (c : ι → ℂ)
    (G : ι → ℍ → ℂ) (hG : ∀ i ∈ t, MDiff (G i)) :
    Derivative.serreDerivative w (fun z => ∑ i ∈ t, c i * G i z) =
      fun z => ∑ i ∈ t, c i * Derivative.serreDerivative w (G i) z := by
  classical
  let H : ι → ℍ → ℂ := fun i => c i • G i
  have hsum : ∀ u : Finset ι, (∀ i ∈ u, MDiff (H i)) →
      Derivative.serreDerivative w (∑ i ∈ u, H i) =
        ∑ i ∈ u, Derivative.serreDerivative w (H i) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.sum_empty]
        have hz : Derivative.normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
          simpa only [Pi.zero_def] using Derivative.normalizedDerivOfComplex_const 0
        ext z
        simp [Derivative.serreDerivative_apply, hz]
    | @insert i u hi ih =>
        intro hu
        have htail : ∀ j ∈ u, MDiff (H j) :=
          fun j hj => hu j (Finset.mem_insert_of_mem hj)
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          Derivative.serreDerivative_add]
        · rw [ih htail]
        · exact hu i (Finset.mem_insert_self i u)
        · exact MDifferentiable.sum htail
  have hlhs : (fun z => ∑ i ∈ t, c i * G i z) = ∑ i ∈ t, H i := by
    ext z
    simp [H, Pi.smul_apply, smul_eq_mul]
  have hrhs :
      (fun z => ∑ i ∈ t, c i * Derivative.serreDerivative w (G i) z) =
        ∑ i ∈ t, c i • Derivative.serreDerivative w (G i) := by
    ext z
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hlhs, hrhs, hsum t (fun i hi => (hG i hi).const_smul (c i))]
  apply Finset.sum_congr rfl
  intro i hi
  exact Derivative.serreDerivative_smul w (c i) (hG i hi)

/-- Changing-weight Serre iteration commutes with finite complex linear combinations. -/
theorem serreIter_sum {ι : Type*} (k : ℤ) (n : ℕ) (t : Finset ι) (c : ι → ℂ)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ t, MDiff (F i)) :
    serreIter k n (fun z => ∑ i ∈ t, c i * F i z) =
      fun z => ∑ i ∈ t, c i * serreIter k n (F i) z := by
  induction n with
  | zero => simp only [serreIter_zero]
  | succ n ih =>
      simp only [serreIter_succ]
      rw [ih]
      exact serreDerivative_sum _ t c (fun i => serreIter k n (F i))
        (fun i hi => serreIter_mdifferentiable k n (hF i hi))

/-- Changing-weight Serre iteration is equivariant for the modular slash action. -/
theorem serreIter_slash {k : ℤ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f)
    (n : ℕ) (g : SL(2, ℤ)) :
    (serreIter k n f) ∣[k + 2 * (n : ℤ)] g = serreIter k n (f ∣[k] g) := by
  induction n with
  | zero => simp [serreIter]
  | succ n ih =>
      rw [show k + 2 * ((n + 1 : ℕ) : ℤ) = (k + 2 * (n : ℤ)) + 2 by push_cast; ring]
      simp only [serreIter]
      rw [Derivative.serreDerivative_slash_equivariant
        (serreIter_mdifferentiable k n hf), ih]

/-- A slash action on a determinant acts columnwise with the sum of column weights. -/
theorem det_slash_columns {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)
    (A : ι → ι → ℍ → ℂ) (g : SL(2, ℤ)) :
    (fun z => Matrix.det ((fun i j => A i j z) : Matrix ι ι ℂ))
        ∣[∑ j, w j] g =
      fun z => Matrix.det
        ((fun i j => (A i j ∣[w j] g) z) : Matrix ι ι ℂ) := by
  classical
  have hleft :
      (fun z => Matrix.det ((fun i j => A i j z) : Matrix ι ι ℂ)) =
        ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (fun z => ∏ i, A (σ i) i z) := by
    funext z
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply'
        ((fun i j => A i j z) : Matrix ι ι ℂ))
  have hright :
      (fun z => Matrix.det
        ((fun i j => (A i j ∣[w j] g) z) : Matrix ι ι ℂ)) =
        ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (∏ i, A (σ i) i ∣[w i] g) := by
    funext z
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply'
        ((fun i j => (A i j ∣[w j] g) z) : Matrix ι ι ℂ))
  rw [hleft, hright, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ModularForm.SL_smul_slash]
  congr 1
  rw [show (fun z => ∏ i, A (σ i) i z) = ∏ i, A (σ i) i by
    funext z
    simp]
  simpa [ModularForm.SL_slash] using
    (ModularForm.prod_slash_sum_weights
      (k := w) (f := fun j => A (σ j) j) (s := Finset.univ)
      (g := (g : GL (Fin 2) ℝ)))

private theorem serreColumnDet_slash {s : ℕ} (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Γ →* GL (Fin s) ℂ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDiff (F i))
    (hρ : ∀ (γ : Γ) i, (F i) ∣[k] (γ : SL(2, ℤ)) =
      fun τ => ∑ j, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i j * F j τ)
    (c : Fin s → ℕ) (γ : Γ) :
    (fun τ => Matrix.det (fun i j : Fin s => serreIter k (c j) (F i) τ))
        ∣[Finset.univ.sum (fun j : Fin s => k + 2 * (c j : ℤ))] (γ : SL(2, ℤ)) =
      fun τ => Matrix.det (ρ γ : Matrix (Fin s) (Fin s) ℂ) *
        Matrix.det (fun i j : Fin s => serreIter k (c j) (F i) τ) := by
  rw [det_slash_columns (fun j : Fin s => k + 2 * (c j : ℤ))
    (fun i j => serreIter k (c j) (F i))]
  funext τ
  have hentry (i j : Fin s) :
      (serreIter k (c j) (F i)) ∣[k + 2 * (c j : ℤ)] (γ : SL(2, ℤ)) =
        fun z => ∑ r, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i r *
          serreIter k (c j) (F r) z := by
    rw [serreIter_slash (hF i), hρ]
    simpa using serreIter_sum k (c j) Finset.univ
      (fun r => (ρ γ : Matrix (Fin s) (Fin s) ℂ) i r) F (fun r _ => hF r)
  simp_rw [hentry]
  let B : Matrix (Fin s) (Fin s) ℂ := fun i j => serreIter k (c j) (F i) τ
  have hmatrix :
      (fun i j : Fin s => ∑ r, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i r *
        serreIter k (c j) (F r) τ) = (ρ γ : Matrix (Fin s) (Fin s) ℂ) * B := by
    ext i j
    rw [Matrix.mul_apply]
  rw [hmatrix]
  rw [Matrix.det_mul]
private lemma sum_column_weights (s : ℕ) (k : ℤ) :
    (∑ j : Fin s, (k + 2 * (j.val : ℤ))) = (s : ℤ) * (k + (s : ℤ) - 1) := by
  calc
    (∑ j : Fin s, (k + 2 * (j.val : ℤ))) =
        ∑ j ∈ Finset.range s, (k + 2 * (j : ℤ)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => k + 2 * (j : ℤ)) s
    _ = (s : ℤ) * (k + (s : ℤ) - 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have h := congrArg (fun n : ℕ => (n : ℤ))
        (Finset.sum_range_id_mul_two s)
      simp only [Nat.cast_mul, Nat.cast_sum] at h
      have hmul : (∑ i ∈ Finset.range s, 2 * (i : ℤ)) =
          (∑ i ∈ Finset.range s, (i : ℤ)) * 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hmul]
      cases s with
      | zero => simp
      | succ s =>
          norm_num at h ⊢
          linear_combination h
private lemma sum_succAbove_column_weights (s : ℕ) (k : ℤ) (l : Fin (s + 1)) :
    (∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ))) =
      (s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ) := by
  have hall := sum_column_weights (s + 1) k
  have hsplit :
      (∑ j : Fin (s + 1), (k + 2 * (j.val : ℤ))) =
        (k + 2 * (l.val : ℤ)) +
          ∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ)) :=
    Fin.sum_univ_succAbove
      (fun j : Fin (s + 1) => k + 2 * (j.val : ℤ)) l
  calc
    (∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ))) =
        (∑ j : Fin (s + 1), (k + 2 * (j.val : ℤ))) -
          (k + 2 * (l.val : ℤ)) := by omega
    _ = (s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ) := by
      rw [hall]
      push_cast
      ring

/-- The modular Wronskian transforms with its total weight and determinant character. -/
theorem wronskian_slash {s : ℕ} (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Γ →* GL (Fin s) ℂ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ (γ : Γ) i,
      (F i) ∣[k] (γ : SL(2, ℤ)) =
        fun τ => ∑ j, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i j * F j τ)
    (γ : Γ) :
    (wronskian k F) ∣[(s : ℤ) * (k + (s : ℤ) - 1)] (γ : SL(2, ℤ)) =
      fun τ => Matrix.det (ρ γ : Matrix (Fin s) (Fin s) ℂ) * wronskian k F τ := by
  unfold wronskian
  rw [← sum_column_weights s k]
  exact serreColumnDet_slash k Γ ρ F hF hρ (fun j => j.val) γ

/-- A cofactor coefficient transforms with the weight of its retained columns. -/
theorem cofactorCoeff_slash {s : ℕ} (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Γ →* GL (Fin s) ℂ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ (γ : Γ) i,
      (F i) ∣[k] (γ : SL(2, ℤ)) =
        fun τ => ∑ j, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i j * F j τ)
    (l : Fin (s + 1)) (γ : Γ) :
    (cofactorCoeff k F l) ∣[(s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ)]
      (γ : SL(2, ℤ)) =
      fun τ => Matrix.det (ρ γ : Matrix (Fin s) (Fin s) ℂ) *
        cofactorCoeff k F l τ := by
  unfold cofactorCoeff
  rw [show (fun z => (-1 : ℂ) ^ (s + l.val) *
      Matrix.det ((fun (i t : Fin s) =>
        serreIter k (Fin.succAbove l t).val (F i) z) : Matrix (Fin s) (Fin s) ℂ)) =
      ((-1 : ℂ) ^ (s + l.val)) •
        (fun z => Matrix.det ((fun (i t : Fin s) =>
          serreIter k (Fin.succAbove l t).val (F i) z) :
            Matrix (Fin s) (Fin s) ℂ)) by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]]
  rw [← sum_succAbove_column_weights s k l]
  rw [ModularForm.SL_smul_slash]
  rw [serreColumnDet_slash k Γ ρ F hF hρ (fun t => (Fin.succAbove l t).val) γ]
  funext τ
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end TauCeti.ModularCovariantDifferentialEquations
