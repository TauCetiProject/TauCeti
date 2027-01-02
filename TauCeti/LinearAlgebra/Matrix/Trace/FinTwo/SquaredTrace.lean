/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
public import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap

/-!
# The squared trace on `PGL(2)` and the adjoint trace on `sl₂`

This file proves the rank-two parts of `SurfaceGroupCharacterVarieties` §0.6.

* `Matrix.ProjGenLinGroup.squaredTrace`: the squared trace `tr(A)² (det A)⁻¹` descends from
  `GL(2, R)` to `PGL(2, R)` because multiplying `A` by a scalar unit `λ` multiplies `tr(A)²` by
  `λ²` and `det A` by `λ²`.
* `TauCeti.exists_squaredTrace_PGL`: existence of this function on `PGL(2, R)`.
* `TauCeti.conjLinear` and `TauCeti.exists_trace_conjLinear_sl`: conjugation by `A ∈ GL(2, R)`
  preserves the trace-zero matrices and its trace there is `tr(A)² (det A)⁻¹ − 1`.

The statements hold over an arbitrary commutative ring `R` (including characteristic two); the
adjoint trace is computed using the full matrix space and the trace-zero subspace without
assuming that `2` is invertible.

## Main results

* `Matrix.ProjGenLinGroup.squaredTrace_mk`,
  `TauCeti.exists_squaredTrace_PGL`
* `TauCeti.conjLinear`, `TauCeti.exists_trace_conjLinear_sl`
-/

public section

noncomputable section

open Matrix
open scoped MatrixGroups

namespace TauCeti

/-- Conjugation `X ↦ A X A⁻¹` by `A ∈ GL₂(R)` as an `R`-linear endomorphism of `M₂(R)`. -/
def conjLinear {R : Type*} [CommRing R] (A : GL (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R :=
  LinearMap.mulLeft R (A : Matrix (Fin 2) (Fin 2) R) ∘ₗ
    LinearMap.mulRight R ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)

private theorem trace_conjLinear {R : Type*} [CommRing R] (A : GL (Fin 2) R)
    (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (conjLinear A X) = Matrix.trace X := by
  rw [conjLinear, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

private theorem conjLinear_mem_ker {R : Type*} [CommRing R] (A : GL (Fin 2) R)
    {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R)) :
    conjLinear A X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) := by
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hX ⊢
  rw [trace_conjLinear, hX]

/-- The matrices `h = diag(1, -1)`, `e = E₀₁` and `f = E₁₀` form a basis of the trace-zero
`2 × 2` matrices over any commutative ring. -/
private def slH {R : Type*} [CommRing R] :
    LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) :=
  ⟨!![1, 0; 0, -1], by
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_fin_two]
    norm_num⟩

private def slE {R : Type*} [CommRing R] :
    LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) :=
  ⟨!![0, 1; 0, 0], by
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_fin_two]
    norm_num⟩

private def slF {R : Type*} [CommRing R] :
    LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) :=
  ⟨!![0, 0; 1, 0], by
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_fin_two]
    norm_num⟩

private def slVec {R : Type*} [CommRing R] :
    Fin 3 → LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) :=
  ![slH, slE, slF]

private theorem slVec_linearIndependent {R : Type*} [CommRing R] :
    LinearIndependent R (slVec (R := R)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h00 : g 0 = 0 := by
    have h := congrArg (fun X : LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) =>
      (X : Matrix (Fin 2) (Fin 2) R) 0 0) hg
    simpa [slVec, slH, slE, slF, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul] using h
  have h01 : g 1 = 0 := by
    have h := congrArg (fun X : LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) =>
      (X : Matrix (Fin 2) (Fin 2) R) 0 1) hg
    simpa [slVec, slH, slE, slF, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul] using h
  have h10 : g 2 = 0 := by
    have h := congrArg (fun X : LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) =>
      (X : Matrix (Fin 2) (Fin 2) R) 1 0) hg
    simpa [slVec, slH, slE, slF, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul] using h
  fin_cases i <;> assumption

private theorem slVec_span {R : Type*} [CommRing R] :
    ⊤ ≤ Submodule.span R (Set.range (slVec (R := R))) := by
  intro X _
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i => ![((X : Matrix (Fin 2) (Fin 2) R) 0 0),
    ((X : Matrix (Fin 2) (Fin 2) R) 0 1), ((X : Matrix (Fin 2) (Fin 2) R) 1 0)] i, ?_⟩
  have hX : (X : Matrix (Fin 2) (Fin 2) R) 0 0 + (X : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := by
    have h := X.property
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_fin_two] at h
    exact h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slVec, slH, slE, slF, Fin.sum_univ_three]
  linear_combination -hX

private noncomputable def slBasis {R : Type*} [CommRing R] :
    Module.Basis (Fin 3) R (LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R)) :=
  Module.Basis.mk slVec_linearIndependent slVec_span

private noncomputable instance slKernelFree {R : Type*} [CommRing R] :
    Module.Free R (LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R)) :=
  Module.Free.of_basis slBasis

private noncomputable instance slKernelFinite {R : Type*} [CommRing R] :
    Module.Finite R (LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R)) :=
  Module.Finite.of_basis slBasis

private abbrev slM2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

private abbrev slW (R : Type*) [CommRing R] :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R)

private def slD (R : Type*) [CommRing R] : slM2 R := !![1, 0; 0, 0]

private theorem slD_trace (R : Type*) [CommRing R] : Matrix.trace (slD R) = 1 := by
  simp [slD, Matrix.trace_fin_two]

private noncomputable def slQ (R : Type*) [CommRing R] : slM2 R →ₗ[R] slM2 R :=
  (Matrix.traceLinearMap (Fin 2) R R).smulRight (slD R)

private theorem slQ_apply (R : Type*) [CommRing R] (X : slM2 R) :
    slQ R X = Matrix.trace X • slD R := by
  simp only [slQ, LinearMap.smulRight_apply]
  rw [Matrix.traceLinearMap_apply]

private noncomputable def slProjection (R : Type*) [CommRing R] : slM2 R →ₗ[R] slW R :=
  ((LinearMap.id : slM2 R →ₗ[R] slM2 R) - slQ R).codRestrict (slW R) fun X => by
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, slQ_apply]
    rw [Matrix.trace_sub, Matrix.trace_smul, slD_trace]
    simp

private theorem slProjection_apply (R : Type*) [CommRing R] (X : slM2 R) :
    (slProjection R X : slM2 R) = X - slQ R X :=
  rfl

private theorem slProjection_id (R : Type*) [CommRing R] (w : slW R) :
    slProjection R (w : slM2 R) = w := by
  apply Subtype.ext
  rw [slProjection_apply, slQ_apply]
  have hw : Matrix.trace (w : slM2 R) = 0 := by
    have h := w.property
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply] at h
    exact h
  rw [hw]
  simp

private noncomputable def conjLinearRestrict (R : Type*) [CommRing R] (A : GL (Fin 2) R) :
    slW R →ₗ[R] slW R :=
  { toFun := fun X => ⟨conjLinear A (X : slM2 R), conjLinear_mem_ker A X.property⟩
    map_add' := by
      intro X Y
      apply Subtype.ext
      simp
    map_smul' := by
      intro r X
      apply Subtype.ext
      simp }

private theorem coe_conjLinearRestrict (R : Type*) [CommRing R] (A : GL (Fin 2) R)
    (X : slW R) :
    (conjLinearRestrict R A X : slM2 R) = conjLinear A X :=
  rfl

private theorem trace_conjLinearRestrict_projection (R : Type*) [CommRing R]
    (A : GL (Fin 2) R) :
    LinearMap.trace R (slW R) (conjLinearRestrict R A) =
      LinearMap.trace R (slM2 R) (conjLinear A - slQ R) := by
  let inc : slW R →ₗ[R] slM2 R := Submodule.subtype (slW R)
  let a : slM2 R →ₗ[R] slW R := slProjection R ∘ₗ conjLinear A
  have ha_inc : a ∘ₗ inc = conjLinearRestrict R A := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (slProjection R (conjLinear A (w : slM2 R)) : slM2 R) =
      (conjLinearRestrict R A w : slM2 R)
    rw [coe_conjLinearRestrict]
    exact congrArg Subtype.val (slProjection_id R (conjLinearRestrict R A w))
  have hinc_a : inc ∘ₗ a = conjLinear A - slQ R := by
    apply LinearMap.ext
    intro X
    change (slProjection R (conjLinear A X) : slM2 R) = conjLinear A X - slQ R X
    rw [slProjection_apply, slQ_apply, slQ_apply, trace_conjLinear]
  calc LinearMap.trace R (slW R) (conjLinearRestrict R A)
      = LinearMap.trace R (slW R) (a ∘ₗ inc) := by rw [ha_inc]
    _ = LinearMap.trace R (slM2 R) (inc ∘ₗ a) :=
      (LinearMap.trace_comp_comm' (f := a) (g := inc)).symm
    _ = LinearMap.trace R (slM2 R) (conjLinear A - slQ R) := by rw [hinc_a]

private theorem trace_conjLinearRestrict (R : Type*) [CommRing R] (A : GL (Fin 2) R) :
    LinearMap.trace R (slW R) (conjLinearRestrict R A) =
      (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 *
        ((Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) - 1 := by
  rw [trace_conjLinearRestrict_projection]
  have htrT : LinearMap.trace R (slM2 R) (conjLinear A) =
      (A : Matrix (Fin 2) (Fin 2) R).trace *
        ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace := by
    simpa only [conjLinear] using Matrix.trace_mulLeft_comp_mulRight
      (A : Matrix (Fin 2) (Fin 2) R) ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
  have htrQ : LinearMap.trace R (slM2 R) (slQ R) = 1 := by
    have h := LinearMap.trace_smulRight (Matrix.traceLinearMap (Fin 2) R R) (slD R)
    simpa only [slQ, Matrix.traceLinearMap_apply, slD_trace] using h
  rw [map_sub, htrT, htrQ, Matrix.GeneralLinearGroup.trace_inv_fin_two A]
  ring

end TauCeti

namespace Matrix.ProjGenLinGroup

open TauCeti

variable {R : Type*} [CommRing R]

/-- The squared trace `tr(A)² (det A)⁻¹` of a projective matrix, defined through a lift to
`GL(2, R)`; `squaredTrace_mk` shows it is independent of the chosen lift. -/
noncomputable def squaredTrace : PGL(2, R) → R :=
  fun g =>
    let A : GL (Fin 2) R := Classical.choose (mk_surjective g)
    (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 *
      ((Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ)

/-- Multiplying a lift by a scalar unit multiplies both `tr(A)²` and `det A` by the square of the
unit, so `tr(A)² (det A)⁻¹` is invariant under scalar multiplication. -/
private theorem squaredTrace_scale (A : GL (Fin 2) R) (u : Rˣ) :
    (((A * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R).trace ^ 2 *
      ((Matrix.GeneralLinearGroup.det
        (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u))⁻¹ : Rˣ)) =
    ((A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 *
      ((Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ)) := by
  have hA : ((A * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = (u : R) • (A : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
  have htr : ((A * Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R).trace = (u : R) * (A : Matrix (Fin 2) (Fin 2) R).trace := by
    rw [hA, Matrix.trace_smul, smul_eq_mul]
  have hdet : Matrix.GeneralLinearGroup.det (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      Matrix.GeneralLinearGroup.det A * u ^ 2 := by
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [htr, hdet]
  have hdet_inv : ((Matrix.GeneralLinearGroup.det A * u ^ 2)⁻¹ : Rˣ) =
      (u ^ 2)⁻¹ * (Matrix.GeneralLinearGroup.det A)⁻¹ := by
    rw [mul_inv, mul_comm]
  rw [hdet_inv]
  have hu2 : ((u ^ 2 : Rˣ) : R) = (u : R) ^ 2 := by simp
  have hu2mul : ((u ^ 2 : Rˣ) : R) * (((u ^ 2)⁻¹ : Rˣ) : R) = 1 := by
    rw [Units.mul_inv]
  rw [hu2] at hu2mul
  simp only [Units.val_mul, mul_pow, mul_assoc, mul_left_comm]
  rw [← mul_assoc ((u : R) ^ 2), hu2mul, one_mul]

/-- The squared trace of a projective matrix is the squared trace of any of its lifts. -/
@[simp]
theorem squaredTrace_mk (A : GL (Fin 2) R) :
    squaredTrace (mk A) =
      (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 *
        ((Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) := by
  unfold squaredTrace
  set B : GL (Fin 2) R :=
    Classical.choose (mk_surjective (mk A))
  have hB : mk B = mk A := Classical.choose_spec (mk_surjective (mk A))
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hB
  rw [← hu]
  exact (squaredTrace_scale B u).symm

end Matrix.ProjGenLinGroup

namespace TauCeti

/-- **The squared trace on `PGL(2, R)`** (Layer 0.6): there is a function
`τ : PGL(2, R) → R` whose value on the class of `A ∈ GL(2, R)` is
`tr(A)² (det A)⁻¹`. -/
theorem exists_squaredTrace_PGL {R : Type*} [CommRing R] :
    ∃ τ : PGL(2, R) → R, ∀ A : GL (Fin 2) R,
      τ (Matrix.ProjGenLinGroup.mk A) =
        (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 *
          ((Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) :=
  ⟨Matrix.ProjGenLinGroup.squaredTrace, Matrix.ProjGenLinGroup.squaredTrace_mk⟩

/-- **The adjoint trace on `sl₂`** (Layer 0.6): conjugation by `A ∈ GL(2, R)` preserves the
trace-zero matrices, and its trace on `ker tr` is `tr(A)² (det A)⁻¹ − 1`. -/
theorem exists_trace_conjLinear_sl {R : Type*} [CommRing R] (A : GL (Fin 2) R) :
    ∃ f : LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R) →ₗ[R]
        LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R),
      (∀ X, (f X : Matrix (Fin 2) (Fin 2) R) = conjLinear A X) ∧
        LinearMap.trace R _ f =
          (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 *
            ((Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) - 1 :=
  ⟨conjLinearRestrict R A, fun X => coe_conjLinearRestrict R A X,
    trace_conjLinearRestrict R A⟩

end TauCeti
