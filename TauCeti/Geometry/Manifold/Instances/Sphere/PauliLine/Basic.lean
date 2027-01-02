/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Pauli
public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction
public import TauCeti.Geometry.Manifold.Instances.Sphere.Hopf
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IdempotentRange
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# The Pauli eigenlines over the two-sphere

For `x` in the unit sphere `S² ⊂ ℝ³`, the Pauli matrix `x ⬝ σ` (`TauCeti.pauli`) is a Hermitian
involution of `ℂ²`, and `P_ε(x) = (1 + ε x ⬝ σ) / 2` is the orthogonal projection onto its
eigenspace for `ε = ±1`. The eigenspaces form two smooth complex lines `L_ε` over `S²`, summands of
the trivial bundle `S² × ℂ²`, and each carries the connection `∇ = P_ε ∘ d`.

## Main definitions

* `TauCeti.pauliProjection ε`: the projection `P_ε`.
* `TauCeti.PauliLine ε`: the eigenline `L_ε`, a smooth Hermitian line over `S²`.
* `TauCeti.pauliConnection ε`: the connection `P_ε ∘ d` on `L_ε`.

## Main results

* `TauCeti.pauliProjection_eq_inner_smul`: over `ε x = h(z)`, for the Hopf map `h`, `P_ε(x)` is the
  projection onto the line of `z`.
* `TauCeti.isHermitianLine_pauliConnection`: the connection is unitary.

## References

* M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A 392
  (1984), 45–57 (the two-state example).
* B. Simon, *Holonomy, the quantum adiabatic theorem, and Berry's phase*, Phys. Rev. Lett. 51
  (1983), 2167–2170.
-/

public section

noncomputable section

open Bundle Complex Matrix Metric Module WithLp
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S³" => sphere (0 : ℂ²) 1
local notation "S²" => sphere (0 : ℝ³) 1

namespace TauCeti

/-- At a point `x` of `S²`, the operator `x ⬝ σ` is an involution. -/
@[simp]
theorem pauliCLM_coe_sphere_self_apply (x : S²) (w : ℂ²) : pauliCLM x (pauliCLM x w) = w := by
  rw [pauliCLM_self_apply, EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x.property,
    one_smul]

/-- The Pauli operator at the Hopf image of `z` is `2 ⟪z, ·⟫ z - 1`. -/
theorem pauliCLM_hopfMap (z : S³) (w : ℂ²) :
    pauliCLM (hopfMap z) w = (2 * ⟪(z : ℂ²), w⟫_ℂ) • (z : ℂ²) - w := by
  have hz : ((z : ℂ²) 0).re ^ 2 + ((z : ℂ²) 0).im ^ 2 +
      (((z : ℂ²) 1).re ^ 2 + ((z : ℂ²) 1).im ^ 2) = 1 := by
    have h := normSq_add_normSq_sphere z
    rw [Complex.normSq_apply, Complex.normSq_apply] at h
    linarith
  rw [pauliCLM_apply, coe_hopfMap]
  ext i
  fin_cases i
  · apply Complex.ext
    · simp [pauli_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, PiLp.inner_apply, Complex.normSq_apply]
      linear_combination (-(w 0).re) * hz
    · simp [pauli_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, PiLp.inner_apply, Complex.normSq_apply]
      linear_combination (-(w 0).im) * hz
  · apply Complex.ext
    · simp [pauli_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, PiLp.inner_apply, Complex.normSq_apply]
      linear_combination (-(w 1).re) * hz
    · simp [pauli_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, PiLp.inner_apply, Complex.normSq_apply]
      linear_combination (-(w 1).im) * hz

/-! ### The spectral projections -/

/-- The projection `P_ε(x) = (1 + ε x ⬝ σ) / 2` onto the `ε`-eigenspace of `x ⬝ σ`. -/
def pauliProjection (ε : ℤˣ) (x : S²) : ℂ² →L[ℂ] ℂ² :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℂ ℂ² + ((ε : ℤ) : ℝ) • pauliCLM x)

/-- The formula `P_ε(x) w = (w + ε (x ⬝ σ) w) / 2`. -/
theorem pauliProjection_apply (ε : ℤˣ) (x : S²) (w : ℂ²) :
    pauliProjection ε x w = (2⁻¹ : ℝ) • (w + ((ε : ℤ) : ℝ) • pauliCLM x w) := by
  simp [pauliProjection]

private theorem pauliProjection_eq_halfOneAdd (ε : ℤˣ) (x : S²) :
    letI := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
    pauliProjection ε x = halfOneAdd ℝ (((ε : ℤ) : ℝ) • pauliCLM x) := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [pauliProjection, halfOneAdd_def, invOf_eq_inv, ContinuousLinearMap.one_def]

/-- `P_ε(x)` is idempotent. -/
theorem isIdempotentElem_pauliProjection (ε : ℤˣ) (x : S²) :
    IsIdempotentElem (pauliProjection ε x) := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [pauliProjection_eq_halfOneAdd]
  apply isIdempotentElem_halfOneAdd ℝ
  apply ContinuousLinearMap.ext
  intro w
  rw [mul_apply_eq_comp, _root_.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.map_smul_of_tower, pauliCLM_coe_sphere_self_apply, smul_smul,
    Int.cast_units_mul_self, one_smul]

/-- `P_ε(x)` is a projection, on vectors. -/
@[simp]
theorem pauliProjection_apply_apply (ε : ℤˣ) (x : S²) (w : ℂ²) :
    pauliProjection ε x (pauliProjection ε x w) = pauliProjection ε x w :=
  congrArg (fun f : ℂ² →L[ℂ] ℂ² ↦ f w) (isIdempotentElem_pauliProjection ε x).eq

/-- The opposite-sign projection is the complementary projection. -/
theorem pauliProjection_neg (ε : ℤˣ) (x : S²) :
    pauliProjection (-ε) x = 1 - pauliProjection ε x := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  have hneg : ((((-ε : ℤˣ) : ℤ) : ℝ)) • pauliCLM x =
      -(((ε : ℤ) : ℝ) • pauliCLM x) := by
    simpa only [Units.val_neg, Int.cast_neg] using
      (_root_.neg_smul ((ε : ℤ) : ℝ) (pauliCLM x))
  rw [pauliProjection_eq_halfOneAdd, pauliProjection_eq_halfOneAdd, hneg,
    halfOneAdd_neg_eq_one_sub]

/-- Opposite-sign projections have vanishing product. -/
@[simp]
theorem pauliProjection_apply_neg_apply (ε : ℤˣ) (x : S²) (w : ℂ²) :
    pauliProjection ε x (pauliProjection (-ε) x w) = 0 := by
  rw [pauliProjection_neg]
  exact congrArg (fun f : ℂ² →L[ℂ] ℂ² ↦ f w)
    (isIdempotentElem_pauliProjection ε x).mul_one_sub_self

/-- Opposite-sign projections have vanishing product, in the other order. -/
@[simp]
theorem pauliProjection_neg_apply_apply (ε : ℤˣ) (x : S²) (w : ℂ²) :
    pauliProjection (-ε) x (pauliProjection ε x w) = 0 := by
  simpa only [neg_neg] using pauliProjection_apply_neg_apply (-ε) x w

/-- The projections `P_ε(x)` are self-adjoint. -/
theorem inner_pauliProjection (ε : ℤˣ) (x : S²) (v w : ℂ²) :
    ⟪pauliProjection ε x v, w⟫_ℂ = ⟪v, pauliProjection ε x w⟫_ℂ := by
  simp only [pauliProjection_apply, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_pauliCLM, Complex.conj_ofReal]

/-- `P_ε(x) w = w` exactly when `(x ⬝ σ) w = ε w`. -/
theorem pauliProjection_eq_iff {ε : ℤˣ} {x : S²} {w : ℂ²} :
    pauliProjection ε x w = w ↔ pauliCLM x w = ((ε : ℤ) : ℝ) • w := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [pauliProjection_eq_halfOneAdd, ← ContinuousLinearMap.smul_def, halfOneAdd_smul_eq_self_iff,
    ContinuousLinearMap.smul_def, _root_.smul_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc pauliCLM x w = (((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ)) • pauliCLM x w := by
          rw [Int.cast_units_mul_self, one_smul]
      _ = ((ε : ℤ) : ℝ) • w := by rw [mul_smul, h]
  · rw [h, smul_smul, Int.cast_units_mul_self, one_smul]

/-- The range of `P_ε(x)` is the `ε`-eigenspace of `x ⬝ σ`. -/
theorem mem_range_pauliProjection_iff {ε : ℤˣ} {x : S²} {w : ℂ²} :
    w ∈ (pauliProjection ε x).range ↔ pauliCLM x w = ((ε : ℤ) : ℝ) • w :=
  (LinearMap.IsIdempotentElem.mem_range_iff (ContinuousLinearMap.IsIdempotentElem.toLinearMap
    (isIdempotentElem_pauliProjection ε x))).trans pauliProjection_eq_iff

/-- `P_ε(x)` depends smoothly on `x ∈ S²`. -/
theorem contMDiff_pauliProjection (ε : ℤˣ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ² →L[ℂ] ℂ²) ∞ (pauliProjection ε) := by
  have h : ContDiff ℝ ∞ fun y : ℝ³ ↦
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℂ ℂ² + ((ε : ℤ) : ℝ) • pauliCLM y) :=
    by fun_prop
  exact h.contMDiff.comp contMDiff_coe_sphere

/-- **The derivative of `P_ε`** along `v` is `(ε / 2) v ⬝ σ`. -/
theorem mvfderiv_pauliProjection (ε : ℤˣ) (x : S²) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (pauliProjection ε) x v =
      (((ε : ℤ) : ℝ) / 2) • pauliCLM (mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x v) := by
  let L : ℝ³ →L[ℝ] ℂ² →L[ℂ] ℂ² := (((ε : ℤ) : ℝ) / 2) • pauliCLM
  have hfun : pauliProjection ε =
      fun y : S² ↦ (2⁻¹ : ℝ) • ContinuousLinearMap.id ℂ ℂ² + (L ∘ ((↑) : S² → ℝ³)) y := by
    funext y
    simp only [L, pauliProjection, Function.comp_apply, _root_.smul_apply]
    module
  rw [hfun, mvfderiv_const_add,
    L.mvfderiv_comp_apply (contMDiff_coe_sphere.mdifferentiable (n := ∞) (by simp) x)]
  simp only [L, _root_.smul_apply]

/-- The derivative of `x ↦ P_ε(x) w` along `v` is `(ε / 2) (v ⬝ σ) w`. -/
theorem mvfderiv_pauliProjection_apply (ε : ℤˣ) (x : S²) (v : TangentSpace (𝓡 2) x) (w : ℂ²) :
    mvfderiv (𝓡 2) (fun y : S² ↦ pauliProjection ε y w) x v =
      (((ε : ℤ) : ℝ) / 2) • pauliCLM (mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x v) w := by
  let L : (ℂ² →L[ℂ] ℂ²) →L[ℝ] ℂ² := (ContinuousLinearMap.apply ℂ ℂ² w).restrictScalars ℝ
  refine (L.mvfderiv_comp_apply
    ((contMDiff_pauliProjection ε).mdifferentiable (by simp) x) v).trans ?_
  rw [mvfderiv_pauliProjection]
  simp only [L, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
    _root_.smul_apply]

/-- Over `ε x = h(z)`, the projection `P_ε(x)` is the orthogonal projection `⟪z, ·⟫ z` onto the
complex line of `z`. -/
theorem pauliProjection_eq_inner_smul {ε : ℤˣ} {x : S²} {z : S³} (hz : hopfMap z = ε • x)
    (w : ℂ²) : pauliProjection ε x w = ⟪(z : ℂ²), w⟫_ℂ • (z : ℂ²) := by
  have h : ((ε : ℤ) : ℝ) • pauliCLM x w = pauliCLM (hopfMap z) w := by
    rw [hz, Sphere.coe_intUnits_smul, map_smul, _root_.smul_apply]
  rw [pauliProjection_apply, h, pauliCLM_hopfMap, add_sub_cancel, mul_smul, ← Complex.coe_smul,
    smul_smul]
  norm_num

/-! ### The eigenlines -/

/-- The **Pauli eigenline** `L_ε`: its fibre over `x ∈ S²` is the `ε`-eigenspace of `x ⬝ σ`. -/
abbrev PauliLine (ε : ℤˣ) (x : S²) : Type := (pauliProjection ε x).range

/-- `P_ε(x)` fixes the fibre of `L_ε` at `x`. -/
@[simp]
theorem pauliProjection_coe {ε : ℤˣ} {x : S²} (a : PauliLine ε x) :
    pauliProjection ε x (a : ℂ²) = a :=
  ContinuousLinearMap.IsIdempotentElem.apply_coe_range (isIdempotentElem_pauliProjection ε x) a

/-- A unit vector `z` with `h(z) = ε x` is a frame of `L_ε` at `x`. -/
def pauliLineEquiv {ε : ℤˣ} {x : S²} {z : S³} (hz : hopfMap z = ε • x) :
    ℂ ≃L[ℂ] PauliLine ε x := by
  have hzz : ⟪(z : ℂ²), (z : ℂ²)⟫_ℂ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere z)
  let zL : PauliLine ε x := ⟨(z : ℂ²), mem_range_pauliProjection_iff.2 <|
    pauliProjection_eq_iff.1 <| by rw [pauliProjection_eq_inner_smul hz, hzz, one_smul]⟩
  have hzL : (zL : ℂ²) = z := rfl
  refine ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.toSpanSingleton ℂ zL) (innerSL ℂ zL) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply]
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_inner]
    exact (pauliProjection_eq_inner_smul hz (w : ℂ²)).symm.trans (pauliProjection_coe w)
  · apply ContinuousLinearMap.ext
    intro c
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, Submodule.coe_inner, Submodule.coe_smul]
    rw [hzL, inner_smul_right, hzz, mul_one]

/-- The frame `z` of `L_ε` is `c ↦ c z`. -/
@[simp]
theorem coe_pauliLineEquiv_apply {ε : ℤˣ} {x : S²} {z : S³} (hz : hopfMap z = ε • x) (c : ℂ) :
    (pauliLineEquiv hz c : ℂ²) = c • (z : ℂ²) := by
  rw [pauliLineEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    ContinuousLinearMap.toSpanSingleton_apply, Submodule.coe_smul]

/-- The coordinate of `w` in the frame `z` of `L_ε` is `⟪z, w⟫`. -/
@[simp]
theorem pauliLineEquiv_symm_apply {ε : ℤˣ} {x : S²} {z : S³} (hz : hopfMap z = ε • x)
    (w : PauliLine ε x) : (pauliLineEquiv hz).symm w = ⟪(z : ℂ²), (w : ℂ²)⟫_ℂ := by
  rw [pauliLineEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, innerSL_apply_apply, Submodule.coe_inner]

/-- The fibres of `L_ε` are complex lines. -/
theorem nonempty_pauliLineEquiv (ε : ℤˣ) (x : S²) :
    Nonempty (ℂ ≃L[ℂ] (pauliProjection ε x).range) :=
  let ⟨_, hz⟩ := hopfMap_surjective (ε • x)
  ⟨pauliLineEquiv hz⟩

/-- The eigenline `L_ε` is a fibre bundle over `S²`. -/
instance (ε : ℤˣ) : FiberBundle ℂ (PauliLine ε) :=
  rangeFiberBundle (contMDiff_pauliProjection ε).continuous (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- The eigenline `L_ε` is a complex vector bundle over `S²`. -/
instance (ε : ℤˣ) : VectorBundle ℂ ℂ (PauliLine ε) :=
  rangeVectorBundle (contMDiff_pauliProjection ε).continuous (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- The eigenline `L_ε`, as a real vector bundle. -/
instance (ε : ℤˣ) : VectorBundle ℝ ℂ (PauliLine ε) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ (PauliLine ε)

/-- The eigenline `L_ε` is a smooth vector bundle over `S²`. -/
instance (ε : ℤˣ) : ContMDiffVectorBundle ∞ ℂ (PauliLine ε) (𝓡 2) :=
  rangeContMDiffVectorBundle (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- The real inner product of the fibres of `L_ε`, inherited from `ℂ²`. -/
instance (ε : ℤˣ) (x : S²) : InnerProductSpace ℝ (PauliLine ε x) :=
  rangeInnerProductSpace (pauliProjection ε) x

/-- The metric that `L_ε` inherits from `ℂ²` is smooth. -/
instance (ε : ℤˣ) : IsContMDiffRiemannianBundle (𝓡 2) ∞ ℂ (PauliLine ε) :=
  isContMDiffRiemannianBundle_range (contMDiff_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε)

/-- A section of `L_ε` is smooth at a point exactly when it is smooth there as a function to
`ℂ²`. -/
theorem contMDiffAt_pauliLine_section_iff {ε : ℤˣ} {s : Π x, PauliLine ε x} {x : S²} :
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun x ↦ TotalSpace.mk' ℂ (E := PauliLine ε) x (s x)) x ↔
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ²) ∞ (fun x ↦ (s x : ℂ²)) x :=
  contMDiffAt_range_section_iff (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- A section of `L_ε` is smooth exactly when it is smooth as a function to `ℂ²`. -/
theorem contMDiff_pauliLine_section_iff {ε : ℤˣ} {s : Π x, PauliLine ε x} :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (fun x ↦ TotalSpace.mk' ℂ (E := PauliLine ε) x (s x)) ↔
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ²) ∞ fun x ↦ (s x : ℂ²) :=
  forall_congr' fun x ↦ contMDiffAt_pauliLine_section_iff (s := s) (x := x)

/-- The inclusion of `L_ε` in `S² × ℂ²` is smooth. -/
theorem contMDiff_pauliInclusion (ε : ℤˣ) :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ²)) ∞ fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ²)
      (E := fun x ↦ PauliLine ε x →L[ℝ] Bundle.Trivial S² ℂ² x) x
      (rangeInclusion ℝ (pauliProjection ε) x) :=
  contMDiff_rangeInclusion (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- The projection of `S² × ℂ²` onto `L_ε` is smooth. -/
theorem contMDiff_pauliRetraction (ε : ℤˣ) :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ² →L[ℝ] ℂ)) ∞ fun x ↦ TotalSpace.mk' (ℂ² →L[ℝ] ℂ)
      (E := fun x ↦ Bundle.Trivial S² ℂ² x →L[ℝ] PauliLine ε x) x
      (rangeRetraction ℝ (pauliProjection ε) x) :=
  contMDiff_rangeRetraction (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- The **Pauli connection** `P_ε ∘ d` on the eigenline `L_ε`. -/
def pauliConnection (ε : ℤˣ) : CovariantDerivative (𝓡 2) ℂ (PauliLine ε) :=
  rangeConnection (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε) (by simp)

/-- The Pauli connection is the connection of the range bundle of `P_ε`. -/
theorem pauliConnection_eq_rangeConnection (ε : ℤˣ) :
    pauliConnection ε = rangeConnection (contMDiff_pauliProjection ε)
      (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε) (by simp) := (rfl)

/-- The Pauli connection is the one induced on the summand `L_ε` of `S² × ℂ²`. -/
theorem pauliConnection_eq_summand (ε : ℤˣ) :
    pauliConnection ε = (CovariantDerivative.trivial (I := 𝓡 2) (M := S²) ℂ²).summand
      (rangeInclusion ℝ (pauliProjection ε)) (rangeRetraction ℝ (pauliProjection ε))
      ((contMDiff_pauliInclusion ε).mdifferentiable (by simp))
      (fun x a ↦ rangeRetraction_rangeInclusion ℝ (isIdempotentElem_pauliProjection ε x) a) :=
  rangeConnection_eq_summand (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε) (by simp)

/-- The Pauli connection differentiates a section as a function to `ℂ²` and projects. -/
theorem coe_pauliConnection_apply (ε : ℤˣ) (s : Π x, PauliLine ε x) (x : S²)
    (v : TangentSpace (𝓡 2) x) :
    (pauliConnection ε s x v : ℂ²) =
      pauliProjection ε x (mvfderiv (𝓡 2) (fun y ↦ (s y : ℂ²)) x v) :=
  coe_rangeConnection_apply (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε) (by simp) s x v

/-- The Pauli connection is smooth. -/
instance (ε : ℤˣ) : CovariantDerivative.ContMDiffCovariantDerivative (I := 𝓡 2) (F := ℂ)
    (V := PauliLine ε) (pauliConnection ε) ∞ :=
  contMDiffCovariantDerivative_rangeConnection (n := ∞) (contMDiff_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε)

/-- Multiplication by `i` on the eigenline, as a real linear map. -/
def pauliComplexStructure (ε : ℤˣ) (x : S²) : PauliLine ε x →L[ℝ] PauliLine ε x :=
  (Complex.smulIEquiv (PauliLine ε x)).toContinuousLinearMap

/-- Multiplication by `i` acts intrinsically on the eigenline fibre. -/
@[simp]
theorem pauliComplexStructure_apply (ε : ℤˣ) (x : S²) (a : PauliLine ε x) :
    pauliComplexStructure ε x a = I • a := by
  rw [pauliComplexStructure, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]

/-- Multiplication by `i` on `L_ε` is that of `ℂ²`. -/
theorem coe_pauliComplexStructure_apply (ε : ℤˣ) (x : S²) (a : PauliLine ε x) :
    (pauliComplexStructure ε x a : ℂ²) = I • (a : ℂ²) := by
  rw [pauliComplexStructure_apply, Submodule.coe_smul]

/-- Multiplication by `i` on `L_ε` is smooth. -/
theorem contMDiff_pauliComplexStructure (ε : ℤˣ) :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞ fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ)
      (E := fun x ↦ PauliLine ε x →L[ℝ] PauliLine ε x) x (pauliComplexStructure ε x) := by
  simpa only [pauliComplexStructure] using
    (contMDiff_smulIEquiv_bundle (IB := 𝓡 2) (n := ∞) (G := ℂ) (W := PauliLine ε))

/-- The Pauli connection is metric. -/
theorem isMetricCompatible_pauliConnection (ε : ℤˣ) :
    CovariantDerivative.IsMetricCompatible (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
      (pauliConnection ε) :=
  isMetricCompatible_rangeConnection (contMDiff_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε) (by simp) fun x v w ↦ by
      rw [inner_real_eq_re_inner ℂ, inner_real_eq_re_inner ℂ, inner_pauliProjection]

/-- The Pauli connection is a unitary connection on the Hermitian line `L_ε`. -/
theorem isHermitianLine_pauliConnection (ε : ℤˣ) :
    CovariantDerivative.IsHermitianLine (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
      (pauliConnection ε) (pauliComplexStructure ε) :=
  (isMetricCompatible_pauliConnection ε).isHermitianLine Complex.finrank_real_complex
    (contMDiff_pauliComplexStructure ε)
    (fun x a b ↦ by
      have hinner (v w : PauliLine ε x) : ⟪v, w⟫_ℝ = ⟪(v : ℂ²), (w : ℂ²)⟫_ℝ :=
        rangeInnerProductSpace_inner (pauliProjection ε) x v w
      rw [hinner, hinner, coe_pauliComplexStructure_apply, coe_pauliComplexStructure_apply]
      have hI (v w : ℂ²) : ⟪I • v, I • w⟫_ℝ = ⟪v, w⟫_ℝ :=
        real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) (E := ℂ²) Complex.norm_I v w
      exact real_inner_I_smul_left (E := ℂ²) hI (a : ℂ²) (b : ℂ²))
    fun x a ↦ by
      rw [pauliComplexStructure_apply, pauliComplexStructure_apply]
      exact Complex.I_smul_I_smul (X := PauliLine ε x) a

/-- The curvature form `f_ε` of the Pauli connection, with `R = f_ε i`. -/
abbrev pauliCurvatureForm (ε : ℤˣ) : RoughForm (𝓡 2) S² ℝ 2 :=
  CovariantDerivative.lineCurvatureForm (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
    (pauliConnection ε) (pauliComplexStructure ε)

end TauCeti
