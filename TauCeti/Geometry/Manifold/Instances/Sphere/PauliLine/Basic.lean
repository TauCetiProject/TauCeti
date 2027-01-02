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
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.SmulI
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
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

/-- The Pauli matrix at the Hopf image of `z` is `2 z z* - 1`. -/
theorem pauli_hopfMap (z : S³) :
    pauli (ofLp (hopfMap z : ℝ³)) =
      (2 : ℂ) • vecMulVec (ofLp (z : ℂ²)) (star (ofLp (z : ℂ²))) - 1 := by
  have hz := normSq_add_normSq_sphere z
  rw [Complex.normSq_apply, Complex.normSq_apply] at hz
  rw [coe_hopfMap, pauli_apply]
  ext i k
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [vecMulVec_apply, Complex.normSq_apply] <;> linarith

/-- The Pauli operator at the Hopf image of `z` is `2 ⟪z, ·⟫ z - 1`. -/
theorem pauliCLM_hopfMap (z : S³) (w : ℂ²) :
    pauliCLM (hopfMap z) w = (2 * ⟪(z : ℂ²), w⟫_ℂ) • (z : ℂ²) - w := by
  rw [pauliCLM_apply, pauli_hopfMap, ← Matrix.toEuclideanCLM_symm_rankOne, map_sub, map_smul,
    map_one, StarAlgEquiv.apply_symm_apply, _root_.sub_apply, _root_.smul_apply,
    InnerProductSpace.rankOne_apply, mul_smul]
  rfl

/-! ### The spectral projections -/

/-- The projection `P_ε(x) = (1 + ε x ⬝ σ) / 2` onto the `ε`-eigenspace of `x ⬝ σ`. -/
def pauliProjection (ε : ℤˣ) (x : S²) : ℂ² →L[ℂ] ℂ² :=
  letI := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  halfOneAdd ℝ (((ε : ℤ) : ℝ) • pauliCLM x)

/-- The formula `P_ε(x) w = (w + ε (x ⬝ σ) w) / 2`. -/
theorem pauliProjection_apply (ε : ℤˣ) (x : S²) (w : ℂ²) :
    pauliProjection ε x w = (2⁻¹ : ℝ) • (w + ((ε : ℤ) : ℝ) • pauliCLM x w) := by
  simp [pauliProjection, halfOneAdd_def, invOf_eq_inv]

/-- `P_ε(x)` is idempotent. -/
theorem isIdempotentElem_pauliProjection (ε : ℤˣ) (x : S²) :
    IsIdempotentElem (pauliProjection ε x) := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [pauliProjection]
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
  rw [pauliProjection, pauliProjection, hneg,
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
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  have h : IsSelfAdjoint (pauliCLM (x : ℝ³)) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (inner_pauliCLM x)
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (isSelfAdjoint_halfOneAdd ℝ ((IsSelfAdjoint.all ((ε : ℤ) : ℝ)).smul h)) v w

/-- `P_ε(x) w = w` exactly when `(x ⬝ σ) w = ε w`. -/
theorem pauliProjection_eq_iff {ε : ℤˣ} {x : S²} {w : ℂ²} :
    pauliProjection ε x w = w ↔ pauliCLM x w = ((ε : ℤ) : ℝ) • w := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [pauliProjection, ← ContinuousLinearMap.smul_def, halfOneAdd_smul_eq_self_iff,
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
theorem contMDiff_pauliProjection (ε : ℤˣ) {n : ℕ∞ω} :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ² →L[ℂ] ℂ²) n (pauliProjection ε) := by
  have h : ContDiff ℝ n fun y : ℝ³ ↦
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℂ ℂ² + ((ε : ℤ) : ℝ) • pauliCLM y) :=
    by fun_prop
  refine (h.contMDiff.comp contMDiff_coe_sphere).congr fun x ↦ ?_
  rw [pauliProjection, halfOneAdd_def, invOf_eq_inv, ContinuousLinearMap.one_def,
    Function.comp_apply]

/-- `P_ε(x)` is differentiable in `x ∈ S²`. -/
theorem mdifferentiable_pauliProjection (ε : ℤˣ) :
    MDifferentiable (𝓡 2) 𝓘(ℝ, ℂ² →L[ℂ] ℂ²) (pauliProjection ε) :=
  (contMDiff_pauliProjection ε (n := 1)).mdifferentiable one_ne_zero

/-- **The derivative of `P_ε`** along `v` is `(ε / 2) v ⬝ σ`. -/
theorem mvfderiv_pauliProjection (ε : ℤˣ) (x : S²) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (pauliProjection ε) x v =
      (((ε : ℤ) : ℝ) / 2) • pauliCLM (mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x v) := by
  let L : ℝ³ →L[ℝ] ℂ² →L[ℂ] ℂ² := (((ε : ℤ) : ℝ) / 2) • pauliCLM
  have hfun : pauliProjection ε =
      fun y : S² ↦ (2⁻¹ : ℝ) • ContinuousLinearMap.id ℂ ℂ² + (L ∘ ((↑) : S² → ℝ³)) y := by
    funext y
    simp only [L, pauliProjection, halfOneAdd_def, invOf_eq_inv, ContinuousLinearMap.one_def,
      Function.comp_apply, _root_.smul_apply]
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
    (mdifferentiable_pauliProjection ε x) v).trans ?_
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
    exact (pauliProjection_eq_inner_smul hz (w : ℂ²)).symm.trans
      (ContinuousLinearMap.IsIdempotentElem.apply_coe_range
        (isIdempotentElem_pauliProjection ε x) w)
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
  rangeFiberBundle (mdifferentiable_pauliProjection ε).continuous
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε)

/-- The eigenline `L_ε` is a complex vector bundle over `S²`. -/
instance (ε : ℤˣ) : VectorBundle ℂ ℂ (PauliLine ε) :=
  rangeVectorBundle (mdifferentiable_pauliProjection ε).continuous
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε)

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

/-- A section of `L_ε` is `C^n` at a point exactly when it is `C^n` there as a function to
`ℂ²`. -/
theorem contMDiffAt_pauliLine_section_iff {ε : ℤˣ} {n : ℕ∞ω} {s : Π x, PauliLine ε x} {x : S²} :
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) n
      (fun x ↦ TotalSpace.mk' ℂ (E := PauliLine ε) x (s x)) x ↔
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ²) n (fun x ↦ (s x : ℂ²)) x :=
  contMDiffAt_range_section_iff (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- A section of `L_ε` is `C^n` exactly when it is `C^n` as a function to `ℂ²`. -/
theorem contMDiff_pauliLine_section_iff {ε : ℤˣ} {n : ℕ∞ω} {s : Π x, PauliLine ε x} :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) n
      (fun x ↦ TotalSpace.mk' ℂ (E := PauliLine ε) x (s x)) ↔
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ²) n fun x ↦ (s x : ℂ²) :=
  forall_congr' fun x ↦ contMDiffAt_pauliLine_section_iff (s := s) (x := x)

/-- The **Pauli connection** `P_ε ∘ d` on the eigenline `L_ε`. -/
def pauliConnection (ε : ℤˣ) : CovariantDerivative (𝓡 2) ℂ (PauliLine ε) :=
  rangeConnection (mdifferentiable_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
    (nonempty_pauliLineEquiv ε)

/-- The Pauli connection is the connection of the range bundle of `P_ε`. -/
theorem pauliConnection_eq_rangeConnection (ε : ℤˣ) :
    pauliConnection ε = rangeConnection (mdifferentiable_pauliProjection ε)
      (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε) := (rfl)

/-- The Pauli connection differentiates a section as a function to `ℂ²` and projects. -/
theorem coe_pauliConnection_apply (ε : ℤˣ) (s : Π x, PauliLine ε x) (x : S²)
    (v : TangentSpace (𝓡 2) x) :
    (pauliConnection ε s x v : ℂ²) =
      pauliProjection ε x (mvfderiv (𝓡 2) (fun y ↦ (s y : ℂ²)) x v) :=
  coe_rangeConnection_apply (mdifferentiable_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε) s x v

/-- The Pauli connection is smooth. -/
instance (ε : ℤˣ) : CovariantDerivative.ContMDiffCovariantDerivative (I := 𝓡 2) (F := ℂ)
    (V := PauliLine ε) (pauliConnection ε) ∞ :=
  contMDiffCovariantDerivative_rangeConnection (n := ∞) (contMDiff_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε)

/-- The Pauli connection is metric. -/
theorem isMetricCompatible_pauliConnection (ε : ℤˣ) :
    CovariantDerivative.IsMetricCompatible (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
      (pauliConnection ε) :=
  isMetricCompatible_rangeConnection (n := ∞) (contMDiff_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε) (by simp) fun x v w ↦ by
      rw [inner_real_eq_re_inner ℂ, inner_real_eq_re_inner ℂ, inner_pauliProjection]

/-- The Pauli connection is a unitary connection on the Hermitian line `L_ε`. -/
theorem isHermitianLine_pauliConnection (ε : ℤˣ) :
    CovariantDerivative.IsHermitianLine (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
      (pauliConnection ε) (fun x ↦ (Complex.smulIEquiv (PauliLine ε x)).toContinuousLinearMap) :=
  (isMetricCompatible_pauliConnection ε).isHermitianLine Complex.finrank_real_complex
    (contMDiff_smulIEquiv_bundle (W := PauliLine ε))
    (fun x a b ↦ Complex.real_inner_smulIEquiv_left a b)
    fun x a ↦ by
      rw [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply, Complex.smulIEquiv_apply]
      exact Complex.I_smul_I_smul (X := PauliLine ε x) a

/-- The curvature form `f_ε` of the Pauli connection, with `R = f_ε i`. -/
abbrev pauliCurvatureForm (ε : ℤˣ) : RoughForm (𝓡 2) S² ℝ 2 :=
  CovariantDerivative.lineCurvatureForm (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
    (pauliConnection ε) (fun x ↦ (Complex.smulIEquiv (PauliLine ε x)).toContinuousLinearMap)

end TauCeti
