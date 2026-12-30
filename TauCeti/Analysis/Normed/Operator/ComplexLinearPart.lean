/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Ring.Units

/-!
# The complex-linear part of a real-linear operator

A continuous real-linear operator `Ψ : E →L[ℝ] F` between complex topological modules has a
**complex-linear part**

`Ψ.complexLinearPart z = ½ (Ψ z - i Ψ (i z))`,

which is a continuous complex-linear operator (`ContinuousLinearMap.complexLinearPart`). Its
underlying real-linear map is the algebraic complex-linear part `TauCeti.complexLinearPart` for the
complex structures given by multiplication by `i`
(`ContinuousLinearMap.coe_complexLinearPart`). Likewise the **complex-antilinear part**
`Ψ.complexAntilinearPart z = ½ (Ψ z + i Ψ (i z))` is a continuous complex-antilinear operator
(`ContinuousLinearMap.complexAntilinearPart`), and `Ψ` is the sum of its two parts. A
complex-linear operator is its own complex-linear part and has zero complex-antilinear part, and
taking either part commutes with composition by complex-linear operators on either side. Between
complex normed spaces both parts depend continuously on `Ψ`
(`ContinuousLinearMap.continuous_complexLinearPart`,
`ContinuousLinearMap.continuous_complexAntilinearPart`), so a continuous family of real-linear
operators has continuous families of complex-linear and complex-antilinear parts. The
complex-linear part of a continuous real-linear projection onto a complex submodule is a
continuous complex-linear projection onto it, so a complex submodule complemented over the reals
is complemented over the complex numbers (`Submodule.ClosedComplemented.of_restrictScalars`).
For real structures on `E` and `F` given separately and compatible with the complex ones, the
complex-antilinear part is a continuous real-linear operator on `E →L[ℝ] F`
(`ContinuousLinearMap.complexAntilinearPartL`), an idempotent operator whose fixed points are the
complex-antilinear maps (`ContinuousLinearMap.complexAntilinearPartL_eq_self_iff`) and whose kernel
consists of the complex-linear maps (`ContinuousLinearMap.complexAntilinearPartL_eq_zero_iff`).

For a real-linear map `Ψ` between complex inner product spaces preserving the standard
symplectic form `Im ⟪·, ·⟫`, the complex-linear part `P` and the complex-antilinear part `A`
satisfy `‖P z‖² = ‖z‖² + ‖A z‖²` (`ContinuousLinearMap.norm_sq_complexLinearPart_apply`).
So the complex-linear part of a linear symplectic map is injective, and for an endomorphism of a
finite-dimensional space it is a complex-linear automorphism
(`ContinuousLinearMap.complexLinearPartEquiv`), in particular of nonzero determinant
(`ContinuousLinearMap.det_complexLinearPart_ne_zero`). This is how the graph of a linear
symplectic map is moved into place by complex-linear automorphisms in
`TauCeti.LinearAlgebra.TotallyReal.Maslov.Symplectic`.

## Main declarations

* `ContinuousLinearMap.complexLinearPart`: the complex-linear part of a real-linear operator.
* `ContinuousLinearMap.complexAntilinearPart`: the complex-antilinear part of a real-linear
  operator, with `ContinuousLinearMap.complexLinearPart_add_complexAntilinearPart_apply`.
* `ContinuousLinearMap.complexLinearPart_add`, `ContinuousLinearMap.complexLinearPart_smul`, …:
  real-linearity in the operator.
* `ContinuousLinearMap.complexLinearPart_restrictScalars`: a complex-linear operator is its own
  complex-linear part.
* `ContinuousLinearMap.complexLinearPart_restrictScalars_comp`,
  `ContinuousLinearMap.complexLinearPart_comp_restrictScalars`: compatibility with composition by
  complex-linear operators.
* `ContinuousLinearMap.restrictScalars_complexLinearPart`: the underlying real-linear operator
  `½ (Ψ - i ∘ Ψ ∘ i)`.
* `ContinuousLinearMap.continuous_complexLinearPart`: continuity in the operator.
* `ContinuousLinearMap.complexLinearPartL`: the complex-linear part as a continuous real-linear
  retraction of scalar restriction.
* `ContinuousLinearMap.norm_complexLinearPart_le`,
  `ContinuousLinearMap.norm_complexAntilinearPart_le`: neither part increases the operator norm.
* `Submodule.ClosedComplemented.of_restrictScalars`: a complex submodule with a continuous
  real-linear projection onto it has a continuous complex-linear one.
* `ContinuousLinearMap.complexAntilinearPart_add`, `ContinuousLinearMap.complexAntilinearPart_smul`,
  `ContinuousLinearMap.complexAntilinearPart_restrictScalars`,
  `ContinuousLinearMap.complexAntilinearPart_restrictScalars_comp`,
  `ContinuousLinearMap.complexAntilinearPart_comp_restrictScalars`,
  `ContinuousLinearMap.continuous_complexAntilinearPart`: the same API for the complex-antilinear
  part.
* `ContinuousLinearMap.complexAntilinearPartL`: the complex-antilinear part as a continuous
  real-linear operator on real-linear maps, for arbitrary compatible real structures, with
  `ContinuousLinearMap.complexAntilinearPartL_eq_self_iff`,
  `ContinuousLinearMap.complexAntilinearPartL_eq_zero_iff`,
  `ContinuousLinearMap.complexAntilinearPartL_add_eq_zero_iff` and the postcomposition and
  precomposition rules `ContinuousLinearMap.complexAntilinearPartL_restrictScalars_comp` and
  `ContinuousLinearMap.complexAntilinearPartL_comp_restrictScalars`.
* `ContinuousLinearMap.norm_sq_complexLinearPart_apply`: the norm identity for a linear map
  preserving `Im ⟪·, ·⟫`.
* `ContinuousLinearMap.complexLinearPartEquiv`: the complex-linear part of such a map, as a
  complex-linear automorphism in finite dimension.
* `ContinuousLinearMap.isUnit_complexLinearPart`: in finite dimension, the complex-linear part of
  such an endomorphism is a unit of the algebra of operators.
* `ContinuousLinearMap.det_complexLinearPart_ne_zero`: its determinant is nonzero.
* `ContinuousLinearMap.pushforwardBeltramiCoeff`: the pushforward Beltrami coefficient `A ∘ P⁻¹` of
  a real-linear endomorphism with parts `P` and `A`, characterized by `D (P v) = A v` when `P` is a
  unit (`IsUnit.pushforwardBeltramiCoeff_apply_complexLinearPart`) and `0` otherwise
  (`ContinuousLinearMap.pushforwardBeltramiCoeff_of_not_isUnit`). The characterization determines
  it (`IsUnit.eq_pushforwardBeltramiCoeff_iff`). It does not change when a complex-linear unit is
  composed on the right (`ContinuousLinearMap.pushforwardBeltramiCoeff_comp_restrictScalars`), and
  is conjugated by a complex-linear unit composed on the left
  (`ContinuousLinearMap.pushforwardBeltramiCoeff_restrictScalars_comp`). It is complex-antilinear
  (`ContinuousLinearMap.pushforwardBeltramiCoeff_apply_smul`), and `0` for a complex-linear map
  (`ContinuousLinearMap.pushforwardBeltramiCoeff_restrictScalars`). On a complete space it depends
  continuously on the endomorphism wherever `P` is a unit
  (`IsUnit.continuousAt_pushforwardBeltramiCoeff`). For an endomorphism of an inner
  product space preserving `Im ⟪·, ·⟫` it has norm less than one
  (`ContinuousLinearMap.norm_pushforwardBeltramiCoeff_lt_one`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 2.2 (the complex-linear part of a real-linear map).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.2 (linear symplectic maps of `ℂⁿ` and their complex-linear parts).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

section Module

variable {E F G : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [ContinuousConstSMul ℂ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module ℝ F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F] [ContinuousConstSMul ℝ F] [ContinuousConstSMul ℂ F]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [Module ℝ G] [Module ℂ G]
  [IsScalarTower ℝ ℂ G] [ContinuousConstSMul ℝ G] [ContinuousConstSMul ℂ G]

/-- The **complex-linear part** `z ↦ ½ (Ψ z - i Ψ (i z))` of a continuous real-linear operator
between complex modules, as a continuous complex-linear operator. -/
def complexLinearPart (Ψ : E →L[ℝ] F) : E →L[ℂ] F :=
  complexOfMapISmul
    ((2⁻¹ : ℝ) • (Ψ - (Complex.smulIEquiv F : F →L[ℝ] F).comp
      (Ψ.comp (Complex.smulIEquiv E : E →L[ℝ] E))))
    fun v => by
      have hI : Complex.I • Complex.I • Ψ (Complex.I • v) = -Ψ (Complex.I • v) := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [smul_apply, sub_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.smulIEquiv_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
      linear_combination (norm := module) (2⁻¹ : ℝ) • hI

/-- The defining formula of the complex-linear part. -/
@[simp]
theorem complexLinearPart_apply (Ψ : E →L[ℝ] F) (v : E) :
    Ψ.complexLinearPart v = (2⁻¹ : ℝ) • (Ψ v - Complex.I • Ψ (Complex.I • v)) := by
  simp [complexLinearPart]

/-- The complex-linear part is, as a function, the algebraic complex-linear part
`TauCeti.complexLinearPart` for the complex structures given by multiplication by `i`. -/
theorem coe_complexLinearPart (Ψ : E →L[ℝ] F) :
    ⇑Ψ.complexLinearPart =
      TauCeti.complexLinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
        (DistribSMul.toLinearMap ℝ F Complex.I) (Ψ : E →ₗ[ℝ] F) := by
  ext v
  simp

/-- The **complex-antilinear part** `z ↦ ½ (Ψ z + i Ψ (i z))` of a continuous real-linear
operator between complex modules, as a continuous complex-antilinear operator. -/
def complexAntilinearPart (Ψ : E →L[ℝ] F) : E →L⋆[ℂ] F where
  toFun v := (2⁻¹ : ℝ) • (Ψ v + Complex.I • Ψ (Complex.I • v))
  map_add' v w := by simp only [map_add, smul_add]; module
  map_smul' c v := by
    -- Split `c • v` into real multiples of `v` and `I • v`.
    rw [← Complex.re_smul_add_im_smul c v, ← Complex.re_smul_add_im_smul (starRingEnd ℂ c)]
    simp only [smul_add, smul_comm Complex.I, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
      map_add, map_smul, map_neg, Complex.conj_re, Complex.conj_im]
    module
  cont := by fun_prop

/-- The defining formula of the complex-antilinear part. -/
@[simp]
theorem complexAntilinearPart_apply (Ψ : E →L[ℝ] F) (v : E) :
    Ψ.complexAntilinearPart v = (2⁻¹ : ℝ) • (Ψ v + Complex.I • Ψ (Complex.I • v)) :=
  (rfl)

/-- The complex-antilinear part is, as a function, the algebraic complex-antilinear part
`TauCeti.complexAntilinearPart` for the complex structures given by multiplication by `i`. -/
theorem coe_complexAntilinearPart (Ψ : E →L[ℝ] F) :
    ⇑Ψ.complexAntilinearPart =
      TauCeti.complexAntilinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
        (DistribSMul.toLinearMap ℝ F Complex.I) (Ψ : E →ₗ[ℝ] F) := by
  ext v
  simp

/-- A real-linear operator is the sum of its complex-linear and complex-antilinear parts. -/
theorem complexLinearPart_add_complexAntilinearPart_apply (Ψ : E →L[ℝ] F) (v : E) :
    Ψ.complexLinearPart v + Ψ.complexAntilinearPart v = Ψ v := by
  simp only [complexLinearPart_apply, complexAntilinearPart_apply]
  module

/-- A complex-linear operator is its own complex-linear part. -/
@[simp]
theorem complexLinearPart_restrictScalars (f : E →L[ℂ] F) :
    (f.restrictScalars ℝ).complexLinearPart = f := by
  ext v
  simp only [complexLinearPart_apply, coe_restrictScalars', map_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add]
  module

/-- The complex-linear part of the identity is the identity. -/
@[simp]
theorem complexLinearPart_id [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] :
    (ContinuousLinearMap.id ℝ E).complexLinearPart = ContinuousLinearMap.id ℂ E :=
  complexLinearPart_restrictScalars (ContinuousLinearMap.id ℂ E)

/-- Postcomposing with a complex-linear operator commutes with taking complex-linear parts. -/
@[simp]
theorem complexLinearPart_restrictScalars_comp (f : F →L[ℂ] G) (Ψ : E →L[ℝ] F) :
    ((f.restrictScalars ℝ).comp Ψ).complexLinearPart = f.comp Ψ.complexLinearPart := by
  ext v
  simp [map_smul, map_sub]

omit [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] in
/-- Precomposing with a complex-linear operator commutes with taking complex-linear parts. -/
@[simp]
theorem complexLinearPart_comp_restrictScalars (Ψ : F →L[ℝ] G) (f : E →L[ℂ] F) :
    (Ψ.comp (f.restrictScalars ℝ)).complexLinearPart = Ψ.complexLinearPart.comp f := by
  ext v
  simp [map_smul]

/-- The complex-linear part of `0` is `0`. -/
@[simp]
theorem complexLinearPart_zero : (0 : E →L[ℝ] F).complexLinearPart = 0 := by
  ext v
  simp

/-- The complex-linear part is additive. -/
@[simp]
theorem complexLinearPart_add (Ψ Φ : E →L[ℝ] F) :
    (Ψ + Φ).complexLinearPart = Ψ.complexLinearPart + Φ.complexLinearPart := by
  ext v
  simp only [complexLinearPart_apply, add_apply]
  module

/-- The complex-linear part commutes with negation. -/
@[simp]
theorem complexLinearPart_neg (Ψ : E →L[ℝ] F) :
    (-Ψ).complexLinearPart = -Ψ.complexLinearPart := by
  ext v
  simp only [complexLinearPart_apply, neg_apply]
  module

/-- The complex-linear part commutes with subtraction. -/
@[simp]
theorem complexLinearPart_sub (Ψ Φ : E →L[ℝ] F) :
    (Ψ - Φ).complexLinearPart = Ψ.complexLinearPart - Φ.complexLinearPart := by
  ext v
  simp only [complexLinearPart_apply, sub_apply]
  module

/-- The complex-linear part commutes with real scalar multiplication. -/
@[simp]
theorem complexLinearPart_smul (c : ℝ) (Ψ : E →L[ℝ] F) :
    (c • Ψ).complexLinearPart = c • Ψ.complexLinearPart := by
  ext v
  simp only [complexLinearPart_apply, smul_apply]
  rw [smul_comm Complex.I c]
  module

/-- The real-linear operator underlying the complex-linear part is
`½ (Ψ - i ∘ Ψ ∘ i)`. -/
theorem restrictScalars_complexLinearPart (Ψ : E →L[ℝ] F) :
    Ψ.complexLinearPart.restrictScalars ℝ =
      (2⁻¹ : ℝ) • (Ψ - (Complex.smulIEquiv F : F →L[ℝ] F).comp
        (Ψ.comp (Complex.smulIEquiv E : E →L[ℝ] E))) :=
  restrictScalars_complexOfMapISmul _ _

/-- The complex-antilinear part of `0` is `0`. -/
@[simp]
theorem complexAntilinearPart_zero : (0 : E →L[ℝ] F).complexAntilinearPart = 0 := by
  ext v
  simp

/-- The complex-antilinear part is additive. -/
@[simp]
theorem complexAntilinearPart_add (Ψ Φ : E →L[ℝ] F) :
    (Ψ + Φ).complexAntilinearPart = Ψ.complexAntilinearPart + Φ.complexAntilinearPart := by
  ext v
  simp only [complexAntilinearPart_apply, add_apply]
  module

/-- The complex-antilinear part commutes with negation. -/
@[simp]
theorem complexAntilinearPart_neg (Ψ : E →L[ℝ] F) :
    (-Ψ).complexAntilinearPart = -Ψ.complexAntilinearPart := by
  ext v
  simp only [complexAntilinearPart_apply, neg_apply]
  module

/-- The complex-antilinear part commutes with subtraction. -/
@[simp]
theorem complexAntilinearPart_sub (Ψ Φ : E →L[ℝ] F) :
    (Ψ - Φ).complexAntilinearPart = Ψ.complexAntilinearPart - Φ.complexAntilinearPart := by
  ext v
  simp only [complexAntilinearPart_apply, sub_apply]
  module

/-- The complex-antilinear part commutes with real scalar multiplication. -/
@[simp]
theorem complexAntilinearPart_smul (c : ℝ) (Ψ : E →L[ℝ] F) :
    (c • Ψ).complexAntilinearPart = c • Ψ.complexAntilinearPart := by
  ext v
  simp only [complexAntilinearPart_apply, smul_apply]
  rw [smul_comm Complex.I c]
  module

/-- A complex-linear operator has zero complex-antilinear part. -/
@[simp]
theorem complexAntilinearPart_restrictScalars (f : E →L[ℂ] F) :
    (f.restrictScalars ℝ).complexAntilinearPart = 0 := by
  ext v
  simp only [complexAntilinearPart_apply, coe_restrictScalars', map_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, zero_apply]

/-- Postcomposing with a complex-linear operator commutes with taking complex-antilinear parts. -/
@[simp]
theorem complexAntilinearPart_restrictScalars_comp (f : F →L[ℂ] G) (Ψ : E →L[ℝ] F) :
    ((f.restrictScalars ℝ).comp Ψ).complexAntilinearPart = f.comp Ψ.complexAntilinearPart := by
  ext v
  simp [map_smul, map_add]

omit [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] in
/-- Precomposing with a complex-linear operator commutes with taking complex-antilinear parts. -/
@[simp]
theorem complexAntilinearPart_comp_restrictScalars (Ψ : F →L[ℝ] G) (f : E →L[ℂ] F) :
    (Ψ.comp (f.restrictScalars ℝ)).complexAntilinearPart = Ψ.complexAntilinearPart.comp f := by
  ext v
  simp [map_smul]

end Module

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
/-- **The complex-linear part depends continuously on the operator.** -/
theorem continuous_complexLinearPart :
    Continuous (complexLinearPart : (E →L[ℝ] F) → E →L[ℂ] F) := by
  refine (restrictScalarsIsometry ℂ E F ℝ ℝ).isometry.isUniformInducing.isInducing.continuous_iff.2
    ?_
  simp only [Function.comp_def, coe_restrictScalarsIsometry, restrictScalars_complexLinearPart]
  have hJE : Continuous fun _ : E →L[ℝ] F => (Complex.smulIEquiv E : E →L[ℝ] E) :=
    continuous_const
  have hJF : Continuous fun _ : E →L[ℝ] F => (Complex.smulIEquiv F : F →L[ℝ] F) :=
    continuous_const
  exact (continuous_id.sub (hJF.clm_comp (continuous_id.clm_comp hJE))).const_smul (2⁻¹ : ℝ)

section CompatibleRealStructure

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- Taking the complex-linear part is a continuous real-linear retraction of scalar restriction. -/
def complexLinearPartL : (E →L[ℝ] F) →L[ℝ] E →L[ℂ] F where
  toFun := complexLinearPart
  map_add' := complexLinearPart_add
  map_smul' := complexLinearPart_smul
  cont := continuous_complexLinearPart

@[simp]
theorem complexLinearPartL_apply (f : E →L[ℝ] F) : complexLinearPartL f = f.complexLinearPart := by
  simp [complexLinearPartL]

/-- **The complex-linear part does not increase the operator norm.** -/
theorem norm_complexLinearPart_le (Ψ : E →L[ℝ] F) : ‖Ψ.complexLinearPart‖ ≤ ‖Ψ‖ := by
  refine opNorm_le_bound _ (norm_nonneg Ψ) fun v ↦ ?_
  rw [complexLinearPart_apply, sub_eq_add_neg]
  have h := Ψ.le_opNorm_of_le (x := Complex.I • v) (c := ‖v‖) (by simp [norm_smul])
  exact TauCeti.norm_two_inv_smul_add_le (𝕜 := ℝ) (Ψ.le_opNorm v) (by simpa [norm_smul] using h)

variable (E F)

/-- The complex-linear part is a left inverse to scalar restriction. -/
theorem complexLinearPartL_comp_restrictScalarsL :
    complexLinearPartL.comp (restrictScalarsL ℂ E F ℝ ℝ) = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [comp_apply, complexLinearPartL_apply, coe_restrict_scalarsL',
    complexLinearPart_restrictScalars, id_apply]

end CompatibleRealStructure

/-- **The complex-antilinear part does not increase the operator norm.** -/
theorem norm_complexAntilinearPart_le (Ψ : E →L[ℝ] F) : ‖Ψ.complexAntilinearPart‖ ≤ ‖Ψ‖ := by
  refine opNorm_le_bound _ (norm_nonneg Ψ) fun v => ?_
  have h := Ψ.le_opNorm_of_le (x := Complex.I • v) (c := ‖v‖) (by simp [norm_smul])
  exact TauCeti.norm_two_inv_smul_add_le (𝕜 := ℝ) (Ψ.le_opNorm v) (by simpa [norm_smul] using h)

/-- **The complex-antilinear part depends continuously on the operator.** -/
theorem continuous_complexAntilinearPart :
    Continuous (complexAntilinearPart : (E →L[ℝ] F) → E →L⋆[ℂ] F) :=
  -- The complex-antilinear part is additive in the operator and bounded by its norm.
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' complexAntilinearPart complexAntilinearPart_add) 1 fun Ψ => by
      rw [one_mul]
      exact norm_complexAntilinearPart_le Ψ

end Normed

open Complex in
open scoped ComplexConjugate in
/-- For a compatible real and Hermitian metric, the `(0,1)` part of the real covector
`⟪g, ·⟫_ℝ` is the conjugate-linear covector `w ↦ ½ ⟪w,g⟫_ℂ`. -/
theorem complexAntilinearPart_ofRealCLM_comp_innerSL_apply
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    [InnerProductSpace ℝ T] [IsScalarTower ℝ ℂ T]
    (hmetric : ∀ v w : T, (inner ℂ v w).re = inner ℝ v w) (g w : T) :
    (Complex.ofRealCLM.comp (innerSL ℝ g)).complexAntilinearPart w =
      (2 : ℂ)⁻¹ * inner ℂ w g := by
  have hc : (inner ℝ g w : ℂ) + I * (inner ℝ g (I • w) : ℂ) = inner ℂ w g := by
    rw [← hmetric, ← hmetric, inner_smul_right]
    calc
      _ = conj (inner ℂ g w) := by
        apply Complex.ext <;> simp [-inner_conj_symm]
      _ = inner ℂ w g := inner_conj_symm w g
  rw [ContinuousLinearMap.complexAntilinearPart_apply]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
    smul_eq_mul, hc, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-! ### The complex-linear part of a linear symplectic map -/

section Symplectic

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- For a real-linear map `Ψ` preserving the symplectic form `Im ⟪·, ·⟫`, the complex-linear part
`P` and the complex-antilinear part `A` satisfy `‖P z‖² = ‖z‖² + ‖A z‖²`. -/
theorem norm_sq_complexLinearPart_apply {Ψ : V →L[ℝ] W}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) (z : V) :
    ‖Ψ.complexLinearPart z‖ ^ 2 = ‖z‖ ^ 2 + ‖Ψ.complexAntilinearPart z‖ ^ 2 := by
  set a := Ψ.complexLinearPart z
  set b := Ψ.complexAntilinearPart z
  -- `Ψ z = a + b` and `Ψ (i z) = i a - i b`.
  have hz : Ψ z = a + b := (complexLinearPart_add_complexAntilinearPart_apply Ψ z).symm
  have hIz : Ψ (Complex.I • z) = Complex.I • a - Complex.I • b := by
    have hI : Complex.I • Complex.I • Ψ (Complex.I • z) = -Ψ (Complex.I • z) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [a, b, complexLinearPart_apply, complexAntilinearPart_apply]
    linear_combination (norm := module) hI
  have key := hΨ z (Complex.I • z)
  rw [hz, hIz] at key
  simp only [inner_add_left, inner_sub_right, inner_smul_right, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at key
  rw [← inner_conj_symm a b] at key
  have hV (v : V) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hW (w : W) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) w
  simp only [Complex.add_re, Complex.conj_re, hV, hW] at key
  linarith

/-- The complex-linear part of a real-linear map preserving `Im ⟪·, ·⟫` is injective. -/
theorem complexLinearPart_injective {Ψ : V →L[ℝ] W}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) :
    Function.Injective Ψ.complexLinearPart := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h := norm_sq_complexLinearPart_apply hΨ z
  rw [hz, norm_zero] at h
  have hz2 : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Ψ.complexAntilinearPart z‖, sq_nonneg ‖z‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz2)

variable [FiniteDimensional ℂ V]

/-- The complex-linear part of a real-linear map preserving `Im ⟪·, ·⟫`, as a complex-linear
automorphism. -/
def complexLinearPartEquiv (Ψ : V →L[ℝ] V) (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) :
    V ≃L[ℂ] V :=
  (LinearEquiv.ofInjectiveEndo (Ψ.complexLinearPart : V →ₗ[ℂ] V)
    (complexLinearPart_injective hΨ)).toContinuousLinearEquiv

/-- The automorphism `ContinuousLinearMap.complexLinearPartEquiv` is the complex-linear part. -/
@[simp]
theorem coe_complexLinearPartEquiv (Ψ : V →L[ℝ] V)
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) :
    (Ψ.complexLinearPartEquiv hΨ : V →L[ℂ] V) = Ψ.complexLinearPart :=
  (rfl)

/-- The complex-linear part of a real-linear endomorphism of a finite-dimensional space preserving
`Im ⟪·, ·⟫` is a unit. -/
theorem isUnit_complexLinearPart {Ψ : V →L[ℝ] V}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) : IsUnit Ψ.complexLinearPart :=
  ⟨(Ψ.complexLinearPartEquiv hΨ).toUnit, coe_complexLinearPartEquiv Ψ hΨ⟩

/-- The linear automorphism underlying `ContinuousLinearMap.complexLinearPartEquiv` is the
complex-linear part. -/
@[simp]
theorem coe_toLinearEquiv_complexLinearPartEquiv (Ψ : V →L[ℝ] V)
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) :
    ((Ψ.complexLinearPartEquiv hΨ).toLinearEquiv : V →ₗ[ℂ] V) = Ψ.complexLinearPart :=
  (rfl)

omit [FiniteDimensional ℂ V] in
/-- The complex-linear part of a real-linear endomorphism preserving `Im ⟪·, ·⟫` has nonzero
determinant. In infinite dimension this holds by Mathlib's convention that the determinant is
`1` there. -/
theorem det_complexLinearPart_ne_zero {Ψ : V →L[ℝ] V}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) :
    LinearMap.det (Ψ.complexLinearPart : V →ₗ[ℂ] V) ≠ 0 := by
  by_cases h : FiniteDimensional ℂ V
  · rw [← coe_toLinearEquiv_complexLinearPartEquiv Ψ hΨ]
    exact (Ψ.complexLinearPartEquiv hΨ).toLinearEquiv.isUnit_det'.ne_zero
  · rw [LinearMap.det_eq_one_of_not_module_finite (R := ℂ) h]
    exact one_ne_zero

/-- The automorphism `ContinuousLinearMap.complexLinearPartEquiv` acts as the complex-linear
part. -/
@[simp]
theorem complexLinearPartEquiv_apply (Ψ : V →L[ℝ] V)
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) (z : V) :
    Ψ.complexLinearPartEquiv hΨ z = Ψ.complexLinearPart z :=
  (rfl)

end Symplectic

end ContinuousLinearMap

/-! ### Complex complements from real ones -/

section ClosedComplemented

open Complex

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℝ V]
  [Module ℂ V] [IsScalarTower ℝ ℂ V] [ContinuousConstSMul ℂ V]

/-- **Complex complements from real ones.** A complex submodule `K` that is the range of a
continuous real-linear projection `P` is the range of a continuous complex-linear projection, the
complex-linear part `x ↦ ½ (P x - i • P (i • x))` of `P`. -/
theorem Submodule.ClosedComplemented.of_restrictScalars {K : Submodule ℂ V}
    (hK : (K.restrictScalars ℝ).ClosedComplemented) : K.ClosedComplemented := by
  obtain ⟨P, hP⟩ := hK
  -- `P` lands in `K.restrictScalars ℝ`, whose carrier is definitionally that of `K`, so `P` is
  -- retyped as a map into `K` by definitional unfolding.
  let P' : V →L[ℝ] K := P
  have hP' (x : K) : P' x = x := hP x
  -- Real scalars act continuously on `K` since they act through the complex ones.
  have : ContinuousConstSMul ℝ K := IsScalarTower.continuousConstSMul ℝ ℂ K
  refine ⟨P'.complexLinearPart, fun x ↦ ?_⟩
  have hIx : P' (I • (x : V)) = I • x := hP' (I • x)
  rw [ContinuousLinearMap.complexLinearPart_apply, hP', hIx]
  match_scalars; norm_num [I_mul_I]

end ClosedComplemented

/-! ### The complex-antilinear part as an operator on real-linear maps -/

namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G]

/-- Multiplication by `i`, as a real-linear map, squares to `-1`. -/
theorem lsmul_I_mul_lsmul_I :
    (lsmul ℝ ℂ Complex.I : F →L[ℝ] F) * lsmul ℝ ℂ Complex.I = -1 := by
  ext v
  simp [smul_smul]

/-- The complex-antilinear part `Ψ ↦ ½ (Ψ + i • Ψ ∘ i)`, as a continuous real-linear operator on
the real-linear maps `E →L[ℝ] F` between complex normed spaces. Unlike
`ContinuousLinearMap.complexAntilinearPart`, the real structures of `E` and `F` are arbitrary real
normed space structures compatible with the complex ones, such as the real model fibre of a
complex vector bundle restricted to the reals by `VectorBundle.restrictScalars`. -/
def complexAntilinearPartL : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (E →L[ℝ] F) +
    (compL ℝ E F F (Complex.I • ContinuousLinearMap.id ℝ F)).comp
      ((compL ℝ E E F).flip (Complex.I • ContinuousLinearMap.id ℝ E)))

/-- The defining formula of `ContinuousLinearMap.complexAntilinearPartL`. -/
@[simp]
theorem complexAntilinearPartL_apply_apply (Ψ : E →L[ℝ] F) (v : E) :
    complexAntilinearPartL Ψ v = (2⁻¹ : ℝ) • (Ψ v + Complex.I • Ψ (Complex.I • v)) :=
  (rfl)

/-- The value on `1` of the complex antilinear part of a real linear map `L : ℂ → F` is
`½ (L 1 + i L i)`. -/
theorem complexAntilinearPartL_apply_one (L : ℂ →L[ℝ] F) :
    complexAntilinearPartL L 1 = (2⁻¹ : ℝ) • (L 1 + lsmul ℝ ℂ Complex.I (L Complex.I)) := by
  simp

/-- `ContinuousLinearMap.complexAntilinearPartL` is the algebraic complex-antilinear part
`TauCeti.complexAntilinearPart` for the complex structures given by multiplication by `i`. -/
theorem toLinearMap_complexAntilinearPartL (Ψ : E →L[ℝ] F) :
    (complexAntilinearPartL Ψ : E →ₗ[ℝ] F) =
      TauCeti.complexAntilinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
        (DistribSMul.toLinearMap ℝ F Complex.I) (Ψ : E →ₗ[ℝ] F) := by
  ext v
  simp [TauCeti.complexAntilinearPart_apply]

/-- A real-linear map is fixed by `ContinuousLinearMap.complexAntilinearPartL` exactly when it is
complex antilinear. -/
theorem complexAntilinearPartL_eq_self_iff {Ψ : E →L[ℝ] F} :
    complexAntilinearPartL Ψ = Ψ ↔ ∀ v, Ψ (Complex.I • v) = -(Complex.I • Ψ v) := by
  rw [← coe_inj, toLinearMap_complexAntilinearPartL]
  refine ⟨fun h ↦ (h ▸ TauCeti.isComplexAntilinear_complexAntilinearPart
    Complex.toLinearMap_I_comp_toLinearMap_I Complex.toLinearMap_I_comp_toLinearMap_I _).apply,
    fun h ↦ (TauCeti.isComplexAntilinear_of_apply h).complexAntilinearPart_eq
      Complex.toLinearMap_I_comp_toLinearMap_I⟩

/-- The image of `ContinuousLinearMap.complexAntilinearPartL` is complex antilinear. -/
theorem complexAntilinearPartL_apply_I_smul (Ψ : E →L[ℝ] F) (v : E) :
    complexAntilinearPartL Ψ (Complex.I • v) = -(Complex.I • complexAntilinearPartL Ψ v) :=
  (toLinearMap_complexAntilinearPartL Ψ ▸ TauCeti.isComplexAntilinear_complexAntilinearPart
    Complex.toLinearMap_I_comp_toLinearMap_I Complex.toLinearMap_I_comp_toLinearMap_I _).apply v

/-- `ContinuousLinearMap.complexAntilinearPartL` is idempotent. -/
@[simp]
theorem complexAntilinearPartL_complexAntilinearPartL (Ψ : E →L[ℝ] F) :
    complexAntilinearPartL (complexAntilinearPartL Ψ) = complexAntilinearPartL Ψ :=
  complexAntilinearPartL_eq_self_iff.2 (complexAntilinearPartL_apply_I_smul Ψ)

/-- A real-linear map is in the kernel of `ContinuousLinearMap.complexAntilinearPartL` exactly when
it is complex linear. -/
theorem complexAntilinearPartL_eq_zero_iff {Ψ : E →L[ℝ] F} :
    complexAntilinearPartL Ψ = 0 ↔ ∀ v, Ψ (Complex.I • v) = Complex.I • Ψ v := by
  rw [← coe_inj, toLinearMap_complexAntilinearPartL, ContinuousLinearMap.toLinearMap_zero,
    ← TauCeti.isComplexLinear_iff_complexAntilinearPart_eq_zero
      Complex.toLinearMap_I_comp_toLinearMap_I]
  exact ⟨fun h v ↦ h.apply v, fun h ↦ TauCeti.isComplexLinear_of_apply h⟩

/-- For a real-linear map `L : ℂ → F` and an antilinear map `B`, the equation `L^{0,1} + B = 0` is
its value on the tangent vector `1`. With `L = dw` and `B = Z w` this turns `∂bar w + Z w = 0` into
the equation `∂ₛw + i ∂ₜw = -2 Z(w) 1`. -/
theorem complexAntilinearPartL_add_eq_zero_iff {L B : ℂ →L[ℝ] F}
    (hB : B Complex.I = -(Complex.I • B 1)) :
    complexAntilinearPartL L + B = 0 ↔
      L 1 + lsmul ℝ ℂ Complex.I (L Complex.I) = -((2 : ℝ) • B 1) := by
  have h₁ := complexAntilinearPartL_apply_one L
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : complexAntilinearPartL L 1 + B 1 = 0 := congr($h 1)
    linear_combination (norm := module) (2 : ℝ) • h1 - (2 : ℝ) • h₁
  · have h1 : complexAntilinearPartL L 1 = -B 1 := by
      linear_combination (norm := module) h₁ + (2⁻¹ : ℝ) • h
    have hI := complexAntilinearPartL_apply_I_smul L 1
    rw [smul_eq_mul, mul_one, h1] at hI
    -- Both sides are real linear, so it suffices to compare them on the basis `1, i` of `ℂ`.
    refine coe_injective (Complex.basisOneI.ext fun j ↦ ?_)
    fin_cases j <;> simp [-complexAntilinearPartL_apply_apply, h1, hI, hB]

/-- The complex-antilinear part of a complex-linear map vanishes. -/
@[simp]
theorem complexAntilinearPartL_restrictScalars (f : E →L[ℂ] F) :
    complexAntilinearPartL (f.restrictScalars ℝ) = 0 :=
  complexAntilinearPartL_eq_zero_iff.2 fun v ↦ by simp

/-- Postcomposing with a complex-linear operator commutes with
`ContinuousLinearMap.complexAntilinearPartL`. -/
@[simp]
theorem complexAntilinearPartL_restrictScalars_comp (f : F →L[ℂ] G) (Ψ : E →L[ℝ] F) :
    complexAntilinearPartL ((f.restrictScalars ℝ).comp Ψ) =
      (f.restrictScalars ℝ).comp (complexAntilinearPartL Ψ) := by
  ext v
  simp [map_smul]

/-- Precomposing with a complex-linear operator commutes with
`ContinuousLinearMap.complexAntilinearPartL`. -/
@[simp]
theorem complexAntilinearPartL_comp_restrictScalars (Ψ : F →L[ℝ] G) (f : E →L[ℂ] F) :
    complexAntilinearPartL (Ψ.comp (f.restrictScalars ℝ)) =
      (complexAntilinearPartL Ψ).comp (f.restrictScalars ℝ) := by
  ext v
  simp [map_smul]

end ContinuousLinearMap

/-! ### The pushforward Beltrami coefficient -/

namespace ContinuousLinearMap

section PushforwardBeltramiCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **pushforward Beltrami coefficient** `D = A ∘ P⁻¹` of a real-linear endomorphism `M` with
complex-linear part `P` and complex-antilinear part `A`. When `P` is not invertible, the value is
`0`. When `P` is invertible, the images `M ∘ u` of holomorphic curves `u` satisfy the Beltrami
equation `∂bar (M ∘ u) = D (∂ (M ∘ u))`.

This is not the complex dilatation `P⁻¹ ∘ A` of `M`. For `M z = a z + b conj z` on `ℂ` the
pushforward coefficient is `w ↦ (b / conj a) conj w` if `a ≠ 0`, while the dilatation
`LinearMap.beltramiCoeff` is `b / a` if `M` has positive determinant, that is, if `|b| < |a|`. -/
def pushforwardBeltramiCoeff (M : E →L[ℝ] E) : E →L[ℝ] E :=
  (complexAntilinearPartL M).comp ((Ring.inverse M.complexLinearPart).restrictScalars ℝ)

/-- The pushforward Beltrami coefficient is the composition `A ∘ P⁻¹` of the complex-antilinear part
with the ring inverse of the complex-linear part. -/
theorem pushforwardBeltramiCoeff_def (M : E →L[ℝ] E) :
    pushforwardBeltramiCoeff M =
      (complexAntilinearPartL M).comp ((Ring.inverse M.complexLinearPart).restrictScalars ℝ) :=
  (rfl)

/-- The pushforward Beltrami coefficient sends `w` to `A (P⁻¹ w)`. -/
theorem pushforwardBeltramiCoeff_apply (M : E →L[ℝ] E) (w : E) :
    pushforwardBeltramiCoeff M w =
      M.complexAntilinearPart (Ring.inverse M.complexLinearPart w) := by
  simp [pushforwardBeltramiCoeff]

/-- The pushforward Beltrami coefficient is complex-antilinear. -/
@[simp]
theorem pushforwardBeltramiCoeff_apply_smul (M : E →L[ℝ] E) (c : ℂ) (w : E) :
    pushforwardBeltramiCoeff M (c • w) = (starRingEnd ℂ) c • pushforwardBeltramiCoeff M w := by
  simp only [pushforwardBeltramiCoeff_apply, map_smul, map_smulₛₗ]

/-- The pushforward Beltrami coefficient of a complex-linear map is `0`. -/
@[simp]
theorem pushforwardBeltramiCoeff_restrictScalars (L : E →L[ℂ] E) :
    pushforwardBeltramiCoeff (L.restrictScalars ℝ) = 0 := by
  ext w
  simp [pushforwardBeltramiCoeff_apply]

/-- When the complex-linear part `P` is a unit, the pushforward Beltrami coefficient `D` satisfies
`D (P v) = A v`, where `A` is the complex-antilinear part. The simp lemma is tried before `P v` is
expanded. -/
@[simp↓]
theorem _root_.IsUnit.pushforwardBeltramiCoeff_apply_complexLinearPart {M : E →L[ℝ] E}
    (hM : IsUnit M.complexLinearPart) (v : E) :
    pushforwardBeltramiCoeff M (M.complexLinearPart v) = M.complexAntilinearPart v := by
  rw [pushforwardBeltramiCoeff_apply, ringInverse_apply_apply hM]

/-- When the complex-linear part is not a unit, the pushforward Beltrami coefficient is `0`. -/
@[simp]
theorem pushforwardBeltramiCoeff_of_not_isUnit {M : E →L[ℝ] E} (hM : ¬IsUnit M.complexLinearPart) :
    pushforwardBeltramiCoeff M = 0 := by
  ext w
  simp [pushforwardBeltramiCoeff_apply, Ring.inverse_non_unit _ hM]

/-- When the complex-linear part `P` is a unit, the pushforward Beltrami coefficient is the only
real-linear map `D` with `D (P v) = A v` for all `v`, where `A` is the complex-antilinear part. -/
theorem _root_.IsUnit.eq_pushforwardBeltramiCoeff_iff {M D : E →L[ℝ] E}
    (hM : IsUnit M.complexLinearPart) :
    D = pushforwardBeltramiCoeff M ↔
      ∀ v, D (M.complexLinearPart v) = M.complexAntilinearPart v := by
  refine ⟨fun h v ↦ by rw [h, hM.pushforwardBeltramiCoeff_apply_complexLinearPart], fun h ↦ ?_⟩
  ext w
  rw [pushforwardBeltramiCoeff_apply, ← h, apply_ringInverse_apply hM]

/-- Precomposing with a complex-linear unit does not change the pushforward Beltrami coefficient. -/
@[simp]
theorem pushforwardBeltramiCoeff_comp_restrictScalars (M : E →L[ℝ] E) {L : E →L[ℂ] E}
    (hL : IsUnit L) :
    pushforwardBeltramiCoeff (M.comp (L.restrictScalars ℝ)) = pushforwardBeltramiCoeff M := by
  have hP : IsUnit (M.comp (L.restrictScalars ℝ)).complexLinearPart ↔
      IsUnit M.complexLinearPart := by
    rw [complexLinearPart_comp_restrictScalars, ← mul_def, hL.mul_right_iff]
  by_cases hM : IsUnit M.complexLinearPart
  · refine ((hP.2 hM).eq_pushforwardBeltramiCoeff_iff.2 fun v ↦ ?_).symm
    rw [complexLinearPart_comp_restrictScalars, complexAntilinearPart_comp_restrictScalars,
      comp_apply, comp_apply, hM.pushforwardBeltramiCoeff_apply_complexLinearPart]
  · rw [pushforwardBeltramiCoeff_of_not_isUnit hM,
      pushforwardBeltramiCoeff_of_not_isUnit (hP.not.2 hM)]

/-- Postcomposing with a complex-linear unit `L` conjugates the pushforward Beltrami coefficient
by `L`. -/
@[simp]
theorem pushforwardBeltramiCoeff_restrictScalars_comp (M : E →L[ℝ] E) {L : E →L[ℂ] E}
    (hL : IsUnit L) :
    pushforwardBeltramiCoeff ((L.restrictScalars ℝ).comp M) =
      (L.restrictScalars ℝ).comp
        ((pushforwardBeltramiCoeff M).comp ((Ring.inverse L).restrictScalars ℝ)) := by
  have hP : IsUnit ((L.restrictScalars ℝ).comp M).complexLinearPart ↔
      IsUnit M.complexLinearPart := by
    rw [complexLinearPart_restrictScalars_comp, ← mul_def, hL.mul_left_iff]
  by_cases hM : IsUnit M.complexLinearPart
  · refine ((hP.2 hM).eq_pushforwardBeltramiCoeff_iff.2 fun v ↦ ?_).symm
    rw [complexLinearPart_restrictScalars_comp, complexAntilinearPart_restrictScalars_comp]
    simp only [comp_apply, coe_restrictScalars', ringInverse_apply_apply hL]
    rw [hM.pushforwardBeltramiCoeff_apply_complexLinearPart]
  · rw [pushforwardBeltramiCoeff_of_not_isUnit hM,
      pushforwardBeltramiCoeff_of_not_isUnit (hP.not.2 hM), zero_comp, comp_zero]

/-- On a complete space, the pushforward Beltrami coefficient depends continuously on the operator
at every real-linear endomorphism whose complex-linear part is a unit. -/
theorem _root_.IsUnit.continuousAt_pushforwardBeltramiCoeff [CompleteSpace E] {M : E →L[ℝ] E}
    (hM : IsUnit M.complexLinearPart) : ContinuousAt (pushforwardBeltramiCoeff (E := E)) M := by
  have h : pushforwardBeltramiCoeff (E := E) = fun N ↦ (complexAntilinearPartL N).comp
      (restrictScalarsL ℂ E E ℝ ℝ (Ring.inverse N.complexLinearPart)) := by
    ext N w
    simp [pushforwardBeltramiCoeff_apply]
  rw [h]
  exact complexAntilinearPartL.continuous.continuousAt.clm_comp
    ((restrictScalarsL ℂ E E ℝ ℝ).continuous.continuousAt.comp
      (continuous_complexLinearPart.continuousAt.ringInverse hM))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For a real-linear endomorphism preserving `Im ⟪·, ·⟫` whose complex-linear part `P` is a unit,
with pushforward Beltrami coefficient `D`, `‖P⁻¹ w‖² = ‖w‖² - ‖D w‖²`. In finite dimension `P` is
always a unit (`ContinuousLinearMap.isUnit_complexLinearPart`). -/
theorem norm_sq_ringInverse_complexLinearPart_apply {Ψ : V →L[ℝ] V}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) (hP : IsUnit Ψ.complexLinearPart) (w : V) :
    ‖Ring.inverse Ψ.complexLinearPart w‖ ^ 2 = ‖w‖ ^ 2 - ‖pushforwardBeltramiCoeff Ψ w‖ ^ 2 := by
  have := norm_sq_complexLinearPart_apply hΨ (Ring.inverse Ψ.complexLinearPart w)
  rw [apply_ringInverse_apply hP] at this
  rw [pushforwardBeltramiCoeff_apply]
  linarith

/-- The pushforward Beltrami coefficient of a real-linear endomorphism preserving `Im ⟪·, ·⟫` has
norm less than one. -/
theorem norm_pushforwardBeltramiCoeff_lt_one {Ψ : V →L[ℝ] V}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) : ‖pushforwardBeltramiCoeff Ψ‖ < 1 := by
  by_cases hP : IsUnit Ψ.complexLinearPart
  swap
  · simp [pushforwardBeltramiCoeff_of_not_isUnit hP]
  -- With `c = ‖P‖²`, `‖P⁻¹ w‖² ≥ ‖w‖² / (1 + c)`, so that `‖D w‖² ≤ (1 - 1 / (1 + c)) ‖w‖²`.
  set c := ‖Ψ.complexLinearPart‖ ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  set b := 1 - 1 / (1 + c)
  have hb1 : b < 1 := sub_lt_self _ (by positivity)
  have hb0 : 0 ≤ b := sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  refine lt_of_le_of_lt (opNorm_le_bound _ (Real.sqrt_nonneg b) fun w ↦ ?_)
    ((Real.sqrt_lt' one_pos).2 (by simpa using hb1))
  have h1 := norm_sq_ringInverse_complexLinearPart_apply hΨ hP w
  have h2 : ‖w‖ ^ 2 ≤ c * ‖Ring.inverse Ψ.complexLinearPart w‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
    simpa [apply_ringInverse_apply hP] using
      Ψ.complexLinearPart.le_opNorm (Ring.inverse Ψ.complexLinearPart w)
  have h3 : ‖w‖ ^ 2 / (1 + c) ≤ ‖Ring.inverse Ψ.complexLinearPart w‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖Ring.inverse Ψ.complexLinearPart w‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hb0]
  have : b * ‖w‖ ^ 2 = ‖w‖ ^ 2 - ‖w‖ ^ 2 / (1 + c) := by ring
  linarith

end PushforwardBeltramiCoeff

end ContinuousLinearMap
