/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.LinearAlgebra.Determinant.LinearIndependent

/-!
# Scalar coordinates for top-degree continuous alternating forms

Over a complete nontrivially normed field, evaluation on a basis identifies the space of
top-degree forms with the scalar field as a continuous linear equivalence. Its inverse
multiplies the continuous determinant form of that basis, so these forms make up a line
(`Module.Basis.finrank_continuousAlternatingMap_eq_one`). This construction needs only a
Hausdorff topological vector space, with no choice of norm or inner product.

For an operator `A : F₁ →L[𝕜] F'` between finite-dimensional normed spaces of equal rank,
`ContinuousLinearMap.coordDet` is the determinant of its columns in the bases `Module.finBasis`.
It is the continuous determinant form applied to those columns, hence continuous in `A`
(`ContinuousLinearMap.continuous_coordDet`). It is nonzero exactly when `A` is invertible
(`ContinuousLinearMap.coordDet_ne_zero_iff`).
-/

public section

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [T2Space E] [ContinuousSMul 𝕜 E]
  [Fintype ι] [DecidableEq ι]

/-- The determinant form of a basis as a continuous alternating map. -/
noncomputable def continuousDet (b : Module.Basis ι 𝕜 E) :
    E [⋀^ι]→L[𝕜] 𝕜 :=
  { b.det with
    cont := by
      convert b.continuous_toMatrix.matrix_det using 1
      exact funext b.det_apply }

@[simp]
theorem continuousDet_apply (b : Module.Basis ι 𝕜 E) (v : ι → E) :
    b.continuousDet v = b.det v := by rfl

/-- The continuous determinant form of a basis takes the value `1` on that basis. -/
theorem continuousDet_self (b : Module.Basis ι 𝕜 E) : b.continuousDet b = 1 := by
  rw [continuousDet_apply, b.det_self]

@[simp]
theorem continuousDet_toAlternatingMap (b : Module.Basis ι 𝕜 E) :
    b.continuousDet.toAlternatingMap = b.det := by rfl

/-- Evaluation on a basis is a continuous linear equivalence from top-degree forms to scalars.
The inverse sends `c` to `c` times the determinant form of the basis. -/
noncomputable def topFormEquiv (b : Module.Basis ι 𝕜 E) :
    (E [⋀^ι]→L[𝕜] 𝕜) ≃L[𝕜] 𝕜 where
  toLinearEquiv :=
    { toFun := fun ω ↦ ω b
      invFun := fun c ↦ c • b.continuousDet
      left_inv := by
        intro ω
        ext v
        simpa only [smul_apply, smul_eq_mul,
          Module.Basis.continuousDet_apply, mul_comm] using (ω.apply_eq_det_mul b v).symm
      right_inv := by intro c; simp [Module.Basis.det_self]
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  continuous_toFun := (ContinuousAlternatingMap.apply 𝕜 E 𝕜 b).continuous
  continuous_invFun := continuous_id.smul continuous_const

@[simp]
theorem topFormEquiv_apply (b : Module.Basis ι 𝕜 E)
    (ω : E [⋀^ι]→L[𝕜] 𝕜) : b.topFormEquiv ω = ω b := by rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Two top-degree forms that agree on a basis are equal. -/
theorem ext_topForm [Finite ι] (b : Module.Basis ι 𝕜 E) {φ₁ φ₂ : E [⋀^ι]→L[𝕜] 𝕜}
    (h : φ₁ b = φ₂ b) : φ₁ = φ₂ := by
  classical
  have := Fintype.ofFinite ι
  exact b.topFormEquiv.injective h

/-- The inverse scalar coordinate map multiplies the continuous determinant form. -/
theorem topFormEquiv_symm_eq_smul (b : Module.Basis ι 𝕜 E) (c : 𝕜) :
    b.topFormEquiv.symm c = c • b.continuousDet := by rfl

@[simp]
theorem topFormEquiv_symm_apply (b : Module.Basis ι 𝕜 E)
    (c : 𝕜) (v : ι → E) : b.topFormEquiv.symm c v = c * b.det v := by
  simp [Module.Basis.topFormEquiv_symm_eq_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- The top-degree scalar-valued continuous alternating forms on a space with a finite basis form
a line. -/
theorem finrank_continuousAlternatingMap_eq_one [Finite ι]
    (b : Module.Basis ι 𝕜 E) : Module.finrank 𝕜 (E [⋀^ι]→L[𝕜] 𝕜) = 1 := by
  classical
  have := Fintype.ofFinite ι
  exact b.topFormEquiv.toLinearEquiv.finrank_eq.trans (Module.finrank_self 𝕜)

end Module.Basis

namespace ContinuousLinearMap

variable {𝕜 F₁ F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']

/-- The determinant, in the bases `Module.finBasis`, of an operator `A : F₁ →L[𝕜] F'` between
spaces of equal rank, whose columns are reindexed along the equality `h` of the ranks. -/
noncomputable def coordDet (A : F₁ →L[𝕜] F') (h : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F') :
    𝕜 :=
  (Module.finBasis 𝕜 F').det fun j ↦ A (Module.finBasis 𝕜 F₁ (Fin.cast h.symm j))

/-- Unfolding of `ContinuousLinearMap.coordDet`. -/
theorem coordDet_apply (A : F₁ →L[𝕜] F') (h : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F') :
    A.coordDet h =
      (Module.finBasis 𝕜 F').det fun j ↦ A (Module.finBasis 𝕜 F₁ (Fin.cast h.symm j)) := by
  rw [coordDet]

/-- On an endomorphism, the coordinate determinant `ContinuousLinearMap.coordDet` is Mathlib's
determinant `LinearMap.det`. -/
theorem coordDet_eq_det (A : F₁ →L[𝕜] F₁) : A.coordDet rfl = LinearMap.det (A : F₁ →ₗ[𝕜] F₁) := by
  rw [← mul_one (LinearMap.det _), ← (Module.finBasis 𝕜 F₁).det_self, ← Module.Basis.det_comp,
    coordDet_apply]
  simp [Function.comp_def]

variable [CompleteSpace 𝕜]

/-- The coordinate determinant `ContinuousLinearMap.coordDet` is the continuous determinant form
of the basis `Module.finBasis 𝕜 F'`, applied to the reindexed columns of the operator. -/
theorem coordDet_eq_continuousDet (A : F₁ →L[𝕜] F')
    (h : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F') :
    A.coordDet h = (Module.finBasis 𝕜 F').continuousDet
      fun j ↦ A (Module.finBasis 𝕜 F₁ (Fin.cast h.symm j)) := by
  simp [coordDet_apply]

/-- The coordinate determinant `ContinuousLinearMap.coordDet` is continuous in the operator. -/
theorem continuous_coordDet (h : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F') :
    Continuous fun A : F₁ →L[𝕜] F' ↦ A.coordDet h := by
  simp_rw [coordDet_eq_continuousDet]
  exact (map_continuous _).comp
    (continuous_pi fun j ↦ (ContinuousLinearMap.apply 𝕜 F' _).continuous)

/-- The coordinate determinant `ContinuousLinearMap.coordDet` of an operator between
finite-dimensional spaces of equal rank is nonzero exactly when the operator is invertible. -/
theorem coordDet_ne_zero_iff {A : F₁ →L[𝕜] F'}
    (h : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F') : A.coordDet h ≠ 0 ↔ A.IsInvertible := by
  rw [coordDet_apply, Module.Basis.det_ne_zero_iff]
  let b := (Module.finBasis 𝕜 F₁).reindex (finCongr h)
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · let e := b.equiv (.mk hA (hA.span_eq_top_of_card_eq_finrank' (by simp)).ge) (Equiv.refl _)
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.coe_injective (b.ext fun j ↦
      (b.equiv_apply j _ _).trans (by simp [b]))⟩
  · simpa [b, Function.comp_def] using
      b.linearIndependent.map' (A : F₁ →ₗ[𝕜] F') (LinearMap.ker_eq_bot.2 hA.injective)

end ContinuousLinearMap
