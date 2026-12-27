/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Tangent coordinate changes of the Riemann sphere

The Riemann sphere `OnePoint ℂ`, regarded as a real surface through its holomorphic charts, has
two charts whose transition map is `w ↦ w⁻¹`. This file computes the resulting tangent coordinate
change from the chart at `∞` to the affine chart: at a nonzero finite point `z` it is
multiplication by `-z²` (`OnePoint.tangentCoordChange_infty_coe`).

For the complex tangent bundle, it also reads tangent vectors in the preferred trivializations:
at a finite point in the affine chart and at `∞` in the inverted chart a tangent vector reads as
itself, while a tangent vector `v` at a nonzero finite point `z` reads in the trivialization at `∞`
as `-z⁻² v` (`OnePoint.trivializationAt_infty_apply_coe`). The base point of such a reading can be
rewritten along an equality of points with `OnePoint.trivializationAt_snd_congr`.

Read in the affine chart, the inclusion `ℂ → OnePoint ℂ` is the identity, so its derivative at
every point is the identity of `ℂ` (`OnePoint.hasMFDerivAt_coe`); read on the plane `ℝ × ℝ`, the
plane `s + it` has the identification `ℝ × ℝ ≃ ℂ` as derivative
(`OnePoint.mfderiv_coe_comp_equivRealProdCLM_symm`). The inverses of both charts, the
inclusion and `w ↦ w⁻¹`, are smooth for the real structure (`OnePoint.contMDiff_coe_real`,
`OnePoint.contMDiff_invChart_symm_real`), since they are holomorphic. Hence a map `v` of the
Riemann sphere into a manifold is `Cⁿ` exactly when its restriction to the plane is, and its
expression `v ∘ invChart.symm` in the inverted chart is at `0`, the coordinate of `∞`
(`TauCeti.contMDiff_onePoint_iff`). In particular the restriction of a `Cⁿ` map of the Riemann
sphere to the plane, read in the real coordinates `ℝ × ℝ`, is `Cⁿ`
(`TauCeti.contMDiff_of_onePoint_of_forall_eq`).
-/

public section

open scoped Manifold TauCeti.ComplexManifold

noncomputable section

namespace OnePoint

/-- On the Riemann sphere regarded as a real surface, the inclusion `ℂ → OnePoint ℂ`, the inverse
of the affine chart, is smooth. -/
theorem contMDiff_coe_real {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ((↑) : ℂ → OnePoint ℂ) := by
  simpa using ((contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le le_top

/-- On the Riemann sphere regarded as a real surface, the inverse of the inverted chart,
`0 ↦ ∞` and `w ↦ w⁻¹` for `w ≠ 0`, is smooth. -/
theorem contMDiff_invChart_symm_real {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (invChart.symm : ℂ → OnePoint ℂ) := by
  simpa using ((contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars ℝ).of_le le_top

/-- On the Riemann sphere regarded as a real surface, the inclusion `ℂ → OnePoint ℂ`, the inverse
of the affine chart, has the identity of `ℂ` as derivative at every point. -/
theorem hasMFDerivAt_coe (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨continuous_coe.continuousAt, ?_⟩
  -- In the preferred charts, the affine chart at `z` and the identity of the model, the
  -- inclusion reads as the identity.
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ((↑) : ℂ → OnePoint ℂ) = id :=
    funext fun _ ↦ by simp [writtenInExtChartAt]
  rw [h]
  exact (hasFDerivAt_id _).hasFDerivWithinAt

/-- **The derivative of the plane `s + it`.** The plane `w(s, t) = s + it` in the Riemann sphere,
the inclusion of the affine chart read on `ℝ × ℝ`, has the identification `ℝ × ℝ ≃ ℂ` of the
coordinates as derivative at every point. -/
theorem mfderiv_coe_comp_equivRealProdCLM_symm (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun y ↦ ((Complex.equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z =
      (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) :=
  ((hasMFDerivAt_coe _).comp z
    (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt).mfderiv

/-- On the Riemann sphere regarded as a real surface, the tangent coordinate change from the chart
at `∞` to the chart at a nonzero finite point `z` is multiplication by `-z²`, the derivative of
the chart transition `w ↦ w⁻¹` at `w = z⁻¹`. -/
theorem tangentCoordChange_infty_coe {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    tangentCoordChange 𝓘(ℝ, ℂ) (∞ : OnePoint ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) v =
      -z ^ 2 * v := by
  have h : HasFDerivAt (fun w : ℂ ↦ w⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(z⁻¹ ^ 2)⁻¹)).restrictScalars ℝ) z⁻¹ :=
    (hasDerivAt_inv (inv_ne_zero hz)).hasFDerivAt.restrictScalars ℝ
  simp [affineChart_comp_invChart_symm, h.fderiv, mul_comm]

/-- In the preferred trivialization of the tangent bundle of the Riemann sphere at a finite point,
a tangent vector at a finite point reads as itself: both charts are the affine chart. -/
theorem trivializationAt_coe_apply_coe (z₀ z v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (z₀ : OnePoint ℂ) ⟨(z : OnePoint ℂ), v⟩).2 = v := by
  have h : (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∘ affineChart.symm = id :=
    funext fun _ ↦ by simp
  simp [TangentBundle.trivializationAt_apply, h]

/-- In the preferred trivialization of the tangent bundle of the Riemann sphere at `∞`, a tangent
vector at `∞` reads as itself. -/
theorem trivializationAt_infty_apply_infty (v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (∞ : OnePoint ℂ) ⟨∞, v⟩).2 = v := by
  have h : (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∘ invChart.symm = id :=
    funext fun _ ↦ invChart.right_inv (by simp)
  simp [TangentBundle.trivializationAt_apply, h]

/-- In the preferred trivialization of the tangent bundle of the Riemann sphere at `∞`, a tangent
vector `v` at a nonzero finite point `z` reads as `-z⁻² v`: the derivative of the chart transition
`z ↦ z⁻¹`. -/
theorem trivializationAt_infty_apply_coe {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) (∞ : OnePoint ℂ) ⟨(z : OnePoint ℂ), v⟩).2 =
      -(z ^ 2)⁻¹ * v := by
  have h : (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∘ affineChart.symm = fun w ↦ w⁻¹ :=
    funext fun _ ↦ by simp
  simp [TangentBundle.trivializationAt_apply, h, (hasDerivAt_inv hz).hasFDerivAt.fderiv, mul_comm]

/-- Transport the value of a trivialization of the tangent bundle of the Riemann sphere along an
equality `x = x'` of base points. The fibre `TangentSpace 𝓘(ℂ, ℂ) x` of the point `⟨x, w⟩` of the
total space depends on `x`, so `rw` cannot rewrite `x` there directly: the motive would not be
type-correct. Once the vector `w` is read as an element of `ℂ`, this lemma rewrites the base point
together with the vector. -/
theorem trivializationAt_snd_congr (b : OnePoint ℂ) {x x' : OnePoint ℂ} (h : x = x') (w : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) b ⟨x, w⟩).2 =
      (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) b ⟨x', w⟩).2 := by
  subst h
  rfl

end OnePoint

namespace TauCeti

open OnePoint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {v : OnePoint ℂ → M}

/-- **Smooth maps of the Riemann sphere.** A map `v` of the Riemann sphere, regarded as a real
surface, is `Cⁿ` exactly when its restriction to the plane is `Cⁿ` and its expression
`v ∘ invChart.symm` in the inverted chart is `Cⁿ` at `0`, the coordinate of `∞`. -/
theorem contMDiff_onePoint_iff {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) I n v ↔
      ContMDiff 𝓘(ℝ, ℂ) I n (fun z : ℂ ↦ v z) ∧
        ContMDiffAt 𝓘(ℝ, ℂ) I n (v ∘ invChart.symm) 0 := by
  refine ⟨fun h ↦ ⟨h.comp contMDiff_coe_real,
    h.contMDiffAt.comp 0 (contMDiff_invChart_symm_real 0)⟩, fun ⟨h, h₀⟩ x ↦ ?_⟩
  -- Read `v` near `x` in the chart at `x`.
  refine contMDiffAt_iff_source.2 ?_
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Set.range_id, Function.comp_id, Function.id_comp,
    contMDiffWithinAt_univ]
  induction x using OnePoint.rec with
  | infty => simpa using h₀
  | coe z =>
    simp only [chartAt_coe, affineChart_coe, funext affineChart_symm_apply]
    exact h z

/-- The restriction to the plane of a `Cⁿ` map `v` of the Riemann sphere, read in the real
coordinates `Complex.equivRealProdCLM` as a map `u` of `ℝ × ℝ`, is `Cⁿ`. -/
theorem contMDiff_of_onePoint_of_forall_eq {n : WithTop ℕ∞} {u : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℂ) I n v) (huv : ∀ z : ℂ, v z = u (Complex.equivRealProdCLM z)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u := by
  have hu : u = fun y ↦ v (Complex.equivRealProdCLM.symm y) :=
    funext fun y ↦ by rw [huv, ContinuousLinearEquiv.apply_symm_apply]
  rw [hu]
  exact (hv.comp contMDiff_coe_real).comp Complex.equivRealProdCLM.symm.contDiff.contMDiff

end TauCeti
