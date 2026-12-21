/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Frame
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Smoothing complex frames of the tangent bundle along a map

Let `J` be a `Cⁿ` almost complex structure on a manifold `M`, let `f : Y → M` be a `Cⁿ` map from a
σ-compact Hausdorff manifold with a finite-dimensional model, and let `G` be a finite-dimensional
complex normed space. A *complex frame of `(TM, J)` along `f`* is a family of real-linear
isomorphisms `φ y : G ≃ T_(f y) M` that are complex linear, `φ y (i v) = J (f y) (φ y v)`. This
file proves that every complex frame along `f` that is continuous into the tangent bundle is close
to a `Cⁿ` complex frame, which can be taken equal to the given one near a closed set where the
given frame is already `Cⁿ`
(`TauCeti.ContMDiffAlmostComplexStructure.exists_contMDiff_frame_eventuallyEq_of_frame`).

Continuous complex frames along maps come from topology, for instance from the contractibility of
the domain (`TauCeti.ContMDiffAlmostComplexStructure.exists_continuous_frame`), and frames which are
prescribed on part of the domain, such as the ends of a punctured Riemann surface, are glued
continuously. Reading a Cauchy–Riemann operator along `f` in a frame, as for the linearized Floer
operator along a map into `M`, needs a frame that can be differentiated.

The proof smooths `φ₀` as a real frame (`TauCeti.exists_contMDiff_frame_eventuallyEq_of_frame`)
and takes the complex-linear part `φ ↦ (φ - J ∘ φ ∘ i) / 2` of the result. Composed with `φ₀⁻¹`,
the complex-linear part is the projection `T ↦ (T - i T i) / 2` on endomorphisms of `G`, which
fixes the identity and does not increase distances, so the result stays as close to `φ₀` as the
real smoothing.
-/

public section

open Bundle Filter Set Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {n : ℕ∞} {f : Y → M}

/-- **Smoothing a complex frame along a map, relative to a closed set.** Let `J` be a `Cⁿ` almost
complex structure on `M`, `f : Y → M` a `Cⁿ` map from a σ-compact Hausdorff manifold with
finite-dimensional model, and `G` a finite-dimensional complex normed space. Let `φ₀` be a frame
`φ₀ y : G ≃ T_(f y) M` along `f`, continuous into the tangent bundle and complex linear,
`φ₀ y (i v) = J (f y) (φ₀ y v)`, which is `Cⁿ` over an open set `U` containing a closed set `S`.
Then for every `ε > 0` there is a complex frame `φ` along `f` which is `Cⁿ` into the tangent
bundle, within `ε` of `φ₀` (`‖φ₀(y)⁻¹ ∘ φ(y) - 1‖ < ε` for every `y`) and equal to `φ₀` on a
neighbourhood of `S`. With `U = S = ∅` this smooths an arbitrary continuous complex frame. -/
theorem ContMDiffAlmostComplexStructure.exists_contMDiff_frame_eventuallyEq_of_frame
    (J : ContMDiffAlmostComplexStructure I n M) (hf : ContMDiff IY I n f)
    {φ₀ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hφ₀J : ∀ y v, φ₀ y (Complex.I • v) = J (f y) (φ₀ y v))
    {U S : Set Y} (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U)
    (hφ₀U : ContMDiffOn (IY.prod 𝓘(ℝ, G)) I.tangent n
      (fun q : Y × G ↦ (⟨f q.1, φ₀ q.1 q.2⟩ : TangentBundle I M)) (U ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
        (fun q : Y × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = J (f y) (φ y v)) ∧
      (∀ y, ‖((φ y).trans (φ₀ y).symm : G →L[ℝ] G) - 1‖ < ε) ∧
      ∀ᶠ y in 𝓝ˢ S, φ y = φ₀ y := by
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  -- Smooth `φ₀` as a real frame.
  obtain ⟨φ₁, hφ₁, hφ₁δ, hφ₁S⟩ :=
    TauCeti.exists_contMDiff_frame_eventuallyEq_of_frame hf hφ₀ hU hS hSU hφ₀U hδ
  -- The complex-linear part of the comparison of `φ₁` with `φ₀` stays within `δ` of the identity.
  let B : Y → G →L[ℝ] G := fun y ↦ ((φ₁ y).trans (φ₀ y).symm : G →L[ℝ] G)
  let T : Y → G →L[ℝ] G := fun y ↦ (B y).complexLinearPart.restrictScalars ℝ
  have hT (y : Y) : ‖T y - 1‖ < δ := by
    have h : T y - 1 = ((B y - 1).complexLinearPart).restrictScalars ℝ := by
      ext v
      simp [T, smul_sub, smul_smul]
      module
    rw [h, ContinuousLinearMap.norm_restrictScalars]
    exact (ContinuousLinearMap.norm_complexLinearPart_le _).trans_lt (hφ₁δ y)
  choose ψ hψ using fun y ↦ ContinuousLinearMap.isInvertible_of_norm_sub_one_lt_one
    ((hT y).trans_le (min_le_right _ _))
  -- The resulting frame is the complex-linear part of `φ₁`.
  have happly (y : Y) (v : G) : (ψ y).trans (φ₀ y) v =
      (2⁻¹ : ℝ) • (φ₁ y v - J (f y) (φ₁ y (Complex.I • v))) := by
    have hψv : ψ y v = T y v := by rw [← hψ y, ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.trans_apply, hψv]
    simp [T, B, map_sub, map_smul, hφ₀J]
  refine ⟨fun y ↦ (ψ y).trans (φ₀ y), ?_, fun y v ↦ ?_, fun y ↦ ?_, ?_⟩
  · simp_rw [happly]
    have hI : ContMDiff (IY.prod 𝓘(ℝ, G)) (IY.prod 𝓘(ℝ, G)) n
        (fun q : Y × G ↦ (q.1, Complex.I • q.2)) :=
      contMDiff_fst.prodMk ((contDiff_const_smul Complex.I).contMDiff.comp contMDiff_snd)
    have hφ₁I : ContMDiff (IY.prod 𝓘(ℝ, G)) I.tangent n
        (fun q : Y × G ↦ TotalSpace.mk' E (f q.1) (φ₁ q.1 (Complex.I • q.2))) :=
      hφ₁.comp hI
    have hJφ₁ := J.contMDiff_apply le_rfl (hf.comp contMDiff_fst) hφ₁I
    exact fun q ↦ (contMDiffAt_const.smul_totalSpace
      ((hφ₁ q).sub_sectionAlong (hJφ₁ q)))
  · rw [happly, happly]
    simp only [smul_smul Complex.I Complex.I v, Complex.I_mul_I, neg_one_smul, map_neg, map_sub,
      ContinuousLinearMap.map_smul, apply_apply]
    module
  · have : ((ψ y).trans (φ₀ y)).trans (φ₀ y).symm = ψ y := by ext v; simp
    rw [this, hψ]
    exact (hT y).trans_le (min_le_left _ _)
  · filter_upwards [hφ₁S] with y hy
    ext v
    rw [happly, hy, hφ₀J, apply_apply, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

end TauCeti
