/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.WeakExtDeriv.Basic
import TauCeti.Analysis.Sobolev.DifferentialForm.Jump
import TauCeti.Analysis.Sobolev.WeakDeriv.Hyperplane
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas

/-!
# Examples: weak exterior derivatives on a manifold

Checks of `TauCeti.HasWeakMExtDeriv`.

* The sign (`hasWeakMExtDeriv_lineForm_iff`): on the line, `v dt` is a weak exterior derivative of
  the function `u` exactly when `u` and `v` are locally integrable and `∫ v χ = -∫ u χ'` for all
  test functions `χ`.
* Weak exterior derivatives can exist where weak derivatives do not: on the plane, the form
  `sign(x₀) dx₀` has weak exterior derivative zero (`hasWeakMExtDeriv_signForm`), but its
  coefficient `sign(x₀)` has no weak differential (`not_hasWeakMFDerivFun_sign`).
* Coefficients along a fixed vector (`hasWeakMExtDeriv_mapCoeff_toSpanSingleton_iff`): for
  `v ≠ 0`, the identity for the vector-valued form `a v` is the identity for the real form `a`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace TauCeti.WeakExtDerivCheck

/-- The form `v dt` on the line. -/
noncomputable def lineForm (v : ℝ → ℝ) : RoughForm 𝓘(ℝ) ℝ ℝ 1 := fun t : ℝ ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ) t) ℝ (0 : Fin 1)
    (ContinuousLinearMap.toSpanSingleton ℝ (v t))

/-- The value of `v dt` on the unit tangent vector is `v`. -/
@[simp]
theorem lineForm_apply_one (v : ℝ → ℝ) (t : ℝ) : lineForm v t (fun _ ↦ (1 : ℝ)) = v t := by
  rw [lineForm]
  -- The tangent space at `t` is `ℝ`, and `ofSubsingleton` evaluates the linear map at `1`.
  exact (ContinuousLinearMap.toSpanSingleton_apply ℝ (v t) (1 : ℝ)).trans (one_smul ℝ (v t))

/-- On the line, the testing identity of a weak exterior derivative of a function is
`∫ v χ = -∫ u χ'`. -/
theorem hasWeakMExtDeriv_lineForm_iff {u v : ℝ → ℝ} :
    HasWeakMExtDeriv 𝓘(ℝ) (RoughForm.ofFunction 𝓘(ℝ) u) (lineForm v) ↔
      LocallyIntegrable u ∧ LocallyIntegrable v ∧
        ∀ χ : 𝓓((⊤ : Opens ℝ), ℝ), ∫ t, v t * χ t = -∫ t, u t * deriv χ t := by
  have hu : RoughForm.ofFunction 𝓘(ℝ) u =
      fun t : ℝ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (u t) :=
    funext fun t ↦ RoughForm.ofFunction_apply_eq_constOfIsEmpty u t
  -- The tangent space of the line at `t` is `ℝ`.
  have hv : lineForm v = fun t : ℝ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
      (ContinuousLinearMap.toSpanSingleton ℝ (v t)) := by
    funext t
    rw [lineForm]
    rfl
  rw [hasWeakMExtDeriv_modelWithCornersSelf_iff, hu, hv,
    hasWeakExtDerivFormOn_constOfIsEmpty_iff]
  have hline : HasWeakFDerivOn volume (⊤ : Opens ℝ) u
      (fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (v t)) ↔
        HasWeakLineDerivOn volume (⊤ : Opens ℝ) u v 1 :=
    ⟨fun h ↦ by simpa using hasWeakFDerivOn_iff.1 h 1, fun h ↦ h.hasWeakFDerivOn_toSpanSingleton⟩
  rw [hline, hasWeakLineDerivOn_iff_testFunction]
  simp only [Opens.coe_top, locallyIntegrableOn_univ, lineDeriv_one, smul_eq_mul]
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2.1, fun χ ↦ ?_⟩, fun h ↦ ⟨inferInstance, h.1, h.2.1, fun χ ↦ ?_⟩⟩
  · simpa only [mul_comm, neg_neg] using (congrArg Neg.neg (h.2.2.2 χ)).symm
  · simpa only [mul_comm, neg_neg] using (congrArg Neg.neg (h.2.2 χ)).symm

/-- The form `sign(x₀) dx₀` on the plane. -/
noncomputable def signForm :
    RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  fun x : EuclideanSpace ℝ (Fin 2) ↦ (SignType.sign (x 0) : ℝ) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1)
      (EuclideanSpace.proj 0)

/-- The value of `sign(x₀) dx₀` at `x` on a tangent vector `v` is `sign(x₀) v₀`. -/
@[simp]
theorem signForm_apply (x : EuclideanSpace ℝ (Fin 2)) (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    signForm x v = (SignType.sign (x 0) : ℝ) * v 0 0 := by
  rw [signForm]
  -- The tangent space at `x` is the plane, and `ofSubsingleton` evaluates the projection at `v 0`.
  rfl

/-- The form `sign(x₀) dx₀` on the plane has weak exterior derivative zero. -/
theorem hasWeakMExtDeriv_signForm :
    HasWeakMExtDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) signForm 0 := by
  let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hn : innerSL ℝ n = EuclideanSpace.proj 0 := by
    ext x
    simp [n, EuclideanSpace.inner_single_left]
  have hli : LinearIndependent ℝ ![n] := by
    rw [linearIndependent_unique_iff]
    simp [n]
  have h := (hli.hasWeakExtDerivOn_sign_smul_ιMulti_and_not_hasWeakFDerivOn (μ := volume)
    (Ω := ⊤) (c := 0) (x₀ := 0) trivial (by simp)).1
  rw [hasWeakMExtDeriv_modelWithCornersSelf_iff]
  refine ((hasWeakExtDerivOn_iff_hasWeakExtDerivFormOn.1 h).congr_ae
    (.of_forall fun x ↦ ?_)).congr_ae_deriv (.of_forall fun _ ↦
      Covector.ofCovector_zero)
  have hx : inner ℝ n x = x 0 := by
    simp [n, EuclideanSpace.inner_single_left]
  simp [signForm, ← ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti, hn, hx]

/-- The coefficient `sign(x₀)` of the form `sign(x₀) dx₀` has no weak differential. -/
theorem not_hasWeakMFDerivFun_sign
    (Du : (x : EuclideanSpace ℝ (Fin 2)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ) :
    ¬ HasWeakMFDerivFun 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (SignType.sign (x 0) : ℝ)) Du := by
  intro h
  have h0 := hasWeakMFDerivFun_iff_of_boundaryless.1 h 0
  have hℓ : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ≠ 0 := fun h ↦ by
    simpa using DFunLike.congr_fun h (EuclideanSpace.single 0 1)
  refine not_hasWeakFDerivOn_sign_smul hℓ (c := 0) (x₀ := 0) ?_ (by simp) (one_ne_zero (α := ℝ))
    _ (h0.congr_ae (.of_forall fun x ↦ ?_))
  · simp
  · simp

section Vector

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] in
/-- For a fixed vector `v ≠ 0`, the form `b v` is a weak exterior derivative of `a v` exactly when
the real form `b` is a weak exterior derivative of `a`. -/
theorem hasWeakMExtDeriv_mapCoeff_toSpanSingleton_iff {a : RoughForm I M ℝ k}
    {b : RoughForm I M ℝ (k + 1)} {v : F} (hv : v ≠ 0) :
    HasWeakMExtDeriv I (RoughForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ v) a)
      (RoughForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ v) b) ↔
        HasWeakMExtDeriv I a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapCoeff _⟩
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  have hid : L ∘L ContinuousLinearMap.toSpanSingleton ℝ v = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [hL]
  simpa only [RoughForm.mapCoeff_mapCoeff, hid, RoughForm.mapCoeff_id] using h.mapCoeff L

end Vector

end TauCeti.WeakExtDerivCheck
