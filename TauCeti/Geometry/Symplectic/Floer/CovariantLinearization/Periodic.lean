/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff

/-!
# The linearized Floer operator along a translated map

The linearized Floer operator `D_u` (`TauCeti.SmoothTwoForm.floerLinearization`) along a map
`u : ℝ × ℝ → M` depends on the point `z` only through the data near `z`. So translating the map, the
field and the data `J`, `Ks`, `Kt` by a vector `τ` of the plane translates `D_u`
(`TauCeti.SmoothTwoForm.floerLinearization_comp_add_right`), and translates its zeroth-order
coefficient in a frame along `u` (`TauCeti.SmoothTwoForm.floerFrameCoeff_comp_add_right`).

For a map, a frame and data which are periodic under `τ`, it follows that the coefficient is
periodic (`TauCeti.SmoothTwoForm.floerFrameCoeff_add_of_forall_eq`). With `τ = (0, 1)` this is how
the coefficient along a map of the cylinder `ℝ × S¹`, read on the universal cover, becomes a family
of loops.

## Main results

* `TauCeti.SmoothTwoForm.floerLinearization_comp_add_right`,
  `TauCeti.SmoothTwoForm.floerFrameCoeff_comp_add_right`: translation of the linearized operator and
  of its coefficient in a frame.
* `TauCeti.SmoothTwoForm.floerFrameCoeff_add_of_forall_eq`: periodicity of the coefficient.
-/

public section

open Bundle CovariantDerivative TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- Translating the parameter translates the covariant derivative along a curve, without regularity
assumptions on the curve or field: it is the composite of two reflections. -/
private theorem alongCurve_comp_add_const
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (c t : ℝ) :
    alongCurve cov (fun r ↦ γ (r + c)) (fun r ↦ V (r + c)) t = alongCurve cov γ V (t + c) := by
  have h₁ := alongCurve_comp_const_sub cov (fun r ↦ γ (c - r)) (fun r ↦ V (c - r)) 0 t
  rw [alongCurve_comp_const_sub cov γ V c (0 - t), neg_neg] at h₁
  have hφ : (fun r : ℝ ↦ c - (0 - r)) = fun r ↦ r + c := funext fun r ↦ by ring
  exact (congrArg (fun φ : ℝ → ℝ ↦
      (alongCurve cov (fun r ↦ γ (φ r)) (fun r ↦ V (φ r)) t : E)) hφ).symm.trans
    (h₁.trans (congrArg (fun r ↦ (alongCurve cov γ V r : E)) (by ring)))

variable (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
  (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)

/-- **Translating the linearized Floer operator.** The linearized operator along the translated map
`w ↦ u (w + τ)` on the translated field, for the translated data, is the translate of the linearized
operator along `u`. -/
theorem floerLinearization_comp_add_right (ξ : ∀ w, TangentSpace I (u w)) (τ z : ℝ × ℝ) :
    ω.floerLinearization cov (fun w ↦ J (w + τ)) (fun w ↦ Ks (w + τ)) (fun w ↦ Kt (w + τ))
        (fun w ↦ u (w + τ)) (fun w ↦ ξ (w + τ)) z =
      ω.floerLinearization cov J Ks Kt u ξ (z + τ) := by
  obtain ⟨s, t⟩ := z
  obtain ⟨a, b⟩ := τ
  simp only [floerLinearization_def, Prod.mk_add_mk]
  rw [alongCurve_comp_add_const cov (fun r ↦ u (r, t + b)) (fun r ↦ ξ (r, t + b)),
    alongCurve_comp_add_const cov (fun r ↦ u (s + a, r)) (fun r ↦ ξ (s + a, r)),
    curveVelocity_comp_add_right I (fun r ↦ u (s + a, r))]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Translating the coefficient in a frame.** The zeroth-order coefficient of the linearized
operator along the translated map `w ↦ u (w + τ)` in the translated frame, for the translated data,
is the translate of the coefficient along `u`. -/
theorem floerFrameCoeff_comp_add_right {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {τ z : ℝ × ℝ}
    (hΦ : (Φ (z + τ)).IsInvertible) :
    ω.floerFrameCoeff cov (fun w ↦ J (w + τ)) (fun w ↦ Ks (w + τ)) (fun w ↦ Kt (w + τ))
        (fun w ↦ u (w + τ)) (fun w ↦ Φ (w + τ)) z =
      ω.floerFrameCoeff cov J Ks Kt u Φ (z + τ) := by
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ F).ext fun i ↦ ?_)
  refine hΦ.injective ?_
  exact (ω.apply_floerFrameCoeff_finBasis cov (fun w ↦ J (w + τ)) (fun w ↦ Ks (w + τ))
    (fun w ↦ Kt (w + τ)) (fun w ↦ u (w + τ)) (Φ := fun w ↦ Φ (w + τ)) hΦ i).trans
    ((ω.floerLinearization_comp_add_right cov J Ks Kt u (fun w ↦ Φ w (Module.finBasis ℝ F i)) τ
      z).trans (ω.apply_floerFrameCoeff_finBasis cov J Ks Kt u hΦ i).symm)

variable {J Ks Kt u}

/-- **The coefficient of a periodic frame is periodic.** If the map `u`, the frame `Φ` along it and
the data `J`, `Ks`, `Kt` are invariant under translation by `τ`, so is the zeroth-order coefficient
of the linearized operator in the frame. -/
theorem floerFrameCoeff_add_of_forall_eq {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {τ : ℝ × ℝ}
    (hJ : ∀ w, J (w + τ) = J w) (hKs : ∀ w, Ks (w + τ) = Ks w) (hKt : ∀ w, Kt (w + τ) = Kt w)
    (hΦ : ∀ w v, (⟨u (w + τ), Φ (w + τ) v⟩ : TangentBundle I M) = ⟨u w, Φ w v⟩) {z : ℝ × ℝ}
    (hΦi : (Φ (z + τ)).IsInvertible) :
    ω.floerFrameCoeff cov J Ks Kt u Φ (z + τ) = ω.floerFrameCoeff cov J Ks Kt u Φ z := by
  have key : ∀ (u' : ℝ × ℝ → M) (Φ' : ∀ w, F →L[ℝ] TangentSpace I (u' w)),
      (∀ w v, (⟨u' w, Φ' w v⟩ : TangentBundle I M) = ⟨u w, Φ w v⟩) →
        ω.floerFrameCoeff cov J Ks Kt u' Φ' z = ω.floerFrameCoeff cov J Ks Kt u Φ z := by
    intro u' Φ' h
    obtain rfl : u' = u := funext fun w ↦ congrArg TotalSpace.proj (h w 0)
    obtain rfl : Φ' = Φ := funext fun w ↦ ContinuousLinearMap.ext fun v ↦
      eq_of_heq (TotalSpace.mk.inj (h w v)).2
    rfl
  rw [← ω.floerFrameCoeff_comp_add_right cov J Ks Kt u hΦi]
  simp only [hJ, hKs, hKt]
  exact key _ _ hΦ

end TauCeti.SmoothTwoForm
