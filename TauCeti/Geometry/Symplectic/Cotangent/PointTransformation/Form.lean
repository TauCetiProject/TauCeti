/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Derivative
public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Canonical forms in nonlinear field coordinates

The one-form and its negative exterior derivative acquire exactly the scalar
for the change of density coordinate. The second derivative of the inverse
coordinate map contributes to each momentum variation. Its two contributions
to the alternating form cancel by symmetry.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
  (r : ℝ) {z : E × StrongDual ℝ E}

theorem fderiv_cotangentPointTransform_fst (hf : DifferentiableAt ℝ f z.1)
    (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1)) (v : E × StrongDual ℝ E) :
    (fderiv ℝ (cotangentPointTransform f g r) z v).1 = fderiv ℝ f z.1 v.1 := by
  rw [fderiv_cotangentPointTransform_apply r hf hA]

/-- Change of coordinates for the tautological density-valued one-form. -/
theorem cotangentLiouvilleForm_cotangentPointTransform (hf : DifferentiableAt ℝ f z.1)
    (hg : DifferentiableAt ℝ g (f z.1)) (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1))
    (hi : g ∘ f =ᶠ[𝓝 z.1] id) (v : Fin 1 → E × StrongDual ℝ E) :
    cotangentLiouvilleForm (cotangentPointTransform f g r z)
      (fun i ↦ fderiv ℝ (cotangentPointTransform f g r) z (v i)) =
        r * cotangentLiouvilleForm z v := by
  rw [cotangentLiouvilleForm_apply, cotangentLiouvilleForm_apply,
    fderiv_cotangentPointTransform_fst r hf hA,
    cotangentPointTransform_snd_fderiv r hf hg hi]

private theorem symmetric_inverse_derivative {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g (f q)) (hA : DifferentiableAt ℝ (fderiv ℝ g) (f q))
    (hi : g ∘ f =ᶠ[𝓝 q] id) : IsSymmSndFDerivAt ℝ g (f q) := by
  intro v w
  cases subsingleton_or_nontrivial E with
  | inl h => exact h.elim _ _
  | inr h =>
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hn : fderiv ℝ g (f q) ≠ 0 := by
      have hc : fderiv ℝ g (f q) (fderiv ℝ f q u) = u := by
        rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ hg hf, hi.fderiv_eq,
          fderiv_id, ContinuousLinearMap.id_apply]
      intro he
      exact hu (hc.symm.trans (by rw [he]; rfl))
    have hd : ∀ᶠ y in 𝓝 (f q), HasFDerivAt g (fderiv ℝ g y) y := by
      filter_upwards [hA.continuousAt.eventually_ne hn] with y hy
      have hdy : DifferentiableAt ℝ g y := by
        by_contra hny
        exact hy (fderiv_zero_of_not_differentiableAt hny)
      exact hdy.hasFDerivAt
    exact second_derivative_symmetric_of_eventually_of_real hd hA.hasFDerivAt v w

/-- Change of coordinates for the two-form. There is no need for a metric on fields. -/
theorem strongDualCotangentSymplecticForm_fderiv_cotangentPointTransform
    (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g (f z.1))
    (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1))
    (hi : g ∘ f =ᶠ[𝓝 z.1] id) (v w : E × StrongDual ℝ E) :
    strongDualCotangentSymplecticForm (fderiv ℝ (cotangentPointTransform f g r) z v)
      (fderiv ℝ (cotangentPointTransform f g r) z w) =
        r * strongDualCotangentSymplecticForm v w := by
  rw [strongDualCotangentSymplecticForm_apply, strongDualCotangentSymplecticForm_apply,
    fderiv_cotangentPointTransform_fst r hf hA,
    fderiv_cotangentPointTransform_fst r hf hA,
    fderiv_cotangentPointTransform_snd_fderiv r hf hg hA hi,
    fderiv_cotangentPointTransform_snd_fderiv r hf hg hA hi,
    symmetric_inverse_derivative hf hg hA hi (fderiv ℝ f z.1 w.1) (fderiv ℝ f z.1 v.1),
    ← mul_sub, add_sub_add_left_eq_sub]

end TauCeti
