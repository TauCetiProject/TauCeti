/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic

/-!
# Differential forms on the flat torus

The smooth forms on the flat torus `ℝⁿ / ℤⁿ` are the descents (`TauCeti.SmoothForm.addDescend`) of
the smooth forms on `ℝⁿ` invariant under the translations by `ℤⁿ`. This file reads them along the
projection `π : ℝⁿ → ℝⁿ / ℤⁿ` (`TauCeti.FlatTorus.mk`) rather than the bare orbit map: pulling back
a descended form along `π` returns it (`TauCeti.FlatTorus.mpullback_mk_addDescend`), and pullback
along `π` is injective (`TauCeti.FlatTorus.mpullback_mk_injective`), so a form on the torus is
determined by its pullback to `ℝⁿ`.

## Main results

* `TauCeti.FlatTorus.mpullback_mk_addDescend`: the pullback along `π` of a descended form.
* `TauCeti.FlatTorus.mpullback_mk_injective`: pullback along `π` is injective.
* `TauCeti.FlatTorus.mpullback_mk_apply`: the pullback of a form along `π` takes at `x` the value
  of the form at `π x`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pullback along `π : ℝⁿ → ℝⁿ / ℤⁿ` of the descent of a translation-invariant form is that
form. -/
@[simp]
theorem mpullback_mk_addDescend {α : SmoothForm 𝓘(ℝ, ℝ^n) (ℝ^n) F k}
    (hα : ∀ l : lattice n, SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) α = α) :
    SmoothForm.mpullback mk contMDiff_mk
      (SmoothForm.addDescend α hα : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k) = α := by
  -- The projection `π` is the orbit map of the lattice.
  have key : ∀ (f : (ℝ^n) → FlatTorus n) (hf : ContMDiff 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) ∞ f),
      f = Quotient.mk _ →
        SmoothForm.mpullback f hf
          (SmoothForm.addDescend α hα : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k) = α := by
    rintro f hf rfl
    exact SmoothForm.mpullback_addQuotientMk_addDescend
  exact key mk contMDiff_mk (funext mk_def)

/-- Pullback of smooth forms along `π : ℝⁿ → ℝⁿ / ℤⁿ` is injective. -/
theorem mpullback_mk_injective :
    Function.Injective (SmoothForm.mpullback (F := F) (k := k) (mk : (ℝ^n) → FlatTorus n)
      contMDiff_mk) := by
  -- The projection `π` is the orbit map of the lattice.
  have key : ∀ (f : (ℝ^n) → FlatTorus n) (hf : ContMDiff 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) ∞ f),
      f = Quotient.mk _ → Function.Injective (SmoothForm.mpullback (F := F) (k := k) f hf) := by
    rintro f hf rfl
    exact SmoothForm.mpullback_addQuotientMk_injective
  exact key mk contMDiff_mk (funext mk_def)

/-- Since the projection `π : ℝⁿ → ℝⁿ / ℤⁿ` has derivative the identity, the pullback of a form
`φ` along `π` takes at `x` the value of `φ` at `π x`. -/
theorem mpullback_mk_apply (φ : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) F k) (x : ℝ^n)
    (w : Fin k → TangentSpace 𝓘(ℝ, ℝ^n) x) :
    (SmoothForm.mpullback mk contMDiff_mk φ).val x w = φ.val (mk x) w := by
  rw [SmoothForm.mpullback_apply]
  -- `π` has derivative the identity of `ℝⁿ`, the tangent spaces of both sides being `ℝⁿ`.
  exact congrArg (φ.val (mk x)) (funext fun i ↦ by rw [mfderiv_mk]; rfl)

end FlatTorus

end TauCeti
