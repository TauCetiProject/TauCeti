/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Helicoid.SecondFundamentalForm

/-!
# Euclidean coordinates on the helicoid

The angular and signed radial coordinates also give a parametrization on the standard
Euclidean plane. This version allows the source to use the usual orthonormal basis of
`EuclideanSpace ℝ (Fin 2)`. The first and second fundamental forms are transported from
the product coordinates by a continuous linear coordinate equivalence.
-/

public noncomputable section

open scoped ContDiff InnerProductSpace

namespace TauCeti.Helicoid

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private def pairCoordinates : E₂ ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

/-- The helicoid with angle `p 0` and signed radius `p 1` in standard Euclidean coordinates. -/
def euclideanParametrization (a : ℝ) : E₂ → E₃ :=
  parametrization a ∘ pairCoordinates

/-- The Euclidean parametrization agrees with the product-coordinate parametrization. -/
theorem euclideanParametrization_apply (a : ℝ) (p : E₂) :
    euclideanParametrization a p = parametrization a (p 0, p 1) := by
  rfl

/-- The Euclidean parametrization is smooth to every order, including analytic. -/
theorem contDiff_euclideanParametrization (a : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (euclideanParametrization a) :=
  (contDiff_parametrization a).comp pairCoordinates.toContinuousLinearMap.contDiff

/-- The differential in Euclidean coordinates is the product-coordinate differential applied
to the corresponding coordinate pair. -/
theorem fderiv_euclideanParametrization (a : ℝ) (p w : E₂) :
    fderiv ℝ (euclideanParametrization a) p w =
      fderiv ℝ (parametrization a) (p 0, p 1) (w 0, w 1) := by
  have h := ((contDiff_parametrization a).differentiable (n := 1) (by simp)
    (pairCoordinates p)).hasFDerivAt.comp p pairCoordinates.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ (parametrization a ∘ pairCoordinates) p w = _
  rw [h.fderiv]
  rfl

/-- The Euclidean first fundamental form is diagonal in the standard angular and radial basis. -/
theorem inner_fderiv_euclideanParametrization (a : ℝ) (p w z : E₂) :
    ⟪fderiv ℝ (euclideanParametrization a) p w, fderiv ℝ (euclideanParametrization a) p z⟫_ℝ =
      (a ^ 2 + p 1 ^ 2) * w 0 * z 0 + w 1 * z 1 := by
  rw [fderiv_euclideanParametrization, fderiv_euclideanParametrization]
  exact inner_fderiv_parametrization a (p 0, p 1) (w 0, w 1) (z 0, z 1)

/-- The Euclidean-coordinate differential is injective exactly at regular parameters. -/
theorem injective_fderiv_euclideanParametrization_iff (a : ℝ) (p : E₂) :
    Function.Injective (fderiv ℝ (euclideanParametrization a) p) ↔ a ≠ 0 ∨ p 1 ≠ 0 := by
  have h : (fderiv ℝ (euclideanParametrization a) p : E₂ → E₃) =
      (fderiv ℝ (parametrization a) (p 0, p 1)) ∘ pairCoordinates :=
    funext (fderiv_euclideanParametrization a p)
  rw [h]
  exact (pairCoordinates.toEquiv.injective_comp _).trans
    (injective_fderiv_parametrization_iff a (p 0, p 1))

/-- The second fundamental form at a regular parameter in Euclidean coordinates. -/
theorem secondFundamentalForm_euclideanParametrization {a : ℝ} (p w z : E₂)
    (hreg : a ≠ 0 ∨ p 1 ≠ 0) :
    TauCeti.secondFundamentalForm ℝ (euclideanParametrization a) p w z =
      (a * (w 0 * z 1 + w 1 * z 0) / (a ^ 2 + p 1 ^ 2)) • normal a (p 0, p 1) := by
  have hd : fderiv ℝ (pairCoordinates : E₂ → ℝ × ℝ) p =
      pairCoordinates.toContinuousLinearMap :=
    pairCoordinates.toContinuousLinearMap.hasFDerivAt.fderiv
  have hc : ContDiff ℝ 2 (parametrization a) := contDiff_parametrization a
  have hφ : ContDiffAt ℝ 2 (pairCoordinates : E₂ → ℝ × ℝ) p :=
    pairCoordinates.toContinuousLinearMap.contDiff.contDiffAt
  have hsurj : Function.Surjective (fderiv ℝ (pairCoordinates : E₂ → ℝ × ℝ) p) := by
    rw [hd]
    exact pairCoordinates.surjective
  have h := hc.contDiffAt.secondFundamentalForm_comp hφ hsurj w z
  rw [hd] at h
  exact h.trans (secondFundamentalForm_parametrization (p 0, p 1) (w 0, w 1) (z 0, z 1) hreg)

end TauCeti.Helicoid
