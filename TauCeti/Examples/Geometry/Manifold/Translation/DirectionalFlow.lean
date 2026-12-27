/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Examples.Geometry.Manifold.Translation.Surface
public import TauCeti.Geometry.Manifold.Translation.DirectionalFlow.MarkedPoints
import TauCeti.Analysis.Complex.DenseLine

/-!
# Checks for directional flows

On the flat torus `ℂ / L` of a lattice `L` the directional flow of direction `θ` moves the class of
`z` to the class of `z + t * θ`. If `t * θ` lies in `L`, then the flow at time `t` is the identity;
if moreover `t ≠ 0`, then all leaves of direction `θ` are closed. For a lattice that contains
`1 + i`, such as `ℤ + iℤ`, this holds for `θ = exp (i * π / 4)` and `t = √2`.

If `L` contains `ℤ + iℤ` and the slope of `θ` is irrational, then every leaf of direction `θ` is
dense in the torus. An example is `θ = exp (i * arctan √2)`, of slope `√2`.

With one marked point `p` the torus has a singular leaf in each direction: a point whose
straight line reaches `p` is fixed by the directional flow at all times, while on the torus without
a marked point it moves.
-/

public section

open MeasureTheory Set

namespace TauCeti.Examples.TranslationSurface

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
/-- The flow of the unit vector field of direction `θ` on the flat torus. -/
theorem flowOf_parallelVectorField_torus (θ : Circle) (t : ℝ) (z : ℂ) :
    flowOf (parallelVectorField (θ : ℂ)) t (Quotient.mk _ z : AddAction.orbitRel.Quotient L ℂ) =
      Quotient.mk _ (z + t * θ) := by
  have h := (isMIntegralCurve_parallelVectorField_quotientMk (E := ℂ) (Γ := L)
    (fun l ↦ ⟨l, fun x ↦ by rw [Submodule.vadd_def, vadd_eq_add]⟩) z (θ : ℂ)).flowOf_eq
      (fun _ ↦ contMDiff_parallelVectorField (AddAction.orbitRel.Quotient L ℂ) (θ : ℂ) 1 _) t
  simpa using h

/-- **The directional flow of the flat torus** `ℂ / L` is induced by the translations
`z ↦ z + t * θ` of `ℂ`. -/
theorem directionalFlow_torus (θ : Circle) (t : ℝ) (z : ℂ) :
    (torus L).directionalFlow θ t (Quotient.mk _ z) = Quotient.mk _ (z + t * θ) := by
  rw [torus_def, TranslationSurface.directionalFlow_ofMarkedPoints_empty,
    flowOf_parallelVectorField_torus]

/-- If `t * θ` lies in the lattice, then the directional flow of the torus at time `t` is the
identity. -/
theorem directionalFlow_torus_eq_one {θ : Circle} {t : ℝ} (h : t * (θ : ℂ) ∈ L) :
    (torus L).directionalFlow θ t = 1 := by
  refine Equiv.ext fun x ↦ ?_
  induction x using Quotient.inductionOn with | _ z
  rw [directionalFlow_torus]
  exact Quotient.sound (AddAction.orbitRel_apply.2 ⟨⟨_, h⟩, add_comm _ _⟩)

/-- For a lattice that contains `1 + i`, such as `ℤ + iℤ`, the directional flow of the torus in the
direction `exp (i * π / 4)` is the identity at time `√2`. -/
theorem directionalFlow_torus_pi_div_four (h : 1 + Complex.I ∈ L) :
    (torus L).directionalFlow (Circle.exp (Real.pi / 4)) √2 = 1 := by
  refine directionalFlow_torus_eq_one L ?_
  convert h using 1
  have h₂ : (√2 : ℂ) * √2 = 2 := by exact_mod_cast Real.mul_self_sqrt zero_le_two
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  linear_combination (1 + Complex.I) / 2 * h₂

/-- **Irrational directions on the flat torus.** If `L` contains `ℤ + iℤ` and the slope of `θ` is
irrational, then every orbit of the directional flow of direction `θ` is dense. -/
theorem dense_range_directionalFlow_torus (h₁ : 1 ∈ L) (hI : Complex.I ∈ L) {θ : Circle}
    (hθ : Irrational ((θ : ℂ).im / (θ : ℂ).re)) (x : AddAction.orbitRel.Quotient L ℂ) :
    Dense (range fun t ↦ (torus L).directionalFlow θ t x) := by
  induction x using Quotient.inductionOn with | _ z
  simpa only [directionalFlow_torus] using L.dense_range_quotientMk_add_mul h₁ hI hθ z

/-- If `L` contains `ℤ + iℤ` and the slope of `θ` is irrational, then every leaf of direction `θ` of
the torus is dense. -/
theorem dense_leaf_torus (h₁ : 1 ∈ L) (hI : Complex.I ∈ L) {θ : Circle}
    (hθ : Irrational ((θ : ℂ).im / (θ : ℂ).re)) (x : ↥(torus L).conePointsᶜ) :
    Dense ((torus L).leaf θ x) := by
  rw [← TranslationSurface.range_directionalFlow
    (by simp [torus_def, TranslationSurface.singularLeaves_ofMarkedPoints_empty])]
  exact dense_range_directionalFlow_torus L h₁ hI hθ x

/-- For a lattice that contains `ℤ + iℤ`, the leaves of the torus in the direction
`exp (i * arctan √2)` are dense. -/
theorem dense_leaf_torus_arctan_sqrt_two (h₁ : 1 ∈ L) (hI : Complex.I ∈ L)
    (x : ↥(torus L).conePointsᶜ) :
    Dense ((torus L).leaf (Circle.exp (Real.arctan √2)) x) := by
  refine dense_leaf_torus L h₁ hI ?_ x
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  exact irrational_sqrt_two

/-- On the torus with the marked point `p`, a point whose straight line of direction `θ` passes
through `p` is fixed by the directional flow of direction `θ` at all times. By
`directionalFlow_torus` it moves on the torus without a marked point. -/
theorem directionalFlow_markedTorus_of_eq (p : AddAction.orbitRel.Quotient L ℂ) {θ : Circle} {z : ℂ}
    {s : ℝ} (h : Quotient.mk _ (z + s * θ) = p) (t : ℝ) :
    (markedTorus L p).directionalFlow θ t (Quotient.mk _ z) = Quotient.mk _ z := by
  refine TranslationSurface.directionalFlow_of_mem_singularLeaves ?_ t
  rw [markedTorus_def, TranslationSurface.mem_singularLeaves_ofMarkedPoints_iff]
  exact ⟨s, by rw [flowOf_parallelVectorField_torus, h]; rfl⟩

end TauCeti.Examples.TranslationSurface
