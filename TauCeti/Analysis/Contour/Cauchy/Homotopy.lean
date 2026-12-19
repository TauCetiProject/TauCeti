/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.HomologyCauchy

/-!
# Cauchy's theorem for null-homotopic contours

A closed absolutely continuous path continuously homotopic to its constant path inside an open set
is null-homologous there. Consequently, the homology form of Cauchy's theorem makes the contour
integral of every holomorphic function vanish along such a path. This is the null-homotopic special
case of the homology Cauchy theorem.

The homotopy is represented by Mathlib's `Path.Homotopy`; no differentiability of it is required.
The source path itself is assumed absolutely continuous, the regularity under which both the
homotopy invariance of the winding number and `homologyCauchyTheorem` are proved.

## Main results

* `AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_pathHomotopy_refl` — an absolutely
  continuous loop continuously homotopic to its constant path through a point-avoiding homotopy has
  winding number zero about that point.
* `AbsolutelyContinuousOnInterval.isNullHomologous_of_pathHomotopy_refl` — an absolutely continuous
  loop continuously contracted inside `Ω` is null-homologous in `Ω`.
* `cauchyTheorem_of_pathHomotopy_refl` — Cauchy's theorem for such a contractible contour.

## Provenance

No formalization is vendored. The proof combines Tau Ceti's homotopy invariance of the winding
number with its homology Cauchy theorem. The implication “null-homotopic implies
null-homologous” and the resulting Cauchy theorem are standard; see S. Lang, *Complex Analysis*,
Chapter VI, and L. Ahlfors, *Complex Analysis*, Chapter 4.
-/

public section

noncomputable section

open scoped unitInterval
open Set

namespace TauCeti.Contour

/-- An absolutely continuous loop continuously homotopic to its constant path through points
avoiding `w` has winding number zero about `w`. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_pathHomotopy_refl
    {x w : ℂ} {p : Path x x} (hp : AbsolutelyContinuousOnInterval p.extend 0 1)
    (φ : p.Homotopy (Path.refl x)) (havoid : ∀ st : I × I, φ st ≠ w) :
    windingNumber p.extend 0 1 w = 0 := by
  -- The extension of the constant path is the constant function on `ℝ`.
  have hrefl : AbsolutelyContinuousOnInterval (Path.refl x).extend 0 1 := by
    simp only [Path.refl_extend, ContinuousMap.coe_const]
    exact contDiffOn_const.absolutelyContinuousOnInterval
  rw [windingNumber_eq_of_pathHomotopy φ hp hrefl havoid, Path.refl_extend]
  exact windingNumber_const x 0 1 w

/-- **Null-homotopic implies null-homologous.** If an absolutely continuous loop admits a continuous
path homotopy to its constant path whose image lies in `Ω`, then its generalized winding number
vanishes at every point outside `Ω`. Thus the loop is null-homologous in `Ω`.

This is one direction only: a null-homologous loop need not be null-homotopic. -/
theorem _root_.AbsolutelyContinuousOnInterval.isNullHomologous_of_pathHomotopy_refl {x : ℂ}
    {p : Path x x} {Ω : Set ℂ} (hp : AbsolutelyContinuousOnInterval p.extend 0 1)
    (φ : p.Homotopy (Path.refl x)) (hφΩ : ∀ st : I × I, φ st ∈ Ω) :
    IsNullHomologous p.extend 0 1 Ω :=
  isNullHomologous_iff.2 fun _ hz ↦
    hp.windingNumber_eq_zero_of_pathHomotopy_refl φ fun st hst ↦ hz (hst ▸ hφΩ st)

/-- **Cauchy's theorem for a null-homotopic contour.** Let `p` be an absolutely continuous loop
admitting a continuous path homotopy to its constant path inside an open set `Ω`. If `f` is
holomorphic on `Ω`, then the contour integral of `f` along `p` vanishes. -/
theorem cauchyTheorem_of_pathHomotopy_refl {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {x : ℂ} (p : Path x x) (hp : AbsolutelyContinuousOnInterval p.extend 0 1)
    (φ : p.Homotopy (Path.refl x)) (hφΩ : ∀ st : I × I, φ st ∈ Ω)
    (hf : DifferentiableOn ℂ f Ω) :
    ∫ t in (0 : ℝ)..1, deriv p.extend t • f (p.extend t) = 0 := by
  apply homologyCauchyTheorem hΩ p.extend 0 1 hp
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [Path.extend_apply p ht]
    simpa using hφΩ ((0 : Set.Icc (0 : ℝ) 1), ⟨t, ht⟩)
  · simp only [Path.extend_zero, Path.extend_one]
  · exact hf
  · exact hp.isNullHomologous_of_pathHomotopy_refl φ hφΩ

end TauCeti.Contour

end
