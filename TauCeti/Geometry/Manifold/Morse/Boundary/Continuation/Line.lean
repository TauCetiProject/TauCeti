/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Curve
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The continuation field along a line

For a vector field `W` on `M × F`, with `F` a real normed space, and an affine line
`t ↦ P + t • D` in `F`, the field `TauCeti.lineContinuationField C W P D` on `M × ℝ` has space
component `W (x, P + t • D)` read in `M`, and time component `C t (1 - t²)`, the field of the
interval base: it is the continuation field `TauCeti.curveContinuationField` along the line, and
the results below are the cases of those of
`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Curve` for a curve of constant velocity
`D`, whose parameter is read off by a linear form taking the value `1` on `D`. When the base
component of `W` along the line is `C t (1 - t²) • D`, so that `W` is tangent to `M × line`, the
map `(x, t) ↦ (x, P + t • D)` carries the integral curves of the line field exactly onto the
integral curves of `W` running along the line
(`TauCeti.isMIntegralCurve_lineContinuationField_iff`). If moreover the trajectories of `W` through
the middle point `P + (1 / 2) • D` stay on the line, the middle-level slice of the continuation
trajectories of the line field from `(p, 0)` to `(q, 1)` is the set of points `x` through which a
trajectory of `W` runs from `(p, P)` to `(q, P + D)`
(`TauCeti.morseContinuationSlice_lineContinuationField_eq`). The line field is as smooth as `W`
(`TauCeti.contMDiff_lineContinuationField`), and for the product `(X x, Y b)` of a vector field `X`
on `M` with any field `Y` on `F` it is the continuation field of the constant path at `X`
(`TauCeti.lineContinuationField_prodVectorField`).

The edges of a triangle field are the main examples
(`TauCeti.IsTriangleField.isContinuationField_bottomEdge` and its siblings).

## Main definitions

* `TauCeti.lineContinuationField`: the continuation field on `M × ℝ` read off a field on `M × F`
  along an affine line of `F`.

## Main results

* `TauCeti.isMIntegralCurve_lineContinuationField_iff`: the integral curves of the line field are
  those of `W` along the line.
* `TauCeti.morseContinuationSlice_lineContinuationField_eq`: its continuation slices are read off
  the trajectories of `W`.
* `TauCeti.contMDiff_lineContinuationField`: the line field is as smooth as `W`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps, Lemma 4.3).
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **continuation field along a line** of a vector field `W` on `M × F`: for the affine line
`t ↦ P + t • D` of `F`, the field on `M × ℝ` whose space component at `(x, t)` is the space
component of `W` at `(x, P + t • D)` and whose time component is `C t (1 - t²)`, the field of the
interval base. When `W` is tangent to `M × line` with base component `C t (1 - t²) • D`, its
trajectories along the line are those of this field (`isMIntegralCurve_lineContinuationField_iff`).
-/
noncomputable def lineContinuationField (C : ℝ)
    (W : (z : M × F) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) z) (P D : F) :
    (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z :=
  curveContinuationField C W fun t ↦ P + t • D

variable {C : ℝ} {W : (z : M × F) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) z} {P D : F}

/-- The space component of the field along a line is the space component of `W` on the line. -/
@[simp]
theorem lineContinuationField_fst (z : M × ℝ) :
    (lineContinuationField C W P D z : E × ℝ).1 = (W (z.1, P + z.2 • D) : E × F).1 :=
  curveContinuationField_fst (c := fun t ↦ P + t • D) z

/-- The time component of the field along a line is the field `C t (1 - t²)` of the interval
base. -/
@[simp]
theorem lineContinuationField_snd (z : M × ℝ) :
    (lineContinuationField C W P D z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2) :=
  curveContinuationField_snd (c := fun t ↦ P + t • D) z

variable (hD : D ≠ 0)
  (hW : ∀ x (t : ℝ), (W (x, P + t • D) : E × F).2 = (C * t * (1 - t ^ 2)) • D)
include hD hW

omit hD hW in
/-- The line is a curve with constant velocity `D`. -/
private theorem hasDerivAt_add_smul (t : ℝ) : HasDerivAt (fun t : ℝ ↦ P + t • D) D t := by
  simpa using ((hasDerivAt_id t).smul_const D).const_add P

omit hW in
/-- A linear form `ℓ` with `ℓ D = 1` reads the parameter off the line. -/
private theorem exists_apply_add_smul_sub_eq :
    ∃ ℓ : F →L[ℝ] ℝ, ∀ t : ℝ, ℓ ((P + t • D) - (P + (0 : ℝ) • D)) = t := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hD
  exact ⟨ℓ, fun t ↦ by simp [hℓ]⟩

/-- **Trajectories along a line.** When the base component of `W` along the line
`t ↦ P + t • D`, `D ≠ 0`, is `C t (1 - t²) • D`, a curve `δ` in `M × ℝ` is an integral curve of the
field along the line exactly when its image `s ↦ ((δ s).1, P + (δ s).2 • D)` is an integral curve
of `W`. -/
theorem isMIntegralCurve_lineContinuationField_iff {δ : ℝ → M × ℝ} :
    IsMIntegralCurve δ (lineContinuationField C W P D) ↔
      IsMIntegralCurve (fun s ↦ ((δ s).1, P + (δ s).2 • D)) W :=
  have ⟨_, hℓ⟩ := exists_apply_add_smul_sub_eq hD
  isMIntegralCurve_curveContinuationField_iff (hasDerivAt_add_smul (P := P)) hW hℓ

/-- **Continuation slices along a line.** When the base component of `W` along the line
`t ↦ P + t • D`, `D ≠ 0`, is `C t (1 - t²) • D` and every trajectory of `W` through the middle point
`P + (1 / 2) • D` of the line stays on the line, the middle-level slice of the continuation
trajectories of the field along the line from `(p, 0)` to `(q, 1)` consists of the points `x` such
that a trajectory of `W` through `(x, P + (1 / 2) • D)` runs from `(p, P)` to `(q, P + D)`. -/
theorem morseContinuationSlice_lineContinuationField_eq
    (hinv : ∀ γ : ℝ → M × F, IsMIntegralCurve γ W → (γ 0).2 = P + (1 / 2 : ℝ) • D →
      ∀ s, ∃ t : ℝ, (γ s).2 = P + t • D) (p q : M) :
    morseContinuationSlice (lineContinuationField C W P D) p q =
      {x | ∃ γ : ℝ → M × F, IsMIntegralCurve γ W ∧ γ 0 = (x, P + (1 / 2 : ℝ) • D) ∧
        Tendsto γ atBot (𝓝 (p, P)) ∧ Tendsto γ atTop (𝓝 (q, P + D))} := by
  obtain ⟨_, hℓ⟩ := exists_apply_add_smul_sub_eq hD
  have h := morseContinuationSlice_curveContinuationField_eq (hasDerivAt_add_smul (P := P)) hW hℓ
    hinv p q
  simp only [zero_smul, add_zero, one_smul] at h
  exact h

omit hD hW

/-- **The field along a line is as smooth as `W`.** -/
theorem contMDiff_lineContinuationField [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ∞ω}
    (hW : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)).tangent n
      fun z ↦ (⟨z, W z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (M × F))) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent n fun z ↦
      (⟨z, lineContinuationField C W P D z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)) :=
  contMDiff_curveContinuationField hW (by fun_prop)

/-- **The line fields of a product field are constant continuation fields.** For the product of a
vector field `X` on `M` with any field `Y` on `F`, the field along every line is the continuation
field of the constant path at `X`. -/
theorem lineContinuationField_prodVectorField (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (Y : (b : F) → TangentSpace 𝓘(ℝ, F) b) (C : ℝ) (P D : F) :
    lineContinuationField C (Manifold.prodVectorField X Y) P D = constantContinuationField X C := by
  funext z
  refine Prod.ext ?_
    ((lineContinuationField_snd z).trans (constantContinuationField_snd X C z).symm)
  rw [lineContinuationField_fst, Manifold.prodVectorField_fst, constantContinuationField_fst]

end TauCeti
