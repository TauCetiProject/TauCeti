/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Reparam
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Graphs in a chart which are orbits up to a change of time

Let `Φ` be a partial diffeomorphism from a manifold `M` onto an open subset of `ℝ × V`, and let `X`
be a complete `C¹` vector field on `M`. Suppose that along the graph `t ↦ (t, ζ t)`,
`τ₀ ≤ t ≤ τ₁`, of a curve in the target of `Φ`, the field `X` reads `h t • (1, ζ' t)` for a
continuous positive function `h`. Then the graph is the image of a piece of an orbit of `X`, run at
a different speed: the global flow of `X` takes the point with coordinates `(τ₀, ζ τ₀)` to the point
with coordinates `(τ₁, ζ τ₁)` in some positive time
(`PartialDiffeomorph.exists_globalFlow_symm_eq`).

This is how the orbits of a field whose first coordinate in a chart is positive, such as a negative
gradient field in a chart whose first coordinate decreases the function, are read off the solutions
of a time-dependent differential equation `z' = B(τ, z)` on `V`.

## Main results

* `PartialDiffeomorph.exists_globalFlow_symm_eq`: a graph along which the field is a positive
  multiple of the velocity of the graph is traced by the global flow.
-/

public section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Graphs in a chart are orbits up to a change of time.** Suppose that along the graph
`t ↦ (t, ζ t)`, `τ₀ ≤ t ≤ τ₁`, of a curve in the target of `Φ`, the complete field `X` reads
`h t • (1, ζ' t)` for a continuous `h > 0`. Then the flow of `X` takes the point with coordinates
`(τ₀, ζ τ₀)` to the point with coordinates `(τ₁, ζ τ₁)` in some positive time. -/
theorem PartialDiffeomorph.exists_globalFlow_symm_eq {n : ℕ∞ω}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × V) M (ℝ × V) n) (hn : n ≠ 0)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    (hc : IsCompleteVectorField X) {ζ u : ℝ → V} {h : ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁)
    (hζ : ∀ t ∈ Icc τ₀ τ₁, HasDerivAt ζ (u t) t) (hmem : ∀ t ∈ Icc τ₀ τ₁, (t, ζ t) ∈ Φ.target)
    (hh : ContinuousOn h (Icc τ₀ τ₁)) (hpos : ∀ t ∈ Icc τ₀ τ₁, 0 < h t)
    (hXu : ∀ t ∈ Icc τ₀ τ₁, (mfderiv I 𝓘(ℝ, ℝ × V) Φ (Φ.symm (t, ζ t)) (X (Φ.symm (t, ζ t))) :
      ℝ × V) = h t • (1, u t)) :
    ∃ T > 0, globalFlow X hX hc T (Φ.symm (τ₀, ζ τ₀)) = Φ.symm (τ₁, ζ τ₁) := by
  let γ (t : ℝ) : M := Φ.symm (t, ζ t)
  -- Along `γ`, the field `X` is the multiple `h` of a field `X₁` of which `γ` is an integral curve.
  let b (y : M) : ℝ := (mfderiv I 𝓘(ℝ, ℝ × V) Φ y (X y) : ℝ × V).1
  let X₁ (y : M) : TangentSpace I y := (b y)⁻¹ • X y
  have hX₁ (t : ℝ) (ht : t ∈ Icc τ₀ τ₁) : X₁ (γ t) = (h t)⁻¹ • X (γ t) := by
    have hb : b (γ t) = h t := by
      rw [show b (γ t) = (h t • ((1 : ℝ), u t)).1 from congrArg Prod.fst (hXu t ht), Prod.smul_fst,
        smul_eq_mul, mul_one]
    simp only [X₁, hb]
  have hXsymm (t : ℝ) (ht : t ∈ Icc τ₀ τ₁) :
      X₁ (γ t) = mfderiv 𝓘(ℝ, ℝ × V) I Φ.symm (t, ζ t) ((1 : ℝ), u t) := by
    have h1 : X (γ t) = mfderiv 𝓘(ℝ, ℝ × V) I Φ.symm (t, ζ t) (h t • ((1 : ℝ), u t)) :=
      (Φ.isInvertible_mfderiv hn (Φ.map_target (hmem t ht))).injective
        ((hXu t ht).trans (Φ.mfderiv_apply_mfderiv_symm_apply hn (hmem t ht) _).symm)
    rw [hX₁ t ht, inv_smul_eq_iff₀ (hpos t ht).ne', h1]
    exact map_smul _ _ _
  -- The graph is an integral curve of `(1, u)` on `ℝ × V`, which `Φ⁻¹` carries to `X₁`.
  have hgraph : IsMIntegralCurveOn (fun t ↦ (t, ζ t)) (fun p : ℝ × V ↦ ((1 : ℝ), u p.1))
      (Icc τ₀ τ₁) :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t ht ↦
      ((hasDerivAt_id t).prodMk (hζ t ht)).hasDerivWithinAt
  have hγ : IsMIntegralCurveOn γ X₁ (Icc τ₀ τ₁) :=
    hgraph.map_of_mfderiv_eq (f := Φ.symm) (fun t ht ↦ Φ.symm.mdifferentiableAt hn (hmem t ht))
      fun t ht ↦ (hXsymm t ht).symm
  obtain ⟨T, hT, ψ, hψ0, hψT, hψ⟩ := hγ.exists_isMIntegralCurveOn_comp_Icc hτ hh hpos
    (Y := X) fun t ht ↦ by rw [hX₁ t ht, smul_inv_smul₀ (hpos t ht).ne']
  have h := eqOn_globalFlow_of_isMIntegralCurveOn hX hc hψ isPreconnected_Icc
    (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  simp only [comp_apply, hψ0, hψT] at h
  exact ⟨T, hT, h.symm⟩
