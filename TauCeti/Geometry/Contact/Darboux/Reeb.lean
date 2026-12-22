/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Darboux charts straighten the Reeb field

Let `α` be a one-form on a manifold `M`, and let `chart` be a **strict Darboux chart** for `α`: a
smooth partial diffeomorphism from `M` to `V × V × ℝ`, for a finite-dimensional real inner product
space `V`, which pulls the standard contact form `dz - ⟪p, dq⟫`
(`TauCeti.innerProductContactForm`) back to `α` on its source. When `α` is a contact form on a
boundaryless manifold, such charts exist around every point, with `V = ℝⁿ`
(`TauCeti.SmoothForm.IsContactForm.exists_strictDarbouxChart`).

The Reeb vector field of the standard form is the constant field `∂_z = (0, 0, 1)`
(`TauCeti.reebVectorField_innerProductContactForm`), and a partial diffeomorphism pulling a contact
form back to `α` carries the Reeb vectors of `α` to those of that form
(`PartialDiffeomorph.mfderiv_reebVectorField_of_mpullback_eq`). Hence a strict Darboux chart carries
the Reeb vector field `R_α` to `∂_z`
(`PartialDiffeomorph.mvfderiv_reebVectorField_of_innerProductContactForm`). A Darboux chart of the
contact structure `ker α`, which pulls `dz - ⟪p, dq⟫` back only to a multiple `g α`
(`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart`), carries `R_(g α)` rather than `R_α` to
`∂_z`.

Integrating, the Reeb trajectories of `α` inside a strict Darboux chart are the vertical lines
`t ↦ (q, p, z + t)`. If `γ` is an integral curve of `R_α` on an interval `s ⊆ ℝ` whose image lies
in the source of the chart, then `chart (γ t) = chart (γ t₀) + (t - t₀) • (0, 0, 1)` for all
`t₀, t ∈ s` (`PartialDiffeomorph.apply_eq_add_smul_of_isMIntegralCurveOn_reebVectorField`).

## Main results

* `PartialDiffeomorph.mvfderiv_reebVectorField_of_innerProductContactForm`: a strict Darboux chart
  carries the Reeb vector field to `∂_z`.
* `PartialDiffeomorph.apply_eq_add_smul_of_isMIntegralCurveOn_reebVectorField`: in a strict Darboux
  chart, Reeb trajectories are vertical lines traversed at unit speed.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Section 2.5 (Darboux's theorem, in whose coordinates the Reeb vector field is `∂_z`).
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {α : SmoothForm I M ℝ 1} (chart : PartialDiffeomorph I 𝓘(ℝ, V × V × ℝ) M (V × V × ℝ) ∞)

/-- **A strict Darboux chart carries the Reeb field to `∂_z`.** Let `chart` be a partial
diffeomorphism from `M` to `V × V × ℝ` which pulls the standard contact form `dz - ⟪p, dq⟫` back to
a one-form `α` on its source. Then at every point of the source its differential carries the Reeb
vector field of `α` to `∂_z = (0, 0, 1)`. -/
theorem mvfderiv_reebVectorField_of_innerProductContactForm
    (hchart : ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
      (innerProductContactForm V).val (chart x) ![mvfderiv I chart x v] = α.val x ![v])
    {x : M} (hx : x ∈ chart.source) :
    mvfderiv I chart x (α.reebVectorField x) = ((0, 0, 1) : V × V × ℝ) := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    ← reebVectorField_innerProductContactForm V (chart x)]
  refine chart.mfderiv_reebVectorField_of_mpullback_eq (fun y hy ↦ ?_) hx
    (SmoothForm.isContactForm_iff_forall_isContactFormAt.1
      (isContactForm_innerProductContactForm V) _)
  ext v
  -- A one-form only sees the single entry `v 0` of `v`.
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.mpullback_apply_one, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply,
    hchart y hy]

/-- **Reeb trajectories are vertical lines in a strict Darboux chart.** Let `chart` be a partial
diffeomorphism from `M` to `V × V × ℝ` which pulls the standard contact form `dz - ⟪p, dq⟫` back to
a one-form `α` on its source, and let `γ` be an integral curve of the Reeb vector field of `α` on a
preconnected set `s ⊆ ℝ`, such as an interval, with `γ '' s` in the source. Then, read in the
chart, `γ` moves along the `z`-axis at unit speed: `chart (γ t) = chart (γ t₀) + (t - t₀) • ∂_z`
for `t₀, t ∈ s`. -/
theorem apply_eq_add_smul_of_isMIntegralCurveOn_reebVectorField
    (hchart : ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
      (innerProductContactForm V).val (chart x) ![mvfderiv I chart x v] = α.val x ![v])
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ α.reebVectorField s)
    (hs : IsPreconnected s) (hγs : MapsTo γ s chart.source) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) :
    chart (γ t) = chart (γ t₀) + (t - t₀) • ((0, 0, 1) : V × V × ℝ) :=
  hγ.apply_eq_add_smul_of_mvfderiv_apply_eq hs
    (fun _ hu ↦ (chart.contMDiffOn.contMDiffAt
      (chart.open_source.mem_nhds (hγs hu))).mdifferentiableAt (by simp))
    (fun _ hu ↦ mvfderiv_reebVectorField_of_innerProductContactForm chart hchart (hγs hu)) ht₀ ht

end PartialDiffeomorph
