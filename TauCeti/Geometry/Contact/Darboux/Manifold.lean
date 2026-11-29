/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Contact.Darboux.Strict

/-!
# Contact Darboux charts on manifolds

Let `M` be a smooth manifold with finite-dimensional real model space `E`. **The contact Darboux
theorem** states that a contact structure is locally standard: around every point of `M` there is
a chart onto an open subset of `ℝⁿ × ℝⁿ × ℝ` carrying the contact structure to the kernel of the
standard contact form `α_std = dz - Σᵢ pᵢ dqᵢ` (`TauCeti.innerProductContactForm`).

For cooriented contact forms, the strict contact Darboux theorem is proved in
`TauCeti/Geometry/Contact/Darboux/Strict.lean`
(`TauCeti.IsContactFormAt.exists_strictDarbouxChart_of_isInteriorPoint`). A contact structure need
not be the kernel of any global one-form, and need not be cooriented. For a smooth contact
distribution `ξ` (`TauCeti.IsContactDistribution`), the local defining forms of `ξ`
(`TauCeti.IsContactDistribution.exists_isContactFormAt`) together with the strict contact Darboux
theorem give contact charts (`TauCeti.IsContactDistribution.exists_darbouxChart_of_isInteriorPoint`
and `TauCeti.IsContactDistribution.exists_darbouxChart`): around every interior point there is a
smooth partial diffeomorphism to `ℝⁿ × ℝⁿ × ℝ` whose differential carries `ξ_x` onto the standard
contact hyperplane `ker α_std` at `chart x`, for every `x` in its source. When `M` has dimension
`2 n + 1`, the chart lands in `ℝⁿ × ℝⁿ × ℝ` for this prescribed `n`
(`TauCeti.IsContactDistribution.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint` and
`TauCeti.IsContactDistribution.exists_darbouxChart_of_finrank_eq`).

## Main results

* `TauCeti.IsContactDistribution.exists_darbouxChart_of_isInteriorPoint`,
  `TauCeti.IsContactDistribution.exists_darbouxChart`: contact charts for smooth contact
  distributions, with no contact form or coorientation chosen.
* `TauCeti.IsContactDistribution.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint`,
  `TauCeti.IsContactDistribution.exists_darbouxChart_of_finrank_eq`: the same, with the dimension
  `n` of the model prescribed by `dim M = 2 n + 1`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Theorem 2.5.1.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Theorem 3.5.14.
-/

public section

noncomputable section

open Set Filter Bundle Module
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A partial diffeomorphism from a manifold of dimension `2 n + 1` to `ℝᵐ × ℝᵐ × ℝ` with nonempty
source forces `m = n`: its differential at a point of the source is a linear isomorphism between
the two model spaces. -/
private theorem eq_of_finrank_eq_of_mem_source {m n : ℕ}
    (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) M
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) ∞)
    {x : M} (hx : x ∈ chart.source) (hn : finrank ℝ E = 2 * n + 1) : m = n := by
  have hL : finrank ℝ E =
      finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) :=
    ((chart.isLocalDiffeomorphAt _ _ _ hx).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv.finrank_eq
  rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_self] at hL
  omega

/-- **The contact Darboux theorem for contact structures at an interior point.** Around any
interior point `x₀` of a manifold with a smooth contact distribution `D`, there are `n` with
`dim E = 2n + 1` and a smooth partial diffeomorphism `chart` from `M` to `ℝⁿ × ℝⁿ × ℝ` with
`x₀ ∈ chart.source` and `chart x₀ = 0` whose differential at each `x ∈ chart.source` carries `D x`
onto the kernel of the standard contact form `dz - Σᵢ pᵢ dqᵢ` at `chart x`: `D x` is the inverse
image of that kernel. No contact form or coorientation of `D` is chosen. -/
theorem IsContactDistribution.exists_darbouxChart_of_isInteriorPoint
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap := by
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, hx₀U, α, hα, hαD⟩ := hD.exists_isContactFormAt (by simp) x₀
  obtain ⟨n, chart, hdim, hx₀', hsU, h0, hchart⟩ :=
    (hαD x₀ hx₀U).2.exists_strictDarbouxChart_of_isInteriorPoint hU hx₀U hα hx₀
  refine ⟨n, chart, hdim, hx₀', h0, fun x hx ↦ ?_⟩
  ext v
  rw [← (hαD x (hsU hx)).1, Submodule.mem_comap, SmoothForm.mem_kerDistribution,
    ContinuousLinearMap.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply, RoughForm.mem_ker,
    hchart x hx v]

/-- **The contact Darboux theorem for contact structures at an interior point, in dimension
`2 n + 1`.** On a manifold of dimension `2 n + 1` with a smooth contact distribution, the contact
chart at an interior point lands in `ℝⁿ × ℝⁿ × ℝ` for this `n`. -/
theorem IsContactDistribution.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap := by
  obtain ⟨m, chart, -, hx₀', h⟩ := hD.exists_darbouxChart_of_isInteriorPoint hx₀
  obtain rfl := eq_of_finrank_eq_of_mem_source chart hx₀' hn
  exact ⟨chart, hx₀', h⟩

section Boundaryless

variable [BoundarylessManifold I M]

/-- **The contact Darboux theorem for contact structures.** Around every point `x₀` of a
boundaryless manifold with a smooth contact distribution `D`, there are `n` with `dim E = 2n + 1`
and a smooth partial diffeomorphism `chart` from `M` to `ℝⁿ × ℝⁿ × ℝ` with `x₀ ∈ chart.source` and
`chart x₀ = 0` whose differential at each `x ∈ chart.source` carries `D x` onto the kernel of the
standard contact form `dz - Σᵢ pᵢ dqᵢ` at `chart x`. -/
theorem IsContactDistribution.exists_darbouxChart
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) (x₀ : M) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap :=
  hD.exists_darbouxChart_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

/-- **The contact Darboux theorem for contact structures in dimension `2 n + 1`.** On a
boundaryless manifold of dimension `2 n + 1` with a smooth contact distribution, the contact chart
lands in `ℝⁿ × ℝⁿ × ℝ` for this `n`. -/
theorem IsContactDistribution.exists_darbouxChart_of_finrank_eq
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (x₀ : M) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap :=
  hD.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint hn BoundarylessManifold.isInteriorPoint

end Boundaryless

end TauCeti
