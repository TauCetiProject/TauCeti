/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.AnalyticCorner
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.ConstantCoordinates
import TauCeti.Analysis.Complex.Conformal.Strip.CornerAsymptotics
import TauCeti.Analysis.Complex.Strip.End

/-!
# Embedded bigons are regular

Let `Ω ⊆ ℂ` have analytic corners of openings `θ₁, θ₂ ∈ (0, π)` at `x` and `y`
(`TauCeti.HasAnalyticCornerAt`). Let `u` be a holomorphic parametrization of `Ω` by the open strip
`0 < Im z < 1`, continuous and injective up to the boundary lines, running from `x` to `y`, such
that `Ω` is one side of an analytic arc near each value of `u` on the boundary lines. For a Jordan
domain such a `u` exists by `TauCeti.exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier`, and
by `TauCeti.exists_eqOn_add_of_continuousOn_strip` it is unique up to real translations.

By `TauCeti.exists_eqOn_closedStrip_bounds_deriv_of_hasAnalyticCornerAt`, in
`TauCeti.Analysis.Complex.Conformal.Strip.CornerAsymptotics`, the map `u` extends holomorphically
past the boundary lines with the corner asymptotics assumed in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Bigon`. This file concludes that the extension has
an index-one frame (`TauCeti.StripSobolev.HasIndexOneFrame`), alone and together with constant
coordinates outside `closure Ω`. So every holomorphic representative of such a bigon in `ℂ`, with
analytic corners of openings in `(0, π)` and analytic sides, is regular: the linearization of the
Cauchy–Riemann equation is onto, and its kernel is the line spanned by the derivative of the strip,
by `TauCeti.StripSobolev.HasIndexOneFrame.surjective_movingCauchyRiemann` and its companions.

The curves are assumed to be straight in a holomorphic coordinate near `x` and near `y`. For a
Heegaard diagram this is a condition on the complex structure near the intersection points of the
curves.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `exists_eqOn_hasIndexOneFrame_deriv`: embedded bigons in `ℂ` with analytic corners.
* `exists_eqOn_hasIndexOneFrame_cons_ofFn`: embedded bigons with analytic corners and constant
  coordinates, in `Sym ℂ (n + 1)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §3.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3.
-/

public section

open Filter Function Set
open scoped Real Topology

namespace TauCeti.StripSobolev

variable {Ω : Set ℂ} {θ₁ θ₂ : ℝ} {x y : ℂ} {u : ℂ → ℂ} (hθ₁ : θ₁ ∈ Ioo 0 π) (hθ₂ : θ₂ ∈ Ioo 0 π)
  (hx : HasAnalyticCornerAt Ω θ₁ x) (hy : HasAnalyticCornerAt Ω θ₂ y)
  (hΩ : ∀ z : ℂ, z.im = 0 ∨ z.im = 1 → HasAnalyticCornerAt Ω π (u z))
  (huc : ContinuousOn u {z | z.im ∈ Icc 0 1}) (hud : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1})
  (hui : InjOn u {z | z.im ∈ Icc 0 1}) (huΩ : MapsTo u {z | z.im ∈ Ioo 0 1} Ω)
  (huxy : MapsTo u {z | z.im ∈ Icc 0 1} {x, y}ᶜ)
  (hux : Tendsto u (comap Complex.re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))
  (huy : Tendsto u (comap Complex.re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y))

include hθ₁ hθ₂ hx hy hΩ huc hud hui huΩ huxy hux huy

/-- **Embedded bigons are regular.** Let `Ω` have analytic corners of openings `θ₁, θ₂ ∈ (0, π)` at
`x` and `y`. Let `u` be a holomorphic injection of the open strip `0 < Im z < 1` into `Ω`,
continuous and injective on the closed strip, avoiding `x` and `y` there, which tends to `x` and `y`
at the negative and positive ends, and near each of whose values on the boundary lines `Ω` is one
side of an analytic arc. Then `u` has a holomorphic extension `v` past the boundary lines, and `v'`
is an index-one frame of `v` for the boundary conditions tangent to the curves `s ↦ v(s)` and
`s ↦ v(s + i)`. -/
theorem exists_eqOn_hasIndexOneFrame_deriv :
    ∃ ε > 0, ∃ v : ℂ → ℂ, EqOn v u {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ v (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
      HasIndexOneFrame v (fun s ↦ ℝ ∙ deriv v s) fun s ↦ ℝ ∙ deriv v (s + Complex.I) := by
  obtain ⟨ε, hε, c, hc, C, v, hvu, hv, hb⟩ :=
    exists_eqOn_closedStrip_bounds_deriv_of_hasAnalyticCornerAt
      (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]) hθ₁)
      (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]) hθ₂) hx hy hΩ huc hud hui huΩ huxy hux huy
  exact ⟨ε, hε, v, hvu, hv, hasIndexOneFrame_deriv hε hθ₁ hθ₂ hv hc (fun z hz ↦ (hb z hz).1)
    fun z hz ↦ (hb z hz).2⟩

/-- **Embedded bigons with constant coordinates are regular.** Let `u` be a holomorphic
parametrization of a bigon `Ω` as in `TauCeti.StripSobolev.exists_eqOn_hasIndexOneFrame_deriv`. Let
`q₁, …, qₙ` be distinct points outside `closure Ω`, on each of which two curves meet with
independent real directions `p₀ i` and `p₁ i`. Then `u` has a holomorphic extension `v` past the
boundary lines such that the strip `z ↦ v z ::ₛ {q₁, …, qₙ}` in `Sym ℂ (n + 1)` has an index-one
frame, for the tangent spaces of the products of the curves. -/
theorem exists_eqOn_hasIndexOneFrame_cons_ofFn {n : ℕ} {q p₀ p₁ : Fin n → ℂ} (hq : Injective q)
    (hqΩ : ∀ i, q i ∉ closure Ω) (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    ∃ ε > 0, ∃ v : ℂ → ℂ, EqOn v u {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ v (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
      HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ (n + 1) (v z ::ₛ Sym.ofFn q))
        (fun s ↦ torusTangentSpace (Fin.cons (v s) q) (Fin.cons (deriv v s) p₀))
        fun s ↦ torusTangentSpace (Fin.cons (v (s + Complex.I)) q)
          (Fin.cons (deriv v (s + Complex.I)) p₁) := by
  obtain ⟨ε, hε, c, hc, C, v, hvu, hv, hb⟩ :=
    exists_eqOn_closedStrip_bounds_deriv_of_hasAnalyticCornerAt
      (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]) hθ₁)
      (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]) hθ₂) hx hy hΩ huc hud hui huΩ huxy hux huy
  -- the closed strip is mapped into `closure Ω`, which the constant coordinates avoid
  have hcl : closure (v '' {z | z.im ∈ Icc 0 1}) ⊆ closure Ω := by
    refine closure_minimal ?_ isClosed_closure
    rw [hvu.image_eq]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzo : z.im ∈ Ioo 0 1
    · exact subset_closure (huΩ hzo)
    · exact frontier_subset_closure ((hΩ z (im_mem_Icc_sdiff_Ioo_iff.1 ⟨hz, hzo⟩)).mem_frontier
        ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  exact ⟨ε, hε, v, hvu, hv, hasIndexOneFrame_cons_ofFn hε hθ₁ hθ₂ hv hc
    (fun z hz ↦ (hb z hz).1) (fun z hz ↦ (hb z hz).2) hq (fun i hi ↦ hqΩ i (hcl hi)) hp⟩

end TauCeti.StripSobolev
