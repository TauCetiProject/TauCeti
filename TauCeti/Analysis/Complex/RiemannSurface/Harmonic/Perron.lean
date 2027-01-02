/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
import TauCeti.Analysis.PDE.Perron.Basic

/-!
# Perron's method on Riemann surfaces

Let `Ω` be an open subset of a Riemann surface `X` and let `F` be a family of functions
subharmonic on `Ω` (`TauCeti.RiemannSurface.SubharmonicOn`). Suppose that `F` is closed under
pointwise maxima, that it is bounded above at each point of `Ω`, and that it is closed under
harmonic lifting on coordinate discs: for every member `v`, every chart `e` of the atlas and every
closed disc `closedBall c r` of positive radius in the part of `e.target` lying over `Ω`, the family
contains a function harmonic on the coordinate disc `e.symm '' ball c r` and equal to `v` on the
rest of `Ω`. Then the pointwise supremum of `F` is harmonic on `Ω`
(`TauCeti.RiemannSurface.harmonicOnNhd_sSup_of_forall_exists_harmonicOnNhd`).

This is the surface form of Perron's theorem. Harmonicity is a local property, so it suffices to
prove it in the preferred chart `e` at each point of `Ω`. There the representatives `v ∘ e.symm`
of the members of `F` form a family of planar subharmonic functions on the open set
`e.target ∩ e.symm ⁻¹' Ω`, with the same closure properties, and Perron's theorem for planar
families (`TauCeti.harmonicOnNhd_sSup_of_forall_exists_harmonicOnNhd_ball`) makes its supremum
harmonic there.

No connectedness, compactness or countability of `X` is needed, and `F` may be empty, in which
case the supremum is the junk value `sSup ∅ = 0`. The harmonic lifting of `v` on a coordinate disc
is determined by `v`: it is continuous on `Ω`, so on the closed disc it solves the Dirichlet
problem with the boundary values of `v`, whose solution is unique by the maximum principle.

## Main results

* `TauCeti.RiemannSurface.harmonicOnNhd_sSup_of_forall_exists_harmonicOnNhd`: **Perron's theorem
  on Riemann surfaces**.

## References

* O. Perron, *Eine neue Behandlung der ersten Randwertaufgabe für Δu = 0*, Math. Z. 18 (1923).
* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*, arXiv:2008.12189v2,
  Theorem 6 and Appendix A (the surface Perron theorem).
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §22, Theorem 22.4 (Perron families on Riemann surfaces).
* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 6, Section 4.2 (Perron families).
-/

public section

open IsManifold Metric Set

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **Perron's theorem on Riemann surfaces.** Let `F` be a family of functions subharmonic on the
open subset `Ω` of a Riemann surface, closed under pointwise maxima and bounded above at each point
of `Ω`. Suppose that for every member `v` of `F`, every chart `e` of the atlas and every closed
disc `closedBall c r` of positive radius in `e.target ∩ e.symm ⁻¹' Ω`, the family contains a
function harmonic on the coordinate disc `e.symm '' ball c r` and equal to `v` on the rest of `Ω`:
the harmonic lifting of `v` on the disc. Then the pointwise supremum of `F` is harmonic on `Ω`. -/
theorem harmonicOnNhd_sSup_of_forall_exists_harmonicOnNhd {F : Set (X → ℝ)} {Ω : Set X}
    (hΩ : IsOpen Ω) (hsub : ∀ v ∈ F, SubharmonicOn v Ω) (hsup : ∀ v ∈ F, ∀ w ∈ F, v ⊔ w ∈ F)
    (hlift : ∀ v ∈ F, ∀ e ∈ atlas ℂ X, ∀ c r, 0 < r → closedBall c r ⊆ e.target ∩ e.symm ⁻¹' Ω →
      ∃ w ∈ F, HarmonicOnNhd w (e.symm '' ball c r) ∧ EqOn w v (Ω \ e.symm '' ball c r))
    (hbdd : ∀ x ∈ Ω, BddAbove ((fun v ↦ v x) '' F)) :
    HarmonicOnNhd (fun x ↦ sSup ((fun v ↦ v x) '' F)) Ω := by
  refine harmonicOnNhd_def.2 fun x hx ↦ ?_
  set e := chartAt ℂ x
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  -- The representatives of the members of `F` in the chart `e`.
  set G := (fun v : X → ℝ ↦ v ∘ e.symm) '' F
  have hsupG : (fun z ↦ sSup ((fun w : ℂ → ℝ ↦ w z) '' G)) =
      (fun x ↦ sSup ((fun v : X → ℝ ↦ v x) '' F)) ∘ e.symm := by
    ext z
    simp only [G, image_image, Function.comp_apply]
  have hG := harmonicOnNhd_sSup_of_forall_exists_harmonicOnNhd_ball
    (e.isOpen_inter_preimage_symm hΩ) (Ω := e.target ∩ e.symm ⁻¹' Ω) (F := G)
    (forall_mem_image.2 fun v hv ↦ (hsub v hv).comp_symm he)
    (forall_mem_image.2 fun v hv ↦ forall_mem_image.2 fun w hw ↦ ⟨v ⊔ w, hsup v hv w hw, rfl⟩)
    (forall_mem_image.2 fun v hv c r hr hcr ↦ ?_)
    fun z hz ↦ by simpa only [G, image_image, Function.comp_apply] using hbdd _ hz.2
  · rw [hsupG] at hG
    have hex : e x ∈ e.target ∩ e.symm ⁻¹' Ω :=
      ⟨e.map_source (mem_chart_source ℂ x), by simpa [e, e.left_inv (mem_chart_source ℂ x)]⟩
    exact harmonicAt_def.2 (hG _ hex)
  -- The harmonic lifting of `v` on the coordinate disc, read in the chart.
  obtain ⟨w, hwF, hw, hwv⟩ := hlift v hv e (chart_mem_atlas ℂ x) c r hr hcr
  refine ⟨w ∘ e.symm, mem_image_of_mem _ hwF, fun z hz ↦ ?_, fun z hz ↦ hwv ⟨hz.1.2, ?_⟩⟩
  · have hzt : z ∈ e.target := (hcr (ball_subset_closedBall hz)).1
    exact hw.comp_symm he z ⟨hzt, mem_image_of_mem _ hz⟩
  · rintro ⟨z', hz', hzz'⟩
    exact hz.2 (e.symm.injOn (hcr (ball_subset_closedBall hz')).1 hz.1.1 hzz' ▸ hz')

end TauCeti.RiemannSurface
