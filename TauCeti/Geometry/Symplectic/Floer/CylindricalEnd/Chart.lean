/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pullback
public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Charts of cylindrical ends of a domain in the plane

A cylindrical end of an open set `U` of the plane with a conformal weight `ρ` is parametrised by a
smooth map `θ` of the half-cylinder `s > 0` into `U`, with local right inverses whose derivatives
are bounded for the weight (`TauCeti.Floer.IsCylindricalEndChart`). The ends of the pair of pants
`ℂ ∖ {0, 1}` and of the plane `ℂ`, with their cylindrical weights, are examples.

## Main definitions

* `TauCeti.Floer.IsCylindricalEndChart`: parametrisations of cylindrical ends of `U`.

## Main results

* `TauCeti.Floer.IsCylindricalEndChart.contMDiff_comp`: a `Cⁿ` map on `U × M` is `Cⁿ` read at a
  fixed height of an end.
* `TauCeti.Floer.IsCylindricalEndChart.contMDiff_uncurry_of_perturbationPullback_eq`: where a `Cⁿ`
  perturbation is `h(t) dt` on an end, the Hamiltonian `h` is `Cⁿ`.
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {θ : ℝ × ℝ → ℝ × ℝ}

/-- **Parametrisations of a cylindrical end.** A smooth map `θ` of the cylinder coordinates `(s, t)`
into the plane parametrises an end of the domain `U` with the weight `ρ` if it maps the half-plane
`s > 0` into `U` and has a differentiable local right inverse near the image of every point of the
half-plane, whose derivative has components at most `ρ^{1/2}` on the two coordinate vectors: the
metric `ρ |dz|²` of the domain is bounded below on the end by the metric `ds² + dt²` of the
cylinder. -/
structure IsCylindricalEndChart (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The parametrisation is smooth. -/
  contDiff : ContDiff ℝ ∞ θ
  /-- The half-plane `s > 0` is mapped into the domain. -/
  mem : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → θ ζ ∈ U
  /-- There are local right inverses whose derivatives are bounded for the weight. -/
  exists_localInverse : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ (θ ζ) = ζ ∧
    (∀ᶠ w in 𝓝 (θ ζ), θ (ψ w) = w) ∧ ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt ψ L (θ ζ) ∧
      ∀ e ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
        |(√(ρ (θ ζ)))⁻¹ * (L e).1| ≤ 1 ∧ |(√(ρ (θ ζ)))⁻¹ * (L e).2| ≤ 1

namespace IsCylindricalEndChart

/-- A regular function on `U × M`, read at a fixed height of an end, is a regular function of the
angle and the point of `M`. -/
theorem contMDiff_comp {EN GN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace GN] {IN : ModelWithCorners ℝ EN GN} [TopologicalSpace N] [ChartedSpace GN N]
    {n : ℕ∞} {f : (ℝ × ℝ) × M → N} (hθ : IsCylindricalEndChart U ρ θ)
    (hf : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) IN n f (z, x)) {s : ℝ} (hs : 0 < s) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) IN n fun p : ℝ × M ↦ f (θ (s, p.1), p.2) := fun p ↦
  (hf _ (hθ.mem (s, p.1) hs) p.2).comp p
    (((((hθ.contDiff.of_le (mod_cast le_top)).comp
      (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) p)

/-- Where the perturbation is `h(t) dt` beyond some height of an end, the Hamiltonian `h` is as
regular as the components of the perturbation. This is the form for functions on a manifold, and
the chart of an end, of `TauCeti.Floer.contDiff_uncurry_of_perturbationPullback_eq`. -/
theorem contMDiff_uncurry_of_perturbationPullback_eq {Ks Kt : ℝ × ℝ → M → ℝ} {h : ℝ → M → ℝ}
    {n : ℕ∞} {T₀ : ℝ} (hθ : IsCylindricalEndChart U ρ θ)
    (hKs : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Kt) (z, x))
    (hKh : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v x, perturbationPullback θ Ks Kt v ζ x = h ζ.2 x * v.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry h) := by
  have hs : 0 < max T₀ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) n
      fun p : ℝ × M ↦ fderiv ℝ θ (max T₀ 1, p.1) stdComplexLineImag :=
    ((((hθ.contDiff.fderiv_right (m := n) (mod_cast le_top)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const).contMDiff.comp contMDiff_fst)
  refine (((contDiff_fst.contMDiff.comp hv).mul (hθ.contMDiff_comp hKs hs)).add
    ((contDiff_snd.contMDiff.comp hv).mul (hθ.contMDiff_comp hKt hs))).congr fun p ↦ ?_
  have := hKh (max T₀ 1, p.1) (le_max_left _ _) stdComplexLineImag p.2
  rw [perturbationPullback_apply, stdComplexLineImag_snd, mul_one] at this
  exact this.symm

end IsCylindricalEndChart

end TauCeti.Floer
