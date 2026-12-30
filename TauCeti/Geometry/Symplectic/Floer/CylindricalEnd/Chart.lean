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

* `TauCeti.Floer.contMDiff_uncurry_of_perturbationPullback_eq`: a Hamiltonian on a manifold read
  off a component of a pulled-back perturbation along a line is as regular as the perturbation.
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
half-plane, whose derivative has components at most `ρ^{1/2}` on the two coordinate vectors. So
on the end `ds² + dt² ≤ 4 ρ |dz|²`: the metric `ρ |dz|²` of the domain is bounded below by a
constant multiple of the metric `ds² + dt²` of the cylinder. -/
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

/-- **Hamiltonians on a manifold read off a perturbation are as regular.** Let `K_s` and `K_t` be
`Cⁿ` jointly on `U × M`, and let `φ` be a `C^{n + 1}` change of coordinates which maps the line
`s = s₀` into `U`. If on that line a component of the pullback `φ^*K` is `G(t)`, then `G` is `Cⁿ`
jointly in `(t, x)`. This is the form for functions on a manifold of
`TauCeti.Floer.contDiff_uncurry_of_perturbationPullback_eq`. -/
theorem contMDiff_uncurry_of_perturbationPullback_eq {φ : ℝ × ℝ → ℝ × ℝ} {Ks Kt : ℝ × ℝ → M → ℝ}
    {G : ℝ → M → ℝ} {s₀ : ℝ} {v : ℝ × ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ (n + 1) φ)
    (hφU : ∀ t, φ (s₀, t) ∈ U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Kt) (U ×ˢ Set.univ))
    (h : ∀ t, perturbationPullback φ Ks Kt v (s₀, t) = G t) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry G) := by
  have hχ : ContDiff ℝ n fun t : ℝ ↦ ((s₀, t) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      fun q : ℝ × M ↦ (φ (s₀, q.1), q.2) :=
    (((hφ.of_le le_self_add).comp hχ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hdφ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) n fun q : ℝ × M ↦ fderiv ℝ φ (s₀, q.1) v :=
    (((hφ.fderiv_right le_rfl).clm_apply contDiff_const).comp hχ).contMDiff.comp contMDiff_fst
  have hmem (q : ℝ × M) : (φ (s₀, q.1), q.2) ∈ U ×ˢ (Set.univ : Set M) :=
    ⟨hφU q.1, Set.mem_univ _⟩
  refine (((contDiff_fst.contMDiff.comp hdφ).mul (hKs.comp_contMDiff hφ' hmem)).add
    ((contDiff_snd.contMDiff.comp hdφ).mul (hKt.comp_contMDiff hφ' hmem))).congr fun q ↦ ?_
  rw [uncurry_apply_pair, ← h, perturbationPullback_apply]
  rfl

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
regular as the components of the perturbation: the case of
`TauCeti.Floer.contMDiff_uncurry_of_perturbationPullback_eq` for the chart of an end. -/
theorem contMDiff_uncurry_of_perturbationPullback_eq {Ks Kt : ℝ × ℝ → M → ℝ} {h : ℝ → M → ℝ}
    {n : ℕ∞} {T₀ : ℝ} (hθ : IsCylindricalEndChart U ρ θ)
    (hKs : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry Kt) (z, x))
    (hKh : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v x, perturbationPullback θ Ks Kt v ζ x = h ζ.2 x * v.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) n (uncurry h) :=
  Floer.contMDiff_uncurry_of_perturbationPullback_eq (s₀ := max T₀ 1) (v := stdComplexLineImag)
    (hθ.contDiff.of_le (mod_cast le_top))
    (fun t ↦ hθ.mem _ (zero_lt_one.trans_le (le_max_right _ _)))
    (fun q hq ↦ (hKs q.1 hq.1 q.2).contMDiffWithinAt)
    (fun q hq ↦ (hKt q.1 hq.1 q.2).contMDiffWithinAt) fun t ↦ funext fun x ↦ by
      rw [hKh (max T₀ 1, t) (le_max_left _ _), stdComplexLineImag_snd, mul_one]

end IsCylindricalEndChart

end TauCeti.Floer
