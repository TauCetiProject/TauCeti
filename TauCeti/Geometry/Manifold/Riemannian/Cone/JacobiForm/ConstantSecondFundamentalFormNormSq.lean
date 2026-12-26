/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.AmbientStability
import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Constant

/-!
# Stability of cones over links of constant `|A|²`

Let `Σ` be a closed link in the unit sphere `Sⁿ` whose second fundamental form has constant squared
norm `|A|² = c`. The lowest eigenvalue of `-Δ - |A|²` on `Σ` is then `-c`, attained by the
constants (`TauCeti.Manifold.isLeast_rayleigh_of_const`), so the criterion
`TauCeti.Manifold.Cone.exists_ambientStable_iff_linkRayleigh` becomes numerical. If `Σ` has
dimension at least `2`, so that the dimension `d = dim Σ + 1` of the cone is at least `3`, then

* the cone is stable exactly when `c ≤ ((d - 2)/2)²`;
* the cone is strictly stable with weight `|X|` exactly when `c < ((d - 2)/2)²`.

## Main results

* `TauCeti.Manifold.Cone.ambientStable_iff_of_linkSecondFundamentalFormNormSq_eq`: the numerical
  stability criterion.

## References

* O. Chodosh, *Introduction to minimal surfaces*, Proposition 26.1.
* L. Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi Analytica
  (2021), Paper No. 5, §§1.1–1.5.
-/

public section

open Bundle CovariantDerivative MeasureTheory Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]

namespace Cone

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = n + 1)] [I.Boundaryless]

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))
local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- **Stability of a cone over a closed link with `|A|²` constant.** If the second fundamental form
of the link in the unit sphere has constant squared norm `c`, the cone, of dimension `d = m + 3`, is
stable exactly when `c ≤ ((d - 2)/2)²`, and strictly stable with weight `|X|` exactly when
`c < ((d - 2)/2)²`. -/
theorem ambientStable_iff_of_linkSecondFundamentalFormNormSq_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : SmoothEmbedding I (𝓡 n) ∞ M (sphere (0 : F) 1))
    {m : ℕ} (hd : finrank ℝ E = m + 2) {c : ℝ} :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let μ := riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)
    let χ := parametrization (incl ∘ f)
    (∀ x, immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f x = c) →
      (IsAmbientStable (I := 𝓘(ℝ).prod I) ∇₀ χ μ ↔ c ≤ ((m + 1 : ℝ) / 2) ^ 2) ∧
      (IsAmbientStrictlyStable (I := 𝓘(ℝ).prod I) ∇₀ χ μ ambientRadialWeight ↔
        c < ((m + 1 : ℝ) / 2) ^ 2) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  intro μ χ hc
  obtain ⟨lam, hlam, hs, hss⟩ := exists_ambientStable_iff_linkRayleigh g f hd
  simp only [hc] at hlam
  obtain rfl := hlam.unique (isLeast_rayleigh_of_const c)
  exact ⟨hs.trans (by rw [neg_add_eq_sub, sub_nonneg]),
    hss.trans (by rw [neg_add_eq_sub, sub_pos])⟩

end Cone

end TauCeti.Manifold
