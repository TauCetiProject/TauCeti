/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Density.Prod

/-!
# The Riemannian density of a product

Let `M` and `N` be smooth Riemannian manifolds and give `M × N` the product metric. The Riemannian
density `ρ` of `M × N` is the product of the Riemannian densities of the factors
(`TauCeti.riemannianDensitySection_prod`), for the product of densities
`TauCeti.DensityBundle.prod`: both take the value `1` on the orthonormal basis of
`T_(x, y) (M × N)` formed by an orthonormal basis of `T_x M` followed by one of `T_y N`.

Since the Riemannian volume of `M × N` is the product of the volumes of the factors
(`TauCeti.riemannianVolume_prod`), Fubini's theorem computes the integral of the density `f ρ` on
`M × N`, for a continuous compactly supported function `f`, as an iterated integral
(`TauCeti.integralDensity_smul_riemannianDensitySection_prod`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Proposition 2.44 (the Riemannian density) and Chapter 2 (product metrics).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff TauCeti

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]

/-- **The Riemannian density of a product** is the product of the Riemannian densities of the
factors. -/
theorem riemannianDensitySection_prod (p : M × N) :
    riemannianDensitySection (I.prod J) (M × N) p =
      DensityBundle.prod (riemannianDensitySection I M p.1) (riemannianDensitySection J N p.2) := by
  have : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
  have : Fact (finrank ℝ E' = finrank ℝ E') := ⟨rfl⟩
  have : Fact (finrank ℝ (E × E') = finrank ℝ (E × E')) := ⟨rfl⟩
  let b := (stdOrthonormalBasis ℝ (TangentSpace I p.1)).reindex
    (finCongr (TauCeti.finrank_tangentSpace p.1))
  let c := (stdOrthonormalBasis ℝ (TangentSpace J p.2)).reindex
    (finCongr (TauCeti.finrank_tangentSpace p.2))
  have hw := Manifold.orthonormal_append_tangentSpaceProdEquiv_symm p finrank_prod b.orthonormal
    c.orthonormal
  let B := OrthonormalBasis.mk hw (hw.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [TauCeti.finrank_tangentSpace])).ge
  -- Both densities take the value `1` on the orthonormal basis `B`.
  refine B.toBasis.density_ext ?_
  have h := DensityBundle.prod_apply_append (x := p.1) (y := p.2)
    (riemannianDensitySection I M p.1) (riemannianDensitySection J N p.2) b c
  simp only [riemannianDensitySection_apply, riemannianDensity_apply_orthonormal, mul_one] at h ⊢
  rw [B.coe_toBasis, riemannianDensity_apply_orthonormal, OrthonormalBasis.coe_mk]
  exact h.symm

-- A smooth Riemannian metric is continuous.
local instance :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

/-- **Fubini's theorem for the Riemannian density of a product.** For a continuous compactly
supported function `f` on `M × N`, the integral of the density `f ρ`, for the Riemannian density
`ρ` of the product metric, is the iterated integral of `f` against the Riemannian volumes of the
factors. -/
theorem integralDensity_smul_riemannianDensitySection_prod {f : M × N → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    integralDensity (fun p ↦ f p • riemannianDensitySection (I.prod J) (M × N) p) =
      ∫ x, ∫ y, f (x, y) ∂riemannianVolume J N ∂riemannianVolume I M := by
  rw [← integral_riemannianVolume_eq_integralDensity_riemannianDensitySection hf hc,
    riemannianVolume_prod]
  exact integral_prod _ (hf.integrable_of_hasCompactSupport hc)

end TauCeti
