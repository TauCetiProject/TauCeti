/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialCharacter.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Prism

/-!
# The homotopy formula for differential characters

Let `F : ℝ × M → N` be a smooth map, a homotopy from `f = F (0, ·)` to `g = F (1, ·)`, and let
`Φ (x, t) = F (t, x)` be its restriction to the cylinder `M × [0, 1]`. For a differential character
`χ` on a boundaryless manifold `N`, of degree `k` in the indexing of
`TauCeti.differentialCharacters` (integral differential cohomology of degree `k + 1`),

`g^* χ - f^* χ = a (h (Φ^* curv χ))`,

where `a η` is the character `z ↦ ∫_z η mod ℤ` of a `k`-form
(`TauCeti.differentialCharacters.ofForm`) and `h = ∫₀¹ ι_(∂ₜ) · dt` is the homotopy operator of the
cylinder (`TauCeti.homotopyOperatorₗ`), with the time interval increasing
(`TauCeti.differentialCharacters.pullback_sub_pullback`). The manifold `M` may have boundary or
corners.

The proof evaluates both sides on a cycle `z` of `M`. The smooth prism operator `P` of `F` is a
chain homotopy from `f` to `g`, so `f z - g z = ∂ (P z)`, and the defining property of the curvature
gives `χ (f z) - χ (g z) = ∫_(P z) curv χ mod ℤ`. The prism formula
(`TauCeti.integrationCochain_smoothSingularChainHomotopyOfRealProd_hom_iCycles`) identifies this
integral with `-∫_z h (Φ^* curv χ)`, since the curvature is closed.

In particular, smoothly homotopic maps pull flat characters back to the same character
(`TauCeti.differentialCharacters.pullback_eq_of_curvature_eq_zero`).

## References

* J. Cheeger and J. Simons, *Differential characters and geometric invariants*, Geometry and
  Topology (College Park, 1983/84), Lecture Notes in Math. 1167, Springer, 1985, §1.
* U. Bunke, *Differential cohomology*, lecture notes, arXiv:1208.3961, Proposition 3.28 (the
  homotopy formula).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped Manifold ContDiff

namespace TauCeti

namespace differentialCharacters

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] {k : ℕ}

/-- **The homotopy formula for differential characters.** Let `F : ℝ × M → N` be a smooth map, a
homotopy from `f = F (0, ·)` to `g = F (1, ·)`, and let `Φ (x, t) = F (t, x)` be its restriction to
the cylinder `M × [0, 1]`. For a differential character `χ` on `N`, the difference of its pullbacks
along `g` and `f` is the character of the form `h (Φ^* curv χ)`, where `h` is the homotopy
operator `∫₀¹ ι_(∂ₜ) · dt`. -/
theorem pullback_sub_pullback {f g : M → N} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F) (h₀ : ∀ x, F (0, x) = f x)
    (h₁ : ∀ x, F (1, x) = g x) (χ : differentialCharacters J N k) :
    pullback hg χ - pullback hf χ = ofForm (homotopyOperatorₗ
      (SmoothForm.mpullback (fun p : M × Icc (0 : ℝ) 1 ↦ F ((p.2 : ℝ), p.1))
        (hF.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst))
        (curvature χ))) := by
  ext z
  -- On the cycle `z`, `f z - g z` is the boundary of the prism of `z` under `F`, over which the
  -- curvature integrates to `-∫_z h (Φ^* curv χ)` by the prism formula.
  have hcyc := congrArg (fun u ↦ u.hom z)
    ((hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ (ModuleCat.of ℤ ℤ)).cyclesMap_sub_eq k)
  rw [ChainComplex.prev] at hcyc
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    at hcyc
  rw [AddSubgroup.coe_sub, AddMonoidHom.sub_apply, pullback_apply, pullback_apply, ofForm_apply,
    ← neg_sub, ← map_sub, hcyc, apply_toCycles,
    integrationCochain_smoothSingularChainHomotopyOfRealProd_hom_iCycles hF h₀ h₁
      ((curvature χ).isSmoothForm.of_le (by simp))
      ((mem_closedForms _ _).mp (curvature_mem_closedForms χ))]
  simp

/-- **Homotopy invariance of flat characters.** Smoothly homotopic maps pull a differential
character of curvature zero back to the same character. -/
theorem pullback_eq_of_curvature_eq_zero {f g : M → N} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff I J ∞ g) {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F)
    (h₀ : ∀ x, F (0, x) = f x) (h₁ : ∀ x, F (1, x) = g x) {χ : differentialCharacters J N k}
    (hχ : curvature χ = 0) : pullback hg χ = pullback hf χ := by
  rw [← sub_eq_zero, pullback_sub_pullback hf hg hF h₀ h₁, hχ, map_zero, map_zero, map_zero]

end differentialCharacters

end TauCeti
