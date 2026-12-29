/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Harmonic
public import TauCeti.Analysis.SierpinskiGasket.Symmetry.Basic
import TauCeti.Analysis.SierpinskiGasket.Dirichlet

/-!
# Symmetries of harmonic functions on the Sierpiński gasket

Let `σ` be an affine map of the plane that permutes the three corners, `σ pᵢ = p_(π i)`. Since the
`(2/5, 2/5, 1/5)` rule treats the corners alike, `f ∘ σ` is harmonic when `f` is
(`IsHarmonic.comp_affineMap`). A harmonic function that is continuous on the gasket is determined
there by its corner values, so for such functions a symmetry of the corner values is a symmetry of
the function on the gasket (`IsHarmonic.eqOn_comp_affineMap_iff`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755.
-/

public section

open Set

namespace TauCeti.SierpinskiGasket

variable {σ : Plane →ᵃ[ℝ] Plane} {π : Equiv.Perm (Fin 3)}

/-- **Harmonicity is invariant under the symmetries of the gasket.** If `f` is harmonic and `σ` is
an affine map permuting the corners, then `f ∘ σ` is harmonic. -/
theorem IsHarmonic.comp_affineMap {f : Plane → ℝ} (hf : IsHarmonic f)
    (hσ : ∀ i, σ (corner i) = corner (π i)) : IsHarmonic (f ∘ σ) := by
  rw [isHarmonic_iff_followsRule, followsRule_iff]
  intro w i
  -- The midpoint is a corner of the cell `F_(i+1)`; use the symmetric form of the rule there.
  have h := congrFun (((isHarmonic_iff_followsRule.1 hf).comp_wordMap
    (w.map π)).comp_cellMap_comp_corner (π (i + 1))) (π (i + 2))
  have hne : π (i + 2) ≠ π (i + 1) := π.injective.ne (by simp)
  rw [ruleMatrix_mulVec_apply, ite_eq_right hne, ← Equiv.sum_comp π] at h
  simp only [Function.comp_apply, cellMap_apply] at h
  simp only [Function.comp_apply, map_wordMap_of_corner hσ, σ.map_midpoint, hσ]
  rw [h, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- **Symmetries of harmonic functions are symmetries of their corner values.** Let `f` and `g` be
harmonic and continuous on the gasket `K`, and let `σ` be an affine map permuting the corners by
`π`. Then `f ∘ σ = g` on `K` exactly when `f(p_(π i)) = g(pᵢ)` at every corner. -/
theorem IsHarmonic.eqOn_comp_affineMap_iff {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    {f g : Plane → ℝ} (hf : IsHarmonic f) (hg : IsHarmonic g) (hfK : ContinuousOn f K)
    (hgK : ContinuousOn g K) (hσ : ∀ i, σ (corner i) = corner (π i)) :
    EqOn (f ∘ σ) g K ↔ ∀ i, f (corner (π i)) = g (corner i) := by
  refine ⟨fun h i ↦ hσ i ▸ h (corner_mem_of_isAttractor hK i), fun h ↦ ?_⟩
  exact (hf.comp_affineMap hσ).eqOn_of_isAttractor hK hg
    (hfK.comp σ.continuous_of_finiteDimensional.continuousOn
      (mapsTo_iff_image_subset.2 (image_eq_of_isAttractor_of_corner hK hσ).subset)) hgK
    fun i ↦ by rw [Function.comp_apply, hσ, h]

end TauCeti.SierpinskiGasket
