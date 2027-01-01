/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

/-!
# The first homology of a torus mapping torus is infinite

Let `T² = Fin 2 → AddCircle 1` and let `φ : T² ≃ₜ T²`. The Wang connecting map
`wangδ φ 0 : H₁(M_φ; ℤ) → H₀(T²; ℤ)` is surjective (`epi_wangδ_zero`), and `H₀(T²; ℤ) ≅ ℤ`
via the augmentation. Hence `H₁(M_φ; ℤ)` admits a surjection onto `ℤ`, so it is infinite.

This is a small consequence of the Wang sequence for torus mapping tori; it does not compute the
cokernel `coker(1 - φ_*)` or the splitting of `0 → coker(1 - φ_*) → H₁(M_φ; ℤ) → ℤ → 0`.

## Main results

* `TauCeti.MappingTorus.torusH0EquivInfinite`: `H₀(T²; ℤ) ≃ₗ[ℤ] ℤ`.
* `TauCeti.MappingTorus.torusH1_surjects_int`: `H₁(M_φ; ℤ)` admits a surjection onto `ℤ`.
* `TauCeti.MappingTorus.torusH1_infinite`: `H₁(M_φ; ℤ)` is infinite.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

namespace TauCeti

namespace MappingTorus

/-- The zeroth integral homology of `T² = Fin 2 → AddCircle 1` is `ℤ`. -/
def torusH0EquivInfinite :
    ((singularChains ℤ).obj (TopCat.of (Fin 2 → AddCircle (1 : ℝ)))).homology 0 ≃ₗ[ℤ] ℤ :=
  (asIso (TopCat.singularHomology₀ε (TopCat.of (Fin 2 → AddCircle (1 : ℝ)))
    (ModuleCat.of ℤ ℤ))).toLinearEquiv

/-- The first homology of a torus mapping torus admits a surjection onto `ℤ`. -/
theorem torusH1_surjects_int
    (φ : (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ (Fin 2 → AddCircle (1 : ℝ))) :
    ∃ f : (((singularChains ℤ).obj (TopCat.of (MappingTorus φ))).homology 1) → ℤ,
      Function.Surjective f := by
  let e := torusH0EquivInfinite
  refine ⟨fun c => e ((wangδ φ (ModuleCat.of ℤ ℤ) 0).hom c), ?_⟩
  exact e.surjective.comp
    ((ModuleCat.epi_iff_surjective _).mp (epi_wangδ_zero (φ := φ) (R := ModuleCat.of ℤ ℤ)))

/-- The first homology of a torus mapping torus is infinite. -/
theorem torusH1_infinite
    (φ : (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ (Fin 2 → AddCircle (1 : ℝ))) :
    Infinite (((singularChains ℤ).obj (TopCat.of (MappingTorus φ))).homology 1) := by
  obtain ⟨f, hf⟩ := torusH1_surjects_int φ
  exact Infinite.of_surjective f hf

end MappingTorus

end TauCeti
