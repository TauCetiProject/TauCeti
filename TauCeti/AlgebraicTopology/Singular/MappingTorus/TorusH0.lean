/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

/-!
# The `H₀` term of the Wang sequence for torus mapping tori

Let `T² = Fin 2 → AddCircle 1`. Its zeroth integral homology is `ℤ`
(`TauCeti.MappingTorus.torusH0Equiv`), and for every homeomorphism `φ : T² ≃ₜ T²` the Wang
connecting map `wangδ φ 0 : H₁(M_φ; ℤ) → H₀(T²; ℤ)` is surjective (`epi_wangδ_zero`). Therefore
the quotient of `H₁(M_φ; ℤ)` by the image of the fibre inclusion is `H₀(T²; ℤ) ≅ ℤ`
(`torus_fibre_quotient_equiv_H0`). This is the right-hand term of the Wang short exact sequence
`0 → coker(1 - φ_*) → H₁(M_φ; ℤ) → H��(T²; ℤ) → 0`.

## Main results

* `TauCeti.MappingTorus.torusH0Equiv`: `H₀(T²; ℤ) ≃ₗ[ℤ] ℤ`.
* `TauCeti.MappingTorus.torus_wangδ_zero_surjective`: the Wang connecting map
  `H₁(M_φ; ℤ) → H₀(T²; ℤ)` is surjective.
* `TauCeti.MappingTorus.torus_fibre_quotient_equiv_H0`:
  `H₁(M_φ; ℤ) ⧸ range(fibre inclusion) ≃ₗ[ℤ] H₀(T²; ℤ)`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

namespace TauCeti

namespace MappingTorus

/-- The two-torus `Fin 2 → AddCircle 1`, used as the fibre of the torus mapping tori. -/
abbrev TorusFiber : Type := Fin 2 → AddCircle (1 : ℝ)

/-- The zeroth integral homology of the two-torus is `ℤ`, via the augmentation
`H₀(T²; ℤ) → ℤ`, which is an isomorphism for a path-connected space. -/
def torusH0Equiv :
    ((singularChains ℤ).obj (TopCat.of TorusFiber)).homology 0 ≃ₗ[ℤ] ℤ := by
  let e := asIso (TopCat.singularHomology₀ε (TopCat.of TorusFiber) (ModuleCat.of ℤ ℤ))
  exact e.toLinearEquiv

/-- The Wang connecting map `H₁(M_φ; ℤ) → H₀(T²; ℤ)` is surjective. -/
theorem torus_wangδ_zero_surjective (φ : TorusFiber ≃ₜ TorusFiber) :
    Function.Surjective (wangδ φ (ModuleCat.of ℤ ℤ) 0).hom :=
  (ModuleCat.epi_iff_surjective _).mp (epi_wangδ_zero (φ := φ) (R := ModuleCat.of ℤ ℤ))

/-- **The quotient of `H₁(M_φ; ℤ)` by the fibre image is `H₀(T²; ℤ)`.** The range of the fibre
inclusion is the kernel of the Wang connecting map, and that map is surjective, so first
isomorphism gives `H₁(M_φ; ℤ) ⧸ range(fibre inclusion) ≃ H₀(T²; ℤ)`. -/
theorem torus_fibre_quotient_equiv_H0 (φ : TorusFiber ≃ₜ TorusFiber) :
    Nonempty
      ((((singularChains ℤ).obj (TopCat.of (MappingTorus φ))).homology 1 ⧸
          LinearMap.range
            (homologyMap (fibreInclusionChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom) ≃+
        (((singularChains ℤ).obj (TopCat.of TorusFiber)).homology 0)) := by
  let p : Submodule ℤ
      (((singularChains ℤ).obj (TopCat.of (MappingTorus φ))).homology 1) :=
    LinearMap.range (homologyMap (fibreInclusionChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom
  let g : (((singularChains ℤ).obj (TopCat.of (MappingTorus φ))).homology 1) →ₗ[ℤ]
      (((singularChains ℤ).obj (TopCat.of TorusFiber)).homology 0) :=
    (wangδ φ (ModuleCat.of ℤ ℤ) 0).hom
  have hker :
      p = LinearMap.ker g :=
    range_homologyMap_fibreInclusionChainMap φ 0
  let f :=
    Submodule.liftQ p g (by rw [hker])
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective p x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective p y
      have hxy' : g x = g y := by
        simpa [f, Submodule.liftQ_apply] using hxy
      have hmem : x - y ∈ p := by
        rw [hker]
        rw [LinearMap.mem_ker]
        rw [map_sub, hxy', sub_self]
      have hmk : (Submodule.Quotient.mk (x - y) :
          (((singularChains ℤ).obj (TopCat.of (MappingTorus φ))).homology 1) ⧸ p) = 0 :=
        (Submodule.Quotient.mk_eq_zero p).mpr hmem
      have hsub : (Submodule.Quotient.mk x :
          (((singularChains ℤ).obj (TopCat.of (MappingTorus φ))).homology 1) ⧸ p) -
            Submodule.Quotient.mk y = 0 := by
        simpa [map_sub] using hmk
      exact sub_eq_zero.mp hsub
    · intro y
      obtain ⟨x, hx⟩ := torus_wangδ_zero_surjective φ y
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      simpa [f, Submodule.liftQ_apply] using hx
  exact ⟨AddEquiv.ofBijective f.toAddMonoidHom hf⟩

end MappingTorus

end TauCeti
