/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Archimedean.Absolute
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois

/-!
# The local Weil maps at the infinite places and the absolute Galois group

Let `K` be a number field with separable closure `Kˢ`, and let `τ : Kˢ → ℂ` be a complex embedding.
This file describes the composites of the local Weil maps of `τ` with the homomorphism
`W_K → Gal(Kᵃˡᵍ/K)`.

* The composite `W_ℂ → W_K → Gal(Kᵃˡᵍ/K)` is trivial.
* If `τ` is real on `K`, then the composite `W_ℝ → W_K → Gal(Kᵃˡᵍ/K)` factors through the projection
  `W_ℝ → Gal(ℂ/ℝ)`. The resulting homomorphism `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` is the decomposition map
  at the real place of `τ`: an automorphism of `ℂ` over `ℝ` is mapped to the automorphism that it
  induces on `Kˢ` through `τ`. It is injective.

## Main definitions

* `TauCeti.ClassFieldTheory.realDecompositionMap hτ`: the homomorphism
  `Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` of a complex embedding `τ` of `Kˢ` that is real on `K`.

## Main results

* `TauCeti.ClassFieldTheory.globalWeilToAbsoluteGaloisGroup_globalRealWeilMap`: the local Weil map
  at a real place lies over the decomposition map.
* `TauCeti.ClassFieldTheory.apply_realDecompositionMap`: the characterization of the decomposition
  map by `τ`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open NumberField NumberField.ComplexEmbedding

namespace TauCeti.ClassFieldTheory

open WeilGroupReal

variable {K : Type} [Field K] [NumberField K] {τ : SeparableClosure K →+* ℂ}

/-- The local Weil map of a complex embedding has trivial image in the absolute Galois group. -/
@[simp]
theorem globalWeilToAbsoluteGaloisGroup_globalComplexWeilMap (τ : SeparableClosure K →+* ℂ)
    (z : WeilGroupComplex) : globalWeilToAbsoluteGaloisGroup K (globalComplexWeilMap τ z) = 1 := by
  rw [globalWeilToAbsoluteGaloisGroup_apply, globalWeilToAbsolute_globalComplexWeilMap, map_one]

variable (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K (SeparableClosure K))))

/-- The subgroup `ℂˣ` of `W_ℝ` has trivial image in the absolute Galois group of `K`. -/
private theorem ker_toGalois_le_ker : (toGalois : WeilGroupReal →* Gal(ℂ/ℝ)).ker ≤
    ((globalWeilToAbsoluteGaloisGroup K : GlobalWeilGroup K →* Field.absoluteGaloisGroup K).comp
      (globalRealWeilMap hτ : WeilGroupReal →* GlobalWeilGroup K)).ker := fun x hx ↦ by
  obtain ⟨z, rfl⟩ := toGalois_eq_one_iff.1 hx
  simp [MonoidHom.mem_ker]

/-- **The decomposition map at a real place** of a number field `K`: the homomorphism
`Gal(ℂ/ℝ) → Gal(Kᵃˡᵍ/K)` of a complex embedding `τ` of `Kˢ` that is real on `K`. It maps an
automorphism of `ℂ` to the automorphism that it induces through `τ`
(`TauCeti.ClassFieldTheory.apply_realDecompositionMap`). -/
def realDecompositionMap : Gal(ℂ/ℝ) →* Field.absoluteGaloisGroup K :=
  (toGalois : WeilGroupReal →* Gal(ℂ/ℝ)).liftOfSurjective toGalois_surjective
    ⟨_, ker_toGalois_le_ker hτ⟩

/-- **The local Weil map at a real place lies over the decomposition map.** -/
@[simp]
theorem globalWeilToAbsoluteGaloisGroup_globalRealWeilMap (x : WeilGroupReal) :
    globalWeilToAbsoluteGaloisGroup K (globalRealWeilMap hτ x) =
      realDecompositionMap hτ (toGalois x) :=
  (MonoidHom.liftOfRightInverse_comp_apply (toGalois : WeilGroupReal →* Gal(ℂ/ℝ)) _
    (Function.rightInverse_surjInv toGalois_surjective) ⟨_, ker_toGalois_le_ker hτ⟩ x).symm

/-- **The characterization of the decomposition map**: the embedding `τ` intertwines the image of
`σ` in the absolute Galois group of `K` with `σ`. -/
@[simp]
theorem apply_realDecompositionMap (σ : Gal(ℂ/ℝ)) (y : SeparableClosure K) :
    τ (absoluteGaloisGroupRestrictEquiv K (realDecompositionMap hτ σ) y) = σ (τ y) := by
  obtain ⟨x, rfl⟩ := toGalois_surjective σ
  rw [← globalWeilToAbsoluteGaloisGroup_globalRealWeilMap,
    absoluteGaloisGroupRestrictEquiv_globalWeilToAbsoluteGaloisGroup,
    apply_globalWeilToAbsolute_globalRealWeilMap]

/-- The decomposition map at a real place is injective. -/
theorem realDecompositionMap_injective : Function.Injective (realDecompositionMap hτ) := by
  refine (injective_iff_map_eq_one _).2 fun σ hσ ↦ ?_
  obtain ⟨x, rfl⟩ := toGalois_surjective σ
  rw [toGalois_eq_one_iff, ← globalWeilToAbsolute_globalRealWeilMap_eq_one_iff hτ,
    ← absoluteGaloisGroupRestrictEquiv_globalWeilToAbsoluteGaloisGroup,
    globalWeilToAbsoluteGaloisGroup_globalRealWeilMap, hσ, map_one]

end TauCeti.ClassFieldTheory
