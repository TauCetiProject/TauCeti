/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.CharacterMultiplicity
public import TauCeti.NumberTheory.NumberField.Units.Log.BaseChange

/-!
# The multiplicity of a character in the units of a number field

Let `L` be a number field, `G = Aut(L/K)` for a subfield `K`, and let `k` be a field which is an
`ℝ`-algebra, for instance `ℂ`. By Dirichlet's unit theorem the logarithmic map
`k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` (`TauCeti.NumberField.Units.unitsLog`) into the permutation module of
the infinite places of `L` is `G`-equivariant and injective, with image the augmentation submodule
of vectors with coefficient sum zero (`TauCeti.NumberField.Units.range_unitsLog`).

For a nontrivial character `χ : G →* kˣ`, every `χ`-eigenvector of `k[S_∞(L)]` has coefficient sum
zero, so the logarithmic map identifies the `χ`-eigenspaces of `k ⊗[ℤ] (𝓞 L)ˣ` and of
`k[S_∞(L)]` (`TauCeti.NumberField.Units.unitsLogCharEquiv`). For a Galois extension `L/F`
and a nontrivial character `χ` of `Gal(L/F)` that is odd, in the sense that it is not trivial on
the stabilizer of any infinite place of `L` above a real place of `F`, the multiplicity of `χ` in
`k ⊗[ℤ] (𝓞 L)ˣ` is therefore the number `r₂(F)` of complex places of `F`
(`TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces`). The
hypothesis concerns the actual stabilizers, so no assumption on the roots of unity in the Galois
closure of `F` is needed.

## Main definitions

* `TauCeti.NumberField.Units.unitsLogCharEquiv`: for a nontrivial character `χ`, the
  isomorphism of `χ`-eigenspaces induced by the logarithmic map.

## Main results

* `TauCeti.NumberField.Units.finrank_charEigenspace_units`: for a nontrivial
  character, the multiplicity in the units is the multiplicity in the permutation module of the
  infinite places.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces`: the
  multiplicity of a nontrivial odd character in the units is `r₂(F)`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Proposition 2.12.
-/

public noncomputable section

open Module MonoidAlgebra NumberField NumberField.InfinitePlace Representation TensorProduct

namespace TauCeti.NumberField.Units

variable {K L k : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [Field k] [Algebra ℝ k]

/-- For a nontrivial character, the logarithmic map is bijective on eigenspaces: it is injective,
and every eigenvector of `k[S_∞(L)]` lies in its image, the augmentation submodule. -/
private theorem bijective_charEigenspaceMap_unitsLog (χ : (L ≃ₐ[K] L) →* kˣ)
    (hχ : χ ≠ 1) : Function.Bijective ((unitsLog K L k).charEigenspaceMap χ) := by
  refine ⟨IntertwiningMap.charEigenspaceMap_injective χ unitsLog_injective, fun v ↦ ?_⟩
  obtain ⟨x, hx⟩ : (v : k[InfinitePlace L]) ∈
      LinearMap.range (unitsLog K L k).toLinearMap := by
    rw [range_unitsLog]
    exact charEigenspace_ofMulAction_le_augmentationSubrepresentation χ hχ v.property
  rw [IntertwiningMap.toLinearMap_apply] at hx
  -- the preimage `x` of `v` is an eigenvector, by injectivity and equivariance
  refine ⟨⟨x, (mem_charEigenspace_iff _ χ).2 fun g ↦ unitsLog_injective (K := K) ?_⟩,
    Subtype.ext ((IntertwiningMap.coe_charEigenspaceMap_apply _ _ _).trans hx)⟩
  rw [(unitsLog K L k).isIntertwining, map_smul, hx]
  exact (mem_charEigenspace_iff _ χ).1 v.property g

/-- **The units and the infinite places have the same eigenspaces for a nontrivial character.**
For a field `k` which is an `ℝ`-algebra and a nontrivial character `χ : Aut(L/K) →* kˣ`, the
logarithmic map restricts to an isomorphism from the `χ`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ` onto the
`χ`-eigenspace of the permutation module `k[S_∞(L)]` of the infinite places of `L`
(`TauCeti.NumberField.Units.coe_unitsLogCharEquiv_apply`). -/
def unitsLogCharEquiv (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ ≃ₗ[k]
      (ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ :=
  LinearEquiv.ofBijective _ (bijective_charEigenspaceMap_unitsLog χ hχ)

/-- The isomorphism of eigenspaces is the restriction of the logarithmic map. -/
@[simp]
theorem coe_unitsLogCharEquiv_apply (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1)
    (u : ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) :
    (unitsLogCharEquiv χ hχ u : k[InfinitePlace L]) = unitsLog K L k u := by
  rw [unitsLogCharEquiv, LinearEquiv.ofBijective_apply,
    IntertwiningMap.coe_charEigenspaceMap_apply]

/-- **The multiplicity of a nontrivial character in the units** of a number field `L` equals its
multiplicity in the permutation module `k[S_∞(L)]` of the infinite places of `L`, over any field
`k` which is an `ℝ`-algebra. -/
theorem finrank_charEigenspace_units (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) :=
  (unitsLogCharEquiv χ hχ).finrank_eq

/-- **The multiplicity of an odd character in the units is `r₂(F)`.** Let `L/F` be a finite
Galois extension of number fields and `k` a field which is an `ℝ`-algebra, such as `ℂ`. Let `χ` be
a nontrivial character of `Gal(L/F)` with values in `k` that is not trivial on the stabilizer of
any infinite place of `L` above a real place of `F`. Then the `χ`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ`
has dimension the number `r₂(F)` of complex places of `F`. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces {F : Type*} [Field F]
    [NumberField F] [Algebra F L] [IsGalois F L] {χ : Gal(L/F) →* kˣ} (hχ : χ ≠ 1)
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ MulAction.stabilizer Gal(L/F) w ≤ χ.ker) :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      nrComplexPlaces F := by
  rw [finrank_charEigenspace_units χ hχ,
    finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces hodd]

end TauCeti.NumberField.Units
