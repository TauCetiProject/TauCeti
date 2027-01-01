/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.ConstantTerm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.UniformGrowth.Basic
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.ConstantTerm

/-!
# Constant terms on Levi subgroups of functions of uniform moderate growth

Let `G` be a smooth affine group over a number field `K`, let `P` be a closed subgroup of `G`, for
instance a parabolic subgroup, and let `M → G` be a homomorphism whose image lies in `P`, for
instance the inclusion of a Levi subgroup of `P`. Suppose that `M → G` maps the chosen maximal
compact subgroup of `M(K_w)` into that of `G(K_w)` for every infinite place `w`. The latter can be
chosen so (`TauCeti.AdelicPoints.AutomorphicData.exists_forall_le_compactSubgroup`). If a function
`f` on `[G] = G(K) \ G(𝔸_K)` is smooth, finite under the maximal compact subgroup at infinity and of
uniform moderate growth, so is the restriction of its constant term `f_P` to `M(𝔸_K)`
(`TauCeti.AdelicPoints.restrictedConstantTerm`), as a function on `[M] = M(K) \ M(𝔸_K)`. This gives
the map `𝒯([G]) → 𝒯([M])` by which questions on `[G]` are reduced to Levi subgroups, by induction on
the semisimple rank.

No finiteness under the centre of the enveloping algebra is involved. That the restriction of the
constant term of an automorphic form is again finite under the centre of the enveloping algebra for
`M` is a theorem of Harish-Chandra and is not proved here.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.uniformModerateGrowthConstantTerm`: the map
  `𝒯([G]) → 𝒯([M])` induced by `f ↦ f_P|_{M(𝔸_K)}`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.restrictedConstantTerm_mem_uniformModerateGrowth`:
  preservation of uniform moderate growth.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.10.
-/

public section

noncomputable section

open NumberField
open scoped NumberField.InfinitePlace.Completion

universe u

namespace TauCeti.AdelicPoints.AutomorphicData

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G] {L : Type u} [CommRing L] [HopfAlgebra K L] [Algebra.Smooth K L]
  {P : HopfIdeal K G} {φ : G →ₐc[K] L} {d : AutomorphicData K G} {d₁ : AutomorphicData K L}
  {f : adelicSmoothFunctions.leftInvariant (infinitePointsModel K G)
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G)}

/-- **Constant terms of functions of uniform moderate growth on Levi subgroups.** Let `M → G` be a
homomorphism with image in `P` which maps the maximal compact subgroup of `M(K_w)` into that of
`G(K_w)` for every infinite place `w`. If `f` lies in `𝒯([G])`, then the restriction of `f_P` to
`M(𝔸_K)` lies in `𝒯([M])`. -/
theorem restrictedConstantTerm_mem_uniformModerateGrowth (hφ : ∀ h ∈ P, φ h = 0)
    (hK : ∀ w, (d₁.compactSubgroup w).map (BialgHom.mapDomain φ) ≤ d.compactSubgroup w)
    (hf : f.val ∈ d.uniformModerateGrowth) :
    restrictedConstantTerm P φ f ∈ d₁.uniformModerateGrowth := by
  obtain ⟨hfK, hf⟩ := mem_uniformModerateGrowth.1 hf
  rw [← coe_groupHeight] at hf
  rw [restrictedConstantTerm_def]
  refine comapSmoothFunctions_mem_uniformModerateGrowth_of_forall_diagonal_mem hK
    (infinitePlacesFiniteContinuousMulEquiv_diagonal_mapDomain_mem_sup hφ)
    (adelicSmoothFunctions.mem_kFiniteUniformModerateGrowth.2
      ⟨adelicSmoothFunctions.isGFinite_constantTerm _ hfK, ?_⟩)
  rw [← coe_groupHeight]
  exact adelicSmoothFunctions.constantTerm_mem_uniformModerateGrowth hf

variable (d d₁ P φ) in
/-- **The constant term `𝒯([G]) → 𝒯([M])`**, `f ↦ f_P|_{M(𝔸_K)}`, for a homomorphism `M → G` with
image in `P` which maps the chosen maximal compact subgroups of `M` at infinity into those of `G`,
for instance the inclusion of a Levi subgroup of a parabolic subgroup `P`. -/
def uniformModerateGrowthConstantTerm (hφ : ∀ h ∈ P, φ h = 0)
    (hK : ∀ w, (d₁.compactSubgroup w).map (BialgHom.mapDomain φ) ≤ d.compactSubgroup w) :
    d.uniformModerateGrowth →ₗ[ℂ] d₁.uniformModerateGrowth :=
  ((restrictedConstantTerm P φ).comp
    (Submodule.inclusion fun _ ↦ mem_leftInvariant_of_mem_uniformModerateGrowth)).codRestrict _
      fun f ↦ restrictedConstantTerm_mem_uniformModerateGrowth hφ hK f.property

@[simp]
theorem coe_uniformModerateGrowthConstantTerm_apply (hφ : ∀ h ∈ P, φ h = 0)
    (hK : ∀ w, (d₁.compactSubgroup w).map (BialgHom.mapDomain φ) ≤ d.compactSubgroup w)
    (f : d.uniformModerateGrowth) :
    (uniformModerateGrowthConstantTerm P φ d d₁ hφ hK f : smoothFunctions K L) =
      restrictedConstantTerm P φ
        ⟨f, mem_leftInvariant_of_mem_uniformModerateGrowth f.property⟩ :=
  (rfl)

end TauCeti.AdelicPoints.AutomorphicData
