/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# The local index and the local degree on local cohomology

Let `F` be a real normed space of dimension `n + 1` with an orientation `ω`, and let `f : F → F`
be a continuous map with `f 0 = 0` and no other zero. Then `f` is a map of pairs
`(F, F ∖ {0}) ⟶ (F, F ∖ {0})`, and it acts on `Hⁿ⁺¹(F, F ∖ {0}; ℤ) ≅ ℤ` by multiplication by its
local index at `0`: it pulls the generator selected by `ω` back to the local index times that
generator (`Orientation.singularCohomologyMap_localCohomologyClass_eq_localIndex_smul`). The local
index is computed for any homological orientation of `F` selecting `ω` at the origin, on source
and target alike.

This is the cohomological form of the defining property of the local index, which is stated in
local homology (`TauCeti.HomologicalOrientation.localIndex_eq_iff_of_preimage_subset`): a class of
`Hⁿ⁺¹(F, F ∖ {0}; ℤ)` is determined by its pairing with the local orientation selected by `ω`
(`Orientation.localCohomology_ext`), and by naturality of the Kronecker pairing the pull-back of
the generator pairs with that local orientation as the generator pairs with its image under `f`.
It computes pull-backs of Thom classes along sections read in local coordinates; for instance the
power map `z ↦ z ^ m` of `ℂ` multiplies the generator by `m`
(`TauCeti.singularCohomologyMap_pow_localCohomologyClass`).

The same naturality computes the local degree of a map `f : M → F` from an oriented manifold of
dimension `n + 1` whose zero set is compact, not necessarily a point: the pull-back of the generator
along `f : (M, M ∖ f⁻¹(0)) ⟶ (F, F ∖ {0})` pairs with the fundamental class `[M]_{f⁻¹(0)}` of `M`
along the zero set to the local degree of `f` at the origin
(`Orientation.kronecker_singularCohomologyMap_localCohomologyClass_fundamentalClassOn`).

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VIII, §4 (local indices).
* A. Hatcher, *Algebraic Topology*, Sections 3.1 and 3.3 (universal coefficients and local
  orientations).
-/

public section

noncomputable section

open CategoryTheory Module Set TauCeti

namespace Orientation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- **A map of `(F, F ∖ {0})` acts on local cohomology by its local index.** Let `f : F → F` be a
continuous map vanishing at the origin and nowhere else, and let `oF` be a homological orientation
of `F` selecting the orientation `ω` at the origin. Then `f`, as a map of pairs
`(F, F ∖ {0}) ⟶ (F, F ∖ {0})`, pulls the generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω` back to
the local index of `f` at the origin times that generator. -/
theorem singularCohomologyMap_localCohomologyClass_eq_localIndex_smul
    (ω : Orientation ℝ F (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
    (oF : HomologicalOrientation F F (n + 1)) (hoF : oF 0 = ω.localOrientation hF)
    (f : C(F, F)) (hf₀ : f 0 = 0) (hf : f ⁻¹' {0} ⊆ {0}) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of F) (Y := TopCat.of F) (B := {0}ᶜ) (B' := {0}ᶜ)
          (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf))) (n + 1)
        (ω.localCohomologyClass hF) =
      oF.localIndex oF f 0 • ω.localCohomologyClass hF := by
  -- The defining property of the local index, in local homology at the origin.
  have hindex := (oF.localIndex_eq_iff_of_preimage_subset oF hF f hf₀ hf).1 rfl
  rw [hoF] at hindex
  refine ω.localCohomology_ext hF ?_
  rw [TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← localHomologyMap_def _ _ hf, hindex, map_zsmul, map_zsmul, ModuleCat.hom_zsmul,
    LinearMap.smul_apply]

/-- **The local degree as a Kronecker pairing.** Let `M` be a manifold of dimension `n + 1` with
homological orientation `o`, let `F` be a real normed space of dimension `n + 1` with an orientation
`ω`, and let `oF` be a homological orientation of `F` selecting `ω` at the origin. A continuous map
`f : M → F` whose zero set `f⁻¹(0)` is compact is a map of pairs `(M, M ∖ f⁻¹(0)) ⟶ (F, F ∖ {0})`.
The pull-back along it of the generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω` pairs with the
fundamental class `[M]_{f⁻¹(0)}` of `M` along the zero set to the local degree of `f` at the
origin. -/
theorem kronecker_singularCohomologyMap_localCohomologyClass_fundamentalClassOn
    {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) (o : HomologicalOrientation M E (n + 1)) (hE : finrank ℝ E = n + 1)
    (oF : HomologicalOrientation F F (n + 1)) (hoF : oF 0 = ω.localOrientation hF) (f : C(M, F))
    (h : IsCompact (f ⁻¹' {0})) :
    (((TopPair.ofSubset ((f ⁻¹' {0})ᶜ : Set (TopCat.of M))).singularKronecker ℤ (n + 1)
      (TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of F) (B := (f ⁻¹' {0})ᶜ)
          (B' := {0}ᶜ) (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left subset_rfl)) (n + 1)
        (ω.localCohomologyClass hF))).hom (o.fundamentalClassOn hE h)).down =
      o.localDegree oF hE f 0 := by
  rw [TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← localHomologyMap_def _ _ subset_rfl,
    o.localHomologyMap_fundamentalClassOn_preimage_singleton oF hE f h, hoF]
  exact ω.kronecker_localCohomologyClass_zsmul hF _

end Orientation
