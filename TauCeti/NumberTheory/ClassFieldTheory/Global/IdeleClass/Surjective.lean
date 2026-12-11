/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
import TauCeti.NumberTheory.NumberField.SignApproximation

/-!
# Surjectivity of the global Artin maps

The absolute global Artin map `r_K : C_K → G_K^ab` of a number field `K` is surjective, and so is
its restriction `Art_K : 𝔸_{K,f}^× → G_K^ab` to the finite ideles
(`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`).

Every idele class is a class of norm one times the class of a positive real idele concentrated at
one infinite place, and `r_K` kills the latter. So the image of `r_K` is the image of the
norm-one idele class group `C_K¹`, which is compact; the image is therefore closed in the
Hausdorff group `G_K^ab`. It is also dense, because modulo every open subgroup `r_K` is a finite
Artin map, which is onto. Hence `r_K` is onto.

On the finite ideles, the image of `Art_K` is a subgroup that contains the symbol `c_w` of `-1` at
every real place `w`: by weak approximation some `x ∈ Kˣ` is negative at `w` and positive at the
other real places, and `Art_K(x) = c_w` by reciprocity. Every idele is its archimedean components
times its finite part, and `r_K` sends an archimedean component to `1` or to some `c_w`; so the
image of `Art_K` contains that of `r_K`.

## Main results

* `TauCeti.ClassFieldTheory.exists_mem_normOne_absoluteGlobalArtinMap_eq`: every value of `r_K`
  is taken on `C_K¹`.
* `TauCeti.ClassFieldTheory.surjective_absoluteGlobalArtinMap`: `r_K` is surjective.
* `TauCeti.ClassFieldTheory.surjective_finiteIdeleArtinMap`: `Art_K` is surjective.

## Provenance

The surjectivity of `Art_K` is `New.artinMap_surjective` in
`src/Lib/ClassField/Global/NormTheorems.lean` of grh-lean
(<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), where it is proved from that project's own construction of the Artin map. The proof here is
new, on Tau Ceti's global class formation: compactness of `C_K¹` and density of the image of the
absolute Artin map, with weak approximation at the real places.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §5 and §6.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-- The absolute global Artin map has dense image. -/
private theorem denseRange_absoluteGlobalArtinMap : DenseRange (absoluteGlobalArtinMap K) := by
  let e := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
  have hf : DenseRange fun c : IdeleClassGroup (𝓞 K) K ↦
      (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c)) := by
    have hs : Function.Surjective fun c : IdeleClassGroup (𝓞 K) K ↦
        globalGroundEquiv K (.ofMul c) :=
      (globalGroundEquiv K).surjective.comp Additive.ofMul.surjective
    have h := (globalClassFormation K).denseRange_absoluteArtinMap
    rwa [DenseRange, ← hs.range_comp] at h
  have hg : Continuous fun a ↦ e (Additive.toMul a) := e.continuous.comp continuous_toMul
  have h := (e.surjective.comp Additive.toMul.surjective).denseRange.comp hf hg
  convert h using 1
  exact funext (absoluteGlobalArtinMap_apply K)

/-- **Every Artin symbol is taken on `C_K¹`.** Every value of the absolute global Artin map is its
value at an idele class of norm one: multiplying an idele class by a positive real idele
concentrated at an infinite place changes its norm arbitrarily and not its Artin symbol. -/
theorem exists_mem_normOne_absoluteGlobalArtinMap_eq (c : IdeleClassGroup (𝓞 K) K) :
    ∃ c₁ ∈ IdeleClassGroup.normOne K, absoluteGlobalArtinMap K c₁ = absoluteGlobalArtinMap K c := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  refine ⟨c * ideleClassNormSection K w (ideleClassNorm c)⁻¹, ?_, ?_⟩
  · rw [IdeleClassGroup.mem_normOne_iff, map_mul, ideleClassNorm_ideleClassNormSection,
      mul_inv_cancel]
  · rw [map_mul, ideleClassNormSection_eq_ofCompletion,
      absoluteGlobalArtinMap_ofCompletion_eq_one w _ fun hw ↦ ?_, mul_one]
    rw [coe_completionNormSection, Completion.extensionEmbeddingOfIsReal_ofReal]
    exact NNReal.coe_pos.mpr (NNReal.rpow_pos (pos_iff_ne_zero.mpr (Units.ne_zero _)))

/-- **The absolute global Artin map is surjective.** Its image is the image of the compact
norm-one idele class group, hence closed, and it is dense. -/
theorem surjective_absoluteGlobalArtinMap : Function.Surjective (absoluteGlobalArtinMap K) := by
  have hclosed : IsClosed (Set.range (absoluteGlobalArtinMap K)) := by
    have hrange : Set.range (absoluteGlobalArtinMap K) =
        absoluteGlobalArtinMap K '' (IdeleClassGroup.normOne K : Set (IdeleClassGroup (𝓞 K) K)) :=
      Set.Subset.antisymm
        (Set.range_subset_iff.mpr fun c ↦
          let ⟨c₁, hc₁, h⟩ := exists_mem_normOne_absoluteGlobalArtinMap_eq K c
          ⟨c₁, hc₁, h⟩)
        (Set.image_subset_range _ _)
    rw [hrange]
    exact ((IdeleClassGroup.isCompact_normOne K).image
      (continuous_absoluteGlobalArtinMap K)).isClosed
  exact Set.range_eq_univ.mp <| by
    rw [← hclosed.closure_eq, (denseRange_absoluteGlobalArtinMap K).closure_range]

variable {K}

/-- At every real place `w`, the absolute global Artin symbol `c_w` of `-1` at `w` is the global
Artin symbol of a finite idele: that of an element of `Kˣ` negative at `w` alone. -/
private theorem absoluteGlobalArtinMap_ofCompletion_neg_one_mem_range {w : InfinitePlace K}
    (hw : w.IsReal) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1)) ∈
      (finiteIdeleArtinMap K).range := by
  classical
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_neg_iff_mem (K := K) {⟨w, hw⟩}
  refine ⟨FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.mk0 x hx0), ?_⟩
  have hneg : negativeRealPlaces x = {w} := Finset.ext fun v ↦ by
    rw [mem_negativeRealPlaces, Finset.mem_singleton]
    refine ⟨fun ⟨hv, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨hw, (hx ⟨w, hw⟩).mpr rfl⟩⟩
    exact congrArg Subtype.val ((hx ⟨v, hv⟩).mp h)
  rw [finiteIdeleArtinMap_unitEmbedding, Units.val_mk0, hneg, Finset.prod_singleton]

/-- The absolute global Artin symbol of an idele concentrated at an infinite place is the global
Artin symbol of a finite idele. -/
private theorem absoluteGlobalArtinMap_ofCompletion_mem_range (w : InfinitePlace K)
    (u : w.Completionˣ) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w u) ∈
      (finiteIdeleArtinMap K).range := by
  by_cases h : ∃ hw : w.IsReal, Completion.extensionEmbeddingOfIsReal hw u < 0
  · obtain ⟨hw, hneg⟩ := h
    rw [absoluteGlobalArtinMap_ofCompletion_eq_ofCompletion_neg_one hw u hneg]
    exact absoluteGlobalArtinMap_ofCompletion_neg_one_mem_range hw
  · rw [absoluteGlobalArtinMap_ofCompletion_eq_one w u fun hw ↦ ?_]
    · exact one_mem _
    exact lt_of_le_of_ne (not_lt.mp fun hneg ↦ h ⟨hw, hneg⟩) ((map_ne_zero _).mpr u.ne_zero).symm

/-- **The global Artin map on finite ideles is surjective.** -/
theorem surjective_finiteIdeleArtinMap : Function.Surjective (finiteIdeleArtinMap K) := by
  intro σ
  obtain ⟨c, hc⟩ := surjective_absoluteGlobalArtinMap K σ⁻¹
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  suffices h : σ⁻¹ ∈ (finiteIdeleArtinMap K).range from inv_mem_iff.mp h
  rw [← hc, ← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele a, QuotientGroup.mk_mul,
    QuotientGroup.mk_prod, map_mul, map_prod]
  refine mul_mem (prod_mem fun w _ ↦ ?_) ?_
  · rw [← IdeleClassGroup.ofCompletion_apply]
    exact absoluteGlobalArtinMap_ofCompletion_mem_range w _
  · rw [← inv_inv (absoluteGlobalArtinMap K _), ← finiteIdeleArtinMap_apply]
    exact inv_mem ⟨_, rfl⟩

end TauCeti.ClassFieldTheory
