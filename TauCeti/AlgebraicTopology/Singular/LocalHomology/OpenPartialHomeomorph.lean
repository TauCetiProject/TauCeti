/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Local homology along an open partial homeomorphism

An open partial homeomorphism `Φ : Z ⇀ T` between `T₁` spaces with `Φ z = x` identifies the local
homology of `Z` at `z` with that of `T` at `x`
(`OpenPartialHomeomorph.localHomologyIso`): by excision, both are the local homology of the source
of `Φ` at `z`. A continuous map `j : W → T` that factors through `Φ` as `j = Φ ∘ i` induces on local
homology the map induced by `i` followed by this isomorphism
(`OpenPartialHomeomorph.localHomologyMap_comp_localHomologyIso_hom`), and this property for the
inclusion `i` of one open neighbourhood of `z` characterizes the isomorphism.

These isomorphisms are natural up to homotopy
(`OpenPartialHomeomorph.localHomologyIso_hom_comp_localHomologyMap_of_homotopy`). Let `f : T → T'`
and `p : Z → Z'` be maps, and let `Φ` and `Φ'` be open partial homeomorphisms at `z` and `z'`. If
`Φ' ∘ p` and `f ∘ Φ` are homotopic on an open neighbourhood of `z` through maps sending no point
other than `z` to `x' = Φ' z'`, then the isomorphisms of `Φ` and `Φ'` intertwine the maps which `p`
and `f` induce on local homology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local homology and excision).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti

universe w v u

namespace OpenPartialHomeomorph

variable {𝒞 : Type u} [Category.{v} 𝒞] [HasCoproducts.{w} 𝒞] [Abelian 𝒞] (R : 𝒞)
  {Z T : Type w} [TopologicalSpace Z] [TopologicalSpace T] [T1Space Z] [T1Space T]
  (Φ : OpenPartialHomeomorph Z T) {z : Z} {x : T}

/-- An open partial homeomorphism as a continuous map on its source. -/
private abbrev sourceMap : C(Φ.source, T) :=
  ⟨Φ.source.domRestrict Φ, Φ.isOpenEmbedding_restrict.continuous⟩

omit [T1Space Z] [T1Space T] in
private lemma sourceMap_preimage_subset (hz : z ∈ Φ.source) (hx : Φ z = x) :
    Φ.sourceMap ⁻¹' {x} ⊆ {⟨z, hz⟩} := fun _ hw ↦
  Φ.isOpenEmbedding_restrict.injective ((mem_singleton_iff.1 hw).trans hx.symm)

/-- **Local homology along an open partial homeomorphism.** An open partial homeomorphism
`Φ : Z ⇀ T` with `Φ z = x` identifies `Hₖ(Z, Z ∖ {z})` with `Hₖ(T, T ∖ {x})`: excision into the
source of `Φ`, followed by the map induced by the open embedding of the source into `T`. -/
def localHomologyIso (hz : z ∈ Φ.source) (hx : Φ z = x) (k : ℕ) :
    localHomology R ({z} : Set Z) k ≅ localHomology R ({x} : Set T) k :=
  (localHomologyIsoOfIsOpenEmbedding R Φ.open_source.isOpenEmbedding_subtypeVal
      (⟨z, hz⟩ : Φ.source) k).symm ≪≫
    have := isIso_localHomologyMap_singleton_of_isOpenEmbedding R Φ.sourceMap
      Φ.isOpenEmbedding_restrict (a := (⟨z, hz⟩ : Φ.source)) hx
      (Φ.sourceMap_preimage_subset hz hx) k
    asIso (localHomologyMap R Φ.sourceMap (Φ.sourceMap_preimage_subset hz hx) k)

/-- **Maps factoring through an open partial homeomorphism.** If `j = Φ ∘ i` for a map `i` into the
source of `Φ`, then `j` induces on local homology the map induced by `i` followed by the
isomorphism of `Φ`. -/
@[reassoc]
theorem localHomologyMap_comp_localHomologyIso_hom {W : Type w} [TopologicalSpace W]
    (hz : z ∈ Φ.source) (hx : Φ z = x) {i : C(W, Z)} {j : C(W, T)} (hi : ∀ w, i w ∈ Φ.source)
    (hij : ∀ w, Φ (i w) = j w) {S : Set W} (hiS : i ⁻¹' {z} ⊆ S) (hjS : j ⁻¹' {x} ⊆ S) (k : ℕ) :
    localHomologyMap R i hiS k ≫ (Φ.localHomologyIso R hz hx k).hom =
      localHomologyMap R j hjS k := by
  -- The corestriction of `i` to the source of `Φ`.
  let i' : C(W, Φ.source) := ⟨fun w ↦ ⟨i w, hi w⟩, i.continuous.subtype_mk _⟩
  have hi' : i' ⁻¹' {⟨z, hz⟩} ⊆ S := fun w hw ↦ hiS (congrArg Subtype.val (mem_singleton_iff.1 hw))
  have h₁ : localHomologyMap R i hiS k = localHomologyMap R i' hi' k ≫
      (localHomologyIsoOfIsOpenEmbedding R Φ.open_source.isOpenEmbedding_subtypeVal
        (⟨z, hz⟩ : Φ.source) k).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k
  rw [h₁, localHomologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    asIso_hom, localHomologyMap_comp]
  exact localHomologyMap_congr R (ContinuousMap.ext hij) _ k

/-- **Naturality up to homotopy.** Let `Φ : Z ⇀ T` and `Φ' : Z' ⇀ T'` be open partial
homeomorphisms with `Φ z = x` and `Φ' z' = x'`, and let `f : T → T'` and `p : Z → Z'` have no
preimages of `x'` and of `z'` other than `x` and `z`. Let `U` be an open neighbourhood of `z` in the
source of `Φ` which `p` maps into the source of `Φ'`. If `Φ' ∘ p` and `f ∘ Φ` are homotopic on `U`
through maps sending no point other than `z` to `x'`, then the isomorphisms of `Φ` and `Φ'`
intertwine the maps of local homology induced by `p` and `f`. -/
theorem localHomologyIso_hom_comp_localHomologyMap_of_homotopy {Z' T' : Type w}
    [TopologicalSpace Z'] [TopologicalSpace T'] [T1Space Z'] [T1Space T']
    (Φ' : OpenPartialHomeomorph Z' T') {z' : Z'} {x' : T'} {U : Set Z} (hU : IsOpen U)
    (hUΦ : U ⊆ Φ.source) (hz : z ∈ U) (hx : Φ z = x) (hz' : z' ∈ Φ'.source) (hx' : Φ' z' = x')
    {f : C(T, T')} (hf : f ⁻¹' {x'} ⊆ {x}) {p : C(Z, Z')} (hp : p ⁻¹' {z'} ⊆ {z})
    (hpU : ∀ w ∈ U, p w ∈ Φ'.source) (G : C(unitInterval × U, T'))
    (hG₀ : ∀ w : U, G (0, w) = Φ' (p w)) (hG₁ : ∀ w : U, G (1, w) = f (Φ w))
    (hGx : ∀ (τ : unitInterval) (w : U), G (τ, w) = x' → (w : Z) = z) (k : ℕ) :
    (Φ.localHomologyIso R (hUΦ hz) hx k).hom ≫ localHomologyMap R f hf k =
      localHomologyMap R p hp k ≫ (Φ'.localHomologyIso R hz' hx' k).hom := by
  -- By excision, it suffices to compare the two maps on `U`.
  let ι : C(U, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hι : ι ⁻¹' {z} ⊆ {⟨z, hz⟩} := fun _ hw ↦ Subtype.ext hw
  have : IsIso (localHomologyMap R ι hι k) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding R ι hU.isOpenEmbedding_subtypeVal
      (a := (⟨z, hz⟩ : U)) rfl hι k
  rw [← cancel_epi (localHomologyMap R ι hι k)]
  let ΦU : C(U, T) := ⟨fun w ↦ Φ w, Φ.continuousOn.comp_continuous continuous_subtypeVal
    fun w ↦ hUΦ w.property⟩
  let ΦpU : C(U, T') := ⟨fun w ↦ Φ' (p w), Φ'.continuousOn.comp_continuous
    (p.continuous.comp continuous_subtypeVal) fun w ↦ hpU w w.property⟩
  let H : ΦpU.Homotopy (f.comp ΦU) :=
    { toContinuousMap := G, map_zero_left := hG₀, map_one_left := hG₁ }
  have hΦU : ΦU ⁻¹' {x} ⊆ {⟨z, hz⟩} := fun w hw ↦
    Subtype.ext (Φ.injOn (hUΦ w.property) (hUΦ hz) ((mem_singleton_iff.1 hw).trans hx.symm))
  have h₀ : ΦpU ⁻¹' {x'} ⊆ {⟨z, hz⟩} := fun w hw ↦ Subtype.ext (hGx 0 w ((hG₀ w).trans hw))
  have h₁ : (f.comp ΦU) ⁻¹' {x'} ⊆ {⟨z, hz⟩} := fun w hw ↦ hΦU (hf hw)
  rw [Φ.localHomologyMap_comp_localHomologyIso_hom_assoc R (hUΦ hz) hx (j := ΦU)
      (fun w ↦ hUΦ w.property) (fun _ ↦ rfl) hι hΦU, localHomologyMap_comp,
    ← Category.assoc, localHomologyMap_comp,
    Φ'.localHomologyMap_comp_localHomologyIso_hom R hz' hx' (j := ΦpU)
      (fun w ↦ hpU w w.property) (fun _ ↦ rfl) _ h₀,
    localHomologyMap_eq_of_homotopy R H (fun τ w hw hHw ↦ hw (Subtype.ext (hGx τ w hHw))) h₀ h₁]

end OpenPartialHomeomorph
