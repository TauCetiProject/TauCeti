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
(`OpenPartialHomeomorph.localHomologyIso`); this is the chart isomorphism
`TauCeti.singularHomologyComplSingletonIsoOfChart`, read at a base point `x` equal to `Φ z`. By
excision, both are the local homology of the source of `Φ` at `z`. A continuous map `j : W → T`
that factors through `Φ` as `j = Φ ∘ i` induces on local homology the map induced by `i` followed
by this isomorphism
(`OpenPartialHomeomorph.localHomologyMap_comp_localHomologyIso_hom`), and this property for the
inclusion `i` of one open neighbourhood of `z` characterizes the isomorphism.

The isomorphism depends only on the germ of `Φ` at `z`
(`OpenPartialHomeomorph.localHomologyIso_congr`). If `Φ` agrees near `z` with a map `j` defined on
all of `Z`, it is the map induced by `j`
(`OpenPartialHomeomorph.localHomologyIso_hom_eq_localHomologyMap`), and the isomorphism of a
composite is the composite of the isomorphisms (`OpenPartialHomeomorph.localHomologyIso_trans`).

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

/-- **Local homology along an open partial homeomorphism.** An open partial homeomorphism
`Φ : Z ⇀ T` with `Φ z = x` identifies `Hₖ(Z, Z ∖ {z})` with `Hₖ(T, T ∖ {x})`: the chart isomorphism
`TauCeti.singularHomologyComplSingletonIsoOfChart` at `z`, read at the point `x = Φ z`. -/
def localHomologyIso (hz : z ∈ Φ.source) (hx : Φ z = x) (k : ℕ) :
    localHomology R ({z} : Set Z) k ≅ localHomology R ({x} : Set T) k :=
  singularHomologyComplSingletonIsoOfChart R Φ hz k ≪≫ eqToIso (by rw [hx])

/-- **Maps factoring through an open partial homeomorphism.** If `j = Φ ∘ i` for a map `i` into the
source of `Φ`, then `j` induces on local homology the map induced by `i` followed by the
isomorphism of `Φ`. -/
@[reassoc]
theorem localHomologyMap_comp_localHomologyIso_hom {W : Type w} [TopologicalSpace W]
    (hz : z ∈ Φ.source) (hx : Φ z = x) {i : C(W, Z)} {j : C(W, T)} (hi : ∀ w, i w ∈ Φ.source)
    (hij : ∀ w, Φ (i w) = j w) {S : Set W} (hiS : i ⁻¹' {z} ⊆ S) (hjS : j ⁻¹' {x} ⊆ S) (k : ℕ) :
    localHomologyMap R i hiS k ≫ (Φ.localHomologyIso R hz hx k).hom =
      localHomologyMap R j hjS k := by
  subst hx
  -- The corestriction of `i` to the source of `Φ`.
  let i' : C(W, Φ.source) := ⟨fun w ↦ ⟨i w, hi w⟩, i.continuous.subtype_mk _⟩
  have hi' : i' ⁻¹' (ContinuousMap.subtypeVal Φ.source ⁻¹' {z}) ⊆ S := hiS
  have h₁ : localHomologyMap R i hiS k = localHomologyMap R i' hi' k ≫
        localHomologyMap R (ContinuousMap.subtypeVal Φ.source) (T := {z}) subset_rfl k := by
    rw [localHomologyMap_comp]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k
  rw [h₁, localHomologyIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id,
    Category.assoc, localHomologyMap_subtypeVal_comp_singularHomologyComplSingletonIsoOfChart_hom
      R Φ hz (Φ.sourceRestrict_preimage hz), localHomologyMap_comp]
  exact localHomologyMap_congr R
    (ContinuousMap.ext fun w ↦ (Φ.sourceRestrict_apply (i' w)).trans (hij w)) _ k

omit [T1Space T] in
/-- Morphisms out of the local homology of `Z` at `z` agree when they agree on the classes of an
open neighbourhood of `z`, by excision. -/
private theorem localHomology_hom_ext {U : Set Z} (hU : IsOpen U) (hz : z ∈ U) {k : ℕ} {B : 𝒞}
    {f g : localHomology R ({z} : Set Z) k ⟶ B}
    (h : ∀ ι : C(U, Z), (∀ w, ι w = w) → ∀ hι : ι ⁻¹' {z} ⊆ {⟨z, hz⟩},
      localHomologyMap R ι hι k ≫ f = localHomologyMap R ι hι k ≫ g) : f = g := by
  let ι : C(U, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hι : ι ⁻¹' {z} ⊆ {⟨z, hz⟩} := fun _ hw ↦ Subtype.ext hw
  have : IsIso (localHomologyMap R ι hι k) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding R ι hU.isOpenEmbedding_subtypeVal
      (a := (⟨z, hz⟩ : U)) rfl hι k
  exact (cancel_epi (localHomologyMap R ι hι k)).1 (h ι (fun _ ↦ rfl) hι)

/-- **The isomorphism of an open partial homeomorphism is local.** If `Φ` agrees near `z` with a
continuous map `j` under which `z` is the only preimage of `x`, then its isomorphism is the map of
local homology induced by `j`. -/
theorem localHomologyIso_hom_eq_localHomologyMap (hz : z ∈ Φ.source) (hx : Φ z = x) {j : C(Z, T)}
    (hj : ∀ᶠ w in 𝓝 z, Φ w = j w) (hjx : j ⁻¹' {x} ⊆ {z}) (k : ℕ) :
    (Φ.localHomologyIso R hz hx k).hom = localHomologyMap R j hjx k := by
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (hj.and (Φ.open_source.eventually_mem hz))
  refine localHomology_hom_ext R hUo hzU fun ι hιv hι ↦ ?_
  rw [localHomologyMap_comp]
  exact Φ.localHomologyMap_comp_localHomologyIso_hom R hz hx
    (fun w ↦ (hιv w).symm ▸ (hU w w.property).2)
    (fun w ↦ by simpa [hιv] using (hU w w.property).1) hι _ k

/-- **The isomorphism depends only on the germ.** Open partial homeomorphisms which agree near `z`
induce the same isomorphism of local homology at `z`. -/
theorem localHomologyIso_congr {Φ Φ' : OpenPartialHomeomorph Z T} (h : ∀ᶠ w in 𝓝 z, Φ w = Φ' w)
    (hz : z ∈ Φ.source) (hz' : z ∈ Φ'.source) (hx : Φ z = x) (k : ℕ)
    (hx' : Φ' z = x := h.self_of_nhds.symm.trans hx) :
    Φ.localHomologyIso R hz hx k = Φ'.localHomologyIso R hz' hx' k := by
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1
    (h.and ((Φ.open_source.eventually_mem hz).and (Φ'.open_source.eventually_mem hz')))
  let j : C(U, T) := ⟨fun w ↦ Φ w, Φ.continuousOn.comp_continuous continuous_subtypeVal
    fun w ↦ (hU w w.property).2.1⟩
  have hj : j ⁻¹' {x} ⊆ {⟨z, hzU⟩} := fun w hw ↦ Subtype.ext
    (Φ.injOn (hU w w.property).2.1 hz ((mem_singleton_iff.1 hw).trans hx.symm))
  ext : 1
  refine localHomology_hom_ext R hUo hzU fun ι hιv hι ↦ ?_
  rw [Φ.localHomologyMap_comp_localHomologyIso_hom R hz hx (j := j)
      (fun w ↦ (hιv w).symm ▸ (hU w w.property).2.1) (fun w ↦ congrArg Φ (hιv w)) hι hj,
    Φ'.localHomologyMap_comp_localHomologyIso_hom R hz' hx' (j := j)
      (fun w ↦ (hιv w).symm ▸ (hU w w.property).2.2)
      (fun w ↦ (congrArg Φ' (hιv w)).trans (hU w w.property).1.symm) hι hj]

/-- **The isomorphism of a composite** of open partial homeomorphisms is the composite of their
isomorphisms. -/
theorem localHomologyIso_trans {Y : Type w} [TopologicalSpace Y] [T1Space Y] {y : Y}
    (Ψ : OpenPartialHomeomorph T Y) (hz : z ∈ Φ.source) (hx : Φ z = x) (hx' : x ∈ Ψ.source)
    (hy : Ψ x = y) (k : ℕ)
    (hz' : z ∈ (Φ.trans Ψ).source :=
      (Φ.trans_source Ψ).symm ▸ mem_inter hz (mem_preimage.2 (hx.symm ▸ hx')))
    (hy' : Φ.trans Ψ z = y := (Φ.trans_apply Ψ).trans ((congrArg Ψ hx).trans hy)) :
    (Φ.trans Ψ).localHomologyIso R hz' hy' k =
      Φ.localHomologyIso R hz hx k ≪≫ Ψ.localHomologyIso R hx' hy k := by
  have hU (w : (Φ.trans Ψ).source) : (w : Z) ∈ Φ.source ∧ Φ w ∈ Ψ.source := by
    simpa using w.property
  let j : C((Φ.trans Ψ).source, T) := ⟨fun w ↦ Φ w,
    Φ.continuousOn.comp_continuous continuous_subtypeVal fun w ↦ (hU w).1⟩
  let j' : C((Φ.trans Ψ).source, Y) := ⟨fun w ↦ Ψ (Φ w),
    Ψ.continuousOn.comp_continuous j.continuous fun w ↦ (hU w).2⟩
  have hj : j ⁻¹' {x} ⊆ {⟨z, hz'⟩} := fun w hw ↦ Subtype.ext
    (Φ.injOn (hU w).1 hz ((mem_singleton_iff.1 hw).trans hx.symm))
  have hj' : j' ⁻¹' {y} ⊆ {⟨z, hz'⟩} := fun w hw ↦
    hj (Ψ.injOn (hU w).2 hx' ((mem_singleton_iff.1 hw).trans hy.symm))
  ext : 1
  refine localHomology_hom_ext R (Φ.trans Ψ).open_source hz' fun ι hιv hι ↦ ?_
  rw [Iso.trans_hom, (Φ.trans Ψ).localHomologyMap_comp_localHomologyIso_hom R hz' hy' (j := j')
      (fun w ↦ (hιv w).symm ▸ w.property) (fun w ↦ congrArg (Φ.trans Ψ) (hιv w)) hι hj',
    Φ.localHomologyMap_comp_localHomologyIso_hom_assoc R hz hx (j := j)
      (fun w ↦ (hιv w).symm ▸ (hU w).1) (fun w ↦ congrArg Φ (hιv w)) hι hj,
    Ψ.localHomologyMap_comp_localHomologyIso_hom R hx' hy (j := j')
      (fun w ↦ (hU w).2) (fun _ ↦ rfl) hj hj']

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
