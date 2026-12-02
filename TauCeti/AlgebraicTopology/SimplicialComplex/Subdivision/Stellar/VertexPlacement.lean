/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplexMove
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Placing vertices at arbitrary points via stellar subdivision

Any finite subset `S` of the realization `Realization K` of a simplicial complex `K` becomes the
image of a set of vertices of some complex `K'` homeomorphic to `Realization K`, preserving vertex
finiteness and combinatorial manifold dimension.

For a single point `x`, if `x` is already a vertex of `K`, no change is required. Otherwise `x`
lies in the open simplex spanned by its support `σ = x.val.support` of cardinality `1 < σ.card`.
Starring `σ` at a fresh vertex `none : Option ι` yields an abstract simplicial complex
`K.stellarSubdivisionOption hσ hgt` on `Option ι` together with a canonical homeomorphism
`K.stellarSubdivisionOptionHomeomorph hσ hgt :`
`Realization (K.stellarSubdivisionOption hσ hgt) ≃ₜ Realization K` sending `vertex none` to the
barycenter of `σ` and fixing all original vertices. Composing with
`AbstractSimplicialComplex.simplexMoveHomeomorph`, which moves the barycenter of `σ` to `x` and
fixes all vertices of `K`, gives a complex `K'` and a homeomorphism
`Realization K' ≃ₜ Realization K` whose vertex images contain `x` and every original vertex.
Iterating over any finite set `S` yields a complex `K'` and homeomorphism in which every point
of `S` is a vertex image.

## Main definitions

* `AbstractSimplicialComplex.stellarSubdivisionOption`: starring a face `σ` of `K` with
  `1 < σ.card` at the fresh vertex `none : Option ι`.
* `AbstractSimplicialComplex.stellarSubdivisionOptionHomeomorph`: canonical homeomorphism from the
  realization of `stellarSubdivisionOption` to `Realization K`, sending `none` to the barycenter
  of `σ` and `some w` to `K.vertex w`.

## Main results

* `AbstractSimplicialComplex.exists_homeomorph_vertex_image`: single-point vertex placement,
  preserving vertex finiteness and combinatorial manifold dimension.
* `AbstractSimplicialComplex.exists_homeomorph_finset_vertex_image` and
  `AbstractSimplicialComplex.exists_homeomorph_vertex_image_of_finite`: finite-set vertex
  placement.
* `AbstractSimplicialComplex.exists_vertex_image_of_compactSpace`: finite-set vertex placement
  in a finite triangulation of any compact triangulated space.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (starrings and subdivisions).
-/

public section

noncomputable section

open Set Finset

namespace AbstractSimplicialComplex

section StellarOption

variable {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι) {σ : Finset ι}

private theorem notMem_map_some_singleton :
    ({none} : Finset (Option ι)) ∉
      K.toPreAbstractSimplicialComplex.map Function.Embedding.some := by
  intro hmem
  obtain ⟨τ, -, hτ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmem
  have hmem' : (none : Option ι) ∈ τ.image some := hτ.symm ▸ Finset.mem_singleton_self none
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem'
  exact Option.some_ne_none w hw

private theorem map_some_mem_of_mem (hσ : σ ∈ K) :
    σ.map Function.Embedding.some ∈
      K.toPreAbstractSimplicialComplex.map Function.Embedding.some :=
  PreAbstractSimplicialComplex.mem_map_iff.mpr
    ⟨σ, hσ, by simp [Finset.map_eq_image]⟩

/-- The abstract simplicial complex on `Option ι` obtained by embedding `K` along `some` and
starring a face `σ` with `1 < σ.card` at the fresh vertex `none`. -/
def stellarSubdivisionOption (hσ : σ ∈ K) (hgt : 1 < σ.card) :
    AbstractSimplicialComplex (Option ι) :=
  let Kopt := K.toPreAbstractSimplicialComplex.map Function.Embedding.some
  let σopt := σ.map Function.Embedding.some
  { PreAbstractSimplicialComplex.stellarSubdivision Kopt σopt none with
    singleton_mem := fun u => by
      rcases u with _ | w
      · exact PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff.mpr
          (K.map_some_mem_of_mem hσ)
      · refine (PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem
          (by simp)).mpr ⟨?_, ?_⟩
        · exact PreAbstractSimplicialComplex.mem_map_iff.mpr
            ⟨{w}, K.singleton_mem w, by simp⟩
        · intro hsub
          have hle : σ.card ≤ 1 := by
            have h1 := Finset.card_le_card hsub
            simpa [σopt] using h1
          exact absurd hle (by omega) }

/-- The underlying precomplex of `stellarSubdivisionOption` is the stellar subdivision of the
`some`-embedded precomplex at `σ.map Function.Embedding.some` and `none`. -/
@[simp]
theorem stellarSubdivisionOption_toPreAbstractSimplicialComplex
    (hσ : σ ∈ K) (hgt : 1 < σ.card) :
    (K.stellarSubdivisionOption hσ hgt).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.stellarSubdivision
        (K.toPreAbstractSimplicialComplex.map Function.Embedding.some)
        (σ.map Function.Embedding.some) none :=
  (rfl)

/-- Face-membership characterization of `stellarSubdivisionOption`, inherited from
`PreAbstractSimplicialComplex.mem_stellarSubdivision_iff`. -/
theorem mem_stellarSubdivisionOption_iff (hσ : σ ∈ K) (hgt : 1 < σ.card)
    {τ : Finset (Option ι)} :
    τ ∈ K.stellarSubdivisionOption hσ hgt ↔
      ((none : Option ι) ∉ τ ∧
        τ ∈ K.toPreAbstractSimplicialComplex.map Function.Embedding.some ∧
        ¬ σ.map Function.Embedding.some ⊆ τ) ∨
      ((none : Option ι) ∈ τ ∧
        ¬ σ.map Function.Embedding.some ⊆ τ.erase none ∧
        τ.erase none ∪ σ.map Function.Embedding.some ∈
          K.toPreAbstractSimplicialComplex.map Function.Embedding.some) :=
  PreAbstractSimplicialComplex.mem_stellarSubdivision_iff

/-- Starring a face with `1 < σ.card` at `none : Option ι` preserves combinatorial manifold
dimension. -/
theorem isCombinatorialManifold_stellarSubdivisionOption (hσ : σ ∈ K) (hgt : 1 < σ.card)
    {n : ℕ}
    (hK : PreAbstractSimplicialComplex.IsCombinatorialManifold
      K.toPreAbstractSimplicialComplex n) :
    PreAbstractSimplicialComplex.IsCombinatorialManifold
      (K.stellarSubdivisionOption hσ hgt).toPreAbstractSimplicialComplex n := by
  have hKopt : PreAbstractSimplicialComplex.IsCombinatorialManifold
      (K.toPreAbstractSimplicialComplex.map Function.Embedding.some) n :=
    (PreAbstractSimplicialComplex.isCombinatorialManifold_map_iff
      (Option.some_injective (α := ι))).mpr hK
  exact hKopt.stellarSubdivision (K.notMem_map_some_singleton)

private def stellarOptionRelabelLeft (hσ : σ ∈ K) (hgt : 1 < σ.card) :
    Realization (K.stellarSubdivisionOption hσ hgt) ≃ₜ
      {z : Realization (⊤ : AbstractSimplicialComplex (Option ι)) //
        z.val.support ∈ PreAbstractSimplicialComplex.stellarSubdivision
          (K.toPreAbstractSimplicialComplex.map Function.Embedding.some)
          (σ.map Function.Embedding.some) none} :=
  let K' := K.stellarSubdivisionOption hσ hgt
  let Kopt := K.toPreAbstractSimplicialComplex.map Function.Embedding.some
  let σopt := σ.map Function.Embedding.some
  let P := PreAbstractSimplicialComplex.stellarSubdivision Kopt σopt none
  K'.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.refl _)
    (by rw [Function.Embedding.coe_refl, PreAbstractSimplicialComplex.map_id,
      stellarSubdivisionOption_toPreAbstractSimplicialComplex])
    rfl (PreAbstractSimplicialComplex.le_top P)

private theorem stellarOptionRelabelLeft_vertex (hσ : σ ∈ K) (hgt : 1 < σ.card)
    (u : Option ι) :
    (K.stellarOptionRelabelLeft hσ hgt
      ((K.stellarSubdivisionOption hσ hgt).vertex u)).val.val = Finsupp.single u 1 := by
  dsimp only [stellarOptionRelabelLeft]
  rw [PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val]
  simp

private def stellarOptionRelabelRight :
    Realization K ≃ₜ
      {z : Realization (⊤ : AbstractSimplicialComplex (Option ι)) //
        z.val.support ∈ K.toPreAbstractSimplicialComplex.map Function.Embedding.some} :=
  let Kopt := K.toPreAbstractSimplicialComplex.map Function.Embedding.some
  K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    Function.Embedding.some rfl rfl (PreAbstractSimplicialComplex.le_top Kopt)

private theorem stellarOptionRelabelRight_val (x : Realization K) :
    (K.stellarOptionRelabelRight x).val.val =
      Finsupp.mapDomain Function.Embedding.some x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _
    Function.Embedding.some rfl rfl _ x

private theorem stellarSubdivisionLinearMap_none_eq_faceBarycenter (hσ : σ ∈ K) :
    Finset.stellarSubdivisionLinearMap (σ.map Function.Embedding.some) none
        (Finsupp.single none 1) =
      (K.stellarOptionRelabelRight ⟨faceBarycenter K ⟨σ, hσ⟩,
        mem_realization_iff.2 ⟨σ, hσ, faceBarycenter_mem K ⟨σ, hσ⟩⟩⟩).val.val := by
  rw [Finset.stellarSubdivisionLinearMap_single, stellarOptionRelabelRight_val]
  ext u
  rcases u with _ | w
  · have hnotin :
        (none : Option ι) ∉ Set.range (Function.Embedding.some : ι ↪ Option ι) := by
      rintro ⟨w, hw⟩
      exact Option.some_ne_none w hw
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin]
    simp [Finset.sum_apply]
  · rw [← Function.Embedding.some_apply,
      Finsupp.mapDomain_apply_of_injective Function.Embedding.some.injective, faceBarycenter_apply]
    by_cases hw : w ∈ σ <;> simp [Finset.sum_apply, Finsupp.single_apply, hw]

private theorem exists_stellarSubdivisionOptionHomeomorph (hσ : σ ∈ K) (hgt : 1 < σ.card) :
    ∃ e : Realization (K.stellarSubdivisionOption hσ hgt) ≃ₜ Realization K,
      (e ((K.stellarSubdivisionOption hσ hgt).vertex none)).val = faceBarycenter K ⟨σ, hσ⟩ ∧
      ∀ w : ι, e ((K.stellarSubdivisionOption hσ hgt).vertex (some w)) = K.vertex w := by
  let K' := K.stellarSubdivisionOption hσ hgt
  let Kopt := K.toPreAbstractSimplicialComplex.map Function.Embedding.some
  let σopt := σ.map Function.Embedding.some
  let P := PreAbstractSimplicialComplex.stellarSubdivision Kopt σopt none
  let top := (⊤ : AbstractSimplicialComplex (Option ι))
  obtain ⟨estPair, hest⟩ := PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    (A := top) (K.map_some_mem_of_mem hσ) (K.notMem_map_some_singleton)
    (PreAbstractSimplicialComplex.le_top Kopt) (PreAbstractSimplicialComplex.le_top P)
  refine ⟨(K.stellarOptionRelabelLeft hσ hgt).trans
      (estPair.trans K.stellarOptionRelabelRight.symm), ?_, ?_⟩
  · let b : Realization K :=
      ⟨faceBarycenter K ⟨σ, hσ⟩,
        mem_realization_iff.2 ⟨σ, hσ, faceBarycenter_mem K ⟨σ, hσ⟩⟩⟩
    have hst : (estPair (K.stellarOptionRelabelLeft hσ hgt (K'.vertex none))).val.val =
        (K.stellarOptionRelabelRight b).val.val := by
      rw [hest, stellarOptionRelabelLeft_vertex, stellarSubdivisionLinearMap_none_eq_faceBarycenter]
    exact congrArg Subtype.val
      (K.stellarOptionRelabelRight.symm_apply_eq.mpr (Subtype.ext (Subtype.ext hst)))
  · intro w
    have hst : (estPair (K.stellarOptionRelabelLeft hσ hgt (K'.vertex (some w)))).val.val =
        (K.stellarOptionRelabelRight (K.vertex w)).val.val := by
      rw [hest, stellarOptionRelabelLeft_vertex,
        Finset.stellarSubdivisionLinearMap_single_of_ne (by simp),
        stellarOptionRelabelRight_val]
      simp
    exact K.stellarOptionRelabelRight.symm_apply_eq.mpr (Subtype.ext (Subtype.ext hst))

/-- Canonical homeomorphism from `Realization (K.stellarSubdivisionOption hσ hgt)` to
`Realization K`, sending `vertex none` to the barycenter of `σ` and `vertex (some w)` to
`K.vertex w`. -/
def stellarSubdivisionOptionHomeomorph (hσ : σ ∈ K) (hgt : 1 < σ.card) :
    Realization (K.stellarSubdivisionOption hσ hgt) ≃ₜ Realization K :=
  Classical.choose (K.exists_stellarSubdivisionOptionHomeomorph hσ hgt)

/-- `stellarSubdivisionOptionHomeomorph` sends the new vertex `none` to the barycenter of `σ`. -/
@[simp]
theorem stellarSubdivisionOptionHomeomorph_vertex_none (hσ : σ ∈ K) (hgt : 1 < σ.card) :
    (K.stellarSubdivisionOptionHomeomorph hσ hgt
      ((K.stellarSubdivisionOption hσ hgt).vertex none)).val = faceBarycenter K ⟨σ, hσ⟩ :=
  (Classical.choose_spec (K.exists_stellarSubdivisionOptionHomeomorph hσ hgt)).1

/-- `stellarSubdivisionOptionHomeomorph` sends each original vertex `some w` to `K.vertex w`. -/
@[simp]
theorem stellarSubdivisionOptionHomeomorph_vertex_some (hσ : σ ∈ K) (hgt : 1 < σ.card) (w : ι) :
    K.stellarSubdivisionOptionHomeomorph hσ hgt
      ((K.stellarSubdivisionOption hσ hgt).vertex (some w)) = K.vertex w :=
  (Classical.choose_spec (K.exists_stellarSubdivisionOptionHomeomorph hσ hgt)).2 w

end StellarOption

section VertexPlacement

private theorem isCombinatorialManifold_classical_decEq {ι : Type u} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ}
    (h : PreAbstractSimplicialComplex.IsCombinatorialManifold
      K.toPreAbstractSimplicialComplex n) :
    @PreAbstractSimplicialComplex.IsCombinatorialManifold ι (Classical.decEq ι)
      K.toPreAbstractSimplicialComplex n := by
  rwa [PreAbstractSimplicialComplex.isCombinatorialManifold_congr_decidableEq
    (Classical.decEq ι) _]

/-- Given any point `x` in `Realization K`, there exist a complex `K'` (constructed by a single
stellar subdivision when `x` is not already a vertex) and a homeomorphism
`e : Realization K' ≃ₜ Realization K` preserving vertex finiteness and combinatorial manifold
dimension whose vertex images include `x` and every vertex of `K`. -/
theorem exists_homeomorph_vertex_image {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (x : Realization K) :
    ∃ (ι' : Type u) (K' : AbstractSimplicialComplex ι')
      (e : Realization K' ≃ₜ Realization K),
      (Finite ι → Finite ι') ∧
      (∀ n, PreAbstractSimplicialComplex.IsCombinatorialManifold
        K.toPreAbstractSimplicialComplex n →
        @PreAbstractSimplicialComplex.IsCombinatorialManifold ι' (Classical.decEq ι')
          K'.toPreAbstractSimplicialComplex n) ∧
      (∃ u : ι', e (K'.vertex u) = x) ∧
      (∀ w : ι, ∃ w' : ι', e (K'.vertex w') = K.vertex w) := by
  classical
  have hσK : x.val.support ∈ K := support_mem K x
  have hne : x.val.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem hσK
  by_cases hcard : x.val.support.card = 1
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    exact ⟨ι, K, Homeomorph.refl _, id, fun _ => isCombinatorialManifold_classical_decEq,
      ⟨v, (Realization.eq_vertex_of_support_eq K x hv).symm⟩, fun w => ⟨w, rfl⟩⟩
  · have hgt : 1 < x.val.support.card :=
      lt_of_le_of_ne (Finset.card_pos.mpr hne) (Ne.symm hcard)
    let K' := K.stellarSubdivisionOption hσK hgt
    let est := K.stellarSubdivisionOptionHomeomorph hσK hgt
    let b : Realization K :=
      ⟨faceBarycenter K ⟨x.val.support, hσK⟩,
        mem_realization_iff.2 ⟨x.val.support, hσK, faceBarycenter_mem K ⟨x.val.support, hσK⟩⟩⟩
    have hb : b.val.support = x.val.support :=
      support_faceBarycenter K ⟨x.val.support, hσK⟩
    let move := K.simplexMoveHomeomorph b x hb rfl
    refine ⟨Option ι, K', est.trans move, fun _ => inferInstance,
      fun _ hK => isCombinatorialManifold_classical_decEq
        (K.isCombinatorialManifold_stellarSubdivisionOption hσK hgt hK),
      ⟨none, ?_⟩, fun w => ⟨some w, ?_⟩⟩
    · have hest : est (K'.vertex none) = b :=
        Subtype.ext (K.stellarSubdivisionOptionHomeomorph_vertex_none hσK hgt)
      simp [hest, move]
    · rw [Homeomorph.trans_apply]
      dsimp only [est, move]
      rw [K.stellarSubdivisionOptionHomeomorph_vertex_some hσK hgt w,
        K.simplexMoveHomeomorph_vertex b x hb rfl w]

/-- Given any finite set of points `S : Finset (Realization K)`, there exist a complex `K'` on the
same universe as `ι` and a homeomorphism `e : Realization K' ≃ₜ Realization K` preserving vertex
finiteness and combinatorial manifold dimension such that every point of `S` is the `e`-image of a
vertex of `K'`. -/
theorem exists_homeomorph_finset_vertex_image {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (S : Finset (Realization K)) :
    ∃ (ι' : Type u) (K' : AbstractSimplicialComplex ι')
      (e : Realization K' ≃ₜ Realization K),
      (Finite ι → Finite ι') ∧
      (∀ n, PreAbstractSimplicialComplex.IsCombinatorialManifold
        K.toPreAbstractSimplicialComplex n →
        @PreAbstractSimplicialComplex.IsCombinatorialManifold ι' (Classical.decEq ι')
          K'.toPreAbstractSimplicialComplex n) ∧
      (∀ s ∈ S, ∃ u : ι', e (K'.vertex u) = s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨ι, K, Homeomorph.refl _, id, fun _ => isCombinatorialManifold_classical_decEq,
      fun _ h => by simp at h⟩
  | @insert x S₀ _ ih =>
    obtain ⟨ι₀, K₀, e₀, hfin₀, hman₀, hvert₀⟩ := ih
    obtain ⟨ι₁, K₁, e₁, hfin₁, hman₁, ⟨u, hu⟩, hkeep⟩ :=
      @exists_homeomorph_vertex_image _ (Classical.decEq ι₀) K₀ (e₀.symm x)
    refine ⟨ι₁, K₁, e₁.trans e₀, hfin₁ ∘ hfin₀,
      fun n h => hman₁ n (hman₀ n h), fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs₀
    · exact ⟨u, by simp [hu]⟩
    · obtain ⟨w, hw⟩ := hvert₀ s hs₀
      obtain ⟨w', hw'⟩ := hkeep w
      exact ⟨w', by simp [hw', hw]⟩

/-- Given any finite subset `S : Set (Realization K)`, there exist a complex `K'`, a
homeomorphism `e : Realization K' ≃ₜ Realization K`, and a vertex subset `V : Set ι'` whose
vertex image under `e` equals `S`, preserving vertex finiteness and combinatorial manifold
dimension. -/
theorem exists_homeomorph_vertex_image_of_finite {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {S : Set (Realization K)} (hS : S.Finite) :
    ∃ (ι' : Type u) (K' : AbstractSimplicialComplex ι')
      (e : Realization K' ≃ₜ Realization K) (V : Set ι'),
      (Finite ι → Finite ι') ∧
      (∀ n, PreAbstractSimplicialComplex.IsCombinatorialManifold
        K.toPreAbstractSimplicialComplex n →
        @PreAbstractSimplicialComplex.IsCombinatorialManifold ι' (Classical.decEq ι')
          K'.toPreAbstractSimplicialComplex n) ∧
      e '' (K'.vertex '' V) = S := by
  obtain ⟨ι', K', e, hfin, hman, hvert⟩ :=
    exists_homeomorph_finset_vertex_image K hS.toFinset
  refine ⟨ι', K', e, {u : ι' | e (K'.vertex u) ∈ S}, hfin, hman, ?_⟩
  ext s
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact hu
  · intro hs
    obtain ⟨u, hu⟩ := hvert s (hS.mem_toFinset.mpr hs)
    exact ⟨K'.vertex u, ⟨u, by simpa [hu] using hs, rfl⟩, hu⟩

/-- Given a triangulation `e : Realization K ≃ₜ X` of a compact space `X` and a finite subset
`S : Set X`, there exist a finite complex `K'`, a homeomorphism `e' : Realization K' ≃ₜ X`, and a
vertex subset `V` whose vertex image under `e'` equals `S`, preserving combinatorial manifold
dimension. -/
theorem exists_vertex_image_of_compactSpace
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {ι : Type u}
    (K : AbstractSimplicialComplex ι) (e : Realization K ≃ₜ X) {S : Set X} (hS : S.Finite) :
    ∃ (ι' : Type u) (K' : AbstractSimplicialComplex ι')
      (e' : Realization K' ≃ₜ X) (V : Set ι'),
      Finite ι' ∧
      (∀ n, @PreAbstractSimplicialComplex.IsCombinatorialManifold ι (Classical.decEq ι)
          K.toPreAbstractSimplicialComplex n →
        @PreAbstractSimplicialComplex.IsCombinatorialManifold ι' (Classical.decEq ι')
          K'.toPreAbstractSimplicialComplex n) ∧
      e' '' (K'.vertex '' V) = S := by
  classical
  have := e.symm.compactSpace
  have hfin : Finite ι := (K.compactSpace_realization_iff_finite).mp inferInstance
  obtain ⟨ι', K', e₀, V, hfin', hman', hV⟩ :=
    K.exists_homeomorph_vertex_image_of_finite (hS.preimage e.injective.injOn)
  refine ⟨ι', K', e₀.trans e, V, hfin' hfin, hman', ?_⟩
  rw [← Set.image_preimage_eq S e.surjective, ← hV]
  ext y
  simp [Homeomorph.trans_apply]

end VertexPlacement

end AbstractSimplicialComplex
