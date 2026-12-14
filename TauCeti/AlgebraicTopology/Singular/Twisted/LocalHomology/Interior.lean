/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Detection
public import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# Local homology with local coefficients along compact subsets of the interior

Let `M` be a Hausdorff charted space modelled with corners, through `I`, on a real normed space
`E` of finite dimension `n`, such as a manifold with boundary modelled on the half-space `𝓡∂ n`,
and let `L` be a local coefficient system of modules on `M`. The interior `M° = I.interior M` is
an open subset of `M` and a manifold without boundary modelled on `E`
(`ModelWithCorners.instChartedSpaceInterior`). For a set `K` whose closure lies in `M°`, excision
identifies `Hₖ(M°, M° ∖ K; L|M°)` with `Hₖ(M, M ∖ K; L)`, compatibly with the restriction maps.
So Hatcher's Lemma 3.27 with twisted coefficients, known for manifolds without boundary
(`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact`,
`TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_eq_of_isCompact`),
holds on `M` for compact subsets `K` of the interior:

* `Hₖ(M, M ∖ K; L) = 0` for `k > n`
  (`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_subset_interior`);
* a class of `Hₙ(M, M ∖ K; L)` is determined by its restrictions to the local homology groups
  `Hₙ(M, M ∖ {x}; L)` at the points `x ∈ K`
  (`TauCeti.LocalCoefficientSystem.twistedLocalHomology_ext_of_subset_interior`);
* a family of local classes at the points of `K` that is locally the family of restrictions of a
  single class is the family of restrictions of exactly one class of `Hₙ(M, M ∖ K; L)`
  (in the namespace `TauCeti.LocalCoefficientSystem`,
  `existsUnique_twistedHomologyComplRestriction_eq_of_subset_interior`).

The excision isomorphism itself is `TauCeti.LocalCoefficientSystem.interiorExcisionIso`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Lemma 3.27 and the discussion of manifolds with
  boundary, and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology TauCeti

universe u' u

namespace TauCeti.LocalCoefficientSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

section Excision

variable {R : Type u'} [Ring R] (L : LocalCoefficientSystem.{u', u, u} R (TopCat.of M))

/-- The restriction of `L` to the interior of `M`. -/
private abbrev res : LocalCoefficientSystem.{u', u, u} R (TopCat.of (I.interior M)) :=
  (pullback (R := R)
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of (I.interior M), TopCat.of M))).obj L

omit [T2Space M] in
/-- Excision of the complement of the interior: for `K` with closure in the interior, the inclusion
`(M°, M° ∖ K) ⟶ (M, M ∖ K)` induces isomorphisms on twisted homology. -/
private lemma isIso_twistedHomologyMap_excisionMap_interior {K : Set M}
    (hK : closure K ⊆ I.interior M) (k : ℕ) :
    IsIso (TopPair.twistedHomologyMap (TopPair.excisionMap (X := TopCat.of M) (I.interior M) Kᶜ)
      L k) :=
  TopPair.isIso_twistedHomologyMap_excisionMap_of_closure_subset L
    (I.isOpen_interior_of_finiteDimensional M) hK k

omit [T2Space M] in
/-- The excision isomorphism `Hₖ(M°, M° ∖ K; L|M°) ≅ Hₖ(M, M ∖ K; L)` for `K` with closure in the
interior `M°`, from the local homology of the interior along the preimage of `K`, with coefficients
in the restriction of `L`, to the local homology of `M` along `K`: the map induced by the inclusion
of pairs `(M°, M° ∖ K) ⟶ (M, M ∖ K)` (`TauCeti.LocalCoefficientSystem.interiorExcisionIso_hom`). -/
def interiorExcisionIso {K : Set M} (hK : closure K ⊆ I.interior M) (k : ℕ) :
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of (I.interior M), TopCat.of M))).obj L).twistedLocalHomology
          (Subtype.val ⁻¹' K) k ≅
      L.twistedLocalHomology K k :=
  -- The universe of the fibres is pinned by passing the instance explicitly.
  @asIso _ _ _ _ _ (isIso_twistedHomologyMap_excisionMap_interior I L hK k)

omit [T2Space M] in
/-- The excision isomorphism to the interior is the map induced by the inclusion of pairs
`(M°, M° ∖ K) ⟶ (M, M ∖ K)`. -/
lemma interiorExcisionIso_hom {K : Set M} (hK : closure K ⊆ I.interior M) (k : ℕ) :
    (interiorExcisionIso I L hK k).hom =
      TopPair.twistedHomologyMap (TopPair.excisionMap (X := TopCat.of M) (I.interior M) Kᶜ) L
        k := by
  rw [interiorExcisionIso]
  rfl

omit [T2Space M] in
/-- The excision isomorphisms commute with the restriction maps. -/
private lemma interiorExcisionIso_hom_restriction {S T : Set M} (hT : closure T ⊆ I.interior M)
    (h : S ⊆ T) (k : ℕ) (a : (res I L).twistedLocalHomology (Subtype.val ⁻¹' T) k) :
    L.twistedHomologyComplRestriction h k ((interiorExcisionIso I L hT k).hom a) =
      (interiorExcisionIso I L ((closure_mono h).trans hT) k).hom
        ((res I L).twistedHomologyComplRestriction (preimage_mono (f := Subtype.val) h) k
          a) := by
  rw [interiorExcisionIso_hom, interiorExcisionIso_hom]
  exact (ConcreteCategory.congr_hom
    (twistedHomologyComplRestriction_preimage_comp_twistedHomologyMap_excisionMap L
      (I.interior M) h k) a).symm

omit [T2Space M] in
/-- The inverse excision isomorphisms commute with the restriction maps. -/
private lemma interiorExcisionIso_inv_restriction {S T : Set M} (hT : closure T ⊆ I.interior M)
    (h : S ⊆ T) (k : ℕ) (a : L.twistedLocalHomology T k) :
    (res I L).twistedHomologyComplRestriction (preimage_mono (f := Subtype.val) h) k
        ((interiorExcisionIso I L hT k).inv a) =
      (interiorExcisionIso I L ((closure_mono h).trans hT) k).inv
        (L.twistedHomologyComplRestriction h k a) := by
  conv_rhs => rw [← (interiorExcisionIso I L hT k).inv_hom_id_apply a,
    interiorExcisionIso_hom_restriction, Iso.hom_inv_id_apply]

end Excision

omit [FiniteDimensional ℝ E] in
private lemma closure_singleton_subset_interior {x : M} (hx : x ∈ I.interior M) :
    closure {x} ⊆ I.interior M := by
  rwa [closure_singleton, singleton_subset_iff]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- In the interior, the preimage of a point `y` of the interior is `{y}`. -/
private lemma preimage_val_singleton (y : I.interior M) :
    (Subtype.val ⁻¹' {(y : M)} : Set (I.interior M)) = {y} := by
  rw [← image_singleton, Subtype.val_injective.preimage_image]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma isCompact_preimage_val {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M) :
    IsCompact (Subtype.val ⁻¹' K : Set (I.interior M)) :=
  IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])

variable {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M)) {n : ℕ}

/-- **Twisted local homology of a compact subset of the interior vanishes above the dimension.**
Let `M` be a Hausdorff charted space modelled with corners on a real normed space of finite
dimension `n`, such as a manifold with boundary, and `L` a local coefficient system of modules on
`M`. For every compact subset `K` of the interior of `M`, `Hₖ(M, M ∖ K; L) = 0` for `k > n`. -/
theorem isZero_twistedHomology_ofSubset_compl_of_subset_interior (hn : finrank ℝ E = n)
    {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M) {k : ℕ} (hk : n < k) :
    IsZero (L.twistedLocalHomology K k) :=
  (isZero_twistedHomology_ofSubset_compl_of_isCompact (res I L) hn (isCompact_preimage_val I hK hKI)
    hk).of_iso (interiorExcisionIso I L (by rwa [hK.isClosed.closure_eq]) k).symm

/-- **A twisted local homology class of a compact subset of the interior is detected at its
points.** Let `M` be a Hausdorff charted space modelled with corners on a real normed space of
finite dimension `n`, such as a manifold with boundary, `L` a local coefficient system of modules
on `M` and `K` a compact subset of the interior of `M`. A class of `Hₙ(M, M ∖ K; L)` whose
restriction to `Hₙ(M, M ∖ {x}; L)` vanishes for every `x ∈ K` is zero. -/
theorem eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero_of_subset_interior
    (hn : finrank ℝ E = n) {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (α : L.twistedLocalHomology K n)
    (hα : ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n α = 0) :
    α = 0 := by
  have hKc : closure K ⊆ I.interior M := by rwa [hK.isClosed.closure_eq]
  let e := interiorExcisionIso I L hKc n
  -- Pull `α` back to the interior and detect it there, at the points of `K`.
  suffices e.inv α = 0 by
    rw [← e.inv_hom_id_apply α, this, map_zero]
  refine eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero (res I L) hn
    (isCompact_preimage_val I hK hKI) _ fun y hy ↦ ?_
  -- The restriction to `{y}` factors through the restriction to the preimage of `{y}`, which is
  -- read in `M` by excision.
  have hy' : (Subtype.val ⁻¹' {(y : M)} : Set (I.interior M)) ⊆ Subtype.val ⁻¹' K :=
    preimage_mono (singleton_subset_iff.2 hy)
  have hzero : (res I L).twistedHomologyComplRestriction hy' n (e.inv α) = 0 := by
    rw [interiorExcisionIso_inv_restriction I L hKc (singleton_subset_iff.2 hy), hα _ hy, map_zero]
  rw [← twistedHomologyComplRestriction_comp_apply (res I L)
    (preimage_val_singleton I y).symm.subset hy', hzero, map_zero]

/-- **Uniqueness of twisted local homology classes of a compact subset of the interior.** Let `M`
be a Hausdorff charted space modelled with corners on a real normed space of finite dimension `n`,
such as a manifold with boundary, `L` a local coefficient system of modules on `M` and `K` a compact
subset of the interior of `M`. Two classes of `Hₙ(M, M ∖ K; L)` with the same restrictions to
`Hₙ(M, M ∖ {x}; L)` for every `x ∈ K` are equal. -/
theorem twistedLocalHomology_ext_of_subset_interior (hn : finrank ℝ E = n) {K : Set M}
    (hK : IsCompact K) (hKI : K ⊆ I.interior M) {α β : L.twistedLocalHomology K n}
    (h : ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n α =
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n β) :
    α = β :=
  sub_eq_zero.1 (eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero_of_subset_interior I L
    hn hK hKI _ fun x hx ↦ by rw [map_sub, h x hx, sub_self])

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- At an interior point `y`, the restriction from the preimage of `{y}` in the interior to `{y}`
itself is injective: the two sets are equal. -/
private lemma twistedHomologyComplRestriction_singleton_injective (y : I.interior M) (k : ℕ) :
    Function.Injective ((res I L).twistedHomologyComplRestriction
      (preimage_val_singleton I y).symm.subset k) := by
  have := isIso_twistedHomologyComplRestriction_of_eq.{u, u, u} (res I L)
    (preimage_val_singleton I y).symm.subset (preimage_val_singleton I y).symm k
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The local class at an interior point `y`, read in the interior: the local class `α y` of `M`,
pulled back to the interior by excision and restricted from the preimage of `{y}` to `{y}`. -/
private def interiorLocalClass (α : ∀ x : M, L.twistedLocalHomology {x} n) (y : I.interior M) :
    (res I L).twistedLocalHomology {y} n :=
  (res I L).twistedHomologyComplRestriction
    (preimage_val_singleton I y).symm.subset n
    ((interiorExcisionIso I L (closure_singleton_subset_interior I y.property) n).inv (α y))

/-- A class of the interior along the preimage of `T` restricts at a point `y` of the preimage to
the interior local class of `α`, if its image in `M` restricts to `α y`. -/
private lemma twistedHomologyComplRestriction_eq_interiorLocalClass
    (α : ∀ x : M, L.twistedLocalHomology {x} n) {T : Set M} (hT : closure T ⊆ I.interior M)
    (β : (res I L).twistedLocalHomology (Subtype.val ⁻¹' T) n) {y : I.interior M}
    (hy : y ∈ Subtype.val ⁻¹' T)
    (hβ : L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n
      ((interiorExcisionIso I L hT n).hom β) = α y) :
    (res I L).twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β =
      interiorLocalClass I L α y := by
  -- Restrict through the preimage of `{y}`, where the class is read in `M` by excision.
  rw [interiorLocalClass, ← hβ,
    ← interiorExcisionIso_inv_restriction I L hT (singleton_subset_iff.2 hy), Iso.hom_inv_id_apply,
    twistedHomologyComplRestriction_comp_apply]

/-- Near a point of a compact subset `K` of the interior, a family of local classes of `M` that is
locally the family of restrictions of a single class gives a family of local classes of the
interior with the same property along the preimage of `K`. -/
private lemma exists_interiorLocalClass (α : ∀ x : M, L.twistedLocalHomology {x} n)
    {K : Set M} (y : I.interior M)
    (hα : ∃ U ∈ 𝓝[K] (y : M), ∃ β : L.twistedLocalHomology U n, ∀ z (hz : z ∈ U), z ∈ K →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hz) n β = α z) :
    ∃ V ∈ 𝓝[Subtype.val ⁻¹' K] y, ∃ β : (res I L).twistedLocalHomology V n,
      ∀ z (hz : z ∈ V), z ∈ Subtype.val ⁻¹' K →
        (res I L).twistedHomologyComplRestriction (singleton_subset_iff.2 hz) n β =
          interiorLocalClass I L α z := by
  obtain ⟨U, hU, β, hβ⟩ := hα
  -- Shrink `U` into the image `C` of a compact neighbourhood of `y` in the interior, a closed
  -- neighbourhood of `y` in `M` inside the interior.
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  obtain ⟨C, hC, -, hCc⟩ := local_compact_nhds (x := y) Filter.univ_mem
  have hCn : Subtype.val '' C ∈ 𝓝 (y : M) :=
    (I.isOpen_interior_of_finiteDimensional M).isOpenMap_subtypeVal.image_mem_nhds hC
  have hWI : closure (U ∩ Subtype.val '' C) ⊆ I.interior M :=
    (closure_minimal inter_subset_right (hCc.image continuous_subtypeVal).isClosed).trans
      (image_subset_range _ _ |>.trans Subtype.range_coe.subset)
  refine ⟨Subtype.val ⁻¹' (U ∩ Subtype.val '' C), ?_,
    (interiorExcisionIso I L hWI n).inv (L.twistedHomologyComplRestriction inter_subset_left n β),
    fun z hz hzK ↦ twistedHomologyComplRestriction_eq_interiorLocalClass I L α hWI _ hz ?_⟩
  · obtain ⟨V, hV, hVK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (Filter.inter_mem (inter_mem_nhdsWithin K hCn) hU)
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, continuous_subtypeVal.continuousAt hV,
      fun z hz ↦ ⟨(hVK hz).2, (hVK hz).1.2⟩⟩
  · rw [Iso.inv_hom_id_apply, twistedHomologyComplRestriction_comp_apply]
    exact hβ _ hz.1 hzK

/-- **Existence of twisted local homology classes of a compact subset of the interior.** Let `M`
be a Hausdorff charted space modelled with corners on a real normed space of finite dimension `n`,
such as a manifold with boundary, `L` a local coefficient system of modules on `M` and `K` a
compact subset of the interior of `M`, and let `α x ∈ Hₙ(M, M ∖ {x}; L)` be local classes that are
locally restrictions of a single class: every `x ∈ K` has a neighbourhood `U` within `K` and a
class of `Hₙ(M, M ∖ U; L)` restricting to `α y` at each point `y ∈ U ∩ K`. Then some class of
`Hₙ(M, M ∖ K; L)` restricts to `α x` at every `x ∈ K`. -/
theorem exists_twistedHomologyComplRestriction_eq_of_subset_interior (hn : finrank ℝ E = n)
    {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (α : ∀ x : M, L.twistedLocalHomology {x} n)
    (hα : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ β : L.twistedLocalHomology U n, ∀ y (hy : y ∈ U), y ∈ K →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β = α y) :
    ∃ γ : L.twistedLocalHomology K n,
      ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ =
        α x := by
  have hKc : closure K ⊆ I.interior M := by rwa [hK.isClosed.closure_eq]
  -- Glue the interior local classes along the preimage of `K` in the interior, and excise.
  obtain ⟨γ, hγ⟩ := exists_twistedHomologyComplRestriction_eq_of_isCompact (res I L) hn
    (isCompact_preimage_val I hK hKI) (interiorLocalClass I L α)
    fun y hy ↦ exists_interiorLocalClass I L α y (hα y hy)
  refine ⟨(interiorExcisionIso I L hKc n).hom γ, fun x hx ↦ ?_⟩
  let y : I.interior M := ⟨x, hKI hx⟩
  -- The restriction of `γ` to the preimage of `{x}` is determined by its restriction to `{y}`.
  have hγx : (res I L).twistedHomologyComplRestriction
      (preimage_mono (f := Subtype.val) (singleton_subset_iff.2 hx)) n γ =
        (interiorExcisionIso I L (closure_singleton_subset_interior I y.property) n).inv (α x) :=
    twistedHomologyComplRestriction_singleton_injective I L y n <| by
      rw [twistedHomologyComplRestriction_comp_apply]
      exact hγ y hx
  rw [interiorExcisionIso_hom_restriction I L hKc (singleton_subset_iff.2 hx), hγx,
    Iso.inv_hom_id_apply]

/-- **Twisted local homology classes of a compact subset of the interior are glued from local
data.** Let `M` be a Hausdorff charted space modelled with corners on a real normed space of finite
dimension `n`, such as a manifold with boundary, `L` a local coefficient system of modules on `M`
and `K` a compact subset of the interior of `M`, and let `α x ∈ Hₙ(M, M ∖ {x}; L)` be local classes
such that every `x ∈ K` has a neighbourhood `U` within `K` and a class of `Hₙ(M, M ∖ U; L)`
restricting to `α y` at each point `y ∈ U ∩ K`. Then exactly one class of `Hₙ(M, M ∖ K; L)`
restricts to `α x` at every `x ∈ K`. This is Hatcher's Lemma 3.27(a) with coefficients in a local
system, for compact subsets of the interior of a manifold with boundary. -/
theorem existsUnique_twistedHomologyComplRestriction_eq_of_subset_interior
    (hn : finrank ℝ E = n) {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (α : ∀ x : M, L.twistedLocalHomology {x} n)
    (hα : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ β : L.twistedLocalHomology U n, ∀ y (hy : y ∈ U), y ∈ K →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β = α y) :
    ∃! γ : L.twistedLocalHomology K n,
      ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ =
        α x := by
  obtain ⟨γ, hγ⟩ := exists_twistedHomologyComplRestriction_eq_of_subset_interior I L hn hK hKI α hα
  exact ⟨γ, hγ, fun δ hδ ↦ twistedLocalHomology_ext_of_subset_interior I L hn hK hKI fun x hx ↦ by
    rw [hδ x hx, hγ x hx]⟩

end TauCeti.LocalCoefficientSystem
