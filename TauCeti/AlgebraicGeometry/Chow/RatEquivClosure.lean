/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# The closure of a rational equivalence

Let `j : U ⟶ X` be a quasi-compact preimmersion, for instance an open immersion into a locally
Noetherian scheme or the inclusion of a fibre of a morphism. A rational equivalence on `U`, given by
integral closed subschemes `W_b` of `U` with rational functions `r_b`, has a closure in `X`: the
scheme-theoretic images `V_b` of the `W_b ⟶ U ⟶ X`, with the same rational functions. Indeed
`W_b ⟶ V_b` is a dominant preimmersion of integral schemes, so it induces isomorphisms of function
fields and of all local rings, and orders of vanishing at the points of `W_b` do not change.

If `j` shifts the dimensions of points by a constant `d`, a family of dimension `n + 1` on `U` gives
one of dimension `n + d + 1` on `X`. The shift is `0` for an open subscheme of a scheme locally of
finite type over a field, and `dim {y}⁻` for the inclusion of the fibre over `y`
(`TauCeti.AlgebraicGeometry.height_fiberι_eq_height_add_height`).

## Main definitions and results

* `Chow.RatEquivFamily.closure`: the closure in `X` of a family on `U`.
* `Chow.RatEquivFamily.range_i_closure`: the members of the closure are supported on the closures
  of the members of the family.
* `Chow.RatEquivFamily.functionFieldMap_toImage_r_closure`: the rational functions of the closure
  pull back to those of the family.
* `Chow.RatEquivFamily.component_closure_apply` and `Chow.RatEquivFamily.cycle_closure_apply`: on
  `U`, the summands and the cycle of the closure are those of the family.
* `Chow.RatEquivFamily.support_cycle_closure_subset`: the cycle of the closure is supported on the
  closure of the image of `U`.
* `Chow.RatEquivFamily.cycle_closure_eq_map`: if `d = 0` and the closure has no components outside
  `U`, its cycle is the pushforward of the cycle of the family. By
  `Chow.RatEquivFamily.component_closure_apply_eq_zero` this can be checked by extending the
  rational functions to units near the points outside `U`.
-/

public section

open AlgebraicGeometry Order CategoryTheory Topology

universe u

namespace TauCeti.AlgebraicGeometry.Chow.RatEquivFamily

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsPreimmersion j] {n n' : ℤ} (G : RatEquivFamily U n)

omit [IsPreimmersion j] in
/-- The closure in `X` of a member `W_b` of a family on `U` is supported on the closure of `W_b`. -/
private lemma range_imageι_comp (b : G.ι) :
    Set.range (G.i b ≫ j).imageι = _root_.closure (j '' Set.range (G.i b)) := by
  rw [Scheme.Hom.range_imageι_of_isReduced, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]

/-- The closure in `X` of a family on `U`, for a quasi-compact preimmersion `j : U ⟶ X` which
increases the dimensions of points by `d`: the scheme-theoretic images of the members, with the same
rational functions. It is exposed because the members of the closure are indexed by `G.ι`: the
lemmas `range_i_closure` and `component_closure_apply` below are stated over `G.ι`. -/
@[expose] noncomputable def closure [QuasiCompact j] {d : ℕ} (hd : ∀ u, height (j u) = height u + d)
    (hn : n + d = n') : RatEquivFamily X n' where
  ι := G.ι
  W b := (G.i b ≫ j).image
  i b := (G.i b ≫ j).imageι
  genericPoint_mem b := by
    obtain ⟨e, he, hen⟩ := mem_pointsOfDimension.mp (G.genericPoint_mem b)
    refine mem_pointsOfDimension.mpr ⟨e + d, ?_, by push_cast; omega⟩
    rw [← Scheme.Hom.height_apply_eq_height (G.i b ≫ j).imageι,
      ← (G.i b ≫ j).toImage.genericPoint_eq_of_isDominant, ← Scheme.Hom.comp_apply,
      Scheme.Hom.toImage_imageι, Scheme.Hom.comp_apply, hd, Scheme.Hom.height_apply_eq_height, he]
    norm_cast
  r b :=
    Units.map (inv (G.i b ≫ j).toImage.functionFieldMap).hom.toMonoidHom (G.r b)
  locallyFinite := by
    simp_rw [range_imageι_comp]
    refine LocallyFinite.closure fun x ↦ ?_
    obtain ⟨A, hA, hxA, hK⟩ := j.exists_isOpen_mem_isCompact_preimage x
    refine ⟨A, hA.mem_nhds hxA, ?_⟩
    simpa only [Set.image_inter_nonempty_iff] using
      G.locallyFinite.finite_nonempty_inter_compact hK

/-- The members of the closure in `X` of a family on `U` are supported on the closures in `X` of the
members of the family. -/
lemma range_i_closure [QuasiCompact j] {d : ℕ} (hd : ∀ u, height (j u) = height u + d)
    (hn : n + d = n') (b : G.ι) :
    Set.range ((G.closure j hd hn).i b) = _root_.closure (j '' Set.range (G.i b)) :=
  range_imageι_comp j G b

/-- The rational functions of the closure in `X` of a family on `U` pull back to those of the
family. -/
lemma functionFieldMap_toImage_r_closure [QuasiCompact j] {d : ℕ}
    (hd : ∀ u, height (j u) = height u + d) (hn : n + d = n') (b : G.ι) :
    (G.i b ≫ j).toImage.functionFieldMap ((G.closure j hd hn).r b).val = G.r b :=
  -- by definition, the rational function of the closure is the inverse image of `G.r b`
  IsIso.inv_hom_id_apply (G.i b ≫ j).toImage.functionFieldMap (G.r b).val

variable [QuasiCompact j] [IsLocallyNoetherian X] {d : ℕ} (hd : ∀ u, height (j u) = height u + d)
  (hn : n + d = n')

variable {G} in
/-- On `U`, the summands of the closure of a family are the summands of the family. -/
lemma component_closure_apply [IsLocallyNoetherian U] (b : G.ι) (u : U) :
    (G.closure j hd hn).component b (j u) = G.component b u := by
  by_cases hu : u ∈ Set.range (G.i b)
  · obtain ⟨v, rfl⟩ := hu
    have : IsLocallyNoetherian (G.i b ≫ j).image :=
      LocallyOfFiniteType.isLocallyNoetherian (G.i b ≫ j).imageι
    have hv : j (G.i b v) = (G.i b ≫ j).imageι ((G.i b ≫ j).toImage v) := by
      rw [← Scheme.Hom.comp_apply (G.i b ≫ j).toImage, Scheme.Hom.toImage_imageι,
        Scheme.Hom.comp_apply]
    rw [hv]
    refine ((G.closure j hd hn).component_apply b _).trans ?_
    rw [component_apply]
    refine ((G.i b ≫ j).toImage.ord_functionFieldMap_of_isIso_stalkMap (w := v) _).symm.trans ?_
    simp [closure]
  · rw [component_apply_eq_zero_of_notMem_range _ _ hu]
    refine (G.closure j hd hn).component_apply_eq_zero_of_notMem_range b ?_
    rw [range_i_closure, ← Set.mem_preimage,
      ← j.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      (G.i b).isClosedEmbedding.isClosed_range.closure_eq]
    exact hu

/-- **Closure of a rational equivalence.** On `U`, the cycle of the closure in `X` of a family is
the cycle of the family. This is not a simp lemma, as `simp` rewrites the left-hand side with
`cycle_apply`. -/
lemma cycle_closure_apply [IsLocallyNoetherian U] (u : U) :
    (G.closure j hd hn).cycle (j u) = G.cycle u := by
  rw [cycle_apply, cycle_apply]
  exact finsum_congr fun b ↦ component_closure_apply j hd hn b u

/-- The cycle of the closure in `X` of a family on `U` is supported on the closure of `U`. -/
lemma support_cycle_closure_subset :
    (G.closure j hd hn).cycle.support ⊆ _root_.closure (Set.range j) := by
  intro x hx
  -- the members of the closure are indexed by `G.ι`, by definition
  obtain ⟨b, hb⟩ : ∃ b : G.ι, (G.closure j hd hn).component b x ≠ 0 := by
    by_contra! h
    exact hx ((cycle_apply _ x).trans (finsum_eq_zero_of_forall_eq_zero h))
  have h := (G.closure j hd hn).support_component_subset b hb
  rw [range_i_closure] at h
  exact closure_mono (Set.image_subset_range j _) h

variable {G} in
/-- Let `x` be a point of `X` and `V` an open neighbourhood of `x` with a unit `a` on it. If the
rational function of a member of a family on `U` is the restriction of `a`, then the corresponding
summand of the closure of the family has coefficient zero at `x`. -/
lemma component_closure_apply_eq_zero (b : G.ι) {V : X.Opens} {x : X} (hx : x ∈ V)
    {a : Γ(X, V)} (ha : IsUnit a)
    (h : ∀ [Nonempty ((G.i b ≫ j) ⁻¹ᵁ V)],
      (G.W b).germToFunctionField ((G.i b ≫ j) ⁻¹ᵁ V) ((G.i b ≫ j).app V a) = G.r b) :
    (G.closure j hd hn).component b x = 0 := by
  by_cases hxb : x ∈ Set.range (G.i b ≫ j).imageι
  · obtain ⟨w, rfl⟩ := hxb
    let q := (G.i b ≫ j).toImage
    let ι := (G.i b ≫ j).imageι
    have hq : q ≫ ι = G.i b ≫ j := (G.i b ≫ j).toImage_imageι
    have : IsLocallyNoetherian (G.i b ≫ j).image := LocallyOfFiniteType.isLocallyNoetherian ι
    have : Nonempty (ι ⁻¹ᵁ V) := ⟨⟨w, hx⟩⟩
    have : Nonempty ((G.i b ≫ j) ⁻¹ᵁ V) := by
      obtain ⟨y, hy⟩ := q.denseRange.exists_mem_open (ι ⁻¹ᵁ V).isOpen ⟨w, hx⟩
      exact ⟨⟨y, by rw [← hq]; exact hy⟩⟩
    refine ((G.closure j hd hn).component_apply b w).trans ?_
    have hr : ((G.closure j hd hn).r b).val =
        (G.i b ≫ j).image.germToFunctionField (ι ⁻¹ᵁ V) (ι.app V a) := by
      apply q.functionFieldMap.hom.injective
      have key (f : G.W b ⟶ X) (hf : q ≫ ι = f) [Nonempty (f ⁻¹ᵁ V)] :
          (G.W b).germToFunctionField (f ⁻¹ᵁ V) (f.app V a) =
            q.functionFieldMap ((G.i b ≫ j).image.germToFunctionField (ι ⁻¹ᵁ V) (ι.app V a)) := by
        subst hf
        exact congr($(q.germToFunctionField_functionFieldMap (ι ⁻¹ᵁ V)) (ι.app V a)).symm
      exact (G.functionFieldMap_toImage_r_closure j hd hn b).trans (h.symm.trans (key _ hq))
    exact (congrArg (fun r ↦ Scheme.ord r w) hr).trans (Scheme.ord_of_isUnit (ha.map _) hx)
  · exact (G.closure j hd hn).component_apply_eq_zero_of_notMem_range b hxb

/-- For a preimmersion that preserves the dimensions of points, such as an open immersion of schemes
locally of finite type over a field: if the summands of the closure of a family have no component
outside `U`, the cycle of the closure is the pushforward of the cycle of the family. -/
lemma cycle_closure_eq_map [IsLocallyNoetherian U] (hd : ∀ u, height (j u) = height u + (0 : ℕ))
    (hn : n + (0 : ℕ) = n')
    (h : ∀ b, ∀ x ∉ Set.range j, (G.closure j hd hn).component b x = 0) :
    (G.closure j hd hn).cycle = AlgebraicCycle.map j height height G.cycle := by
  ext x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hx
    rw [cycle_closure_apply, AlgebraicCycle.map_height_apply_of_isPreimmersion j
      (by simpa using hd u)]
  · rw [cycle_apply, AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx]
    exact finsum_eq_zero_of_forall_eq_zero fun b ↦ h b x hx

end TauCeti.AlgebraicGeometry.Chow.RatEquivFamily
