/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.OrderFilterFan.Star

/-!
# Singleton-flat stars of matroid order-filter fans

For a singleton flat `{i}` of a finite matroid `M`, the factor on `{i}` in the star decomposition
from `TauCeti.Combinatorics.Matroid.OrderFilterFan.Star` vanishes modulo constants, so the star
of the ray `e_i` is equivalent as a fan to `Σ_(M ／ {i}, P ／ {i})`, where
`P ／ {i} = {H | i ∉ H ∧ insert i H ∈ P ∧ H.Nonempty}`. This covers both the element-ray case
`{i} ∉ P` (`Matroid.orderFilterStarSingletonEquiv`,
`Matroid.reducedOrderFilterStarSingletonEquiv`) and the flat-ray case `{i} ∈ P`
(`Matroid.orderFilterStarSingletonMemEquiv`, `Matroid.reducedOrderFilterStarSingletonMemEquiv`).
The singleton hypothesis is essential: in the reduced case we also assume `M.IsNonloop i` so that
the element ray lies in the reduced fan and contraction drops ranks by one.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, Proposition 3.5.
-/

public noncomputable section

open Set Submodule TauCeti TauCeti.Toric

namespace Matroid

variable {α : Type*} {M : Matroid α} {P C C' : Set (Set α)} {I I' : Set α} {i : α}

/-! ### Singleton-flat stars -/

section SingletonStar

/-- For a singleton `{i}`, the space of functions modulo constants is unique (trivial). -/
@[instance_reducible]
private def uniqueQuotientByConstantsSingleton (R : Type*) [Ring R] (i : α) :
    Unique (QuotientByConstants R ({i} : Set α)) where
  default := 0
  uniq q := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    refine mem_span_singleton.2 ⟨v ⟨i, rfl⟩, funext fun e ↦ ?_⟩
    rw [show e = ⟨i, rfl⟩ from Subtype.ext e.property]; simp

private theorem contractPair_compatible_of_mem_elements (hP : M.IsOrderFilter P)
    (hFi : M.IsFlat {i}) (h : M.IsOrderFilterCompatible P I C) (hiI : i ∈ I) :
    (M ／ {i}).IsOrderFilterCompatible (contractFilter P i) (I \ {i}) ((· \ {i}) '' C) := by
  have hiC : ∀ G ∈ C, i ∈ G := fun G hG ↦ h.subset_of_mem G hG hiI
  have hcl_eq : (M ／ {i}).closure (I \ {i}) = M.closure I \ {i} := by
    rw [contract_closure_eq, sdiff_union_self, union_eq_left.2 (singleton_subset_iff.2 hiI)]
  have hnot_eq : {i} ∉ P := fun hmem ↦ h.closure_notMem <| by
    by_cases hIeq : I = {i}
    · rwa [hIeq, hFi.closure]
    · exact hP.mem_of_subset hmem (M.isFlat_closure I)
        ((singleton_subset_iff.2 hiI).trans (M.subset_closure I h.subset_ground))
        ((M.closure_subset_ground I).ssubset_of_ne h.closure_ne_ground)
  exact
    { isChain := by
        rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ hne
        exact (h.isChain hG₁ hG₂ fun he ↦ hne (by rw [he])).imp
          sdiff_subset_sdiff_left sdiff_subset_sdiff_left
      subset_ground := by rw [contract_ground]; exact sdiff_subset_sdiff_left h.subset_ground
      subset_filter := by
        rintro _ ⟨G, hG, rfl⟩
        refine mem_contractFilter_iff.2 ⟨fun hm ↦ hm.2 rfl, ?_, sdiff_nonempty.2 fun hsub ↦
          hnot_eq ((Subset.antisymm hsub (singleton_subset_iff.2 (hiC G hG))) ▸ h.subset_filter hG)⟩
        rw [insert_sdiff_singleton, insert_eq_of_mem (hiC G hG)]; exact h.subset_filter hG
      isFlat := by
        rintro _ ⟨G, hG, rfl⟩
        refine (isFlat_contract_iff hFi.subset_ground).2 ?_
        rw [sdiff_union_self, union_eq_left.2 (singleton_subset_iff.2 (hiC G hG))]
        exact ⟨h.isFlat G hG, disjoint_sdiff_left⟩
      subset_of_mem := by
        rintro _ ⟨G, hG, rfl⟩; exact sdiff_subset_sdiff_left (h.subset_of_mem G hG)
      ssubset_ground_of_mem := by
        rintro _ ⟨G, hG, rfl⟩
        rw [contract_ground]
        have hGE := h.ssubset_ground_of_mem G hG
        refine ⟨sdiff_subset_sdiff_left hGE.1, fun heq ↦ hGE.not_subset fun x hx ↦ ?_⟩
        by_cases hxi : x = i
        · exact hxi ▸ hiC G hG
        · exact (heq ⟨hx, hxi⟩).1
      closure_notMem := fun hm ↦ h.closure_notMem <| by
        rw [hcl_eq] at hm
        have hins : insert i (M.closure I \ {i}) = M.closure I := by
          rw [insert_sdiff_singleton,
            insert_eq_of_mem (M.mem_closure_of_mem' hiI (h.subset_ground hiI))]
        exact hins ▸ (mem_contractFilter_iff.1 hm).2.1
      closure_ne_ground := fun heq ↦ h.closure_ne_ground <| by
        rw [hcl_eq, contract_ground] at heq
        refine Subset.antisymm (M.closure_subset_ground I) fun x hx ↦ ?_
        by_cases hxi : x = i
        · exact hxi ▸ M.mem_closure_of_mem' hiI (h.subset_ground hiI)
        · have hx' : x ∈ M.E \ {i} := ⟨hx, hxi⟩
          rw [← heq] at hx'
          exact hx'.1 }

private theorem mem_elements_compatible_of_contractPair (hFi : M.IsFlat {i})
    (hnot : {i} ∉ P)
    (h' : (M ／ {i}).IsOrderFilterCompatible (contractFilter P i) I' C') :
    M.IsOrderFilterCompatible P (insert i I') (insert i '' C') ∧
    i ∈ insert i I' := by
  have hiE : i ∈ M.E := singleton_subset_iff.1 hFi.subset_ground
  have hcl_eq : M.closure (insert i I') = insert i ((M ／ {i}).closure I') := by
    rw [contract_closure_eq, union_singleton, insert_sdiff_singleton,
      insert_eq_of_mem (M.mem_closure_of_mem' (mem_insert i I') hiE)]
  refine ⟨{
    isChain := by
      rintro _ ⟨H₁, hH₁, rfl⟩ _ ⟨H₂, hH₂, rfl⟩ hne'
      exact (h'.isChain hH₁ hH₂ fun he ↦ hne' (by rw [he])).imp
        insert_subset_insert insert_subset_insert
    subset_ground := insert_subset hiE (h'.subset_ground.trans sdiff_subset)
    subset_filter := by
      rintro _ ⟨H, hH, rfl⟩; exact (mem_contractFilter_iff.1 (h'.subset_filter hH)).2.1
    isFlat := by
      rintro _ ⟨H, hH, rfl⟩
      simpa [union_singleton] using ((isFlat_contract_iff hFi.subset_ground).1 (h'.isFlat H hH)).1
    subset_of_mem := by rintro _ ⟨H, hH, rfl⟩; exact insert_subset_insert (h'.subset_of_mem H hH)
    ssubset_ground_of_mem := by
      rintro _ ⟨H, hH, rfl⟩
      have hHE := h'.ssubset_ground_of_mem H hH
      rw [contract_ground] at hHE
      refine ⟨insert_subset hiE (hHE.1.trans sdiff_subset), fun hsub ↦ ?_⟩
      obtain ⟨x, ⟨hxE, hxi⟩, hxH⟩ := exists_of_ssubset hHE
      exact (mem_insert_iff.1 (hsub hxE)).elim (hxi ·) hxH
    closure_notMem := fun hm ↦ by
      rw [hcl_eq] at hm
      by_cases hcl_empty : (M ／ {i}).closure I' = ∅
      · rw [hcl_empty, insert_empty_eq] at hm; exact hnot hm
      · exact h'.closure_notMem (mem_contractFilter_iff.2
          ⟨by rw [contract_closure_eq]; exact fun h ↦ h.2 rfl,
          hm, ne_empty_iff_nonempty.1 hcl_empty⟩)
    closure_ne_ground := fun heq ↦ h'.closure_ne_ground <| by
      rw [hcl_eq] at heq; rw [contract_ground]; ext x
      constructor
      · intro hx
        have hxi : x ≠ i := by rw [contract_closure_eq] at hx; exact hx.2
        have hx' : x ∈ insert i ((M ／ {i}).closure I') := mem_insert_of_mem i hx
        rw [heq] at hx'
        exact ⟨hx', hxi⟩
      · rintro ⟨hxE, hxi⟩
        exact (mem_insert_iff.1 (heq.symm ▸ hxE)).resolve_left hxi }, mem_insert i I'⟩

private theorem map_orderFilterCone_split_singleton_le (hFi : M.IsFlat {i})
    (h : M.IsOrderFilterCompatible P I C) (hiI : i ∈ I) :
    Submodule.span (Nonneg ℝ)
      (((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFi.subset_ground)) ''
        range (M.orderFilterGenerator ℝ I C)) ≤
      (M ／ {i}).orderFilterCone (I \ {i}) ((· \ {i}) '' C) := by
  have hFE := hFi.subset_ground
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.snd_apply]
  cases x with
  | inl e =>
    by_cases hei : e.val = i
    · rw [orderFilterGenerator_inl, hei, splitMap_indicatorClass_self ℝ M {i} hFE]
      exact Submodule.zero_mem _
    · have hmem := (M ／ {i}).orderFilterGenerator_mem_orderFilterCone
        (I := I \ {i}) (C := (· \ {i}) '' C) (.inl ⟨e.val, e.property, hei⟩)
      have heq : (splitMap ℝ M {i} hFE (M.orderFilterGenerator ℝ I C (.inl e))).2 =
          (M ／ {i}).orderFilterGenerator ℝ (I \ {i}) ((· \ {i}) '' C)
            (.inl ⟨e.val, e.property, hei⟩) := by
        rw [orderFilterGenerator_inl, indicatorClass_def, splitMap_mk,
          orderFilterGenerator_inl, indicatorClass_def]
        exact congrArg Submodule.Quotient.mk (funext fun _ ↦ rfl)
      exact heq.symm ▸ hmem
  | inr G =>
    rw [orderFilterGenerator_inr, splitMap_indicatorClass_of_superset ℝ M {i} hFE
      (singleton_subset_iff.2 (h.subset_of_mem G G.property hiI))]
    have hmem := (M ／ {i}).orderFilterGenerator_mem_orderFilterCone
      (I := I \ {i}) (C := (· \ {i}) '' C) (.inr ⟨G.val \ {i}, G.val, G.property, rfl⟩)
    rwa [orderFilterGenerator_inr, indicatorClass_def] at hmem

private theorem contract_orderFilterCone_le_split (hFi : M.IsFlat {i})
    (h : M.IsOrderFilterCompatible P I C) (hiI : i ∈ I) :
    (M ／ {i}).orderFilterCone (I \ {i}) ((· \ {i}) '' C) ≤
      Submodule.span (Nonneg ℝ)
        (((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFi.subset_ground)) ''
          range (M.orderFilterGenerator ℝ I C)) := by
  have hFE := hFi.subset_ground
  let LHS : PointedCone ℝ (QuotientByConstants ℝ (M.E \ {i} : Set α)) :=
    Submodule.span (Nonneg ℝ)
      (((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFE)) '' range (M.orderFilterGenerator ℝ I C))
  refine (orderFilterCone_le (M := M ／ {i}) (σ := LHS)).2 fun j ↦ ?_
  cases j with
  | inl e =>
    have heq : ((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFE))
        (M.orderFilterGenerator ℝ I C (.inl ⟨e.val, e.property.1⟩)) =
        (M ／ {i}).orderFilterGenerator ℝ (I \ {i}) ((· \ {i}) '' C) (.inl e) := by
      simp only [LinearMap.comp_apply, LinearMap.snd_apply]
      rw [orderFilterGenerator_inl, indicatorClass_def, splitMap_mk,
        orderFilterGenerator_inl, indicatorClass_def]
      exact congrArg Submodule.Quotient.mk (funext fun _ ↦ rfl)
    have hmem : ((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFE))
        (M.orderFilterGenerator ℝ I C (.inl ⟨e.val, e.property.1⟩)) ∈ LHS :=
      Submodule.subset_span ⟨_, mem_range_self _, rfl⟩
    rwa [heq] at hmem
  | inr H =>
    obtain ⟨G, hGC, hHG⟩ := H.property
    have heq : ((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFE))
        (M.orderFilterGenerator ℝ I C (.inr ⟨G, hGC⟩)) =
        (M ／ {i}).orderFilterGenerator ℝ (I \ {i}) ((· \ {i}) '' C) (.inr H) := by
      simp only [LinearMap.comp_apply, LinearMap.snd_apply]
      rw [orderFilterGenerator_inr,
        splitMap_indicatorClass_of_superset ℝ M {i} hFE
          (singleton_subset_iff.2 (h.subset_of_mem G hGC hiI)),
        orderFilterGenerator_inr, indicatorClass_def]
      exact congrArg (fun S : Set α ↦
        (Submodule.Quotient.mk ((Subtype.val ⁻¹' S : Set (M.E \ {i} : Set α)).indicator 1) :
          QuotientByConstants ℝ (M.E \ {i} : Set α))) hHG
    have hmem : ((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFE))
        (M.orderFilterGenerator ℝ I C (.inr ⟨G, hGC⟩)) ∈ LHS :=
      Submodule.subset_span ⟨_, mem_range_self _, rfl⟩
    rwa [heq] at hmem

private theorem map_orderFilterCone_split_singleton (hFi : M.IsFlat {i})
    (h : M.IsOrderFilterCompatible P I C) (hiI : i ∈ I) :
    PointedCone.map
        ((letI := uniqueQuotientByConstantsSingleton ℝ i
          (coneQuotientSplitRealEquiv M {i} hFi.subset_ground (M.orderFilterCone {i} ∅)
            (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans
              (LinearEquiv.uniqueProd (R := ℝ))).toLinearMap.comp
          (Submodule.span ℝ (M.orderFilterCone {i} ∅ : Set (QuotientByConstants ℝ M.E))).mkQ)
        (M.orderFilterCone I C) =
      (M ／ {i}).orderFilterCone (I \ {i}) ((· \ {i}) '' C) := by
  let := uniqueQuotientByConstantsSingleton ℝ i
  have hFE := hFi.subset_ground
  have hf_eq :
      ((coneQuotientSplitRealEquiv M {i} hFE (M.orderFilterCone {i} ∅)
          (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans
            (LinearEquiv.uniqueProd (R := ℝ))).toLinearMap.comp
        (Submodule.span ℝ (M.orderFilterCone {i} ∅ : Set (QuotientByConstants ℝ M.E))).mkQ =
      (LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFE) :=
    LinearMap.ext fun q ↦
      congrArg Prod.snd (coneQuotientSplitRealEquiv_mk M {i} hFE _ _ q)
  rw [hf_eq, orderFilterCone_def, PointedCone.map, PointedCone.hull, Submodule.map_span]
  let LHS : PointedCone ℝ (QuotientByConstants ℝ (M.E \ {i} : Set α)) :=
    Submodule.span (Nonneg ℝ)
      (((LinearMap.snd ℝ _ _).comp (splitMap ℝ M {i} hFE)) '' range (M.orderFilterGenerator ℝ I C))
  let RHS : PointedCone ℝ (QuotientByConstants ℝ (M.E \ {i} : Set α)) :=
    (M ／ {i}).orderFilterCone (I \ {i}) ((· \ {i}) '' C)
  change LHS = RHS
  exact le_antisymm
    (map_orderFilterCone_split_singleton_le hFi h hiI)
    (contract_orderFilterCone_le_split hFi h hiI)

private theorem contract_flag_recover
    (h' : (M ／ {i}).IsOrderFilterCompatible (contractFilter P i) I' C') :
    insert i I' \ {i} = I' ∧ (· \ {i}) '' (insert i '' C') = C' := by
  have hiI' : i ∉ I' := fun hi ↦ (h'.subset_ground hi).2 rfl
  refine ⟨insert_sdiff_self_of_notMem hiI', ?_⟩
  ext H
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    have hiK : i ∉ K := fun hi ↦ ((h'.ssubset_ground_of_mem K hK).1 hi).2 rfl
    rwa [insert_sdiff_self_of_notMem hiK]
  · intro hH
    have hiH : i ∉ H := fun hi ↦ ((h'.ssubset_ground_of_mem H hH).1 hi).2 rfl
    exact ⟨insert i H, ⟨H, hH, rfl⟩, insert_sdiff_self_of_notMem hiH⟩

private theorem map_star_singleton_eq_of_split (hFi : M.IsFlat {i})
    (h : M.IsOrderFilterCompatible P I C) (hiI : i ∈ I)
    {ξ : PointedCone ℝ (QuotientByConstants ℝ M.E ⧸
      Submodule.span ℝ (M.orderFilterCone {i} ∅ : Set (QuotientByConstants ℝ M.E)))}
    (hξ : PointedCone.map
        (letI := uniqueQuotientByConstantsSingleton ℝ i
         ((coneQuotientSplitRealEquiv M {i} hFi.subset_ground (M.orderFilterCone {i} ∅)
           (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans
             (LinearEquiv.uniqueProd (R := ℝ))).toLinearMap) ξ =
      (M ／ {i}).orderFilterCone (I \ {i}) ((· \ {i}) '' C)) :
    (M.orderFilterCone I C).map (Submodule.span ℝ
      (M.orderFilterCone {i} ∅ : Set (QuotientByConstants ℝ M.E))).mkQ = ξ := by
  let := uniqueQuotientByConstantsSingleton ℝ i
  let eR := (coneQuotientSplitRealEquiv M {i} hFi.subset_ground (M.orderFilterCone {i} ∅)
    (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans
      (LinearEquiv.uniqueProd (R := ℝ))
  refine Submodule.map_injective_of_injective (f := eR.toLinearMap.restrictScalars (Nonneg ℝ))
    eR.injective ?_
  change PointedCone.map eR.toLinearMap _ = PointedCone.map eR.toLinearMap ξ
  rw [PointedCone.map_map, hξ]
  exact map_orderFilterCone_split_singleton hFi h hiI

/-- **Star of a singleton element ray** (AHK, Proposition 3.5): for a proper singleton flat
`{i} ∉ P`, the star of the element ray `e_i` in `Σ_(M, P)` is equivalent as a fan to
`Σ_(M ／ {i}, P ／ {i})`. -/
def orderFilterStarSingletonEquiv [M.Finite] (hP : M.IsOrderFilter P) (hFi : M.IsFlat {i})
    (hnot : {i} ∉ P) (hne : {i} ≠ M.E) :
    FanEquiv
      ((M.orderFilterFan P hP).star (M.orderFilterCone {i} ∅)
        ((mem_orderFilterFan_cones_iff hP).2
          ⟨{i}, ∅, isOrderFilterCompatible_singleton_empty hFi hnot hne, rfl⟩))
      ((M ／ {i}).orderFilterFan (contractFilter P i) (hP.contract_singleton hFi)) where
  latticeEquiv :=
    letI := uniqueQuotientByConstantsSingleton ℤ i
    (coneQuotientSplitAddEquiv M {i} hFi.subset_ground (M.orderFilterCone {i} ∅)
      (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans AddEquiv.uniqueProd
  realEquiv :=
    letI := uniqueQuotientByConstantsSingleton ℝ i
    (coneQuotientSplitRealEquiv M {i} hFi.subset_ground (M.orderFilterCone {i} ∅)
      (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans
        (LinearEquiv.uniqueProd (R := ℝ) (M₂ := QuotientByConstants ℝ ({i} : Set α))
          (M := QuotientByConstants ℝ (M.E \ {i} : Set α)))
  map_lattice n := by
    let := uniqueQuotientByConstantsSingleton ℝ i
    let := uniqueQuotientByConstantsSingleton ℤ i
    exact congrArg Prod.snd (coneQuotientSplitRealEquiv_map_lattice M {i} hFi.subset_ground
      (M.orderFilterCone {i} ∅) (span_orderFilterCone_singleton_empty (M := M) (i := i)) n)
  map_mem ξ := by
    rw [Fan.mem_star_cones_iff, mem_orderFilterFan_cones_iff]
    constructor
    · rintro ⟨I', C', h', hξ⟩
      obtain ⟨hcomp, hiI⟩ := mem_elements_compatible_of_contractPair hFi hnot h'
      obtain ⟨hI', hC'⟩ := contract_flag_recover h'
      refine ⟨M.orderFilterCone (insert i I') (insert i '' C'),
        (mem_orderFilterFan_cones_iff hP).2 ⟨_, _, hcomp, rfl⟩,
        (hcomp.isFaceOf_orderFilterCone (singleton_subset_iff.2 hiI) (empty_subset _)).le, ?_⟩
      refine map_star_singleton_eq_of_split hFi hcomp hiI ?_
      rwa [hI', hC']
    · rintro ⟨σ, hσ, hτσ, rfl⟩
      obtain ⟨I, C, hcomp, rfl⟩ := (mem_orderFilterFan_cones_iff hP).1 hσ
      have hiI : i ∈ I := singleton_subset_iff.1
        ((orderFilterCone_le_iff hP
          (isOrderFilterCompatible_singleton_empty hFi hnot hne) hcomp).1 hτσ).1
      refine ⟨I \ {i}, (· \ {i}) '' C,
        contractPair_compatible_of_mem_elements hP hFi hcomp hiI, ?_⟩
      rw [PointedCone.map_map]
      exact map_orderFilterCone_split_singleton hFi hcomp hiI

private theorem eRk_contract_singleton_add_one (hFi : M.IsFlat {i}) (hi : M.IsNonloop i)
    (G : M.Flat) (hiG : i ∈ G) :
    (M ／ {i}).eRk ((G : Set α) \ {i}) + 1 = M.eRk G := by
  let F₀ : M.Flat := ⟨{i}, hFi⟩
  have h := Flat.eRk_iciOrderIso_add_eRk (F := F₀)
    (H := ⟨G, show F₀ ≤ G from singleton_subset_iff.2 hiG⟩)
  rw [Flat.coe_iciOrderIso] at h
  change (M ／ {i}).eRk ((G : Set α) \ {i}) + M.eRk {i} = M.eRk G at h
  rwa [hi.eRk_eq] at h

private theorem isReduced_insert_of_contract (hFi : M.IsFlat {i}) (hi : M.IsNonloop i)
    (hnot : {i} ∉ P) {C' : Set (Set α)}
    (h' : (M ／ {i}).IsReducedOrderFilterCompatible (contractFilter P i) I' C') :
    M.IsReducedOrderFilterCompatible P (insert i I') (insert i '' C') := by
  have hiI' : i ∉ I' := fun h ↦ (h'.subset_ground h).2 rfl
  have hrank : M.eRank = (M ／ {i}).eRank + 1 := by
    rw [← M.eRk_ground, ← (M ／ {i}).eRk_ground]
    simpa [contract_ground] using
      (eRk_contract_singleton_add_one hFi hi ⊤ (singleton_subset_iff.1 hFi.subset_ground)).symm
  exact
    { toIsOrderFilterCompatible :=
        (mem_elements_compatible_of_contractPair hFi hnot h'.toIsOrderFilterCompatible).1
      encard_lt_eRank := by
        rw [encard_insert_of_notMem hiI', hrank]
        exact WithTop.add_lt_add_right ENat.one_ne_top h'.encard_lt_eRank
      encard_lt_eRk := by
        rintro _ ⟨H, hH, rfl⟩
        have hHflat : M.IsFlat (insert i H) := by
          simpa [union_singleton] using ((isFlat_contract_iff hFi.subset_ground).1
            (h'.isFlat H hH)).1
        have hiH : i ∉ H := fun h ↦ ((h'.ssubset_ground_of_mem H hH).1 h).2 rfl
        rw [encard_insert_of_notMem hiI',
          show M.eRk (insert i H) = (M ／ {i}).eRk H + 1 by
            simpa [insert_sdiff_self_of_notMem hiH] using
              (eRk_contract_singleton_add_one hFi hi ⟨insert i H, hHflat⟩ (mem_insert i H)).symm]
        exact WithTop.add_lt_add_right ENat.one_ne_top (h'.encard_lt_eRk H hH) }

private theorem isReduced_contract_of_mem_elements (hP : M.IsOrderFilter P)
    (hFi : M.IsFlat {i}) (hi : M.IsNonloop i)
    (hred : M.IsReducedOrderFilterCompatible P I C) (hiI : i ∈ I) :
    (M ／ {i}).IsReducedOrderFilterCompatible (contractFilter P i) (I \ {i}) ((· \ {i}) '' C) := by
  have hrank : M.eRank = (M ／ {i}).eRank + 1 := by
    rw [← M.eRk_ground, ← (M ／ {i}).eRk_ground]
    simpa [contract_ground] using
      (eRk_contract_singleton_add_one hFi hi ⊤ (singleton_subset_iff.1 hFi.subset_ground)).symm
  have hIcard : I.encard = (I \ {i}).encard + 1 := by
    rw [← encard_insert_of_notMem (fun h : i ∈ I \ {i} ↦ h.2 rfl), insert_sdiff_singleton,
      insert_eq_of_mem hiI]
  exact
    { toIsOrderFilterCompatible :=
        contractPair_compatible_of_mem_elements hP hFi hred.toIsOrderFilterCompatible hiI
      encard_lt_eRank := lt_of_add_lt_add_right (hIcard ▸ hrank ▸ hred.encard_lt_eRank)
      encard_lt_eRk := by
        rintro _ ⟨G, hG, rfl⟩
        have hlt := hred.encard_lt_eRk G hG
        rw [hIcard,
          show M.eRk G = (M ／ {i}).eRk (G \ {i}) + 1 from
            (eRk_contract_singleton_add_one hFi hi ⟨G, hred.isFlat G hG⟩
              (hred.subset_of_mem G hG hiI)).symm] at hlt
        exact lt_of_add_lt_add_right hlt }

/-- **Star of a nonloop singleton element ray in the reduced fan** (AHK, Proposition 3.5): for a
proper nonloop singleton flat `{i} ∉ P`, the star of `e_i` in the reduced order-filter fan is
equivalent as a fan to `Σ^red_(M ／ {i}, P ／ {i})`. -/
def reducedOrderFilterStarSingletonEquiv [M.Finite] (hP : M.IsOrderFilter P)
    (hFi : M.IsFlat {i}) (hi : M.IsNonloop i) (hnot : {i} ∉ P) (hne : {i} ≠ M.E) :
    FanEquiv
      ((M.reducedOrderFilterFan P hP).star (M.orderFilterCone {i} ∅)
        ((mem_reducedOrderFilterFan_cones_iff hP).2
          ⟨{i}, ∅, isReducedOrderFilterCompatible_singleton_empty hFi hi hnot hne, rfl⟩))
      ((M ／ {i}).reducedOrderFilterFan (contractFilter P i) (hP.contract_singleton hFi)) where
  latticeEquiv :=
    letI := uniqueQuotientByConstantsSingleton ℤ i
    (coneQuotientSplitAddEquiv M {i} hFi.subset_ground (M.orderFilterCone {i} ∅)
      (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans AddEquiv.uniqueProd
  realEquiv :=
    letI := uniqueQuotientByConstantsSingleton ℝ i
    (coneQuotientSplitRealEquiv M {i} hFi.subset_ground (M.orderFilterCone {i} ∅)
      (span_orderFilterCone_singleton_empty (M := M) (i := i))).trans
        (LinearEquiv.uniqueProd (R := ℝ) (M₂ := QuotientByConstants ℝ ({i} : Set α))
          (M := QuotientByConstants ℝ (M.E \ {i} : Set α)))
  map_lattice n := by
    let := uniqueQuotientByConstantsSingleton ℝ i
    let := uniqueQuotientByConstantsSingleton ℤ i
    exact congrArg Prod.snd (coneQuotientSplitRealEquiv_map_lattice M {i} hFi.subset_ground
      (M.orderFilterCone {i} ∅) (span_orderFilterCone_singleton_empty (M := M) (i := i)) n)
  map_mem ξ := by
    rw [Fan.mem_star_cones_iff, mem_reducedOrderFilterFan_cones_iff]
    constructor
    · rintro ⟨I', C', h', hξ⟩
      obtain ⟨hcomp, hiI⟩ := mem_elements_compatible_of_contractPair hFi hnot
        h'.toIsOrderFilterCompatible
      obtain ⟨hI', hC'⟩ := contract_flag_recover h'.toIsOrderFilterCompatible
      refine ⟨M.orderFilterCone (insert i I') (insert i '' C'),
        (mem_reducedOrderFilterFan_cones_iff hP).2
          ⟨_, _, isReduced_insert_of_contract hFi hi hnot h', rfl⟩,
        (hcomp.isFaceOf_orderFilterCone (singleton_subset_iff.2 hiI) (empty_subset _)).le, ?_⟩
      refine map_star_singleton_eq_of_split hFi hcomp hiI ?_
      rwa [hI', hC']
    · rintro ⟨σ, hσ, hτσ, rfl⟩
      obtain ⟨I, C, hred, rfl⟩ := (mem_reducedOrderFilterFan_cones_iff hP).1 hσ
      have hiI : i ∈ I := singleton_subset_iff.1
        ((orderFilterCone_le_iff hP
          (isOrderFilterCompatible_singleton_empty hFi hnot hne)
          hred.toIsOrderFilterCompatible).1 hτσ).1
      refine ⟨I \ {i}, (· \ {i}) '' C,
        isReduced_contract_of_mem_elements hP hFi hi hred hiI, ?_⟩
      rw [PointedCone.map_map]
      exact map_orderFilterCone_split_singleton hFi hred.toIsOrderFilterCompatible hiI

/-- When the first factor of a product fan lives in a trivial ambient space and contains the
zero cone, a fan equivalence to the product induces a fan equivalence to the second factor. -/
private def fanEquivSndOfUnique {N₁ N₂ N₃ V₁ V₂ V₃ : Type*}
    [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [Module ℝ V₁] [Module ℝ V₂] [Module ℝ V₃]
    [Unique N₂] [Unique V₂]
    {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂} {i₃ : N₃ →+ V₃}
    {Φ : Fan i₁} {Ψ : Fan i₂} {Ω : Fan i₃}
    (e : FanEquiv Φ (Ψ.prod Ω)) (hbot : (⊥ : PointedCone ℝ V₂) ∈ Ψ.cones) :
    FanEquiv Φ Ω where
  latticeEquiv := e.latticeEquiv.trans AddEquiv.uniqueProd
  realEquiv := e.realEquiv.trans (LinearEquiv.uniqueProd (R := ℝ))
  map_lattice n := congrArg Prod.snd (e.map_lattice n)
  map_mem ξ := by
    rw [← e.map_mem ξ, Fan.mem_prod_cones]
    constructor
    · intro hξ
      refine ⟨⊥, hbot,
        PointedCone.map (e.realEquiv.trans (LinearEquiv.uniqueProd (R := ℝ))).toLinearMap ξ,
        hξ, ?_⟩
      ext ⟨a, b⟩
      simp only [Submodule.mem_prod, PointedCone.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨x, hx, hxb⟩
        exact ⟨Subsingleton.elim a 0, x, hx, congrArg Prod.snd hxb⟩
      · rintro ⟨_, x, hx, hxb⟩
        exact ⟨x, hx, Prod.ext (Subsingleton.elim _ _) hxb⟩
    · rintro ⟨σ₁, -, σ₂, hσ₂, hprod⟩
      have hmap_eq : PointedCone.map
          (e.realEquiv.trans (LinearEquiv.uniqueProd (R := ℝ))).toLinearMap ξ = σ₂ := by
        ext b
        simp only [PointedCone.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hm : e.realEquiv x ∈ PointedCone.map e.realEquiv.toLinearMap ξ := ⟨x, hx, rfl⟩
          rw [hprod] at hm; exact hm.2
        · intro hb
          have hm : ((0 : V₂), b) ∈ PointedCone.map e.realEquiv.toLinearMap ξ := by
            rw [hprod]; exact ⟨σ₁.zero_mem, hb⟩
          obtain ⟨x, hx, hx0⟩ := hm
          exact ⟨x, hx, congrArg Prod.snd hx0⟩
      rwa [hmap_eq]

/-- Reindex an order-filter fan along an equality of order filters. -/
private def orderFilterFanEquivOfFilterEq [M.Finite] {P₁ P₂ : Set (Set α)}
    (hP₁ : M.IsOrderFilter P₁) (hP₂ : M.IsOrderFilter P₂) (h : P₁ = P₂) :
    FanEquiv (M.orderFilterFan P₁ hP₁) (M.orderFilterFan P₂ hP₂) where
  latticeEquiv := AddEquiv.refl _
  realEquiv := LinearEquiv.refl ℝ _
  map_lattice _ := rfl
  map_mem σ := by subst h; simp

/-- Reindex a reduced order-filter fan along an equality of order filters. -/
private def reducedOrderFilterFanEquivOfFilterEq [M.Finite] {P₁ P₂ : Set (Set α)}
    (hP₁ : M.IsOrderFilter P₁) (hP₂ : M.IsOrderFilter P₂) (h : P₁ = P₂) :
    FanEquiv (M.reducedOrderFilterFan P₁ hP₁) (M.reducedOrderFilterFan P₂ hP₂) where
  latticeEquiv := AddEquiv.refl _
  realEquiv := LinearEquiv.refl ℝ _
  map_lattice _ := rfl
  map_mem σ := by subst h; simp

/-- **Star of a singleton flat ray** (AHK, Proposition 3.5): when a singleton flat `{i}` belongs
to `P` (and `M.loops ∉ P`), the star of `e_{ {i} }` in `Σ_(M, P)` is equivalent as a fan to
`Σ_(M ／ {i}, P ／ {i})`. -/
def orderFilterStarSingletonMemEquiv [M.Finite] (hP : M.IsOrderFilter P)
    (hFi : {i} ∈ P) (hloops : M.loops ∉ P) :
    FanEquiv
      ((M.orderFilterFan P hP).star (M.orderFilterCone ∅ {{i}})
        ((mem_orderFilterFan_cones_iff hP).2
          ⟨∅, {{i}}, isOrderFilterCompatible_empty_singleton hP hFi hloops, rfl⟩))
      ((M ／ {i}).orderFilterFan (contractFilter P i)
        (hP.contract_singleton (hP.isFlat {i} hFi))) :=
  letI : (M ↾ {i}).Finite :=
    M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground {i} hFi).1)
  letI : Unique (QuotientByConstants ℤ (M ↾ {i}).E) := by
    rw [restrict_ground_eq]; exact uniqueQuotientByConstantsSingleton ℤ i
  letI : Unique (QuotientByConstants ℝ (M ↾ {i}).E) := by
    rw [restrict_ground_eq]; exact uniqueQuotientByConstantsSingleton ℝ i
  have hcl : (M ↾ {i}).closure ∅ = M.loops := by
    rw [restrict_closure_eq _ (empty_subset _) (hP.isFlat {i} hFi).subset_ground,
      closure_empty, inter_eq_left.2 (hP.isFlat {i} hFi).loops_subset]
  have hbot : (⊥ : PointedCone ℝ (QuotientByConstants ℝ (M ↾ {i}).E)) ∈
      ((M ↾ {i}).orderFilterFan (restrictFilter P {i})
        (hP.restrict (hP.isFlat {i} hFi))).cones :=
    (mem_orderFilterFan_cones_iff _).2 ⟨∅, ∅,
      { isChain := IsChain.empty
        subset_ground := empty_subset _
        subset_filter := empty_subset _
        isFlat := fun _ h ↦ h.elim
        subset_of_mem := fun _ h ↦ h.elim
        ssubset_ground_of_mem := fun _ h ↦ h.elim
        closure_notMem := by
          rw [hcl]; exact fun (h : M.loops ∈ restrictFilter P {i}) ↦
            hloops (mem_restrictFilter_iff.1 h).1
        closure_ne_ground := by rw [hcl]; exact fun h ↦ hloops (h ▸ hFi) },
      ((M ↾ {i}).orderFilterCone_empty).symm⟩
  (fanEquivSndOfUnique (orderFilterStarFlatEquiv hP hFi hloops) hbot).trans
    (orderFilterFanEquivOfFilterEq (M ／ {i}).isOrderFilter_all
      (hP.contract_singleton (hP.isFlat {i} hFi))
      (contractFilter_eq_all_of_singleton_mem hP hFi).symm)

/-- **Star of a singleton flat ray in the reduced fan** (AHK, Proposition 3.5): when a singleton
flat `{i}` belongs to `P` (and `M.loops ∉ P`), the star of `e_{ {i} }` in the reduced order-filter
fan is equivalent as a fan to `Σ^red_(M ／ {i}, P ／ {i})`. -/
def reducedOrderFilterStarSingletonMemEquiv [M.Finite] (hP : M.IsOrderFilter P)
    (hFi : {i} ∈ P) (hloops : M.loops ∉ P) :
    FanEquiv
      ((M.reducedOrderFilterFan P hP).star (M.orderFilterCone ∅ {{i}})
        ((mem_reducedOrderFilterFan_cones_iff hP).2
          ⟨∅, {{i}}, isReducedOrderFilterCompatible_empty_singleton hP hFi hloops, rfl⟩))
      ((M ／ {i}).reducedOrderFilterFan (contractFilter P i)
        (hP.contract_singleton (hP.isFlat {i} hFi))) :=
  letI : (M ↾ {i}).Finite :=
    M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground {i} hFi).1)
  letI : Unique (QuotientByConstants ℤ (M ↾ {i}).E) := by
    rw [restrict_ground_eq]; exact uniqueQuotientByConstantsSingleton ℤ i
  letI : Unique (QuotientByConstants ℝ (M ↾ {i}).E) := by
    rw [restrict_ground_eq]; exact uniqueQuotientByConstantsSingleton ℝ i
  have hcl : (M ↾ {i}).closure ∅ = M.loops := by
    rw [restrict_closure_eq _ (empty_subset _) (hP.isFlat {i} hFi).subset_ground,
      closure_empty, inter_eq_left.2 (hP.isFlat {i} hFi).loops_subset]
  have hpos : (0 : ℕ∞) < (M ↾ {i}).eRank := by
    have hlt := (isReducedOrderFilterCompatible_empty_singleton hP hFi hloops).encard_lt_eRk {i} rfl
    rw [encard_empty] at hlt
    rwa [← (M ↾ {i}).eRk_ground, restrict_ground_eq, restrict_eRk_eq M Subset.rfl]
  have hbot : (⊥ : PointedCone ℝ (QuotientByConstants ℝ (M ↾ {i}).E)) ∈
      ((M ↾ {i}).reducedOrderFilterFan (restrictFilter P {i})
        (hP.restrict (hP.isFlat {i} hFi))).cones :=
    (mem_reducedOrderFilterFan_cones_iff _).2 ⟨∅, ∅,
      { isChain := IsChain.empty
        subset_ground := empty_subset _
        subset_filter := empty_subset _
        isFlat := fun _ h ↦ h.elim
        subset_of_mem := fun _ h ↦ h.elim
        ssubset_ground_of_mem := fun _ h ↦ h.elim
        closure_notMem := by
          rw [hcl]; exact fun (h : M.loops ∈ restrictFilter P {i}) ↦
            hloops (mem_restrictFilter_iff.1 h).1
        closure_ne_ground := by rw [hcl]; exact fun h ↦ hloops (h ▸ hFi)
        encard_lt_eRank := by simpa only [encard_empty] using hpos
        encard_lt_eRk := fun _ h ↦ h.elim },
      ((M ↾ {i}).orderFilterCone_empty).symm⟩
  (fanEquivSndOfUnique (reducedOrderFilterStarFlatEquiv hP hFi hloops) hbot).trans
    (reducedOrderFilterFanEquivOfFilterEq (M ／ {i}).isOrderFilter_all
      (hP.contract_singleton (hP.isFlat {i} hFi))
      (contractFilter_eq_all_of_singleton_mem hP hFi).symm)

end SingletonStar

end Matroid
