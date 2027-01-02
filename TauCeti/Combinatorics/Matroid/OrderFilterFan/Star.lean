/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Flat.Interval
public import TauCeti.Combinatorics.Matroid.OrderFilterFan.Fan
public import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv
public import TauCeti.Geometry.Toric.Algebraic.Fan.OrbitStar
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Basic

/-!
# Stars of matroid order-filter fans

Let `M` be a finite matroid and `P` an order filter of nonempty proper flats of `M`.

For a flat `F ∈ P`, restricting a weight on `M.E` to `F` and to `M.E \ F` gives an isomorphism
of integral lattices (and real vector spaces)
`(R^(M.E) / R · 1) / R · 1_F ≃ₗ[R] (R^F / R · 1_F) × (R^(M.E \ F) / R · 1_(M.E \ F))`.
Under this isomorphism, the star of the flat ray `e_F` in `Σ_(M, P)` is equivalent as a fan to
`Σ_(M ↾ F, P ↾ F) × Σ_(M ／ F)`, where `P ↾ F = {G ∈ P | G ⊂ F}` and the contraction factor
carries the full filter of nonempty proper flats (`Matroid.orderFilterStarFlatEquiv`). The same
equivalence holds for the reduced order-filter fans (`Matroid.reducedOrderFilterStarFlatEquiv`).

For a singleton flat `{i}`, the corresponding star equivalences
`Matroid.orderFilterStarSingletonEquiv`, `Matroid.reducedOrderFilterStarSingletonEquiv`,
`Matroid.orderFilterStarSingletonMemEquiv`, and `Matroid.reducedOrderFilterStarSingletonMemEquiv`
live in `TauCeti.Combinatorics.Matroid.OrderFilterFan.StarSingleton`.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, Proposition 3.5.
-/

public noncomputable section

open Set Submodule TauCeti TauCeti.Toric

namespace Matroid

variable {α : Type*} {M : Matroid α} {P C C₁ C₂ : Set (Set α)} {I I' F : Set α} {i : α}

/-! ### Induced order filters on restrictions and contractions -/

/-- The order filter on `M ↾ F` induced by `P`: the members of `P` strictly contained in `F`. -/
def restrictFilter (P : Set (Set α)) (F : Set α) : Set (Set α) :=
  {G ∈ P | G ⊂ F}

@[simp]
theorem mem_restrictFilter_iff : G ∈ restrictFilter P F ↔ G ∈ P ∧ G ⊂ F :=
  (Iff.rfl)

/-- The filter on `M ／ {i}` induced by `P`: the nonempty sets avoiding `i` whose union with
`{i}` belongs to `P`. -/
def contractFilter (P : Set (Set α)) (i : α) : Set (Set α) :=
  {H | i ∉ H ∧ insert i H ∈ P ∧ H.Nonempty}

@[simp]
theorem mem_contractFilter_iff :
    H ∈ contractFilter P i ↔ i ∉ H ∧ insert i H ∈ P ∧ H.Nonempty :=
  (Iff.rfl)

/-- Restricting an order filter to a flat gives an order filter on the restriction. -/
theorem IsOrderFilter.restrict (hP : M.IsOrderFilter P) (hF : M.IsFlat F) :
    (M ↾ F).IsOrderFilter (restrictFilter P F) where
  isFlat G hG := (hF.isFlat_restrict_iff).2 ⟨hP.isFlat G hG.1, hG.2.1⟩
  nonempty G hG := hP.nonempty G hG.1
  ssubset_ground G hG := hG.2
  mem_of_subset := by
    intro G H hG hH hGH hHF
    have hHM := (hF.isFlat_restrict_iff.1 hH).1
    exact ⟨hP.mem_of_subset hG.1 hHM hGH (hHF.trans_subset hF.subset_ground), hHF⟩

/-- Contracting a singleton flat turns an order filter into an order filter on the contraction. -/
theorem IsOrderFilter.contract_singleton (hP : M.IsOrderFilter P) (hFi : M.IsFlat {i}) :
    (M ／ {i}).IsOrderFilter (contractFilter P i) where
  isFlat H hH := (isFlat_contract_iff hFi.subset_ground).2
    ⟨by simpa [union_singleton] using hP.isFlat _ hH.2.1, disjoint_singleton_right.2 hH.1⟩
  nonempty H hH := hH.2.2
  ssubset_ground H hH := by
    have hsub := hP.ssubset_ground _ hH.2.1
    rw [contract_ground]
    refine ⟨fun x hx ↦ ⟨hsub.1 (mem_insert_of_mem i hx), fun hxi ↦ hH.1 (hxi ▸ hx)⟩, fun heq ↦ ?_⟩
    obtain ⟨x, hxE, hxH⟩ := exists_of_ssubset hsub
    have hxi : x ≠ i := fun h ↦ hxH (h ▸ mem_insert i H)
    have : x ∈ H := heq ⟨hxE, hxi⟩
    exact hxH (mem_insert_of_mem i this)
  mem_of_subset := by
    intro H K hH hK hHK hKE
    rw [contract_ground] at hKE
    have ⟨hKM, hdisj⟩ := (isFlat_contract_iff hFi.subset_ground).1 hK
    have hiK : i ∉ K := disjoint_singleton_right.1 hdisj
    have hK' : M.IsFlat (insert i K) := by simpa [union_singleton] using hKM
    have hsub : insert i K ⊂ M.E := by
      refine ⟨insert_subset (singleton_subset_iff.1 hFi.subset_ground)
        (hKE.1.trans sdiff_subset), fun heq ↦ ?_⟩
      obtain ⟨x, ⟨hxE, hxi⟩, hxK⟩ := exists_of_ssubset hKE
      have : x ∈ insert i K := heq hxE
      rcases mem_insert_iff.1 this with rfl | hxK'
      · exact hxi rfl
      · exact hxK hxK'
    exact ⟨hiK, hP.mem_of_subset hH.2.1 hK' (insert_subset_insert hHK) hsub, hH.2.2.mono hHK⟩

/-- When a singleton flat `{i}` lies in an order filter `P`, its contraction filter is the full
filter of nonempty proper flats of `M ／ {i}`. -/
theorem contractFilter_eq_all_of_singleton_mem (hP : M.IsOrderFilter P) (hFi : {i} ∈ P) :
    contractFilter P i = {H | (M ／ {i}).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ {i}).E} := by
  have hiF : M.IsFlat {i} := hP.isFlat {i} hFi
  ext H
  constructor
  · intro hH
    have hc := hP.contract_singleton hiF
    exact ⟨hc.isFlat H hH, hH.2.2, hc.ssubset_ground H hH⟩
  · rintro ⟨hH, hHne, hHE⟩
    rw [contract_ground] at hHE
    have ⟨hHM, hdisj⟩ := (isFlat_contract_iff hiF.subset_ground).1 hH
    have hiH : i ∉ H := disjoint_singleton_right.1 hdisj
    have hH' : M.IsFlat (insert i H) := by simpa [union_singleton] using hHM
    have hsub : insert i H ⊂ M.E := by
      refine ⟨insert_subset (singleton_subset_iff.1 hiF.subset_ground)
        (hHE.1.trans sdiff_subset), fun heq ↦ ?_⟩
      obtain ⟨x, ⟨hxE, hxi⟩, hxH⟩ := exists_of_ssubset hHE
      have : x ∈ insert i H := heq hxE
      rcases mem_insert_iff.1 this with rfl | hxH'
      · exact hxi rfl
      · exact hxH hxH'
    exact ⟨hiH, hP.mem_of_subset hFi hH' (singleton_subset_iff.2 (mem_insert i H)) hsub, hHne⟩

/-- Every compatible pair for the full filter of nonempty proper flats has empty element set. -/
theorem IsOrderFilterCompatible.eq_empty_of_full
    (h : M.IsOrderFilterCompatible {F | M.IsFlat F ∧ F.Nonempty ∧ F ⊂ M.E} I C) : I = ∅ := by
  by_contra hne
  have hIne : I.Nonempty := ne_empty_iff_nonempty.1 hne
  have hcl : M.closure I ∈ {F | M.IsFlat F ∧ F.Nonempty ∧ F ⊂ M.E} :=
    ⟨M.isFlat_closure I, hIne.mono (M.subset_closure I h.subset_ground),
      (M.closure_subset_ground I).ssubset_of_ne h.closure_ne_ground⟩
  exact h.closure_notMem hcl

/-- A flat in an order filter `P` not containing the loops gives a compatible pair `(∅, {F})`. -/
theorem isOrderFilterCompatible_empty_singleton (hP : M.IsOrderFilter P)
    (hF : F ∈ P) (hloops : M.loops ∉ P) : M.IsOrderFilterCompatible P ∅ {F} where
  isChain := subsingleton_singleton.isChain
  subset_ground := empty_subset _
  subset_filter := singleton_subset_iff.2 hF
  isFlat G hG := by rw [mem_singleton_iff.1 hG]; exact hP.isFlat F hF
  subset_of_mem _ _ := empty_subset _
  ssubset_ground_of_mem G hG := by rw [mem_singleton_iff.1 hG]; exact hP.ssubset_ground F hF
  closure_notMem := by rwa [closure_empty]
  closure_ne_ground := by
    rw [closure_empty]
    intro heq
    have hsub : M.loops ⊆ F := (hP.isFlat F hF).loops_subset
    exact (hP.ssubset_ground F hF).not_subset (heq ▸ hsub)

/-- A flat in an order filter `P` not containing the loops gives a reduced compatible pair
`(∅, {F})`. -/
theorem isReducedOrderFilterCompatible_empty_singleton (hP : M.IsOrderFilter P)
    (hF : F ∈ P) (hloops : M.loops ∉ P) : M.IsReducedOrderFilterCompatible P ∅ {F} := by
  have hpos : (0 : ℕ∞) < M.eRk F := by
    have hne : F ≠ M.loops := fun h ↦ hloops (h ▸ hF)
    have hss : M.loops ⊂ F := (hP.isFlat F hF).loops_subset.ssubset_of_ne hne.symm
    obtain ⟨e, heF, heL⟩ := exists_of_ssubset hss
    have hn : M.IsNonloop e :=
      isNonloop_of_not_isLoop ((hP.ssubset_ground F hF).1 heF) heL
    calc (0 : ℕ∞) < 1 := zero_lt_one
      _ = M.eRk {e} := hn.eRk_eq.symm
      _ ≤ M.eRk F := M.eRk_mono (singleton_subset_iff.2 heF)
  exact
    { toIsOrderFilterCompatible := isOrderFilterCompatible_empty_singleton hP hF hloops
      encard_lt_eRank := by
        simpa only [encard_empty] using hpos.trans_le (M.eRk_le_eRank F)
      encard_lt_eRk := fun G hG ↦ by
        rw [mem_singleton_iff.1 hG, encard_empty]
        exact hpos }

/-- A proper singleton flat outside `P` gives a compatible element-ray pair `({i}, ∅)`. -/
theorem isOrderFilterCompatible_singleton_empty (hFi : M.IsFlat {i})
    (hnot : {i} ∉ P) (hne : {i} ≠ M.E) : M.IsOrderFilterCompatible P {i} ∅ where
  isChain := IsChain.empty
  subset_ground := hFi.subset_ground
  subset_filter := empty_subset _
  isFlat _ h := h.elim
  subset_of_mem _ h := h.elim
  ssubset_ground_of_mem _ h := h.elim
  closure_notMem := by rwa [hFi.closure]
  closure_ne_ground := by rwa [hFi.closure]

/-- A proper nonloop singleton flat outside `P` gives a reduced compatible element-ray pair
`({i}, ∅)`. -/
theorem isReducedOrderFilterCompatible_singleton_empty (hFi : M.IsFlat {i})
    (hi : M.IsNonloop i) (hnot : {i} ∉ P) (hne : {i} ≠ M.E) :
    M.IsReducedOrderFilterCompatible P {i} ∅ := by
  have hlt : ({i} : Set α).encard < M.eRank := by
    rw [encard_singleton, ← hi.eRk_eq, ← M.eRk_ground]
    have hss : ({i} : Set α) ⊂ M.E := hFi.subset_ground.ssubset_of_ne hne
    obtain ⟨j, hjE, hji⟩ := exists_of_ssubset hss
    have hnotcl : j ∉ M.closure {i} := by rwa [hFi.closure]
    have hadd : M.eRk (insert j {i}) = M.eRk {i} + 1 :=
      M.eRk_insert_eq_add_one ⟨hjE, hnotcl⟩
    calc M.eRk {i} < M.eRk {i} + 1 := by
          rw [hi.eRk_eq]; exact_mod_cast (by omega : (1 : ℕ) < 1 + 1)
      _ = M.eRk (insert j {i}) := hadd.symm
      _ ≤ M.eRk M.E := M.eRk_mono (insert_subset hjE hFi.subset_ground)
  exact
    { toIsOrderFilterCompatible := isOrderFilterCompatible_singleton_empty hFi hnot hne
      encard_lt_eRank := hlt
      encard_lt_eRk := fun _ h ↦ h.elim }

/-! ### Splitting functions modulo constants along a subset -/

section Split

variable (R : Type*) [Ring R] (M : Matroid α) (F : Set α) (hFE : F ⊆ M.E)

/-- Restricting a weight modulo constants on `M.E` to `F` and to `M.E \ F`. -/
def splitMap :
    QuotientByConstants R M.E →ₗ[R]
      QuotientByConstants R F × QuotientByConstants R (M.E \ F : Set α) :=
  (QuotientByConstants.funLeft R (Set.inclusion hFE)).prod
    (QuotientByConstants.funLeft R (Set.inclusion Set.sdiff_subset))

theorem splitMap_mk (v : M.E → R) :
    splitMap R M F hFE (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (fun e : F ↦ v ⟨e.val, hFE e.property⟩),
        Submodule.Quotient.mk (fun e : (M.E \ F : Set α) ↦ v ⟨e.val, e.property.1⟩)) := by
  simp [splitMap, Function.comp_def]

theorem splitMap_indicatorClass_self :
    splitMap R M F hFE (M.indicatorClass R F) = 0 := by
  rw [indicatorClass_def, splitMap_mk]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_zero, Submodule.Quotient.mk_eq_zero]
    refine mem_span_singleton.2 ⟨1, funext fun e ↦ ?_⟩
    simp [e.property]
  · simp only [Prod.snd_zero, Submodule.Quotient.mk_eq_zero]
    refine mem_span_singleton.2 ⟨0, funext fun e ↦ ?_⟩
    simp [e.property.2]

private theorem ker_splitMap :
    LinearMap.ker (splitMap R M F hFE) = R ∙ M.indicatorClass R F := by
  refine le_antisymm ?_ ?_
  · intro q hq
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, splitMap_mk, Prod.mk_eq_zero] at hq
    obtain ⟨c₁, hc₁⟩ := mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hq.1)
    obtain ⟨c₂, hc₂⟩ := mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hq.2)
    have hEq : (Submodule.Quotient.mk v : QuotientByConstants R M.E) =
        (c₁ - c₂) • M.indicatorClass R F := by
      rw [indicatorClass_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      refine mem_span_singleton.2 ⟨c₂, funext fun e ↦ ?_⟩
      by_cases he : e.val ∈ F
      · have h1 := congrFun hc₁ ⟨e.val, he⟩
        simp only [Pi.smul_apply, Pi.one_apply, Pi.sub_apply, smul_eq_mul, mul_one] at h1 ⊢
        rw [Set.indicator_of_mem (show e ∈ Subtype.val ⁻¹' F from he), Pi.one_apply, mul_one, ← h1]
        abel
      · have h2 := congrFun hc₂ ⟨e.val, e.property, he⟩
        simp only [Pi.smul_apply, Pi.one_apply, Pi.sub_apply, smul_eq_mul, mul_one] at h2 ⊢
        rw [Set.indicator_of_notMem (show e ∉ Subtype.val ⁻¹' F from he), mul_zero, sub_zero]
        exact h2
    exact hEq ▸ Submodule.smul_mem _ _ (mem_span_singleton_self _)
  · rw [span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact splitMap_indicatorClass_self R M F hFE

private theorem splitMap_surjective : Function.Surjective (splitMap R M F hFE) := by
  classical
  rintro ⟨q₁, q₂⟩
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  let w : M.E → R := fun e ↦
    if h : e.val ∈ F then u ⟨e.val, h⟩ else v ⟨e.val, e.property, h⟩
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  rw [splitMap_mk]
  refine Prod.ext (congrArg Submodule.Quotient.mk (funext fun e ↦ ?_))
    (congrArg Submodule.Quotient.mk (funext fun e ↦ ?_))
  · simp [w, e.property]
  · simp [w, e.property.2]

/-- The quotient of weights modulo constants on `M.E` by the indicator of `F` splits as the
product of the quotients on `F` and `M.E \ F`. -/
private def splitEquiv :
    (QuotientByConstants R M.E ⧸ (R ∙ M.indicatorClass R F)) ≃ₗ[R]
      QuotientByConstants R F × QuotientByConstants R (M.E \ F : Set α) :=
  (Submodule.quotEquivOfEq _ _ (ker_splitMap R M F hFE).symm).trans
    (LinearMap.quotKerEquivOfSurjective (splitMap R M F hFE) (splitMap_surjective R M F hFE))

private theorem splitEquiv_mk (q : QuotientByConstants R M.E) :
    splitEquiv R M F hFE (Submodule.Quotient.mk q) = splitMap R M F hFE q :=
  (rfl)

private theorem splitMap_indicatorClass_of_subset {S : Set α} (hSF : S ⊆ F) :
    splitMap R M F hFE (M.indicatorClass R S) =
      (Submodule.Quotient.mk ((Subtype.val ⁻¹' S : Set F).indicator 1), 0) := by
  rw [indicatorClass_def, splitMap_mk]
  refine Prod.ext (congrArg Submodule.Quotient.mk (funext fun e ↦ ?_)) ?_
  · by_cases he : e.val ∈ S <;> simp [he]
  · rw [Submodule.Quotient.mk_eq_zero]
    refine mem_span_singleton.2 ⟨0, funext fun e ↦ ?_⟩
    have hnot : e.val ∉ S := fun h ↦ e.property.2 (hSF h)
    simp [hnot]

theorem splitMap_indicatorClass_of_superset {S : Set α} (hFS : F ⊆ S) :
    splitMap R M F hFE (M.indicatorClass R S) =
      (0, Submodule.Quotient.mk
        ((Subtype.val ⁻¹' (S \ F) : Set (M.E \ F : Set α)).indicator 1)) := by
  rw [indicatorClass_def, splitMap_mk]
  refine Prod.ext ?_ (congrArg Submodule.Quotient.mk (funext fun e ↦ ?_))
  · rw [Submodule.Quotient.mk_eq_zero]
    refine mem_span_singleton.2 ⟨1, funext fun e ↦ ?_⟩
    simp [hFS e.property]
  · by_cases he : e.val ∈ S <;> simp [he, e.property.2]

private theorem splitMap_intCast (hFE : F ⊆ M.E) (q : QuotientByConstants ℤ M.E) :
    splitMap ℝ M F hFE (quotientByConstantsIntCast M.E q) =
      (quotientByConstantsIntCast F (splitMap ℤ M F hFE q).1,
        quotientByConstantsIntCast (M.E \ F : Set α) (splitMap ℤ M F hFE q).2) := by
  refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
  simp only [quotientByConstantsIntCast_mk, splitMap_mk]

/-- The cone sublattice of the ray spanned by the indicator of a subset `F ⊆ M.E` is the cyclic
subgroup generated by that integral indicator class. -/
private theorem coneSublattice_span_indicator (hFE : F ⊆ M.E)
    (τ : PointedCone ℝ (QuotientByConstants ℝ M.E))
    (hspan : Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F) :
    coneSublattice (quotientByConstantsIntCast M.E) τ =
      (ℤ ∙ M.indicatorClass ℤ F).toAddSubgroup := by
  ext q
  rw [mem_coneSublattice, hspan, ← ker_splitMap ℝ M F hFE, LinearMap.mem_ker,
    splitMap_intCast M F hFE q, Prod.mk_eq_zero, Submodule.mem_toAddSubgroup,
    ← ker_splitMap ℤ M F hFE, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (quotientByConstantsIntCast_injective F (by simpa using h1))
      (quotientByConstantsIntCast_injective (M.E \ F : Set α) (by simpa using h2))
  · intro h
    simp [h]

private theorem span_orderFilterCone_empty_singleton :
    Submodule.span ℝ (M.orderFilterCone ∅ {F} : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F := by
  rw [orderFilterCone_def, PointedCone.hull, Submodule.span_span_of_tower]
  congr 1
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | inl i => exact i.property.elim
    | inr G =>
      have hG : G.val = F := G.property
      simp [hG]
  · rintro rfl
    exact ⟨.inr ⟨F, rfl⟩, by simp⟩

theorem span_orderFilterCone_singleton_empty :
    Submodule.span ℝ (M.orderFilterCone {i} ∅ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ {i} := by
  rw [orderFilterCone_def, PointedCone.hull, Submodule.span_span_of_tower]
  congr 1
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | inl j =>
      have hj : j.val = i := j.property
      simp [hj]
    | inr G => exact G.property.elim
  · rintro rfl
    exact ⟨.inl ⟨i, rfl⟩, by simp⟩

/-- The integral lattice equivalence from the quotient lattice of a ray spanned by `1_F` to the
product of the quotient lattices on `F` and `M.E \ F`. -/
def coneQuotientSplitAddEquiv (hFE : F ⊆ M.E)
    (τ : PointedCone ℝ (QuotientByConstants ℝ M.E))
    (hspan : Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F) :
    (QuotientByConstants ℤ M.E ⧸ coneSublattice (quotientByConstantsIntCast M.E) τ) ≃+
      QuotientByConstants ℤ F × QuotientByConstants ℤ (M.E \ F : Set α) :=
  (QuotientAddGroup.quotientAddEquivOfEq (coneSublattice_span_indicator M F hFE τ hspan)).trans
    (splitEquiv ℤ M F hFE).toAddEquiv

/-- The real linear equivalence from the quotient space modulo `ℝ ∙ 1_F` to the product of the
quotient spaces on `F` and `M.E \ F`. -/
def coneQuotientSplitRealEquiv (hFE : F ⊆ M.E)
    (τ : PointedCone ℝ (QuotientByConstants ℝ M.E))
    (hspan : Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F) :
    (QuotientByConstants ℝ M.E ⧸ Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E))) ≃ₗ[ℝ]
      QuotientByConstants ℝ F × QuotientByConstants ℝ (M.E \ F : Set α) :=
  (Submodule.quotEquivOfEq _ _ hspan).trans (splitEquiv ℝ M F hFE)

theorem coneQuotientSplitRealEquiv_mk (hFE : F ⊆ M.E)
    (τ : PointedCone ℝ (QuotientByConstants ℝ M.E))
    (hspan : Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F)
    (q : QuotientByConstants ℝ M.E) :
    coneQuotientSplitRealEquiv M F hFE τ hspan (Submodule.Quotient.mk q) =
      splitMap ℝ M F hFE q :=
  (rfl)

theorem coneQuotientSplitRealEquiv_map_lattice (hFE : F ⊆ M.E)
    (τ : PointedCone ℝ (QuotientByConstants ℝ M.E))
    (hspan : Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F)
    (n : QuotientByConstants ℤ M.E ⧸ coneSublattice (quotientByConstantsIntCast M.E) τ) :
    coneQuotientSplitRealEquiv M F hFE τ hspan
        (coneQuotientMap (quotientByConstantsIntCast M.E) τ n) =
      (quotientByConstantsIntCast F).prodMap (quotientByConstantsIntCast (M.E \ F : Set α))
        (coneQuotientSplitAddEquiv M F hFE τ hspan n) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective n
  rw [coneQuotientMap_mk]
  change splitEquiv ℝ M F hFE (Submodule.Quotient.mk (quotientByConstantsIntCast M.E q)) =
    (quotientByConstantsIntCast F).prodMap (quotientByConstantsIntCast (M.E \ F : Set α))
      (splitEquiv ℤ M F hFE (Submodule.Quotient.mk q))
  rw [splitEquiv_mk, splitEquiv_mk]
  exact splitMap_intCast M F hFE q

end Split

/-! ### Compatibility decomposition at a flat `F ∈ P` -/

section FlatStar

private theorem splitPair_restrict_compatible (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h : M.IsOrderFilterCompatible P I C) (hFC : F ∈ C) :
    (M ↾ F).IsOrderFilterCompatible (restrictFilter P F) I {G ∈ C | G ⊂ F} := by
  have hFflat : M.IsFlat F := hP.isFlat F hF
  have hIF : I ⊆ F := h.subset_of_mem F hFC
  have hcl_eq : (M ↾ F).closure I = M.closure I := by
    rw [restrict_closure_eq _ hIF hFflat.subset_ground,
      inter_eq_left.2 ((M.closure_subset_closure hIF).trans_eq hFflat.closure)]
  exact
    { isChain := h.isChain.mono fun _ hG ↦ hG.1
      subset_ground := hIF
      subset_filter := fun G hG ↦ ⟨h.subset_filter hG.1, hG.2⟩
      isFlat := fun G hG ↦ (hFflat.isFlat_restrict_iff).2 ⟨h.isFlat G hG.1, hG.2.1⟩
      subset_of_mem := fun G hG ↦ h.subset_of_mem G hG.1
      ssubset_ground_of_mem := fun _ hG ↦ hG.2
      closure_notMem := by rw [hcl_eq]; exact fun hm ↦ h.closure_notMem hm.1
      closure_ne_ground := by rw [hcl_eq]; exact fun he ↦ h.closure_notMem (he ▸ hF) }

private theorem splitPair_contract_compatible (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h : M.IsOrderFilterCompatible P I C) :
    (M ／ F).IsOrderFilterCompatible {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E} ∅
      ((· \ F) '' {G ∈ C | F ⊂ G}) := by
  have hFflat : M.IsFlat F := hP.isFlat F hF
  have hFsub : F ⊂ M.E := hP.ssubset_ground F hF
  have hflat_mem : ∀ G ∈ C, F ⊂ G → (M ／ F).IsFlat (G \ F) := fun G hGC hFG ↦ by
    refine (isFlat_contract_iff hFflat.subset_ground).2 ?_
    rw [sdiff_union_self, union_eq_left.2 hFG.1]
    exact ⟨h.isFlat G hGC, disjoint_sdiff_left⟩
  have hss_mem : ∀ G ∈ C, F ⊂ G → G \ F ⊂ (M ／ F).E := fun G hGC hFG ↦ by
    rw [contract_ground]
    have hGE := h.ssubset_ground_of_mem G hGC
    refine ⟨sdiff_subset_sdiff_left hGE.1, fun heq ↦ hGE.not_subset fun x hx ↦ ?_⟩
    by_cases hxF : x ∈ F
    · exact hFG.1 hxF
    · exact (heq ⟨hx, hxF⟩).1
  exact
    { isChain := by
        rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ hne
        rcases h.isChain hG₁.1 hG₂.1 (fun he ↦ hne (by rw [he])) with hle | hle
        · exact Or.inl (sdiff_subset_sdiff_left hle)
        · exact Or.inr (sdiff_subset_sdiff_left hle)
      subset_ground := empty_subset _
      subset_filter := by
        rintro _ ⟨G, hG, rfl⟩
        exact ⟨hflat_mem G hG.1 hG.2, sdiff_nonempty.2 hG.2.not_subset, hss_mem G hG.1 hG.2⟩
      isFlat := by rintro _ ⟨G, hG, rfl⟩; exact hflat_mem G hG.1 hG.2
      subset_of_mem := fun _ _ ↦ empty_subset _
      ssubset_ground_of_mem := by rintro _ ⟨G, hG, rfl⟩; exact hss_mem G hG.1 hG.2
      closure_notMem := by
        rintro ⟨_, hne, _⟩
        rw [contract_closure_eq, empty_union, hFflat.closure, Set.sdiff_self] at hne
        exact hne.ne_empty rfl
      closure_ne_ground := by
        rw [contract_closure_eq, empty_union, hFflat.closure, Set.sdiff_self, contract_ground]
        intro heq
        obtain ⟨x, hxE, hxF⟩ := exists_of_ssubset hFsub
        exact (heq.symm ▸ (⟨hxE, hxF⟩ : x ∈ M.E \ F) : x ∈ (∅ : Set α)) }

private theorem flatStar_union_info (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h₂ : (M ／ F).IsOrderFilterCompatible
      {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E} ∅ C₂) {H : Set α} (hH : H ∈ C₂) :
    M.IsFlat (H ∪ F) ∧ F ⊂ H ∪ F ∧ H ∪ F ⊂ M.E ∧ H ∪ F ∈ P := by
  have hFflat : M.IsFlat F := hP.isFlat F hF
  have hFsub : F ⊂ M.E := hP.ssubset_ground F hF
  have ⟨hHflat, hHdisj⟩ := (isFlat_contract_iff hFflat.subset_ground).1 (h₂.isFlat H hH)
  have hHE := h₂.ssubset_ground_of_mem H hH
  rw [contract_ground] at hHE
  have hss₁ : F ⊂ H ∪ F := by
    refine ⟨subset_union_right, fun hsub ↦ ?_⟩
    obtain ⟨x, hxH⟩ := (h₂.subset_filter hH).2.1
    exact disjoint_left.1 hHdisj hxH (hsub (mem_union_left F hxH))
  have hss₂ : H ∪ F ⊂ M.E := by
    refine ⟨union_subset (hHE.1.trans sdiff_subset) hFsub.1, fun hsub ↦ ?_⟩
    obtain ⟨x, ⟨hxE, hxF⟩, hxH⟩ := exists_of_ssubset hHE
    exact (hsub hxE).elim hxH hxF
  exact ⟨hHflat, hss₁, hss₂, hP.mem_of_subset hF hHflat subset_union_right hss₂⟩

private theorem mem_flag_compatible_of_splitPair (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h₁ : (M ↾ F).IsOrderFilterCompatible (restrictFilter P F) I C₁)
    (h₂ : (M ／ F).IsOrderFilterCompatible
      {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E} ∅ C₂) :
    M.IsOrderFilterCompatible P I (C₁ ∪ {F} ∪ ((· ∪ F) '' C₂)) ∧
    F ∈ C₁ ∪ {F} ∪ ((· ∪ F) '' C₂) := by
  have hFflat : M.IsFlat F := hP.isFlat F hF
  have hFsub : F ⊂ M.E := hP.ssubset_ground F hF
  have hIF : I ⊆ F := h₁.subset_ground
  have hcl_eq : M.closure I = (M ↾ F).closure I := by
    rw [restrict_closure_eq _ hIF hFflat.subset_ground,
      inter_eq_left.2 ((M.closure_subset_closure hIF).trans_eq hFflat.closure)]
  refine ⟨{
    isChain := fun A hA B hB hne ↦ by
      rcases hA with (hA | rfl) | ⟨H₁, hH₁, rfl⟩ <;> rcases hB with (hB | rfl) | ⟨H₂, hH₂, rfl⟩
      · exact h₁.isChain hA hB hne
      · exact Or.inl (h₁.ssubset_ground_of_mem A hA).1
      · exact Or.inl ((h₁.ssubset_ground_of_mem A hA).1.trans subset_union_right)
      · exact Or.inr (h₁.ssubset_ground_of_mem B hB).1
      · exact (hne rfl).elim
      · exact Or.inl subset_union_right
      · exact Or.inr ((h₁.ssubset_ground_of_mem B hB).1.trans subset_union_right)
      · exact Or.inr subset_union_right
      · exact (h₂.isChain hH₁ hH₂ fun he ↦ hne (by rw [he])).imp
          (union_subset_union_left F) (union_subset_union_left F)
    subset_ground := hIF.trans hFsub.1
    subset_filter := by
      rintro G ((hG | rfl) | ⟨H, hH, rfl⟩)
      · exact (h₁.subset_filter hG).1
      · exact hF
      · exact (flatStar_union_info hP hF h₂ hH).2.2.2
    isFlat := by
      rintro G ((hG | rfl) | ⟨H, hH, rfl⟩)
      · exact (hFflat.isFlat_restrict_iff.1 (h₁.isFlat G hG)).1
      · exact hFflat
      · exact (flatStar_union_info hP hF h₂ hH).1
    subset_of_mem := by
      rintro G ((hG | rfl) | ⟨H, _, rfl⟩)
      · exact h₁.subset_of_mem G hG
      · exact hIF
      · exact hIF.trans subset_union_right
    ssubset_ground_of_mem := by
      rintro G ((hG | rfl) | ⟨H, hH, rfl⟩)
      · exact (h₁.ssubset_ground_of_mem G hG).trans_subset hFsub.1
      · exact hFsub
      · exact (flatStar_union_info hP hF h₂ hH).2.2.1
    closure_notMem := fun hm ↦ h₁.closure_notMem <| by
      rw [← hcl_eq]
      exact ⟨hm, hcl_eq ▸ ((M ↾ F).closure_subset_ground I).ssubset_of_ne h₁.closure_ne_ground⟩
    closure_ne_ground := fun he ↦
      hFsub.not_subset (hcl_eq.symm.trans he ▸ (M ↾ F).closure_subset_ground I) },
    Or.inl (Or.inr rfl)⟩

private theorem split_flag_left_eq (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h₁ : (M ↾ F).IsOrderFilterCompatible (restrictFilter P F) I C₁)
    (h₂ : (M ／ F).IsOrderFilterCompatible
      {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E} ∅ C₂) :
    {G ∈ C₁ ∪ {F} ∪ ((· ∪ F) '' C₂) | G ⊂ F} = C₁ := by
  ext G
  refine ⟨?_, fun hG ↦ ⟨Or.inl (Or.inl hG), h₁.ssubset_ground_of_mem G hG⟩⟩
  rintro ⟨(hG | rfl) | ⟨H, hH, rfl⟩, hss⟩
  · exact hG
  · exact (hss.ne rfl).elim
  · exact ((flatStar_union_info hP hF h₂ hH).2.1.not_subset hss.1).elim

private theorem split_flag_right_eq (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h₁ : (M ↾ F).IsOrderFilterCompatible (restrictFilter P F) I C₁)
    (h₂ : (M ／ F).IsOrderFilterCompatible
      {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E} ∅ C₂) :
    (· \ F) '' {G ∈ C₁ ∪ {F} ∪ ((· ∪ F) '' C₂) | F ⊂ G} = C₂ := by
  have hFflat : M.IsFlat F := hP.isFlat F hF
  ext H
  constructor
  · rintro ⟨G, ⟨(hG | rfl) | ⟨K, hK, rfl⟩, hss⟩, rfl⟩
    · exact (((h₁.ssubset_ground_of_mem G hG).trans hss).ne rfl).elim
    · exact (hss.ne rfl).elim
    · have ⟨_, hdisj⟩ := (isFlat_contract_iff hFflat.subset_ground).1 (h₂.isFlat K hK)
      change (K ∪ F) \ F ∈ C₂
      rwa [union_sdiff_right, hdisj.sdiff_eq_left]
  · intro hH
    have ⟨_, hdisj⟩ := (isFlat_contract_iff hFflat.subset_ground).1 (h₂.isFlat H hH)
    refine ⟨H ∪ F, ⟨Or.inr ⟨H, hH, rfl⟩, (flatStar_union_info hP hF h₂ hH).2.1⟩, ?_⟩
    change (H ∪ F) \ F = H
    rw [union_sdiff_right, hdisj.sdiff_eq_left]

private theorem splitMap_generator_mem_prod (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h : M.IsOrderFilterCompatible P I C) (hFC : F ∈ C)
    (x : I ⊕ C) :
    splitMap ℝ M F (hP.ssubset_ground F hF).1 (M.orderFilterGenerator ℝ I C x) ∈
      ((M ↾ F).orderFilterCone I {G ∈ C | G ⊂ F}).prod
        ((M ／ F).orderFilterCone ∅ ((· \ F) '' {G ∈ C | F ⊂ G})) := by
  have hFE := (hP.ssubset_ground F hF).1
  cases x with
  | inl e =>
    rw [orderFilterGenerator_inl, splitMap_indicatorClass_of_subset ℝ M F hFE
      (singleton_subset_iff.2 (h.subset_of_mem F hFC e.property))]
    refine ⟨?_, Submodule.zero_mem _⟩
    have hmem := (M ↾ F).orderFilterGenerator_mem_orderFilterCone
      (I := I) (C := {G ∈ C | G ⊂ F}) (.inl e)
    rwa [orderFilterGenerator_inl, indicatorClass_def] at hmem
  | inr G =>
    rw [orderFilterGenerator_inr]
    by_cases hGF : G.val = F
    · rw [hGF, splitMap_indicatorClass_self]; exact Submodule.zero_mem _
    · rcases h.isChain G.property hFC hGF with hle | hle
      · rw [splitMap_indicatorClass_of_subset ℝ M F hFE hle]
        refine ⟨?_, Submodule.zero_mem _⟩
        have hmem := (M ↾ F).orderFilterGenerator_mem_orderFilterCone
          (I := I) (C := {G ∈ C | G ⊂ F}) (.inr ⟨G.val, G.property, hle.ssubset_of_ne hGF⟩)
        rwa [orderFilterGenerator_inr, indicatorClass_def] at hmem
      · rw [splitMap_indicatorClass_of_superset ℝ M F hFE hle]
        refine ⟨Submodule.zero_mem _, ?_⟩
        have hmem := (M ／ F).orderFilterGenerator_mem_orderFilterCone
          (I := ∅) (C := (· \ F) '' {G ∈ C | F ⊂ G})
          (.inr ⟨G.val \ F, G.val, ⟨G.property, hle.ssubset_of_ne (Ne.symm hGF)⟩, rfl⟩)
        rwa [orderFilterGenerator_inr, indicatorClass_def] at hmem

private theorem prod_le_span_splitMap_flat (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h : M.IsOrderFilterCompatible P I C) (hFC : F ∈ C) :
    (((M ↾ F).orderFilterCone I {G ∈ C | G ⊂ F} : PointedCone ℝ (QuotientByConstants ℝ F)).prod
      ((M ／ F).orderFilterCone ∅ ((· \ F) '' {G ∈ C | F ⊂ G}) :
        PointedCone ℝ (QuotientByConstants ℝ (M.E \ F : Set α)))) ≤
    (Submodule.span (Nonneg ℝ)
      (splitMap ℝ M F (hP.ssubset_ground F hF).1 '' range (M.orderFilterGenerator ℝ I C)) :
        PointedCone ℝ (QuotientByConstants ℝ F × QuotientByConstants ℝ (M.E \ F : Set α))) := by
  have hFE := (hP.ssubset_ground F hF).1
  let LHS : PointedCone ℝ (QuotientByConstants ℝ F × QuotientByConstants ℝ (M.E \ F : Set α)) :=
    Submodule.span (Nonneg ℝ) (splitMap ℝ M F hFE '' range (M.orderFilterGenerator ℝ I C))
  change _ ≤ LHS
  rintro ⟨x₀, y₀⟩ ⟨hx, hy⟩
  have hx' : (x₀, (0 : QuotientByConstants ℝ (M.E \ F : Set α))) ∈ LHS := by
    let S₁ : PointedCone ℝ (QuotientByConstants ℝ (M ↾ F).E) :=
      PointedCone.comap (LinearMap.inl ℝ _ _) LHS
    refine (orderFilterCone_le (M := M ↾ F) (σ := S₁)).2 (fun j ↦ ?_) hx
    cases j with
    | inl e =>
      refine Submodule.subset_span ⟨M.orderFilterGenerator ℝ I C (.inl e), mem_range_self _, ?_⟩
      rw [orderFilterGenerator_inl, splitMap_indicatorClass_of_subset ℝ M F hFE
        (singleton_subset_iff.2 (h.subset_of_mem F hFC e.property)),
        orderFilterGenerator_inl, indicatorClass_def]; rfl
    | inr G =>
      refine Submodule.subset_span
        ⟨M.orderFilterGenerator ℝ I C (.inr ⟨G.val, G.property.1⟩), mem_range_self _, ?_⟩
      rw [orderFilterGenerator_inr, splitMap_indicatorClass_of_subset ℝ M F hFE G.property.2.1,
        orderFilterGenerator_inr, indicatorClass_def]; rfl
  have hy' : ((0 : QuotientByConstants ℝ F), y₀) ∈ LHS := by
    let S₂ : PointedCone ℝ (QuotientByConstants ℝ (M ／ F).E) :=
      PointedCone.comap (LinearMap.inr ℝ _ _) LHS
    refine (orderFilterCone_le (M := M ／ F) (σ := S₂)).2 (fun j ↦ ?_) hy
    cases j with
    | inl e => exact e.property.elim
    | inr H =>
      obtain ⟨G, ⟨hGC, hFG⟩, hHG⟩ := H.property
      refine Submodule.subset_span
        ⟨M.orderFilterGenerator ℝ I C (.inr ⟨G, hGC⟩), mem_range_self _, ?_⟩
      rw [orderFilterGenerator_inr, splitMap_indicatorClass_of_superset ℝ M F hFE hFG.1,
        orderFilterGenerator_inr, indicatorClass_def]
      exact Prod.ext rfl (congrArg (fun S : Set α ↦
        (Submodule.Quotient.mk ((Subtype.val ⁻¹' S : Set (M.E \ F : Set α)).indicator 1) :
          QuotientByConstants ℝ (M.E \ F : Set α))) hHG)
  have hadd : (x₀, (0 : QuotientByConstants ℝ (M.E \ F : Set α))) +
      ((0 : QuotientByConstants ℝ F), y₀) ∈ LHS := Submodule.add_mem LHS hx' hy'
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using hadd

private theorem map_orderFilterCone_split_flat (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h : M.IsOrderFilterCompatible P I C) (hFC : F ∈ C) :
    PointedCone.map
        ((coneQuotientSplitRealEquiv M F (hP.ssubset_ground F hF).1
            (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)).toLinearMap.comp
          (Submodule.span ℝ (M.orderFilterCone ∅ {F} :
            Set (QuotientByConstants ℝ M.E))).mkQ)
        (M.orderFilterCone I C) =
      ((M ↾ F).orderFilterCone I {G ∈ C | G ⊂ F}).prod
        ((M ／ F).orderFilterCone ∅ ((· \ F) '' {G ∈ C | F ⊂ G})) := by
  have hFE := (hP.ssubset_ground F hF).1
  have hf_eq : (coneQuotientSplitRealEquiv M F hFE (M.orderFilterCone ∅ {F})
      (span_orderFilterCone_empty_singleton M F)).toLinearMap.comp
      (Submodule.span ℝ (M.orderFilterCone ∅ {F} :
        Set (QuotientByConstants ℝ M.E))).mkQ = splitMap ℝ M F hFE :=
    LinearMap.ext fun q ↦ splitEquiv_mk ℝ M F hFE q
  rw [hf_eq, orderFilterCone_def, PointedCone.map, PointedCone.hull, Submodule.map_span]
  let P₁ : PointedCone ℝ (QuotientByConstants ℝ F) :=
    (M ↾ F).orderFilterCone I {G ∈ C | G ⊂ F}
  let P₂ : PointedCone ℝ (QuotientByConstants ℝ (M.E \ F : Set α)) :=
    (M ／ F).orderFilterCone ∅ ((· \ F) '' {G ∈ C | F ⊂ G})
  let LHS : PointedCone ℝ (QuotientByConstants ℝ F × QuotientByConstants ℝ (M.E \ F : Set α)) :=
    Submodule.span (Nonneg ℝ) (splitMap ℝ M F hFE '' range (M.orderFilterGenerator ℝ I C))
  change LHS = P₁.prod P₂
  exact le_antisymm
    (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact splitMap_generator_mem_prod hP hF h hFC x))
    (prod_le_span_splitMap_flat hP hF h hFC)

private theorem map_star_flat_eq_prod_of_split (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h : M.IsOrderFilterCompatible P I C) (hFC : F ∈ C)
    {ξ : PointedCone ℝ (QuotientByConstants ℝ M.E ⧸
      Submodule.span ℝ (M.orderFilterCone ∅ {F} : Set (QuotientByConstants ℝ M.E)))}
    (hprod : PointedCone.map
        (coneQuotientSplitRealEquiv M F (hP.ssubset_ground F hF).1
          (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)).toLinearMap ξ =
      ((M ↾ F).orderFilterCone I {G ∈ C | G ⊂ F}).prod
        ((M ／ F).orderFilterCone ∅ ((· \ F) '' {G ∈ C | F ⊂ G}))) :
    (M.orderFilterCone I C).map (Submodule.span ℝ
      (M.orderFilterCone ∅ {F} : Set (QuotientByConstants ℝ M.E))).mkQ = ξ := by
  let eR := coneQuotientSplitRealEquiv M F (hP.ssubset_ground F hF).1
    (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)
  refine Submodule.map_injective_of_injective (f := eR.toLinearMap.restrictScalars (Nonneg ℝ))
    eR.injective ?_
  change PointedCone.map eR.toLinearMap _ = PointedCone.map eR.toLinearMap ξ
  rw [PointedCone.map_map, hprod]
  exact map_orderFilterCone_split_flat hP hF h hFC

/-- **Star of a flat ray** (AHK, Proposition 3.5): for a flat `F ∈ P` in an order filter not
containing the loops of `M`, the star of the flat ray `e_F` in `Σ_(M, P)` is equivalent as a fan
to `Σ_(M ↾ F, P ↾ F) × Σ_(M ／ F)`. -/
def orderFilterStarFlatEquiv [M.Finite] (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (hloops : M.loops ∉ P) :
    haveI : (M ↾ F).Finite := M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground F hF).1)
    FanEquiv
      ((M.orderFilterFan P hP).star (M.orderFilterCone ∅ {F})
        ((mem_orderFilterFan_cones_iff hP).2
          ⟨∅, {F}, isOrderFilterCompatible_empty_singleton hP hF hloops, rfl⟩))
      (((M ↾ F).orderFilterFan (restrictFilter P F) (hP.restrict (hP.isFlat F hF))).prod
        ((M ／ F).orderFilterFan {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E}
          (M ／ F).isOrderFilter_all)) :=
  letI : (M ↾ F).Finite := M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground F hF).1)
  { latticeEquiv := coneQuotientSplitAddEquiv M F (hP.ssubset_ground F hF).1
      (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)
    realEquiv := coneQuotientSplitRealEquiv M F (hP.ssubset_ground F hF).1
      (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)
    map_lattice := coneQuotientSplitRealEquiv_map_lattice M F (hP.ssubset_ground F hF).1
      (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)
    map_mem := fun ξ ↦ by
      rw [Fan.mem_star_cones_iff, Fan.mem_prod_cones]
      constructor
      · rintro ⟨σ₁, hσ₁, σ₂, hσ₂, hprod⟩
        obtain ⟨I, C₁, h₁, rfl⟩ := (mem_orderFilterFan_cones_iff _).1 hσ₁
        obtain ⟨I₂, C₂, h₂, rfl⟩ := (mem_orderFilterFan_cones_iff _).1 hσ₂
        have hI₂ : I₂ = ∅ := h₂.eq_empty_of_full
        subst hI₂
        obtain ⟨hcomp, hFC⟩ := mem_flag_compatible_of_splitPair hP hF h₁ h₂
        refine ⟨M.orderFilterCone I (C₁ ∪ {F} ∪ ((· ∪ F) '' C₂)),
          (mem_orderFilterFan_cones_iff hP).2 ⟨I, _, hcomp, rfl⟩,
          (hcomp.isFaceOf_orderFilterCone (empty_subset _) (singleton_subset_iff.2 hFC)).le, ?_⟩
        refine map_star_flat_eq_prod_of_split hP hF hcomp hFC ?_
        rwa [split_flag_left_eq hP hF h₁ h₂, split_flag_right_eq hP hF h₁ h₂]
      · rintro ⟨σ, hσ, hτσ, rfl⟩
        obtain ⟨I, C, hcomp, rfl⟩ := (mem_orderFilterFan_cones_iff hP).1 hσ
        have hFC : F ∈ C := singleton_subset_iff.1
          ((orderFilterCone_le_iff hP
            (isOrderFilterCompatible_empty_singleton hP hF hloops) hcomp).1 hτσ).2
        refine ⟨(M ↾ F).orderFilterCone I {G ∈ C | G ⊂ F},
          (mem_orderFilterFan_cones_iff _).2
            ⟨I, _, splitPair_restrict_compatible hP hF hcomp hFC, rfl⟩,
          (M ／ F).orderFilterCone ∅ ((· \ F) '' {G ∈ C | F ⊂ G}),
          (mem_orderFilterFan_cones_iff _).2
            ⟨∅, _, splitPair_contract_compatible hP hF hcomp, rfl⟩, ?_⟩
        rw [PointedCone.map_map]
        exact map_orderFilterCone_split_flat hP hF hcomp hFC }

private theorem isReduced_union_of_splitPair (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (h₁ : (M ↾ F).IsReducedOrderFilterCompatible (restrictFilter P F) I C₁)
    (h₂ : (M ／ F).IsReducedOrderFilterCompatible
      {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E} ∅ C₂) :
    M.IsReducedOrderFilterCompatible P I (C₁ ∪ {F} ∪ ((· ∪ F) '' C₂)) := by
  have hcomp := (mem_flag_compatible_of_splitPair hP hF
    h₁.toIsOrderFilterCompatible h₂.toIsOrderFilterCompatible).1
  have hI_lt_F : I.encard < M.eRk F := by
    have hlt := h₁.encard_lt_eRank
    rwa [← (M ↾ F).eRk_ground, restrict_ground_eq, restrict_eRk_eq M Subset.rfl] at hlt
  exact
    { toIsOrderFilterCompatible := hcomp
      encard_lt_eRank := hI_lt_F.trans_le (M.eRk_le_eRank F)
      encard_lt_eRk := by
        rintro G ((hG | rfl) | ⟨H, _, rfl⟩)
        · have hlt := h₁.encard_lt_eRk G hG
          have hGF : G ⊆ F := (h₁.ssubset_ground_of_mem G hG).1
          rwa [restrict_eRk_eq M hGF] at hlt
        · exact hI_lt_F
        · exact hI_lt_F.trans_le (M.eRk_mono subset_union_right) }

private theorem isReduced_splitPair_of_mem (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (hred : M.IsReducedOrderFilterCompatible P I C) (hFC : F ∈ C) :
    (M ↾ F).IsReducedOrderFilterCompatible (restrictFilter P F) I {G ∈ C | G ⊂ F} ∧
    (M ／ F).IsReducedOrderFilterCompatible
      {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E} ∅
      ((· \ F) '' {G ∈ C | F ⊂ G}) := by
  have hFflat : M.IsFlat F := hP.isFlat F hF
  refine ⟨{
    toIsOrderFilterCompatible :=
      splitPair_restrict_compatible hP hF hred.toIsOrderFilterCompatible hFC
    encard_lt_eRank := by
      rw [← (M ↾ F).eRk_ground, restrict_ground_eq, restrict_eRk_eq M Subset.rfl]
      exact hred.encard_lt_eRk F hFC
    encard_lt_eRk := fun G hG ↦ by
      rw [restrict_eRk_eq M hG.2.1]; exact hred.encard_lt_eRk G hG.1 }, {
    toIsOrderFilterCompatible :=
      splitPair_contract_compatible hP hF hred.toIsOrderFilterCompatible
    encard_lt_eRank := by
      rw [encard_empty]
      exact pos_iff_ne_zero.2 fun h ↦
        (hP.ssubset_ground F hF).ne (by
          simpa using congrArg SetLike.coe
            ((Flat.eRank_contract_eq_zero_iff (F := ⟨F, hFflat⟩)).1 h))
    encard_lt_eRk := by
      rintro H ⟨G, hG, rfl⟩
      rw [encard_empty]
      obtain ⟨x, hx⟩ := sdiff_nonempty.2 hG.2.not_subset
      have hxe : x ∈ (M ／ F).E := by
        rw [contract_ground]; exact ⟨(hred.ssubset_ground_of_mem G hG.1).1 hx.1, hx.2⟩
      have := hFflat.contract_loopless
      have hnl : (M ／ F).IsNonloop x := (M ／ F).isNonloop_of_loopless hxe
      exact zero_lt_one.trans_le (hnl.eRk_eq ▸ (M ／ F).eRk_mono (singleton_subset_iff.2 hx)) }⟩

/-- **Star of a flat ray in the reduced fan** (AHK, Proposition 3.5): for a flat `F ∈ P` in an
order filter not containing the loops of `M`, the star of `e_F` in the reduced order-filter fan is
equivalent as a fan to `Σ^red_(M ↾ F, P ↾ F) × Σ^red_(M ／ F)`. -/
def reducedOrderFilterStarFlatEquiv [M.Finite] (hP : M.IsOrderFilter P) (hF : F ∈ P)
    (hloops : M.loops ∉ P) :
    haveI : (M ↾ F).Finite := M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground F hF).1)
    FanEquiv
      ((M.reducedOrderFilterFan P hP).star (M.orderFilterCone ∅ {F})
        ((mem_reducedOrderFilterFan_cones_iff hP).2
          ⟨∅, {F}, isReducedOrderFilterCompatible_empty_singleton hP hF hloops, rfl⟩))
      (((M ↾ F).reducedOrderFilterFan (restrictFilter P F) (hP.restrict (hP.isFlat F hF))).prod
        ((M ／ F).reducedOrderFilterFan {H | (M ／ F).IsFlat H ∧ H.Nonempty ∧ H ⊂ (M ／ F).E}
          (M ／ F).isOrderFilter_all)) :=
  letI : (M ↾ F).Finite := M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground F hF).1)
  { latticeEquiv := coneQuotientSplitAddEquiv M F (hP.ssubset_ground F hF).1
      (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)
    realEquiv := coneQuotientSplitRealEquiv M F (hP.ssubset_ground F hF).1
      (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)
    map_lattice := coneQuotientSplitRealEquiv_map_lattice M F (hP.ssubset_ground F hF).1
      (M.orderFilterCone ∅ {F}) (span_orderFilterCone_empty_singleton M F)
    map_mem := fun ξ ↦ by
      rw [Fan.mem_star_cones_iff, Fan.mem_prod_cones]
      constructor
      · rintro ⟨σ₁, hσ₁, σ₂, hσ₂, hprod⟩
        obtain ⟨I, C₁, h₁, rfl⟩ := (mem_reducedOrderFilterFan_cones_iff _).1 hσ₁
        obtain ⟨I₂, C₂, h₂, rfl⟩ := (mem_reducedOrderFilterFan_cones_iff _).1 hσ₂
        have hI₂ : I₂ = ∅ := h₂.toIsOrderFilterCompatible.eq_empty_of_full
        subst hI₂
        obtain ⟨hcomp, hFC⟩ := mem_flag_compatible_of_splitPair hP hF
          h₁.toIsOrderFilterCompatible h₂.toIsOrderFilterCompatible
        refine ⟨M.orderFilterCone I (C₁ ∪ {F} ∪ ((· ∪ F) '' C₂)),
          (mem_reducedOrderFilterFan_cones_iff hP).2
            ⟨I, _, isReduced_union_of_splitPair hP hF h₁ h₂, rfl⟩,
          (hcomp.isFaceOf_orderFilterCone (empty_subset _) (singleton_subset_iff.2 hFC)).le, ?_⟩
        refine map_star_flat_eq_prod_of_split hP hF hcomp hFC ?_
        rwa [split_flag_left_eq hP hF h₁.toIsOrderFilterCompatible h₂.toIsOrderFilterCompatible,
          split_flag_right_eq hP hF h₁.toIsOrderFilterCompatible h₂.toIsOrderFilterCompatible]
      · rintro ⟨σ, hσ, hτσ, rfl⟩
        obtain ⟨I, C, hred, rfl⟩ := (mem_reducedOrderFilterFan_cones_iff hP).1 hσ
        have hFC : F ∈ C := singleton_subset_iff.1
          ((orderFilterCone_le_iff hP
            (isOrderFilterCompatible_empty_singleton hP hF hloops)
            hred.toIsOrderFilterCompatible).1 hτσ).2
        obtain ⟨h₁r, h₂r⟩ := isReduced_splitPair_of_mem hP hF hred hFC
        refine ⟨(M ↾ F).orderFilterCone I {G ∈ C | G ⊂ F},
          (mem_reducedOrderFilterFan_cones_iff _).2 ⟨I, _, h₁r, rfl⟩,
          (M ／ F).orderFilterCone ∅ ((· \ F) '' {G ∈ C | F ⊂ G}),
          (mem_reducedOrderFilterFan_cones_iff _).2 ⟨∅, _, h₂r, rfl⟩, ?_⟩
        rw [PointedCone.map_map]
        exact map_orderFilterCone_split_flat hP hF hred.toIsOrderFilterCompatible hFC }

end FlatStar

end Matroid
