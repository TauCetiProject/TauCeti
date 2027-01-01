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

For a singleton flat `{i}`, the first factor vanishes modulo constants, so the star of the
ray `e_i` is equivalent to `Σ_(M ／ {i}, P ／ {i})`, where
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
theorem isReducedOrderFilterCompatible_singleton_empty [M.Finite] (hFi : M.IsFlat {i})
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
private def splitMap :
    QuotientByConstants R M.E →ₗ[R]
      QuotientByConstants R F × QuotientByConstants R (M.E \ F : Set α) :=
  (QuotientByConstants.funLeft R (Set.inclusion hFE)).prod
    (QuotientByConstants.funLeft R (Set.inclusion Set.sdiff_subset))

private theorem splitMap_mk (v : M.E → R) :
    splitMap R M F hFE (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (fun e : F ↦ v ⟨e.val, hFE e.property⟩),
        Submodule.Quotient.mk (fun e : (M.E \ F : Set α) ↦ v ⟨e.val, e.property.1⟩)) := by
  simp [splitMap, Function.comp_def]

private theorem splitMap_indicatorClass_self :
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

private theorem splitMap_indicatorClass_of_superset {S : Set α} (hFS : F ⊆ S) :
    splitMap R M F hFE (M.indicatorClass R S) =
      (0, Submodule.Quotient.mk ((Subtype.val ⁻¹' (S \ F) : Set (M.E \ F : Set α)).indicator 1)) := by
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

private theorem span_orderFilterCone_singleton_empty :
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
private def coneQuotientSplitAddEquiv (hFE : F ⊆ M.E)
    (τ : PointedCone ℝ (QuotientByConstants ℝ M.E))
    (hspan : Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F) :
    (QuotientByConstants ℤ M.E ⧸ coneSublattice (quotientByConstantsIntCast M.E) τ) ≃+
      QuotientByConstants ℤ F × QuotientByConstants ℤ (M.E \ F : Set α) :=
  (QuotientAddGroup.quotientAddEquivOfEq (coneSublattice_span_indicator M F hFE τ hspan)).trans
    (splitEquiv ℤ M F hFE).toAddEquiv

/-- The real linear equivalence from the quotient space modulo `ℝ ∙ 1_F` to the product of the
quotient spaces on `F` and `M.E \ F`. -/
private def coneQuotientSplitRealEquiv (hFE : F ⊆ M.E)
    (τ : PointedCone ℝ (QuotientByConstants ℝ M.E))
    (hspan : Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E)) =
      ℝ ∙ M.indicatorClass ℝ F) :
    (QuotientByConstants ℝ M.E ⧸ Submodule.span ℝ (τ : Set (QuotientByConstants ℝ M.E))) ≃ₗ[ℝ]
      QuotientByConstants ℝ F × QuotientByConstants ℝ (M.E \ F : Set α) :=
  (Submodule.quotEquivOfEq _ _ hspan).trans (splitEquiv ℝ M F hFE)

private theorem coneQuotientSplitRealEquiv_map_lattice (hFE : F ⊆ M.E)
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
    (Submodule.span_le.2 (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact splitMap_generator_mem_prod hP hF h hFC x))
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
          (mem_reducedOrderFilterFan_cones_iff hP).2 ⟨I, _, isReduced_union_of_splitPair hP hF h₁ h₂, rfl⟩,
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
        refine ⟨fun hm ↦ hm.2 rfl, ?_, sdiff_nonempty.2 fun hsub ↦
          hnot_eq ((Subset.antisymm hsub (singleton_subset_iff.2 (hiC G hG))) ▸ h.subset_filter hG)⟩
        rw [insert_sdiff_singleton, insert_eq_of_mem (hiC G hG)]; exact h.subset_filter hG
      isFlat := by
        rintro _ ⟨G, hG, rfl⟩
        refine (isFlat_contract_iff hFi.subset_ground).2 ?_
        rw [sdiff_union_self, union_eq_left.2 (singleton_subset_iff.2 (hiC G hG))]
        exact ⟨h.isFlat G hG, disjoint_sdiff_left⟩
      subset_of_mem := by rintro _ ⟨G, hG, rfl⟩; exact sdiff_subset_sdiff_left (h.subset_of_mem G hG)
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
          rw [insert_sdiff_singleton, insert_eq_of_mem (M.mem_closure_of_mem' hiI (h.subset_ground hiI))]
        exact hins ▸ hm.2.1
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
    subset_filter := by rintro _ ⟨H, hH, rfl⟩; exact (h'.subset_filter hH).2.1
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
      · exact h'.closure_notMem ⟨by rw [contract_closure_eq]; exact fun h ↦ h.2 rfl,
          hm, ne_empty_iff_nonempty.1 hcl_empty⟩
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
    LinearMap.ext fun q ↦ congrArg Prod.snd (splitEquiv_mk ℝ M {i} hFE q)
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
  letI : (M ↾ {i}).Finite := M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground {i} hFi).1)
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
        closure_notMem := by rw [hcl]; exact fun (h : M.loops ∈ restrictFilter P {i}) ↦ hloops h.1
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
  letI : (M ↾ {i}).Finite := M.restrict_finite (M.ground_finite.subset (hP.ssubset_ground {i} hFi).1)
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
        closure_notMem := by rw [hcl]; exact fun (h : M.loops ∈ restrictFilter P {i}) ↦ hloops h.1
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
