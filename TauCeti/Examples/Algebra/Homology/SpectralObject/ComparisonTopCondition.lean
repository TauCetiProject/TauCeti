/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.ConvergenceBounds
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Comparison
public import TauCeti.Examples.Algebra.Homology.SpectralObject.Tower.NonExhaustive
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The comparison theorem needs a condition at the top

Let `K = (ℤ →(id) ℤ)` in degrees `-1, 0`, with the filtration `G_t = 0` for `t < 0` and
`G_t = K^0` for `t ≥ 0`, which is not exhaustive (`TauCeti.Examples.NonExhaustive`), and let
`K′ = ℤ` in degree `0` with the filtration `G′_t = 0` for `t < 0` and `G′_t = K′` for `t ≥ 0`.
The inclusion `K′ ⟶ K` of the degree-`0` term (`mappingCone.inr`) is filtered, and an
isomorphism `G′_t ⟶ G_t` on every piece. So the induced morphism of spectral sequences is an
isomorphism on every object of every page `r ≥ 2`, but the induced morphism of the abutments in
degree `0`, `H^0(K′) = ℤ ⟶ H^0(K) = 0`, is not an isomorphism.

The comparison theorems `isIso_hom_app_abutment_of_isIso_page` and
`CochainComplex.isIso_homologyMap_of_isIso_spectralSequence_page` therefore need their conditions
at the top: here `H^0(⊥ ≤ j) = H^0(G_j) = ℤ ⟶ H^0(⊥ ≤ ⊤) = H^0(K) = 0` is not an isomorphism for
`j ≥ 0`, while the pages see only the pieces `G_t`.

## Main declarations

* `TauCeti.Examples.ComparisonTopCondition.filtrationMap`: the morphism of filtration functors
  induced by the inclusion `K′ ⟶ K`.
* `TauCeti.Examples.ComparisonTopCondition.isIso_spectralSequenceMap_hom_f`: the induced morphism
  of spectral sequences is an isomorphism on every object of every page `r ≥ 2`.
* `TauCeti.Examples.ComparisonTopCondition.not_isIso_hom_app_abutment`: the induced morphism of
  the abutments in degree `0` is not an isomorphism.
* `TauCeti.Examples.ComparisonTopCondition.not_isIso_homologyMap`: neither is `H^0(K′) ⟶ H^0(K)`.
* `TauCeti.Examples.ComparisonTopCondition.not_hasConvergenceBounds`: the spectral object of `K`
  has no convergence bounds in degree `0`.
-/

public section

noncomputable section

namespace TauCeti.Examples.ComparisonTopCondition

open CategoryTheory Limits ComposableArrows CategoryTheory.Abelian CochainComplex
  HomologicalComplex NonExhaustive

/-- The filtration `G′_t = 0` for `t < 0` and `G′_t = K′` for `t ≥ 0` of `K′ = ℤ` in degree `0`. -/
def filtration' (t : ℤ) : Subobject degreeZero :=
  if t < 0 then ⊥ else ⊤

/-- The filtration `0 ⊆ K′` is increasing. -/
theorem monotone_filtration' : Monotone filtration' := by
  intro s t hst
  unfold filtration'
  split_ifs <;> first | exact bot_le | exact le_top | lia

/-- The pieces `G′_t` for `t < 0` are zero. -/
theorem filtration'_of_neg {t : ℤ} (ht : t < 0) : filtration' t = ⊥ := by
  simp [filtration', ht]

/-- The pieces `G′_t` for `t ≥ 0` are `K′`. -/
theorem filtration'_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    filtration' t = Subobject.mk (𝟙 degreeZero) := by
  simp [filtration', not_lt.2 ht, Subobject.top_eq_id]

/-- The inclusion `K′ ⟶ K` of the degree-`0` term. -/
abbrev inclusion : degreeZero ⟶ complex :=
  mappingCone.inr (𝟙 degreeZero)

/-- The inclusion `K′ ⟶ K` sends `G′_t` into `G_t`. -/
theorem factors (t : ℤ) : (filtration t).Factors ((filtration' t).arrow ≫ inclusion) := by
  by_cases ht : t < 0
  · rw [filtration'_of_neg ht, Subobject.bot_arrow, zero_comp]
    exact Subobject.factors_zero
  · rw [filtration_of_nonneg (not_lt.1 ht), Subobject.mk_factors_iff]
    exact ⟨(filtration' t).arrow, rfl⟩

/-- The morphism of filtration functors induced by the inclusion `K′ ⟶ K`. -/
abbrev filtrationMap :
    CochainComplex.filtrationFunctor filtration' monotone_filtration' ⟶ filtrationFunctor :=
  filtrationFunctorMap monotone_filtration' monotone_filtration inclusion factors

/-- The morphism `filtrationMap` is compatible with the inclusions `G′_t ⟶ K′` and `G_t ⟶ K`. -/
@[reassoc]
theorem filtrationMap_app_comp (t : EInt) :
    filtrationMap.app t ≫ filtrationFunctorArrow filtration monotone_filtration t =
      filtrationFunctorArrow filtration' monotone_filtration' t ≫ inclusion :=
  filtrationFunctorMap_app_comp _ _ t

/-- The inclusion `K′ ⟶ K` is an isomorphism `G′_t ⟶ G_t` on every piece: both are zero for
`t < 0`, and both are `ℤ` in degree `0` for `t ≥ 0`. -/
instance isIso_filtrationMap_app (t : ℤ) : IsIso (filtrationMap.app t) := by
  by_cases ht : t < 0
  · refine isIso_of_source_target_iso_zero _ ?_ ?_
    · exact eqToIso (filtrationFunctor_obj_coe _ _ t) ≪≫
        Subobject.underlying.mapIso (eqToIso (filtration'_of_neg ht)) ≪≫ Subobject.botCoeIsoZero
    · exact eqToIso (filtrationFunctor_obj_coe _ _ t) ≪≫
        Subobject.underlying.mapIso (eqToIso (filtration_of_neg ht)) ≪≫ Subobject.botCoeIsoZero
  · have ht' : 0 ≤ t := not_lt.1 ht
    let e' := filtrationFunctorObjIsoOfEqMk filtration' monotone_filtration' (𝟙 degreeZero)
      (p := t) (filtration'_of_nonneg ht')
    let e := filtrationFunctorObjIsoOfEqMk filtration monotone_filtration inclusion
      (p := t) (filtration_of_nonneg ht')
    have h : filtrationMap.app t = e'.hom ≫ e.inv := by
      rw [Iso.eq_comp_inv, ← cancel_mono inclusion]
      simpa [e, e', filtrationMap_app_comp] using
        (filtrationFunctorObjIsoOfEqMk_hom_comp filtration' monotone_filtration' (𝟙 degreeZero)
          (p := t) (filtration'_of_nonneg ht')).symm =≫ inclusion
    rw [h]
    infer_instance

/-- **The pages agree**: the morphism of spectral sequences induced by the inclusion `K′ ⟶ K` is
an isomorphism on every object of every page `r ≥ 2`. -/
theorem isIso_spectralSequenceMap_hom_f (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((SpectralObject.spectralSequenceMap SpectralObject.coreE₂Cohomological
      (spectralObjectMap filtrationMap)).hom r hr).f pq) :=
  isIso_spectralSequenceMap_hom_f_of_quasiIso filtrationMap (fun _ ↦ inferInstance) r hr pq

/-- `H^0(K′) = ℤ` is nonzero. -/
theorem not_isZero_homology_degreeZero : ¬ IsZero (degreeZero.homology 0) := fun h ↦ by
  have := ModuleCat.isZero_iff_subsingleton.1
    (h.of_iso (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm)
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- **The abutments differ in cohomology**: `H^0(K′) = ℤ ⟶ H^0(K) = 0`, the map in degree `0`
induced on the pieces at `⊤`, is not an isomorphism. -/
theorem not_isIso_homologyMap : ¬ IsIso (homologyMap (filtrationMap.app ⊤) 0) := fun _ ↦ by
  refine not_isZero_homology_degreeZero ((isZero_homology_complex 0).of_iso ?_)
  exact (homologyMapIso (asIso (filtrationFunctorArrow filtration' monotone_filtration' ⊤)) 0).symm
    ≪≫ asIso (homologyMap (filtrationMap.app ⊤) 0) ≪≫
      homologyMapIso (asIso (filtrationFunctorArrow filtration monotone_filtration ⊤)) 0

/-- **The comparison fails on the abutment**: the morphism of spectral objects induced by the
inclusion `K′ ⟶ K` is not an isomorphism on the abutment `H^0(⊥ ≤ ⊤)`, although the induced
morphism of spectral sequences is an isomorphism on every page `r ≥ 2`
(`isIso_spectralSequenceMap_hom_f`). -/
theorem not_isIso_hom_app_abutment :
    ¬ IsIso (((spectralObjectMap filtrationMap).hom 0).app
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := fun h ↦
  not_isIso_homologyMap (isIso_homologyMap_app_top_of_isIso_abutment filtrationMap 0 h)

/-- **`K` violates the condition at the top**: its spectral object has no convergence bounds in
degree `0`, since `H^0(⊥ ≤ j) = H^0(G_j) = ℤ` while `H^0(⊥ ≤ ⊤) = H^0(K) = 0` for `j ≥ 0`. -/
theorem not_hasConvergenceBounds (a b : ℤ) : ¬ spectralObject.HasConvergenceBounds 0 a b := by
  intro h
  have := h.isIso_H_map (max b 0) (le_max_left _ _)
  refine not_isZero_homology_degreeZero ((isZero_homology_complex 0).of_iso ?_)
  exact homologyMapIso (filtrationFunctorObjIsoOfEqMk filtration monotone_filtration inclusion
      (p := max b 0) (filtration_of_nonneg (le_max_right _ _))).symm 0 ≪≫
    (spectralObjectHBotIso _ (isZero_filtrationFunctor_obj_bot filtration monotone_filtration) _
      0).symm ≪≫
    asIso ((spectralObject.H 0).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (max b 0 : ℤ)))
      (homOfLE (le_top : ((max b 0 : ℤ) : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _))) ≪≫
    filtrationAbutmentIso filtration monotone_filtration 0

end TauCeti.Examples.ComparisonTopCondition
