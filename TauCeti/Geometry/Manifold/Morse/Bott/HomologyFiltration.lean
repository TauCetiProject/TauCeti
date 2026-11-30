/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration
public import TauCeti.Algebra.Homology.ModuleCat.SpectralInvariant
import TauCeti.Algebra.Homology.Embedding.Restriction.Homology
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The critical-value filtration of the homology of the Bott complex

Let `B` be Bott chain data whose nonzero pushforwards strictly lower a value `v : ι → ℝ` of the
critical components. For each cut value `b`, the components with value at most `b` span a
subcomplex of the Bott complex (`TauCeti.BottChainData.complexOn` of `Iic b`), and these
sublevel complexes form a functor of `b` with a cocone to the Bott complex
(`TauCeti.BottChainData.sublevelFunctor`, `TauCeti.BottChainData.sublevelCocone`). The induced
filtration of the homology is

`F_b H_n = im (H_n(C(Iic b)) → H_n(C))`

(`CategoryTheory.Limits.Cocone.homologyFiltration` of the sublevel cocone): the classes
represented by cycles on the components with value at most `b`. For `v` the critical values of a
Morse–Bott function this is the critical-value filtration of the homology, and for `v` the
negative-normal ranks, under the index-monotonicity hypothesis, it is the index filtration. Its
spectral invariants (`TauCeti.spectralInvariant`) are the levels at which classes appear.

* **The filtration of the abutment.** For monotone cut values `a : ℤ → ℝ`, the `q`th piece of the
  filtration of the abutment of the critical-value spectral sequence
  (`TauCeti.BottChainData.spectralSequence`) is carried by its identification with the homology
  of the Bott complex (`TauCeti.BottChainData.filtrationAbutmentIso`) onto `F_(a q) H_n`
  (`TauCeti.BottChainData.range_abutmentFiltrationι_comp_filtrationAbutmentIso_hom`). So the
  convergence of the spectral sequence (`TauCeti.BottChainData.spectralSequencePageXIsoGraded`)
  identifies its late pages with the graded pieces of this filtration.
* **Representatives.** The class of a cycle vanishing on the components of value above `b` lies
  in `F_b H_n` (`TauCeti.BottChainData.moduleCatKerHomologyClass_mem_homologyFiltration`).
* **Extremes.** `F_b H_n` is everything when `b` lies above all values
  (`TauCeti.BottChainData.homologyFiltration_sublevelCocone_eq_top`) and vanishes when the
  sublevel complex has no nonzero cycle of total degree `n`
  (`TauCeti.BottChainData.homologyFiltration_sublevelCocone_eq_bot_of_injective`), in particular
  when `b` lies below all values
  (`TauCeti.BottChainData.homologyFiltration_sublevelCocone_eq_bot`).

## Main definitions

* `TauCeti.BottChainData.sublevelFunctor`, `TauCeti.BottChainData.sublevelCocone`: the sublevel
  complexes of the Bott complex and their inclusions into it.

## Main results

* `TauCeti.BottChainData.range_abutmentFiltrationι_comp_filtrationAbutmentIso_hom`: the
  filtration of the abutment of the critical-value spectral sequence is the sublevel filtration of
  the homology.
* `TauCeti.BottChainData.moduleCatKerHomologyClass_mem_homologyFiltration`: cycles on a sublevel
  represent classes of its filtration piece.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type*} {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [Fintype ι] (B : BottChainData R ι M)
  (v : ι → ℝ) (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
  {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))

/-- The inclusion of a sublevel into a larger one does not change the underlying chains. -/
private theorem sublevelInclusion_f_apply_val {b c : ℝ} (hbc : b ≤ c) (k : ℤ)
    (x : (B.complexOn v hv hboundary hpushforward (Iic b)).X k) :
    (((B.sublevelInclusion v hv hboundary hpushforward hbc).f k).hom x).val = x.val :=
  (congrArg Subtype.val
    (B.chainComplexOnInclusion_f_apply _ _ hboundary hpushforward _ _ _ k x)).trans
      (Submodule.coe_inclusion _ _)

/-- **The sublevel complexes of the Bott complex**, as a functor of the cut value: `b` goes to the
Bott complex of the components with value at most `b`, and `b ≤ c` to the inclusion of the
components with value at most `b` among those with value at most `c`. -/
-- The body is exposed so that the stages compute to the sublevel complexes, on which the cocone
-- below is built.
@[expose]
noncomputable def sublevelFunctor : ℝ ⥤ ChainComplex (ModuleCat R) ℤ where
  obj b := B.complexOn v hv hboundary hpushforward (Iic b)
  map f := B.sublevelInclusion v hv hboundary hpushforward (leOfHom f)
  map_id _ := HomologicalComplex.hom_ext _ _ fun k ↦ by
    ext x : 2
    exact Subtype.ext (B.sublevelInclusion_f_apply_val v hv hboundary hpushforward _ k x)
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun k ↦ by
    ext x : 2
    refine Subtype.ext
      ((B.sublevelInclusion_f_apply_val v hv hboundary hpushforward _ k x).trans ?_)
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      B.sublevelInclusion_f_apply_val v hv hboundary hpushforward _ k,
      B.sublevelInclusion_f_apply_val v hv hboundary hpushforward _ k]

@[simp]
theorem sublevelFunctor_obj (b : ℝ) :
    (B.sublevelFunctor v hv hboundary hpushforward).obj b =
      B.complexOn v hv hboundary hpushforward (Iic b) :=
  (rfl)

@[simp]
theorem sublevelFunctor_map {b c : ℝ} (f : b ⟶ c) :
    (B.sublevelFunctor v hv hboundary hpushforward).map f =
      B.sublevelInclusion v hv hboundary hpushforward (leOfHom f) :=
  (rfl)

/-- **The sublevel cocone**: the inclusions of the sublevel complexes into the Bott complex. -/
-- The body is exposed so that its point computes to the Bott complex, whose homology carries the
-- filtration.
@[expose]
noncomputable def sublevelCocone : Cocone (B.sublevelFunctor v hv hboundary hpushforward) where
  pt := B.chainComplex hboundary hpushforward
  ι :=
    { app _ := B.chainComplexOnι _ _ hboundary hpushforward
        fun _ _ hC hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD
      naturality _ _ _ :=
        (B.chainComplexOnInclusion_comp_chainComplexOnι ..).trans (Category.comp_id _).symm }

@[simp]
theorem sublevelCocone_pt :
    (B.sublevelCocone v hv hboundary hpushforward).pt = B.chainComplex hboundary hpushforward :=
  (rfl)

@[simp]
theorem sublevelCocone_ι_app (b : ℝ) :
    (B.sublevelCocone v hv hboundary hpushforward).ι.app b =
      B.chainComplexOnι _ _ hboundary hpushforward
        fun _ _ hC hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD :=
  (rfl)

/-- **The filtration of the abutment is the sublevel filtration.** For monotone cut values `a`,
the identification of the abutment of the critical-value spectral sequence in degree `-n` with the
homology of the Bott complex in total degree `n` (`TauCeti.BottChainData.filtrationAbutmentIso`)
carries the `q`th piece of the filtration of the abutment onto the classes represented on the
components with value at most `a q`. -/
theorem range_abutmentFiltrationι_comp_filtrationAbutmentIso_hom {a : ℤ → ℝ} (ha : Monotone a)
    (q n : ℤ) :
    LinearMap.range ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha))).abutmentFiltrationι q (-n) ≫
          (B.filtrationAbutmentIso v hv hboundary hpushforward ha n).hom).hom =
      (B.sublevelCocone v hv hboundary hpushforward).homologyFiltration n (a q) := by
  have hF := B.monotone_filtration v hv hboundary hpushforward ha
  -- The arrow of the subobject `Subobject.mk f` is `f` up to an isomorphism, which does not change
  -- the range in homology.
  have harrow {X : CochainComplex (ModuleCat R) ℤ} (f : X ⟶ (B.chainComplex hboundary
      hpushforward).restriction ComplexShape.embeddingUpIntDownInt) [Mono f]
      (T : ((B.chainComplex hboundary hpushforward).restriction
        ComplexShape.embeddingUpIntDownInt).homology (-n) ⟶
          (B.chainComplex hboundary hpushforward).homology n) :
      LinearMap.range (homologyMap (Subobject.mk f).arrow (-n) ≫ T).hom =
        LinearMap.range (homologyMap f (-n) ≫ T).hom := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, homologyMap_comp, Category.assoc,
      ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 (by infer_instance))
  -- precompose with the epimorphism from the homology of the `q`th stage, whose composite with the
  -- embedding of the `q`th piece is induced by the inclusion of the `q`th stage
  rw [Cocone.homologyFiltration_def, sublevelCocone_ι_app,
    ← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      ((ModuleCat.epi_iff_surjective _).1
        (inferInstance : Epi (CochainComplex.toFiltrationAbutmentFiltration _ hF q (-n))))),
    ← ModuleCat.hom_comp, filtrationAbutmentIso_def, Iso.trans_hom,
    CochainComplex.toFiltrationAbutmentFiltration_comp_filtrationAbutmentIso_hom_assoc,
    filtration_eq_mk, harrow, filtrationι_def, restrictionHomologyIso_hom_naturality,
    ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
  -- both sides are the range of the inclusion of the sublevel complex in homology; they differ
  -- only in how its source and target are written, as `(B.sublevelFunctor …).obj (a q)` and
  -- `(Functor.const _).obj (B.chainComplex …)` on the right, which unfold to the sublevel complex
  -- and the Bott complex
  · rfl
  -- the identification of the homology of the regraded sublevel complex is an isomorphism
  · exact LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 (by infer_instance))

/-- **Cycles on a sublevel represent classes of its filtration piece.** The class of a cycle of
total degree `n` vanishing on every component of value above `b` lies in `F_b H_n`. -/
theorem moduleCatKerHomologyClass_mem_homologyFiltration {n m : ℤ}
    (hm : (ComplexShape.down ℤ).next n = m)
    (z : LinearMap.ker ((B.chainComplex hboundary hpushforward).d n m).hom) {b : ℝ}
    (hz : ∀ C, b < v C → (z : (B.chainComplex hboundary hpushforward).X n).val C = 0) :
    (B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass hm z ∈
      (B.sublevelCocone v hv hboundary hpushforward).homologyFiltration n b := by
  have hp := B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic b)
  -- `z` is a chain on the components with value at most `b`
  have hy : (z : (B.chainComplex hboundary hpushforward).X n).val ∈
      (B.restrict _ hp).totalDegree (restrictGrading (fun C ↦ v C ∈ Iic b) S) n := by
    have hz' := (z : (B.chainComplex hboundary hpushforward).X n).property
    rw [mem_totalDegree_iff] at hz' ⊢
    intro C
    by_cases hC : v C ∈ Iic b
    · rw [restrict_rank, restrictGrading_of_pos S hC]
      exact hz' C
    · rw [hz C (not_le.1 hC)]
      exact zero_mem _
  have hlow : ∀ C D, v C ∈ Iic b → v D ∉ Iic b → B.pushforward C D = 0 :=
    fun _ _ hC hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD
  let y : (B.chainComplexOn _ hp hboundary hpushforward).X n := ⟨_, hy⟩
  have hιy : ((B.chainComplexOnι _ hp hboundary hpushforward hlow).f n).hom y = z :=
    Subtype.ext ((congrArg Subtype.val
      (B.chainComplexOnι_f_apply _ hp hboundary hpushforward hlow n y)).trans
        (Submodule.coe_inclusion _ _))
  -- it is a cycle there, since the inclusion commutes with the differentials and is injective
  have hdy : ((B.chainComplexOn _ hp hboundary hpushforward).d n m).hom y = 0 := by
    have h := congrArg (fun g ↦ g.hom y)
      ((B.chainComplexOnι _ hp hboundary hpushforward hlow).comm n m)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [hιy, LinearMap.mem_ker.1 z.property] at h
    have e := congrArg Subtype.val (B.chainComplexOnι_f_apply _ hp hboundary hpushforward hlow m
      (((B.chainComplexOn _ hp hboundary hpushforward).d n m).hom y))
    exact Subtype.ext ((e.trans (Submodule.coe_inclusion _ _)).symm.trans
      (congrArg Subtype.val h).symm)
  refine (Cocone.mem_homologyFiltration_iff (s := B.sublevelCocone v hv hboundary hpushforward)).2
    ⟨(B.chainComplexOn _ hp hboundary hpushforward).moduleCatKerHomologyClass hm
      ⟨y, LinearMap.mem_ker.2 hdy⟩, ?_⟩
  exact (homologyMap_moduleCatKerHomologyClass hm _ _).trans (congrArg _ (Subtype.ext hιy))

/-- **The filtration pieces consist of the classes of cycles on the sublevels.** A class lies in
`F_b H_n` exactly when it is the class of a cycle of total degree `n` vanishing on every component
of value above `b`. -/
theorem mem_homologyFiltration_sublevelCocone_iff {n m : ℤ}
    (hm : (ComplexShape.down ℤ).next n = m) {b : ℝ}
    {σ : (B.chainComplex hboundary hpushforward).homology n} :
    σ ∈ (B.sublevelCocone v hv hboundary hpushforward).homologyFiltration n b ↔
      ∃ z : LinearMap.ker ((B.chainComplex hboundary hpushforward).d n m).hom,
        (B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass hm z = σ ∧
          ∀ C, b < v C → (z : (B.chainComplex hboundary hpushforward).X n).val C = 0 := by
  refine ⟨fun hσ ↦ ?_, fun ⟨z, hz, h⟩ ↦
    hz ▸ B.moduleCatKerHomologyClass_mem_homologyFiltration v hv hboundary hpushforward hm z h⟩
  obtain ⟨τ, rfl⟩ := Cocone.mem_homologyFiltration_iff.1 hσ
  obtain ⟨w, rfl⟩ := ((B.sublevelFunctor v hv hboundary hpushforward).obj
    b).moduleCatKerHomologyClass_surjective hm τ
  refine ⟨_, (homologyMap_moduleCatKerHomologyClass hm _ w).symm, fun C hC ↦ ?_⟩
  -- the inclusion does not change the chain, which vanishes off the sublevel
  have hw := congrArg Subtype.val (B.chainComplexOnι_f_apply _ _ hboundary hpushforward
    (fun _ _ hC hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD) n w.val)
  exact (congrFun (hw.trans (Submodule.coe_inclusion _ _)) C).trans
    (B.apply_eq_zero_of_mem_restrict_totalDegree _ _ w.val.property (not_le.2 hC))

/-- **Above all values the filtration is everything**: every class is represented on the
components with value at most `b` when all values are at most `b`. -/
theorem homologyFiltration_sublevelCocone_eq_top (n : ℤ) {b : ℝ} (hb : ∀ C, v C ≤ b) :
    (B.sublevelCocone v hv hboundary hpushforward).homologyFiltration n b = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun σ ↦ ?_
  obtain ⟨z, rfl⟩ := (B.chainComplex hboundary hpushforward).moduleCatKerHomologyClass_surjective
    (by simp : (ComplexShape.down ℤ).next n = n - 1) σ
  exact B.moduleCatKerHomologyClass_mem_homologyFiltration v hv hboundary hpushforward _ z
    fun C hC ↦ absurd (hb C) (not_le.2 hC)

/-- **A sublevel without cycles contributes nothing.** If the differential of the sublevel complex
of the components with value at most `b` is injective in total degree `n`, then `F_b H_n = 0`. -/
theorem homologyFiltration_sublevelCocone_eq_bot_of_injective {n m : ℤ}
    (hm : (ComplexShape.down ℤ).next n = m) {b : ℝ}
    (h : Function.Injective ((B.complexOn v hv hboundary hpushforward (Iic b)).d n m).hom) :
    (B.sublevelCocone v hv hboundary hpushforward).homologyFiltration n b = ⊥ :=
  Cocone.homologyFiltration_eq_bot_of_isZero
    ((B.complexOn v hv hboundary hpushforward (Iic b)).isZero_homology_of_injective_d hm h)

/-- **Below all values the filtration vanishes**: there are no components with value at most `b`
when all values exceed `b`. -/
theorem homologyFiltration_sublevelCocone_eq_bot (n : ℤ) {b : ℝ} (hb : ∀ C, b < v C) :
    (B.sublevelCocone v hv hboundary hpushforward).homologyFiltration n b = ⊥ :=
  B.homologyFiltration_sublevelCocone_eq_bot_of_injective v hv hboundary hpushforward
    (by simp : (ComplexShape.down ℤ).next n = n - 1) fun x y _ ↦ Subtype.ext <| funext fun C ↦
      by rw [B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property (not_le.2 (hb C)),
        B.apply_eq_zero_of_mem_restrict_totalDegree _ _ y.property (not_le.2 (hb C))]

end BottChainData

end TauCeti
