/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Subdivision

/-!
# Actual chains of an open-cover loop subdivision

Consecutive subpaths lie in the original cover members. Their lifts to Čech degree zero,
and the overlap vertices in Čech degree one, give actual chains in the same total complex
used by both native nerve-theorem augmentations.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Simplicial

namespace TauCeti.TopCat

variable {M : Type} [TopologicalSpace M] {ι : Type}
  {U : ι → Opens (_root_.TopCat.of M)} {x : M} {γ : Path x x}

/-- Restriction of an actual tuple intersection along a simplicial map of indices. -/
@[expose] def cechTupleRestriction {p q : ℕ} (a : Fin (q + 1) → ι)
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    _root_.TopCat.of (openCoverTupleIntersection U a) ⟶
      _root_.TopCat.of (openCoverTupleIntersection U (a ∘ θ.toOrderHom)) :=
  _root_.TopCat.ofHom ⟨fun y ↦ ⟨y.val,
    openCoverTupleIntersection_subset_comp U a θ.toOrderHom y.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- The actual Čech face map restricts the tuple and keeps its original point. -/
theorem cechTupleInclusion_comp_map {p q : ℕ} (a : Fin (q + 1) → ι)
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    openCoverCechTupleInclusion U a ≫ (openCoverArrow U).cechNerve.map θ.op =
      cechTupleRestriction a θ ≫ openCoverCechTupleInclusion U (a ∘ θ.toOrderHom) := by
  dsimp only [openCoverCechTupleInclusion]
  apply WidePullback.hom_ext
  · intro j
    simp only [Arrow.cechNerve_map, Category.assoc, WidePullback.lift_π]
    apply ConcreteCategory.hom_ext
    intro y
    simp only [ConcreteCategory.comp_apply]
    erw [openCoverTupleInclusion_π_apply, openCoverTupleInclusion_π_apply]
    rfl
  · simp only [Arrow.cechNerve_map, Category.assoc, WidePullback.lift_base]
    erw [openCoverTupleInclusion_base, openCoverTupleInclusion_base]
    rfl

/-- An original point of a tuple intersection included in the actual Čech nerve. -/
@[expose] def cechTuplePoint {n : ℕ} (a : Fin (n + 1) → ι) (y : M)
    (hy : y ∈ openCoverTupleIntersection U a) : (openCoverArrow U).cechNerve _⦋n⦌ :=
  (openCoverCechTupleInclusion U a).hom ⟨y, hy⟩

/-- Equal tuples and equal original points give the same actual Čech point. -/
theorem cechTuplePoint_congr {n : ℕ} (a b : Fin (n + 1) → ι) (y z : M)
    (hy : y ∈ openCoverTupleIntersection U a) (hz : z ∈ openCoverTupleIntersection U b)
    (hab : a = b) (hyz : y = z) : cechTuplePoint a y hy = cechTuplePoint b z hz := by
  subst b z
  rfl

/-- Pushing an actual singular point chain forward retains its original image point. -/
theorem singularChains_map_pointChain {X Y : _root_.TopCat} (f : X ⟶ Y) (y : X) :
    ((TauCeti.singularChains ℤ).map f).f 0 (TauCeti.pointChain ℤ y) =
      TauCeti.pointChain ℤ (f y) := by
  erw [TauCeti.singularChains_map_f_simplexChain]
  rw [TopCat.toSSet_map_app_toSSetObj₀Equiv_symm]

/-- A point in one original cover member, regarded as an actual Čech zero-simplex. -/
@[expose] def cechPoint (a : ι) (y : M) (hy : y ∈ U a) :
    (openCoverArrow U).cechNerve _⦋0⦌ :=
  (openCoverCechTupleInclusion U (fun _ : Fin 1 ↦ a)).hom
    ⟨y, (mem_openCoverTupleIntersection U _ _).2 (fun _ ↦ hy)⟩

namespace OpenCoverLoopSubdivision

variable (s : OpenCoverLoopSubdivision U γ)

/-- The original consecutive subpath, lifted into Čech degree zero. -/
@[expose] def cechPath (i : Fin s.n) :
    C(unitInterval, (openCoverArrow U).cechNerve _⦋0⦌) :=
  (openCoverCechTupleInclusion U (fun _ : Fin 1 ↦ s.index i.castSucc)).hom.comp
    ⟨fun t ↦ ⟨γ.subpath (s.t i.castSucc) (s.t i.succ) t,
      (mem_openCoverTupleIntersection U _ _).2 fun _ ↦
        s.subordinate i (Set.mem_range.mpr ⟨t, rfl⟩)⟩,
      (γ.subpath (s.t i.castSucc) (s.t i.succ)).continuous.subtype_mk _⟩

/-- The actual common endpoint, lifted into the ordered overlap in Čech degree one. -/
@[expose] def cechEdge (i : Fin s.n) : (openCoverArrow U).cechNerve _⦋1⦌ :=
  (openCoverCechTupleInclusion U ![s.index i.castSucc, s.index i.succ]).hom
    ⟨γ (s.t i.succ), (mem_openCoverTupleIntersection U _ _).2 (by
      intro j
      fin_cases j
      · exact s.subordinate i (Set.mem_range.mpr
          ⟨1, (γ.subpath (s.t i.castSucc) (s.t i.succ)).target⟩)
      · exact s.vertex i.succ)⟩

/-- The actual subpath chain in bidegree (0,1), included into total degree one. -/
@[expose] def totalPath (i : Fin s.n) :
    (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).X 1 :=
  (openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
    0 1 1 (by simp) (TauCeti.pathChain ℤ (s.cechPath i))

/-- The actual overlap point chain in bidegree (1,0), included into total degree one. -/
@[expose] def totalEdge (i : Fin s.n) :
    (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).X 1 :=
  (openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
    1 0 1 (by simp) (TauCeti.pointChain ℤ (s.cechEdge i))

/-- The actual sum of subpath chains and the ordered overlap point chains. -/
@[expose] def totalChain : (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).X 1 :=
  ∑ i : Fin s.n, (s.totalPath i + s.totalEdge i)

/-- Projection of a lifted subpath through the actual Čech augmentation recovers that subpath. -/
theorem cechPath_comp_augmentation (i : Fin s.n) :
    ((openCoverArrow U).augmentedCechNerve.hom.app (Opposite.op ⦋0⦌)).hom.comp
      (s.cechPath i) = (γ.subpath (s.t i.castSucc) (s.t i.succ)).toContinuousMap := by
  change (WidePullback.base (fun _ : Fin 1 ↦ openCoverMap U)).hom.comp
    ((openCoverCechTupleInclusion U _).hom.comp _) = _
  rw [← ContinuousMap.comp_assoc]
  change ((openCoverTupleInclusion U _ ≫ WidePullback.base _).hom).comp _ = _
  rw [openCoverTupleInclusion_base]
  rfl

/-- The singular augmentation reads the original consecutive subpath chain. -/
theorem singularAugmentation_totalPath (i : Fin s.n) :
    (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 (s.totalPath i) =
      TauCeti.pathChain ℤ (γ.subpath (s.t i.castSucc) (s.t i.succ)).toContinuousMap := by
  change ((openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
    0 1 1 (zero_add 1) ≫ (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1)
      (TauCeti.pathChain ℤ (s.cechPath i)) = _
  rw [ιTotal_openCoverSingularTotalAugmentation_f_zero]
  change ((TauCeti.singularChains ℤ).map _).f 1 (TauCeti.pathChain ℤ (s.cechPath i)) = _
  erw [TauCeti.singularChains_map_f_pathChain]
  erw [s.cechPath_comp_augmentation]
  rfl

/-- Overlap point chains vanish under the singular augmentation. -/
theorem singularAugmentation_totalEdge (i : Fin s.n) :
    (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 (s.totalEdge i) = 0 := by
  change ((openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
    1 0 1 (by simp) ≫ (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1)
      (TauCeti.pointChain ℤ (s.cechEdge i)) = _
  rw [ιTotal_openCoverSingularTotalAugmentation_f_succ]
  rfl

/-- The singular augmentation of the actual total chain is the sum of original subpath chains. -/
theorem singularAugmentation_totalChain :
    (openCoverSingularTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 s.totalChain =
      ∑ i : Fin s.n, TauCeti.pathChain ℤ
        (γ.subpath (s.t i.castSucc) (s.t i.succ)).toContinuousMap := by
  simp only [totalChain, map_sum, map_add, s.singularAugmentation_totalPath,
    s.singularAugmentation_totalEdge, add_zero]

/-- Consecutive subpath chains vanish under the nerve augmentation. -/
theorem nerveAugmentation_totalPath (i : Fin s.n) :
    (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 (s.totalPath i) = 0 := by
  change ((openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
    0 1 1 (by simp) ≫ (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1)
      (TauCeti.pathChain ℤ (s.cechPath i)) = _
  rw [ιTotal_openCoverNerveTotalAugmentation_f_succ]
  rfl

/-- The nerve augmentation reads the actual ordered overlap edge. -/
theorem nerveAugmentation_totalEdge (i : Fin s.n) :
    (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 (s.totalEdge i) =
      (openCoverNerve U).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (openCoverNerveTuple U (s.cechEdge i)) 1 := by
  change ((openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
    1 0 1 (add_zero 1) ≫ (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1)
      (TauCeti.pointChain ℤ (s.cechEdge i)) = _
  rw [ιTotal_openCoverNerveTotalAugmentation_f_zero]
  have h := ConcreteCategory.congr_hom
    (ιChainComplex_openCoverNerveAugmentationX U (ModuleCat.of ℤ ℤ) 1
      (TopCat.toSSetObj₀Equiv.symm (s.cechEdge i))) 1
  simp only [ConcreteCategory.comp_apply, Equiv.apply_symm_apply] at h
  exact h

/-- The nerve augmentation of the total chain is its finite ordered edge chain. -/
theorem nerveAugmentation_totalChain :
    (openCoverNerveTotalAugmentation U (ModuleCat.of ℤ ℤ)).f 1 s.totalChain =
      ∑ i : Fin s.n, (openCoverNerve U).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (openCoverNerveTuple U (s.cechEdge i)) 1 := by
  simp only [totalChain, map_sum, map_add, s.nerveAugmentation_totalPath,
    s.nerveAugmentation_totalEdge, zero_add]

/-- In bidegree (0,1), the total differential is the original singular boundary,
with the native total-complex sign. -/
theorem total_d_totalPath (i : Fin s.n) :
    (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).d 1 0 (s.totalPath i) =
      (openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
        0 0 0 (by simp)
        (TauCeti.pointChain ℤ (s.cechPath i 1) - TauCeti.pointChain ℤ (s.cechPath i 0)) := by
  let B := openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)
  change (B.ιTotal (ComplexShape.down ℕ) 0 1 1 (by simp) ≫
    (B.total (ComplexShape.down ℕ)).d 1 0) (TauCeti.pathChain ℤ (s.cechPath i)) = _
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_add]
  erw [HomologicalComplex₂.d₂_eq B (ComplexShape.down ℕ) 0
    (ComplexShape.down_mk 1 0 rfl) 0 (by simp)]
  have hsign : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (0, 1) = 1 := by
    change (ComplexShape.down ℕ).ε 0 = 1
    exact ComplexShape.ε_zero _
  rw [hsign, one_smul]
  change ((B.X 0).d 1 0 ≫ B.ιTotal (ComplexShape.down ℕ) 0 0 0 (by simp))
    (TauCeti.pathChain ℤ (s.cechPath i)) = _
  simp only [ConcreteCategory.comp_apply]
  congr 1
  exact TauCeti.singularChains_d_pathChain (s.cechPath i)

/-- The first face of the actual overlap edge is its endpoint in the next cover member. -/
theorem cechEdge_face_zero (i : Fin s.n) :
    ((openCoverArrow U).cechNerve.δ 0).hom (s.cechEdge i) =
      cechPoint (s.index i.succ) (γ (s.t i.succ)) (s.vertex i.succ) := by
  change (openCoverCechTupleInclusion U ![s.index i.castSucc, s.index i.succ] ≫
    (openCoverArrow U).cechNerve.map (SimplexCategory.δ (0 : Fin 2)).op).hom _ = _
  erw [cechTupleInclusion_comp_map]
  have ha : ![s.index i.castSucc, s.index i.succ] ∘
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
      (fun _ : Fin 1 ↦ s.index i.succ) := by
    funext j
    fin_cases j
    rfl
  change cechTuplePoint _ (γ (s.t i.succ)) _ = cechTuplePoint _ (γ (s.t i.succ)) _
  exact cechTuplePoint_congr _ _ _ _ _ _ ha rfl

/-- The last face of the actual overlap edge is the terminal point of the preceding subpath. -/
theorem cechEdge_face_one (i : Fin s.n) :
    ((openCoverArrow U).cechNerve.δ 1).hom (s.cechEdge i) = s.cechPath i 1 := by
  change (openCoverCechTupleInclusion U ![s.index i.castSucc, s.index i.succ] ≫
    (openCoverArrow U).cechNerve.map (SimplexCategory.δ (1 : Fin 2)).op).hom _ = _
  erw [cechTupleInclusion_comp_map]
  have ha : ![s.index i.castSucc, s.index i.succ] ∘
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
      (fun _ : Fin 1 ↦ s.index i.castSucc) := by
    funext j
    fin_cases j
    rfl
  change cechTuplePoint _ (γ (s.t i.succ)) _ =
    cechTuplePoint _ ((γ.subpath (s.t i.castSucc) (s.t i.succ)) 1) _
  exact cechTuplePoint_congr _ _ _ _ _ _ ha
    (γ.subpath (s.t i.castSucc) (s.t i.succ)).target.symm

/-- The initial point of an actual lifted subpath is its original vertex in that cover member. -/
theorem cechPath_zero (i : Fin s.n) :
    s.cechPath i 0 =
      cechPoint (s.index i.castSucc) (γ (s.t i.castSucc)) (s.vertex i.castSucc) := by
  change (openCoverCechTupleInclusion U _).hom _ =
    (openCoverCechTupleInclusion U _).hom _
  congr 1
  apply Subtype.ext
  exact (γ.subpath (s.t i.castSucc) (s.t i.succ)).source

/-- The horizontal boundary of an actual overlap chain is its ordered difference of faces. -/
theorem cech_d_edge (i : Fin s.n) :
    ((openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).d 1 0).f 0
      (TauCeti.pointChain ℤ (s.cechEdge i)) =
      TauCeti.pointChain ℤ (((openCoverArrow U).cechNerve.δ 0).hom (s.cechEdge i)) -
        TauCeti.pointChain ℤ (((openCoverArrow U).cechNerve.δ 1).hom (s.cechEdge i)) := by
  have hd : (openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).d 1 0 =
      (openCoverSingularNerve U (ModuleCat.of ℤ ℤ)).δ 0 -
        (openCoverSingularNerve U (ModuleCat.of ℤ ℤ)).δ 1 := by
    rw [openCoverSingularBicomplex_d]
    change (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
      (openCoverSingularNerve U (ModuleCat.of ℤ ℤ)).δ j) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      sub_eq_add_neg]
  rw [hd]
  change ((TauCeti.singularChains ℤ).map ((openCoverArrow U).cechNerve.δ 0)).f 0
      (TauCeti.pointChain ℤ (s.cechEdge i)) -
    ((TauCeti.singularChains ℤ).map ((openCoverArrow U).cechNerve.δ 1)).f 0
      (TauCeti.pointChain ℤ (s.cechEdge i)) = _
  rw [singularChains_map_pointChain, singularChains_map_pointChain]

/-- In bidegree (1,0), the native total differential is the ordered Čech edge boundary. -/
theorem total_d_totalEdge (i : Fin s.n) :
    (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).d 1 0 (s.totalEdge i) =
      (openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
        0 0 0 (by simp)
        (TauCeti.pointChain ℤ (((openCoverArrow U).cechNerve.δ 0).hom (s.cechEdge i)) -
          TauCeti.pointChain ℤ (((openCoverArrow U).cechNerve.δ 1).hom (s.cechEdge i))) := by
  let B := openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)
  change (B.ιTotal (ComplexShape.down ℕ) 1 0 1 (by simp) ≫
    (B.total (ComplexShape.down ℕ)).d 1 0) (TauCeti.pointChain ℤ (s.cechEdge i)) = _
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), add_zero]
  erw [HomologicalComplex₂.d₁_eq B (ComplexShape.down ℕ)
    (ComplexShape.down_mk 1 0 rfl) 0 0 (by simp)]
  have hsign : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (1, 0) = 1 := rfl
  rw [hsign, one_smul]
  change (((B.d 1 0).f 0) ≫ B.ιTotal (ComplexShape.down ℕ) 0 0 0 (by simp))
    (TauCeti.pointChain ℤ (s.cechEdge i)) = _
  simp only [ConcreteCategory.comp_apply]
  congr 1
  exact s.cech_d_edge i

/-- An original lifted vertex included into total degree zero. -/
@[expose] def totalVertex (j : Fin (s.n + 1)) :
    (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).X 0 :=
  (openCoverSingularBicomplex U (ModuleCat.of ℤ ℤ)).ιTotal (ComplexShape.down ℕ)
    0 0 0 (by simp)
    (TauCeti.pointChain ℤ (cechPoint (s.index j) (γ (s.t j)) (s.vertex j)))

/-- The overlap boundary cancels the terminal lifted subpath vertex exactly. -/
theorem total_d_path_add_edge (i : Fin s.n) :
    (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).d 1 0
      (s.totalPath i + s.totalEdge i) = s.totalVertex i.succ - s.totalVertex i.castSucc := by
  rw [map_add, s.total_d_totalPath, s.total_d_totalEdge,
    s.cechEdge_face_zero, s.cechEdge_face_one, s.cechPath_zero]
  simp only [totalVertex]
  erw [map_sub, map_sub]
  abel_nf
  simp only [Mathlib.Tactic.Abel.termg, add_zero]
  exact add_comm (G := (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).X 0) _ _

/-- The original first and last lifted vertices agree by cyclic index and loop closure. -/
theorem totalVertex_last : s.totalVertex (Fin.last s.n) = s.totalVertex 0 := by
  simp only [totalVertex]
  congr 2
  apply cechTuplePoint_congr
  · funext _
    exact s.closed
  · rw [s.final, s.initial, γ.target, γ.source]

/-- The finite ordered total chain of an actual loop subdivision is a cycle. -/
theorem totalChain_d : (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).d 1 0 s.totalChain = 0 := by
  simp only [totalChain, map_sum, s.total_d_path_add_edge, Finset.sum_sub_distrib]
  have h : (∑ i : Fin s.n, s.totalVertex i.succ) + s.totalVertex 0 =
      (∑ i : Fin s.n, s.totalVertex i.castSucc) + s.totalVertex (Fin.last s.n) := by
    calc
      _ = s.totalVertex 0 + ∑ i : Fin s.n, s.totalVertex i.succ := add_comm _ _
      _ = ∑ j : Fin (s.n + 1), s.totalVertex j := (Fin.sum_univ_succ _).symm
      _ = _ := Fin.sum_univ_castSucc _
  rw [s.totalVertex_last] at h
  exact sub_eq_zero.mpr (add_right_cancel h)

/-- The actual total chain in the native cycle object, with its proven original boundary. -/
@[expose] def totalCycle : (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).cycles 1 :=
  HomologicalComplex.moduleCatCyclesMk _ s.totalChain 0
    ((ComplexShape.down ℕ).next_eq' rfl) s.totalChain_d

/-- The cycle inclusion reads the original actual total chain. -/
theorem iCycles_totalCycle :
    (openCoverSingularTotal U (ModuleCat.of ℤ ℤ)).iCycles 1 s.totalCycle = s.totalChain := by
  rw [totalCycle, HomologicalComplex.iCycles_moduleCatCyclesMk]

end OpenCoverLoopSubdivision

end TauCeti.TopCat
