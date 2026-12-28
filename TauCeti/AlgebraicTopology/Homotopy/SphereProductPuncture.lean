/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.SphereWedge
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
public import TauCeti.Topology.CWComplex.Classical.Product
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.ContinuousMap.QuotientPresentation
public import TauCeti.Topology.MetricSpace.Isometry.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# A marked puncture of the standard sphere product

This file uses the top product cell of the native CW structures on two copies of the unit
two-sphere.  Its characteristic map gives coordinates on the complement of the two factor
spheres.  Radial expansion in these coordinates retracts the complement of a smaller coordinate
ball onto the factor union.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology Topology.RelCWComplex
open scoped Topology.Homotopy unitInterval

namespace TauCeti

/-- The native unit two-sphere used in the marked sphere product. -/
noncomputable abbrev sphereTwo := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The ambient coordinate count of the unit two-sphere, in the form `2 + 1` required by the
native sphere CW API. -/
theorem sphereTwoCard : Fintype.card (Fin 3) = 2 + 1 := by simp

/-- The native CW structure on the unit two-sphere, with one zero-cell and one two-cell. -/
noncomputable local instance sphereTwoCWComplex : CWComplex sphereTwo :=
  sphereCWComplex (n := 2) sphereTwoCard

/-- The native CW structure on the unit two-sphere has exactly one two-cell. -/
noncomputable local instance sphereTwoUniqueTopCell : Unique (cell sphereTwo 2) :=
  uniqueCellSphereCWComplex (n := 2) sphereTwoCard (by omega)

/-- The unique two-cell of the native CW structure on the unit two-sphere. -/
def sphereTwoTopCell : cell sphereTwo 2 := default

/-- The top product cell in the native product CW structure on `S² × S²`. -/
def sphereTwoProductTopCell : ProdCell sphereTwo sphereTwo 4 :=
  ⟨⟨(2, 2), by simp⟩, sphereTwoTopCell, sphereTwoTopCell⟩

/-- The splitting of the four top-cell coordinates into the two native two-cell coordinates. -/
abbrev sphereTwoProductCoordSplit :
    (Fin 4 → ℝ) ≃ᵢ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (Fin.appendIsometryOfEq (by omega : 2 + 2 = 4)).symm

/-- The native characteristic map of the two-cell, with codomain restricted to the sphere. -/
def sphereTwoCharacteristic (x : Fin 2 → ℝ) : sphereTwo :=
  ⟨sphereTopCellMap sphereTwoCard x, sphereTopCellMap_mem_sphere sphereTwoCard x⟩

/-- The native top product characteristic map, with codomain restricted to the actual product of
the two unit spheres. -/
def sphereTwoProductCharacteristic (x : Fin 4 → ℝ) : sphereTwo × sphereTwo :=
  (sphereTwoCharacteristic (sphereTwoProductCoordSplit x).1,
    sphereTwoCharacteristic (sphereTwoProductCoordSplit x).2)

/-- The marked factor union `(S² × {q}) ∪ ({p} × S²)`, where `p` and `q` are the native CW
poles. -/
@[expose] def sphereTwoFactorUnion : Set (sphereTwo × sphereTwo) :=
  {y | y.1 = spherePolePoint sphereTwoCard ∨ y.2 = spherePolePoint sphereTwoCard}

/-- The open coordinate ball of radius `ρ` in the top product cell. -/
def sphereTwoProductOpenBall (ρ : ℝ) : Set (sphereTwo × sphereTwo) :=
  sphereTwoProductCharacteristic '' ball 0 ρ

/-- The actual complement of the open coordinate ball in `S² × S²`. -/
def puncturedSphereTwoProduct (ρ : ℝ) : Set (sphereTwo × sphereTwo) :=
  (sphereTwoProductOpenBall ρ)ᶜ

/-- The inner boundary of the coordinate-ball complement. -/
def sphereTwoProductInnerBoundary (ρ : ℝ) : Set (sphereTwo × sphereTwo) :=
  sphereTwoProductCharacteristic '' sphere 0 ρ

/-- The closed coordinate shell between radii `ρ` and `1`. -/
def sphereTwoProductShell (ρ : ℝ) : Set (Fin 4 → ℝ) :=
  closedBall 0 1 \ ball 0 ρ

/-- The restricted characteristic map really is the native product-cell characteristic map. -/
theorem sphereTwoProductCharacteristic_eq_prodCellMap (x : Fin 4 → ℝ) :
    ((sphereTwoProductCharacteristic x).1.val, (sphereTwoProductCharacteristic x).2.val) =
      prodCellMap sphereTwoProductTopCell x := by
  rw [prodCellMap_apply]
  simp only [sphereTwoProductCharacteristic, sphereTwoProductTopCell, sphereTwoTopCell,
    sphereTwoCharacteristic,
    map_sphereCWComplex_of_ne_zero sphereTwoCard (by omega) default]
  congr 1

/-- Every point of the two-sphere has a preimage in the closed native characteristic disk. -/
theorem sphereTwoCharacteristic_surjective_closedBall (y : sphereTwo) :
    ∃ x ∈ closedBall (0 : Fin 2 → ℝ) 1, sphereTwoCharacteristic x = y := by
  by_cases hy : y.val = spherePole sphereTwoCard
  · let x : Fin 2 → ℝ := Pi.single 0 1
    have hx : ‖x‖ = 1 := by simp [x, Pi.norm_single]
    refine ⟨x, mem_closedBall_zero_iff.2 hx.le, Subtype.ext ?_⟩
    exact (sphereTopCellMap_apply_of_norm_eq_one sphereTwoCard hx).trans hy.symm
  · have htarget : y.val ∈ (sphereTopCellMap sphereTwoCard).target := by
      rw [sphereTopCellMap_target]
      exact ⟨y.property, by simpa using hy⟩
    have hsource := (sphereTopCellMap sphereTwoCard).map_target htarget
    rw [sphereTopCellMap_source] at hsource
    refine ⟨(sphereTopCellMap sphereTwoCard).symm y.val,
      ball_subset_closedBall hsource, Subtype.ext ?_⟩
    exact (sphereTopCellMap sphereTwoCard).right_inv htarget

/-- Every point of the actual sphere product has a preimage in the closed top product cell. -/
theorem sphereTwoProductCharacteristic_surjective_closedBall (y : sphereTwo × sphereTwo) :
    ∃ x ∈ closedBall (0 : Fin 4 → ℝ) 1, sphereTwoProductCharacteristic x = y := by
  obtain ⟨a, ha, hya⟩ := sphereTwoCharacteristic_surjective_closedBall y.1
  obtain ⟨b, hb, hyb⟩ := sphereTwoCharacteristic_surjective_closedBall y.2
  let x := sphereTwoProductCoordSplit.symm (a, b)
  refine ⟨x, ?_, ?_⟩
  · rw [Fin.mem_closedBall_iff_appendIsometryOfEq_symm (by omega : 2 + 2 = 4)]
    simpa [x] using And.intro ha hb
  · rw [sphereTwoProductCharacteristic]
    simpa [x] using Prod.ext hya hyb

/-- The top product characteristic map is onto the actual sphere product. -/
theorem sphereTwoProductCharacteristic_surjective :
    Function.Surjective sphereTwoProductCharacteristic := fun y ↦
  let ⟨x, _, hx⟩ := sphereTwoProductCharacteristic_surjective_closedBall y
  ⟨x, hx⟩

/-- The native characteristic map is injective on the open top product cell. -/
theorem sphereTwoProductCharacteristic_injOn :
    Set.InjOn sphereTwoProductCharacteristic (ball (0 : Fin 4 → ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨hxa, hxb⟩ :=
    (Fin.mem_ball_iff_appendIsometryOfEq_symm (by omega : 2 + 2 = 4)).1 hx
  obtain ⟨hya, hyb⟩ :=
    (Fin.mem_ball_iff_appendIsometryOfEq_symm (by omega : 2 + 2 = 4)).1 hy
  rw [← sphereTopCellMap_source sphereTwoCard] at hxa hxb hya hyb
  have ha : (sphereTwoProductCoordSplit x).1 = (sphereTwoProductCoordSplit y).1 :=
    (sphereTopCellMap sphereTwoCard).injOn hxa hya (congrArg (fun z ↦ z.1.val) hxy)
  have hb : (sphereTwoProductCoordSplit x).2 = (sphereTwoProductCoordSplit y).2 :=
    (sphereTopCellMap sphereTwoCard).injOn hxb hyb (congrArg (fun z ↦ z.2.val) hxy)
  exact sphereTwoProductCoordSplit.injective (Prod.ext ha hb)

/-- The outer coordinate sphere maps into the two marked factors. -/
theorem sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one
    {x : Fin 4 → ℝ} (hx : ‖x‖ = 1) :
    sphereTwoProductCharacteristic x ∈ sphereTwoFactorUnion := by
  have hxs : x ∈ sphere (0 : Fin 4 → ℝ) 1 := mem_sphere_zero_iff_norm.2 hx
  rcases (Fin.mem_sphere_iff_appendIsometryOfEq_symm
    (by omega : 2 + 2 = 4)).1 hxs with h | h
  · left
    apply Subtype.ext
    simpa [sphereTwoProductCharacteristic, sphereTwoCharacteristic] using
      sphereTopCellMap_apply_of_norm_eq_one sphereTwoCard (mem_sphere_zero_iff_norm.1 h.1)
  · right
    apply Subtype.ext
    simpa [sphereTwoProductCharacteristic, sphereTwoCharacteristic] using
      sphereTopCellMap_apply_of_norm_eq_one sphereTwoCard (mem_sphere_zero_iff_norm.1 h.2)

/-- No point of the open top product cell lies in the marked factor union. -/
theorem sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball
    {x : Fin 4 → ℝ} (hx : x ∈ ball (0 : Fin 4 → ℝ) 1) :
    sphereTwoProductCharacteristic x ∉ sphereTwoFactorUnion := by
  obtain ⟨hx₁, hx₂⟩ :=
    (Fin.mem_ball_iff_appendIsometryOfEq_symm (by omega : 2 + 2 = 4)).1 hx
  rw [← sphereTopCellMap_source sphereTwoCard] at hx₁ hx₂
  have ht₁ := (sphereTopCellMap sphereTwoCard).map_source hx₁
  have ht₂ := (sphereTopCellMap sphereTwoCard).map_source hx₂
  rw [sphereTopCellMap_target] at ht₁ ht₂
  intro h
  rcases h with h | h
  · exact ht₁.2 (by
      simpa [sphereTwoProductCharacteristic, sphereTwoCharacteristic] using
        congrArg Subtype.val h)
  · exact ht₂.2 (by
      simpa [sphereTwoProductCharacteristic, sphereTwoCharacteristic] using
        congrArg Subtype.val h)

/-- The outer coordinate sphere maps exactly onto the two marked factors. -/
theorem image_sphere_sphereTwoProductCharacteristic :
    sphereTwoProductCharacteristic '' sphere (0 : Fin 4 → ℝ) 1 = sphereTwoFactorUnion := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one
      (mem_sphere_zero_iff_norm.1 hx)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := sphereTwoProductCharacteristic_surjective_closedBall y
    have hnorm : ‖x‖ = 1 := by
      apply le_antisymm (mem_closedBall_zero_iff.1 hx)
      by_contra h
      have hlt : ‖x‖ < 1 := lt_of_not_ge h
      exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball
        (mem_ball_zero_iff.2 hlt) (hxy ▸ hy)
    exact ⟨x, mem_sphere_zero_iff_norm.2 hnorm, hxy⟩

/-- The open top product cell is exactly the complement of the marked factor union. -/
theorem image_ball_sphereTwoProductCharacteristic :
    sphereTwoProductCharacteristic '' ball (0 : Fin 4 → ℝ) 1 = sphereTwoFactorUnionᶜ := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball hx
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := sphereTwoProductCharacteristic_surjective_closedBall y
    have hlt : ‖x‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx) fun h ↦ by
      exact hy (hxy ▸ sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one h)
    exact ⟨x, mem_ball_zero_iff.2 hlt, hxy⟩

/-- The characteristic image of the closed top product cell is the whole actual product. -/
theorem image_closedBall_sphereTwoProductCharacteristic :
    sphereTwoProductCharacteristic '' closedBall (0 : Fin 4 → ℝ) 1 = univ := by
  rw [eq_univ_iff_forall]
  exact sphereTwoProductCharacteristic_surjective_closedBall

/-- The two marked factors form a closed subset of the actual sphere product. -/
theorem isClosed_sphereTwoFactorUnion : IsClosed sphereTwoFactorUnion := by
  apply (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

/-- The inverse top-cell coordinates away from the marked factor union. -/
def sphereTwoProductCharacteristicInv (y : sphereTwo × sphereTwo) : Fin 4 → ℝ :=
  sphereTwoProductCoordSplit.symm
    ((sphereTopCellMap sphereTwoCard).symm y.1.val,
      (sphereTopCellMap sphereTwoCard).symm y.2.val)

/-- The native top-cell coordinates as a partial equivalence between the open four-ball and the
complement of the two marked factors. -/
def sphereTwoProductPartialEquiv : PartialEquiv (Fin 4 → ℝ) (sphereTwo × sphereTwo) where
  toFun := sphereTwoProductCharacteristic
  invFun := sphereTwoProductCharacteristicInv
  source := ball 0 1
  target := sphereTwoFactorUnionᶜ
  map_source' x hx := by
    exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball hx
  map_target' y hy := by
    have hy₁ : y.1.val ∈ (sphereTopCellMap sphereTwoCard).target := by
      rw [sphereTopCellMap_target]
      refine ⟨y.1.property, ?_⟩
      intro h
      exact hy (Or.inl (Subtype.ext (by simpa using mem_singleton_iff.1 h)))
    have hy₂ : y.2.val ∈ (sphereTopCellMap sphereTwoCard).target := by
      rw [sphereTopCellMap_target]
      refine ⟨y.2.property, ?_⟩
      intro h
      exact hy (Or.inr (Subtype.ext (by simpa using mem_singleton_iff.1 h)))
    have hs₁ := (sphereTopCellMap sphereTwoCard).map_target hy₁
    have hs₂ := (sphereTopCellMap sphereTwoCard).map_target hy₂
    rw [sphereTopCellMap_source] at hs₁ hs₂
    rw [Fin.mem_ball_iff_appendIsometryOfEq_symm (by omega : 2 + 2 = 4)]
    simpa [sphereTwoProductCharacteristicInv] using And.intro hs₁ hs₂
  left_inv' x hx := by
    obtain ⟨hx₁, hx₂⟩ :=
      (Fin.mem_ball_iff_appendIsometryOfEq_symm (by omega : 2 + 2 = 4)).1 hx
    rw [← sphereTopCellMap_source sphereTwoCard] at hx₁ hx₂
    apply sphereTwoProductCoordSplit.injective
    apply Prod.ext
    · simpa [sphereTwoProductCharacteristicInv, sphereTwoProductCharacteristic,
        sphereTwoCharacteristic] using (sphereTopCellMap sphereTwoCard).left_inv hx₁
    · simpa [sphereTwoProductCharacteristicInv, sphereTwoProductCharacteristic,
        sphereTwoCharacteristic] using (sphereTopCellMap sphereTwoCard).left_inv hx₂
  right_inv' y hy := by
    have hy₁ : y.1.val ∈ (sphereTopCellMap sphereTwoCard).target := by
      rw [sphereTopCellMap_target]
      refine ⟨y.1.property, ?_⟩
      intro h
      exact hy (Or.inl (Subtype.ext (by simpa using mem_singleton_iff.1 h)))
    have hy₂ : y.2.val ∈ (sphereTopCellMap sphereTwoCard).target := by
      rw [sphereTopCellMap_target]
      refine ⟨y.2.property, ?_⟩
      intro h
      exact hy (Or.inr (Subtype.ext (by simpa using mem_singleton_iff.1 h)))
    apply Prod.ext <;> apply Subtype.ext
    · simpa [sphereTwoProductCharacteristicInv, sphereTwoProductCharacteristic,
        sphereTwoCharacteristic] using (sphereTopCellMap sphereTwoCard).right_inv hy₁
    · simpa [sphereTwoProductCharacteristicInv, sphereTwoProductCharacteristic,
        sphereTwoCharacteristic] using (sphereTopCellMap sphereTwoCard).right_inv hy₂

/-- The native two-cell characteristic map is continuous, including across the collapsed
boundary. -/
theorem continuous_sphereTwoCharacteristic : Continuous sphereTwoCharacteristic := by
  apply Continuous.subtype_mk
  have h := continuous_subtypeVal.comp
    ((onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := Fin 2 → ℝ) (by simp)).continuous.comp
      continuous_unitBallToOnePoint)
  exact h.congr fun x ↦ (sphereTopCellMap_apply sphereTwoCard x).symm

/-- The native top product characteristic map is continuous. -/
theorem continuous_sphereTwoProductCharacteristic : Continuous sphereTwoProductCharacteristic :=
  (continuous_sphereTwoCharacteristic.comp
    (sphereTwoProductCoordSplit.continuous.fst)).prodMk
      (continuous_sphereTwoCharacteristic.comp sphereTwoProductCoordSplit.continuous.snd)

/-- The inverse top-cell coordinates are continuous away from the marked factor union. -/
theorem continuousOn_sphereTwoProductCharacteristicInv :
    ContinuousOn sphereTwoProductCharacteristicInv sphereTwoFactorUnionᶜ := by
  have h₁ : ContinuousOn (fun y : sphereTwo × sphereTwo ↦
      (sphereTopCellMap sphereTwoCard).symm y.1.val) sphereTwoFactorUnionᶜ :=
    (continuousOn_sphereTopCellMap_symm sphereTwoCard).comp
      ((continuous_subtypeVal.comp continuous_fst).continuousOn) fun y hy ↦ by
        rw [sphereTopCellMap_target]
        refine ⟨y.1.property, ?_⟩
        intro h
        exact hy (Or.inl (Subtype.ext (by simpa using mem_singleton_iff.1 h)))
  have h₂ : ContinuousOn (fun y : sphereTwo × sphereTwo ↦
      (sphereTopCellMap sphereTwoCard).symm y.2.val) sphereTwoFactorUnionᶜ :=
    (continuousOn_sphereTopCellMap_symm sphereTwoCard).comp
      ((continuous_subtypeVal.comp continuous_snd).continuousOn) fun y hy ↦ by
        rw [sphereTopCellMap_target]
        refine ⟨y.2.property, ?_⟩
        intro h
        exact hy (Or.inr (Subtype.ext (by simpa using mem_singleton_iff.1 h)))
  exact sphereTwoProductCoordSplit.symm.continuous.comp_continuousOn (h₁.prodMk h₂)

/-- The open top product chart from the four-dimensional sup-norm ball onto the complement of the
two marked factors. -/
def sphereTwoProductChart : OpenPartialHomeomorph (Fin 4 → ℝ) (sphereTwo × sphereTwo) where
  toPartialEquiv := sphereTwoProductPartialEquiv
  continuousOn_toFun := continuous_sphereTwoProductCharacteristic.continuousOn
  continuousOn_invFun := continuousOn_sphereTwoProductCharacteristicInv
  open_source := isOpen_ball
  open_target := isClosed_sphereTwoFactorUnion.isOpen_compl

/-- The source of the top product chart is the open unit sup-norm ball of top-cell coordinates. -/
@[simp]
theorem sphereTwoProductChart_source :
    sphereTwoProductChart.source = ball (0 : Fin 4 → ℝ) 1 := by
  simp [sphereTwoProductChart, sphereTwoProductPartialEquiv]

/-- The target of the top product chart is the complement of the marked factor union. -/
@[simp]
theorem sphereTwoProductChart_target :
    sphereTwoProductChart.target = sphereTwoFactorUnionᶜ := by
  simp [sphereTwoProductChart, sphereTwoProductPartialEquiv]

/-- A smaller coordinate ball is open in the actual sphere product. -/
theorem isOpen_sphereTwoProductOpenBall {ρ : ℝ} (hρ : ρ ≤ 1) :
    IsOpen (sphereTwoProductOpenBall ρ) := by
  apply sphereTwoProductChart.isOpen_image_of_subset_source isOpen_ball
  intro x hx
  exact mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx).trans_le hρ)

/-- A homeomorphic radial parameter in `(0, 1)`, shifted so that time zero has radius `ρ`. -/
def sphereTwoProductCollarRadius (ρ : ℝ) (t : ℝ) : ℝ :=
  let e := OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / 2 : ℝ)
  e ((Homeomorph.addRight (e.symm ρ)) t)

/-- Every collar radius lies strictly between zero and one. -/
theorem sphereTwoProductCollarRadius_mem_Ioo (ρ t : ℝ) :
    sphereTwoProductCollarRadius ρ t ∈ Ioo (0 : ℝ) 1 := by
  let e := OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / 2 : ℝ)
  have hsource : (Homeomorph.addRight (e.symm ρ)) t ∈ e.source := by
    rw [OpenPartialHomeomorph.univBall_source]
    exact mem_univ _
  have htarget := e.map_source hsource
  rw [OpenPartialHomeomorph.univBall_target (1 / 2 : ℝ) (by norm_num),
    Real.ball_eq_Ioo] at htarget
  norm_num at htarget ⊢
  exact htarget

/-- The collar-radius parameter is an open embedding of the real line. -/
theorem isOpenEmbedding_sphereTwoProductCollarRadius (ρ : ℝ) :
    IsOpenEmbedding (sphereTwoProductCollarRadius ρ) := by
  let e := OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / 2 : ℝ)
  exact (e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).comp
    (Homeomorph.addRight (e.symm ρ)).isOpenEmbedding

/-- At collar time zero the radial parameter is exactly `ρ`. -/
theorem sphereTwoProductCollarRadius_zero {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    sphereTwoProductCollarRadius ρ 0 = ρ := by
  let e := OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / 2 : ℝ)
  have htarget : ρ ∈ e.target := by
    rw [OpenPartialHomeomorph.univBall_target (1 / 2 : ℝ) (by norm_num),
      Real.ball_eq_Ioo]
    norm_num
    exact ⟨hρ, hρ₁⟩
  simpa [sphereTwoProductCollarRadius, e] using e.right_inv htarget

/-- Rescaling identifies the radius-`ρ` coordinate sphere with the unit coordinate sphere. -/
def sphereTwoProductRadiusSphereHomeomorph (ρ : ℝ) (hρ : 0 < ρ) :
    sphere (0 : Fin 4 → ℝ) ρ ≃ₜ sphere (0 : Fin 4 → ℝ) 1 :=
  ((Homeomorph.smulOfNeZero ρ hρ.ne').subtype fun x ↦ by
    simp [norm_smul, abs_of_pos hρ, hρ.ne']).symm

/-- The coordinate formula for the two-sided collar of the inner sphere. -/
def sphereTwoProductCollarCoord (ρ : ℝ) (hρ : 0 < ρ)
    (p : sphere (0 : Fin 4 → ℝ) ρ × ℝ) : Fin 4 → ℝ :=
  sphereTwoProductCollarRadius ρ p.2 • (sphereTwoProductRadiusSphereHomeomorph ρ hρ p.1 : Fin 4 → ℝ)

/-- The collar coordinates form an open embedding into the four-dimensional open unit ball. -/
theorem isOpenEmbedding_sphereTwoProductCollarCoord (ρ : ℝ) (hρ : 0 < ρ) :
    IsOpenEmbedding (sphereTwoProductCollarCoord ρ hρ) := by
  have hpolar : IsOpenEmbedding (fun q : sphere (0 : Fin 4 → ℝ) 1 × ℝ ↦
      sphereTwoProductCollarRadius ρ q.2 • (q.1 : Fin 4 → ℝ)) :=
    (isOpenEmbedding_sphereTwoProductCollarRadius ρ).smul_coe_sphere
      (fun t ↦ (sphereTwoProductCollarRadius_mem_Ioo ρ t).1)
  exact hpolar.comp
    ((sphereTwoProductRadiusSphereHomeomorph ρ hρ).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding

/-- The explicit two-sided collar, expressed through the native top-product chart. -/
def sphereTwoProductInnerBicollar (ρ : ℝ) (hρ : 0 < ρ) :
    sphere (0 : Fin 4 → ℝ) ρ × ℝ → sphereTwo × sphereTwo := fun p ↦
  sphereTwoProductCharacteristic (sphereTwoProductCollarCoord ρ hρ p)

/-- The explicit collar is an open embedding. -/
theorem isOpenEmbedding_sphereTwoProductInnerBicollar (ρ : ℝ) (hρ : 0 < ρ) :
    IsOpenEmbedding (sphereTwoProductInnerBicollar ρ hρ) := by
  have hmem (p : sphere (0 : Fin 4 → ℝ) ρ × ℝ) :
      sphereTwoProductCollarCoord ρ hρ p ∈ sphereTwoProductChart.source := by
    rw [sphereTwoProductChart_source, mem_ball_zero_iff]
    rw [sphereTwoProductCollarCoord, norm_smul_of_nonneg
      (sphereTwoProductCollarRadius_mem_Ioo ρ p.2).1.le,
      norm_eq_of_mem_sphere (sphereTwoProductRadiusSphereHomeomorph ρ hρ p.1)]
    simpa using (sphereTwoProductCollarRadius_mem_Ioo ρ p.2).2
  have hcoord : IsOpenEmbedding (Set.codRestrict (sphereTwoProductCollarCoord ρ hρ)
      sphereTwoProductChart.source hmem) :=
    (IsOpenEmbedding.of_comp_iff _
      sphereTwoProductChart.open_source.isOpenEmbedding_subtypeVal).1 (by
        convert isOpenEmbedding_sphereTwoProductCollarCoord ρ hρ using 1
        ext p
        rfl)
  have hcomp := sphereTwoProductChart.isOpenEmbedding_sourceRestrict.comp hcoord
  have heq : sphereTwoProductChart.sourceRestrict ∘
      Set.codRestrict (sphereTwoProductCollarCoord ρ hρ)
        sphereTwoProductChart.source hmem = sphereTwoProductInnerBicollar ρ hρ := by
    funext p
    rw [Function.comp_apply, sphereTwoProductChart.sourceRestrict_apply]
    rfl
  rwa [heq] at hcomp

/-- The zero slice of the explicit collar is the inner characteristic sphere. -/
theorem sphereTwoProductInnerBicollar_zero {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (x : sphere (0 : Fin 4 → ℝ) ρ) :
    sphereTwoProductInnerBicollar ρ hρ (x, 0) = sphereTwoProductCharacteristic x := by
  rw [sphereTwoProductInnerBicollar, sphereTwoProductCollarCoord,
    sphereTwoProductCollarRadius_zero hρ hρ₁]
  apply congrArg sphereTwoProductCharacteristic
  let e : sphere (0 : Fin 4 → ℝ) 1 ≃ₜ sphere (0 : Fin 4 → ℝ) ρ :=
    (Homeomorph.smulOfNeZero ρ hρ.ne').subtype fun y ↦ by
      simp [norm_smul, abs_of_pos hρ, hρ.ne']
  exact congrArg Subtype.val (e.apply_symm_apply x)

/-- The common pole of the two marked factor spheres. -/
@[expose] def sphereTwoFactorBase : sphereTwoFactorUnion :=
  ⟨(spherePolePoint sphereTwoCard, spherePolePoint sphereTwoCard), Or.inl rfl⟩

/-- The characteristic disk of the factor `S² × {q}`. -/
@[expose] def sphereTwoFirstFactorDisk : TopCat.disk 2 ⟶ TopCat.of sphereTwoFactorUnion :=
  TopCat.ofHom ⟨fun z ↦
    ⟨(sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z), spherePolePoint sphereTwoCard),
      Or.inr rfl⟩,
    Continuous.subtype_mk
      ((continuous_sphereTwoCharacteristic.comp
        (continuous_subtypeVal.comp (diskHomeomorphClosedBall 2).continuous)).prodMk
          continuous_const) _⟩

/-- The characteristic disk of the factor `{p} × S²`. -/
@[expose] def sphereTwoSecondFactorDisk : TopCat.disk 2 ⟶ TopCat.of sphereTwoFactorUnion :=
  TopCat.ofHom ⟨fun z ↦
    ⟨(spherePolePoint sphereTwoCard, sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z)),
      Or.inl rfl⟩,
    Continuous.subtype_mk
      (continuous_const.prodMk
        (continuous_sphereTwoCharacteristic.comp
          (continuous_subtypeVal.comp (diskHomeomorphClosedBall 2).continuous))) _⟩

/-- The two characteristic disks whose images are the two marked factor spheres. -/
@[expose] def sphereTwoFactorDisk (i : Fin 2) :
    TopCat.disk 2 ⟶ TopCat.of sphereTwoFactorUnion :=
  Fin.cases sphereTwoFirstFactorDisk (fun _ ↦ sphereTwoSecondFactorDisk) i

/-- The zeroth characteristic disk is the one onto the first marked factor sphere. -/
@[simp]
theorem sphereTwoFactorDisk_zero : sphereTwoFactorDisk 0 = sphereTwoFirstFactorDisk := by
  rfl

/-- The remaining characteristic disk is the one onto the second marked factor sphere. -/
@[simp]
theorem sphereTwoFactorDisk_succ (i : Fin 1) :
    sphereTwoFactorDisk i.succ = sphereTwoSecondFactorDisk := by
  rfl

/-- Both characteristic-disk boundaries map to the common factor pole. -/
theorem sphereTwoFactorDisk_boundary (i : Fin 2) :
    TopCat.diskBoundaryInclusion 2 ≫ sphereTwoFactorDisk i =
      TopCat.ofHom (ContinuousMap.const _ sphereTwoFactorBase) := by
  ext s : 1
  have hs : ‖(diskHomeomorphClosedBall 2 (TopCat.diskBoundaryInclusion 2 s) : Fin 2 → ℝ)‖ = 1 :=
    (norm_diskHomeomorphClosedBall_eq_one_iff
      (TopCat.diskBoundaryInclusion 2 s)).2 ⟨s, rfl⟩
  induction i using Fin.cases with
  | zero =>
    rw [sphereTwoFactorDisk_zero]
    rw [ConcreteCategory.comp_apply]
    have hχ : sphereTwoCharacteristic
        (diskHomeomorphClosedBall 2 (TopCat.diskBoundaryInclusion 2 s)) =
        spherePolePoint sphereTwoCard := by
      apply Subtype.ext
      rw [coe_spherePolePoint]
      exact sphereTopCellMap_apply_of_norm_eq_one sphereTwoCard hs
    change sphereTwoFirstFactorDisk (TopCat.diskBoundaryInclusion 2 s) = sphereTwoFactorBase
    apply Subtype.ext
    exact Prod.ext hχ rfl
  | succ i =>
    rw [sphereTwoFactorDisk_succ]
    rw [ConcreteCategory.comp_apply]
    have hχ : sphereTwoCharacteristic
        (diskHomeomorphClosedBall 2 (TopCat.diskBoundaryInclusion 2 s)) =
        spherePolePoint sphereTwoCard := by
      apply Subtype.ext
      rw [coe_spherePolePoint]
      exact sphereTopCellMap_apply_of_norm_eq_one sphereTwoCard hs
    change sphereTwoSecondFactorDisk (TopCat.diskBoundaryInclusion 2 s) = sphereTwoFactorBase
    apply Subtype.ext
    exact Prod.ext rfl hχ

/-- The native two-sphere wedge maps onto the union of the two marked factor spheres, disk by
disk and with their boundaries identified at the common pole. -/
def sphereWedgeToSphereTwoFactorUnion :
    sphereWedge (Fin 2) 2 ⟶ TopCat.of sphereTwoFactorUnion :=
  cellAttachmentLift (sphereWedgeAttachingMap (Fin 2) 2)
    (TopCat.ofHom (ContinuousMap.const _ sphereTwoFactorBase)) sphereTwoFactorDisk
    (fun i ↦ by rw [sphereTwoFactorDisk_boundary]; rfl)

/-- On each native wedge disk, the comparison is the corresponding marked factor disk. -/
@[simp]
theorem cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion (i : Fin 2) :
    cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i ≫
      sphereWedgeToSphereTwoFactorUnion = sphereTwoFactorDisk i :=
  cellAttachmentCell_lift _ _ _ _ i

/-- The wedge base maps to the common pole. -/
@[simp]
theorem sphereWedgeToSphereTwoFactorUnion_base :
    sphereWedgeToSphereTwoFactorUnion (sphereWedgeBase (Fin 2) 2) = sphereTwoFactorBase := by
  rw [sphereWedgeBase_def, sphereWedgeToSphereTwoFactorUnion, ← ConcreteCategory.comp_apply,
    cellAttachmentIncl_lift]
  rfl

/-- The native two-sphere characteristic map is injective away from its collapsed boundary. -/
theorem sphereTwoCharacteristic_injOn :
    Set.InjOn sphereTwoCharacteristic (ball (0 : Fin 2 → ℝ) 1) := by
  intro x hx y hy hxy
  apply (sphereTopCellMap sphereTwoCard).injOn
  · simpa using hx
  · simpa using hy
  · exact congrArg Subtype.val hxy

/-- A point of the native characteristic disk maps to the pole exactly on its boundary. -/
theorem sphereTwoCharacteristic_disk_eq_pole_iff (z : TopCat.disk 2) :
    sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z) =
        spherePolePoint sphereTwoCard ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion 2) := by
  constructor
  · intro hz
    apply (norm_diskHomeomorphClosedBall_eq_one_iff z).1
    apply le_antisymm
    · exact mem_closedBall_zero_iff.1 (diskHomeomorphClosedBall 2 z).property
    · by_contra h
      have hball : (diskHomeomorphClosedBall 2 z : Fin 2 → ℝ) ∈ ball 0 1 :=
        mem_ball_zero_iff.2 (lt_of_not_ge h)
      have hsource : (diskHomeomorphClosedBall 2 z : Fin 2 → ℝ) ∈
          (sphereTopCellMap sphereTwoCard).source := by
        rw [sphereTopCellMap_source]
        exact hball
      have htarget := (sphereTopCellMap sphereTwoCard).map_source hsource
      rw [sphereTopCellMap_target] at htarget
      exact htarget.2 (by
        rw [Set.mem_singleton_iff]
        simpa [sphereTwoCharacteristic] using congrArg Subtype.val hz)
  · rintro ⟨s, rfl⟩
    apply Subtype.ext
    rw [coe_spherePolePoint]
    exact sphereTopCellMap_apply_of_norm_eq_one sphereTwoCard
      ((norm_diskHomeomorphClosedBall_eq_one_iff
        (TopCat.diskBoundaryInclusion 2 s)).2 ⟨s, rfl⟩)

/-- The only fibres of the native characteristic disk with more than one point are on the
collapsed boundary. -/
theorem eq_or_mem_boundary_of_sphereTwoCharacteristic_disk_eq {z w : TopCat.disk 2}
    (h : sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z) =
      sphereTwoCharacteristic (diskHomeomorphClosedBall 2 w)) :
    z = w ∨
      (z ∈ Set.range (TopCat.diskBoundaryInclusion 2) ∧
        w ∈ Set.range (TopCat.diskBoundaryInclusion 2)) := by
  by_cases hz : z ∈ Set.range (TopCat.diskBoundaryInclusion 2)
  · exact Or.inr ⟨hz, sphereTwoCharacteristic_disk_eq_pole_iff w |>.1
      (h.symm.trans ((sphereTwoCharacteristic_disk_eq_pole_iff z).2 hz))⟩
  · have hzb : (diskHomeomorphClosedBall 2 z : Fin 2 → ℝ) ∈ ball 0 1 :=
      (diskHomeomorphClosedBall_mem_ball_iff z).2 hz
    have hw : w ∉ Set.range (TopCat.diskBoundaryInclusion 2) := by
      intro hw
      exact hz ((sphereTwoCharacteristic_disk_eq_pole_iff z).1
        (h.trans ((sphereTwoCharacteristic_disk_eq_pole_iff w).2 hw)))
    have hwb : (diskHomeomorphClosedBall 2 w : Fin 2 → ℝ) ∈ ball 0 1 :=
      (diskHomeomorphClosedBall_mem_ball_iff w).2 hw
    exact Or.inl ((diskHomeomorphClosedBall 2).injective (Subtype.ext
      (sphereTwoCharacteristic_injOn hzb hwb h)))

/-- Every point of the native wedge is either its common base or lies on a characteristic disk. -/
theorem sphereWedge_eq_base_or_cell (x : sphereWedge (Fin 2) 2) :
    x = sphereWedgeBase (Fin 2) 2 ∨
      ∃ i z, x = cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z := by
  let φ := sphereWedgeAttachingMap (Fin 2) 2
  have hx := (TopCat.range_union_range_of_isPushout
    (IsPushout.of_hasPushout (Limits.Sigma.desc φ)
      (Limits.Sigma.map fun _ ↦ TopCat.diskBoundaryInclusion 2))).symm ▸ Set.mem_univ x
  rcases hx with ⟨u, rfl⟩ | ⟨z, rfl⟩
  · left
    obtain ⟨⟩ := u
    exact (sphereWedgeBase_def (Fin 2) 2).symm
  · right
    obtain ⟨i, z, hz⟩ := TopCat.exists_sigma_ι_eq _ z
    refine ⟨i, z, ?_⟩
    rw [← hz]
    rw [← ConcreteCategory.comp_apply,
      ← cellAttachmentAttachCells_cell φ i]
    rfl

/-- Every boundary point of either wedge disk is the common wedge base. -/
theorem cellAttachmentCell_sphereWedge_of_mem_boundary (i : Fin 2) {z : TopCat.disk 2}
    (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion 2)) :
    cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z =
      sphereWedgeBase (Fin 2) 2 := by
  obtain ⟨s, rfl⟩ := hz
  have h := ConcreteCategory.congr_hom
    (cellAttachment_boundary (sphereWedgeAttachingMap (Fin 2) 2) i) s
  simpa [sphereWedgeBase_def, ConcreteCategory.comp_apply] using h.symm

/-- A marked factor disk reaches the common pole exactly on its boundary. -/
theorem sphereTwoFactorDisk_eq_base_iff (i : Fin 2) (z : TopCat.disk 2) :
    sphereTwoFactorDisk i z = sphereTwoFactorBase ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion 2) := by
  induction i using Fin.cases with
  | zero =>
    rw [sphereTwoFactorDisk_zero]
    constructor
    · intro h
      apply (sphereTwoCharacteristic_disk_eq_pole_iff z).1
      exact congrArg (fun y : sphereTwoFactorUnion ↦ y.val.1) h
    · intro hz
      apply Subtype.ext
      exact Prod.ext ((sphereTwoCharacteristic_disk_eq_pole_iff z).2 hz) rfl
  | succ i =>
    rw [sphereTwoFactorDisk_succ]
    constructor
    · intro h
      apply (sphereTwoCharacteristic_disk_eq_pole_iff z).1
      exact congrArg (fun y : sphereTwoFactorUnion ↦ y.val.2) h
    · intro hz
      apply Subtype.ext
      exact Prod.ext rfl ((sphereTwoCharacteristic_disk_eq_pole_iff z).2 hz)

/-- The native wedge comparison covers both marked factor spheres. -/
theorem surjective_sphereWedgeToSphereTwoFactorUnion :
    Function.Surjective sphereWedgeToSphereTwoFactorUnion := by
  intro y
  rcases y.property with hy | hy
  · obtain ⟨x, hx, hxy⟩ := sphereTwoCharacteristic_surjective_closedBall y.val.2
    let z : TopCat.disk 2 := (diskHomeomorphClosedBall 2).symm ⟨x, hx⟩
    refine ⟨cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) 1 z, ?_⟩
    rw [← ConcreteCategory.comp_apply,
      cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion]
    change sphereTwoSecondFactorDisk z = y
    apply Subtype.ext
    apply Prod.ext
    · exact hy.symm
    · change sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z) = y.val.2
      simpa [z] using hxy
  · obtain ⟨x, hx, hxy⟩ := sphereTwoCharacteristic_surjective_closedBall y.val.1
    let z : TopCat.disk 2 := (diskHomeomorphClosedBall 2).symm ⟨x, hx⟩
    refine ⟨cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) 0 z, ?_⟩
    rw [← ConcreteCategory.comp_apply,
      cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion]
    change sphereTwoFirstFactorDisk z = y
    apply Subtype.ext
    apply Prod.ext
    · change sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z) = y.val.1
      simpa [z] using hxy
    · exact hy.symm

/-- Equal points on the same marked characteristic disk represent equal wedge points. -/
theorem cellAttachmentCell_sphereWedge_eq_of_factorDisk_eq_same (i : Fin 2)
    {z w : TopCat.disk 2} (h : sphereTwoFactorDisk i z = sphereTwoFactorDisk i w) :
    cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z =
      cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i w := by
  induction i using Fin.cases with
  | zero =>
    rw [sphereTwoFactorDisk_zero] at h
    obtain rfl | ⟨hz, hw⟩ :=
      eq_or_mem_boundary_of_sphereTwoCharacteristic_disk_eq
        (congrArg (fun q : sphereTwoFactorUnion ↦ q.val.1) h)
    · rfl
    · rw [cellAttachmentCell_sphereWedge_of_mem_boundary 0 hz,
        cellAttachmentCell_sphereWedge_of_mem_boundary 0 hw]
  | succ i =>
    rw [sphereTwoFactorDisk_succ] at h
    obtain rfl | ⟨hz, hw⟩ :=
      eq_or_mem_boundary_of_sphereTwoCharacteristic_disk_eq
        (congrArg (fun q : sphereTwoFactorUnion ↦ q.val.2) h)
    · rfl
    · rw [cellAttachmentCell_sphereWedge_of_mem_boundary i.succ hz,
        cellAttachmentCell_sphereWedge_of_mem_boundary i.succ hw]

/-- Equal points on distinct marked characteristic disks are both the common wedge point. -/
theorem cellAttachmentCell_sphereWedge_eq_of_factorDisk_eq_ne {i j : Fin 2}
    (hij : i ≠ j) {z w : TopCat.disk 2}
    (h : sphereTwoFactorDisk i z = sphereTwoFactorDisk j w) :
    cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z =
      cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) j w := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      rw [sphereTwoFactorDisk_zero, sphereTwoFactorDisk_succ] at h
      have hz := (sphereTwoCharacteristic_disk_eq_pole_iff z).1
        (congrArg (fun q : sphereTwoFactorUnion ↦ q.val.1) h)
      have hw := (sphereTwoCharacteristic_disk_eq_pole_iff w).1
        (congrArg (fun q : sphereTwoFactorUnion ↦ q.val.2) h).symm
      rw [cellAttachmentCell_sphereWedge_of_mem_boundary 0 hz,
        cellAttachmentCell_sphereWedge_of_mem_boundary j.succ hw]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [sphereTwoFactorDisk_succ, sphereTwoFactorDisk_zero] at h
      have hz := (sphereTwoCharacteristic_disk_eq_pole_iff z).1
        (congrArg (fun q : sphereTwoFactorUnion ↦ q.val.2) h)
      have hw := (sphereTwoCharacteristic_disk_eq_pole_iff w).1
        (congrArg (fun q : sphereTwoFactorUnion ↦ q.val.1) h).symm
      rw [cellAttachmentCell_sphereWedge_of_mem_boundary i.succ hz,
        cellAttachmentCell_sphereWedge_of_mem_boundary 0 hw]
    | succ j => exact (hij (congrArg Fin.succ (Subsingleton.elim i j))).elim

/-- Equality on the two marked factor disks is exactly sufficient for equality after attaching
their boundaries to the wedge point. -/
theorem cellAttachmentCell_sphereWedge_eq_of_factorDisk_eq (i j : Fin 2)
    {z w : TopCat.disk 2} (h : sphereTwoFactorDisk i z = sphereTwoFactorDisk j w) :
    cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z =
      cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) j w := by
  by_cases hij : i = j
  · subst j
    exact cellAttachmentCell_sphereWedge_eq_of_factorDisk_eq_same i h
  · exact cellAttachmentCell_sphereWedge_eq_of_factorDisk_eq_ne hij h

/-- The native wedge comparison identifies no points beyond the prescribed common disk
boundaries. -/
theorem injective_sphereWedgeToSphereTwoFactorUnion :
    Function.Injective sphereWedgeToSphereTwoFactorUnion := by
  intro x y hxy
  rcases sphereWedge_eq_base_or_cell x with rfl | ⟨i, z, rfl⟩
  · rcases sphereWedge_eq_base_or_cell y with rfl | ⟨j, w, rfl⟩
    · rfl
    · have hbase : sphereTwoFactorDisk j w = sphereTwoFactorBase := by
        rw [← cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion,
          ConcreteCategory.comp_apply, ← hxy,
          sphereWedgeToSphereTwoFactorUnion_base]
      exact (cellAttachmentCell_sphereWedge_of_mem_boundary j
        ((sphereTwoFactorDisk_eq_base_iff j w).1 hbase)).symm
  · rcases sphereWedge_eq_base_or_cell y with rfl | ⟨j, w, rfl⟩
    · have hbase : sphereTwoFactorDisk i z = sphereTwoFactorBase := by
        rw [← cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion,
          ConcreteCategory.comp_apply, hxy,
          sphereWedgeToSphereTwoFactorUnion_base]
      exact cellAttachmentCell_sphereWedge_of_mem_boundary i
        ((sphereTwoFactorDisk_eq_base_iff i z).1 hbase)
    · have hdisk : sphereTwoFactorDisk i z = sphereTwoFactorDisk j w := by
        rw [← cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion,
          ← cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion,
          ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        exact hxy
      exact cellAttachmentCell_sphereWedge_eq_of_factorDisk_eq i j hdisk

/-- The finite two-disk attachment defining the native two-sphere wedge is compact. -/
noncomputable local instance compactSpace_sphereWedgeFinTwoTwo :
    CompactSpace (sphereWedge (Fin 2) 2) := by
  let _ : CompactSpace (∐ fun _ : Fin 2 ↦ TopCat.disk 2 : TopCat) :=
    (TopCat.homeoOfIso (TopCat.sigmaIsoSigma (fun _ : Fin 2 ↦ TopCat.disk 2))).symm.compactSpace
  exact TopCat.compactSpace_of_isPushout
    (IsPushout.of_hasPushout
      (Limits.Sigma.desc (sphereWedgeAttachingMap (Fin 2) 2))
      (Limits.Sigma.map fun _ ↦ TopCat.diskBoundaryInclusion 2))

/-- The union of the two marked factor spheres is the native wedge of two two-spheres. -/
@[expose] def sphereWedgeHomeomorphSphereTwoFactorUnion :
    sphereWedge (Fin 2) 2 ≃ₜ sphereTwoFactorUnion :=
  sphereWedgeToSphereTwoFactorUnion.hom.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective sphereWedgeToSphereTwoFactorUnion
      ⟨injective_sphereWedgeToSphereTwoFactorUnion,
        surjective_sphereWedgeToSphereTwoFactorUnion⟩)

/-- The wedge homeomorphism is the corresponding marked characteristic map on each disk. -/
@[simp]
theorem sphereWedgeHomeomorphSphereTwoFactorUnion_apply_cell (i : Fin 2)
    (z : TopCat.disk 2) :
    sphereWedgeHomeomorphSphereTwoFactorUnion
        (cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z) =
      sphereTwoFactorDisk i z := by
  change sphereWedgeToSphereTwoFactorUnion
      (cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z) = _
  rw [← ConcreteCategory.comp_apply,
    cellAttachmentCell_sphereWedgeToSphereTwoFactorUnion]

/-- In the reverse direction, each marked characteristic disk is the corresponding wedge disk. -/
@[simp]
theorem sphereWedgeHomeomorphSphereTwoFactorUnion_symm_apply_disk (i : Fin 2)
    (z : TopCat.disk 2) :
    sphereWedgeHomeomorphSphereTwoFactorUnion.symm (sphereTwoFactorDisk i z) =
      cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z := by
  apply sphereWedgeHomeomorphSphereTwoFactorUnion.injective
  rw [sphereWedgeHomeomorphSphereTwoFactorUnion_apply_cell,
    Homeomorph.apply_symm_apply]

/-- The common wedge point is the common native pole of the two marked factors. -/
@[simp]
theorem sphereWedgeHomeomorphSphereTwoFactorUnion_apply_base :
    sphereWedgeHomeomorphSphereTwoFactorUnion (sphereWedgeBase (Fin 2) 2) =
      sphereTwoFactorBase := by
  exact sphereWedgeToSphereTwoFactorUnion_base

/-- The common native pole returns to the common wedge point. -/
@[simp]
theorem sphereWedgeHomeomorphSphereTwoFactorUnion_symm_apply_base :
    sphereWedgeHomeomorphSphereTwoFactorUnion.symm sphereTwoFactorBase =
      sphereWedgeBase (Fin 2) 2 := by
  apply sphereWedgeHomeomorphSphereTwoFactorUnion.injective
  rw [sphereWedgeHomeomorphSphereTwoFactorUnion_apply_base,
    Homeomorph.apply_symm_apply]

/-- The closure of a positive-radius coordinate ball is the image of the corresponding closed
ball. -/
theorem closure_sphereTwoProductOpenBall {ρ : ℝ} (hρ : 0 < ρ) :
    closure (sphereTwoProductOpenBall ρ) =
      sphereTwoProductCharacteristic '' closedBall (0 : Fin 4 → ℝ) ρ := by
  rw [sphereTwoProductOpenBall]
  calc
    closure (sphereTwoProductCharacteristic '' ball (0 : Fin 4 → ℝ) ρ) =
        sphereTwoProductCharacteristic '' closure (ball (0 : Fin 4 → ℝ) ρ) := by
      symm
      apply image_closure_of_isCompact
      · rw [closure_ball 0 hρ.ne']
        exact isCompact_closedBall 0 ρ
      · exact continuous_sphereTwoProductCharacteristic.continuousOn
    _ = sphereTwoProductCharacteristic '' closedBall (0 : Fin 4 → ℝ) ρ := by
      rw [closure_ball 0 hρ.ne']

/-- The frontier of a strictly smaller positive coordinate ball is its coordinate sphere. -/
theorem frontier_sphereTwoProductOpenBall {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    frontier (sphereTwoProductOpenBall ρ) = sphereTwoProductInnerBoundary ρ := by
  rw [sphereTwoProductOpenBall, sphereTwoProductInnerBoundary]
  change frontier (sphereTwoProductChart '' ball (0 : Fin 4 → ℝ) ρ) =
    sphereTwoProductChart '' sphere (0 : Fin 4 → ℝ) ρ
  rw [sphereTwoProductChart.frontier_image_of_closure_subset]
  · rw [frontier_ball 0 hρ.ne']
  · rw [closure_ball 0 hρ.ne', sphereTwoProductChart_source]
    intro x hx
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt hρ₁)
  · rw [show closure (sphereTwoProductChart '' ball (0 : Fin 4 → ℝ) ρ) =
        sphereTwoProductCharacteristic '' closedBall (0 : Fin 4 → ℝ) ρ from
      closure_sphereTwoProductOpenBall hρ, sphereTwoProductChart_target]
    rintro y ⟨x, hx, rfl⟩ hy
    exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball
      (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt hρ₁)) hy

/-- The actual complement of a strictly smaller coordinate ball is exactly the characteristic
image of the closed shell between radii `ρ` and `1`. -/
theorem image_shell_sphereTwoProductCharacteristic {ρ : ℝ} (hρ₁ : ρ < 1) :
    sphereTwoProductCharacteristic '' sphereTwoProductShell ρ =
      puncturedSphereTwoProduct ρ := by
  rw [sphereTwoProductShell, puncturedSphereTwoProduct, sphereTwoProductOpenBall]
  apply subset_antisymm
  · rintro y ⟨x, ⟨hx, hxρ⟩, rfl⟩ ⟨z, hz, hzx⟩
    have hz₁ : z ∈ ball (0 : Fin 4 → ℝ) 1 :=
      mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz).trans hρ₁)
    have hxle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    by_cases hxeq : ‖x‖ = 1
    · exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball hz₁
        (hzx ▸ sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one hxeq)
    · have hx₁ : x ∈ ball (0 : Fin 4 → ℝ) 1 :=
        mem_ball_zero_iff.2 (lt_of_le_of_ne hxle hxeq)
      have hxz := sphereTwoProductCharacteristic_injOn hx₁ hz₁ hzx.symm
      exact hxρ (hxz ▸ hz)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := sphereTwoProductCharacteristic_surjective_closedBall y
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    intro hxρ
    exact hy ⟨x, hxρ, hxy⟩

/-- The closed coordinate shell is compact. -/
theorem isCompact_sphereTwoProductShell (ρ : ℝ) :
    IsCompact (sphereTwoProductShell ρ) := by
  exact (isCompact_closedBall (0 : Fin 4 → ℝ) 1).diff isOpen_ball

/-- The characteristic map from the compact coordinate shell onto the actual punctured product. -/
def sphereTwoProductShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    sphereTwoProductShell ρ → puncturedSphereTwoProduct ρ := fun x ↦
  ⟨sphereTwoProductCharacteristic x, by
    rw [← image_shell_sphereTwoProductCharacteristic hρ₁]
    exact ⟨x, x.property, rfl⟩⟩

/-- The shell map is continuous. -/
theorem continuous_sphereTwoProductShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Continuous (sphereTwoProductShellMap ρ hρ₁) :=
  Continuous.subtype_mk
    (continuous_sphereTwoProductCharacteristic.comp continuous_subtypeVal) _

/-- The shell map is onto the actual punctured product. -/
theorem surjective_sphereTwoProductShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Function.Surjective (sphereTwoProductShellMap ρ hρ₁) := by
  intro y
  have hy : y.val ∈ sphereTwoProductCharacteristic '' sphereTwoProductShell ρ := by
    rw [image_shell_sphereTwoProductCharacteristic hρ₁]
    exact y.property
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- Compact-to-Hausdorff descent makes the shell map a quotient map. -/
theorem isQuotientMap_sphereTwoProductShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Topology.IsQuotientMap (sphereTwoProductShellMap ρ hρ₁) := by
  let _ : CompactSpace (sphereTwoProductShell ρ) :=
    isCompact_iff_compactSpace.mp (isCompact_sphereTwoProductShell ρ)
  exact Topology.IsQuotientMap.of_surjective_continuous
    (surjective_sphereTwoProductShellMap ρ hρ₁)
    (continuous_sphereTwoProductShellMap ρ hρ₁)

/-- Radial expansion of a nonzero top-cell coordinate at time `t`. -/
def sphereTwoProductRadial (t : I) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (((1 - (t : ℝ)) + (t : ℝ) / ‖x‖) : ℝ) • x

/-- The norm under radial expansion interpolates linearly from `‖x‖` to `1`. -/
theorem norm_sphereTwoProductRadial (t : I) {x : Fin 4 → ℝ} (hx : 0 < ‖x‖) :
    ‖sphereTwoProductRadial t x‖ = (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) := by
  have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖x‖ :=
    add_nonneg (sub_nonneg.2 t.property.2) (div_nonneg t.property.1 hx.le)
  rw [sphereTwoProductRadial, norm_smul_of_nonneg hc, add_mul, div_mul_cancel₀ _ hx.ne']

/-- At time zero the radial expansion is the identity. -/
@[simp]
theorem sphereTwoProductRadial_zero (x : Fin 4 → ℝ) :
    sphereTwoProductRadial 0 x = x := by simp [sphereTwoProductRadial]

/-- At time one the radial expansion normalizes a nonzero coordinate to norm one. -/
theorem norm_sphereTwoProductRadial_one {x : Fin 4 → ℝ} (hx : 0 < ‖x‖) :
    ‖sphereTwoProductRadial 1 x‖ = 1 := by
  simpa using norm_sphereTwoProductRadial (1 : I) hx

/-- Every outer-boundary point is fixed throughout the radial homotopy. -/
theorem sphereTwoProductRadial_of_norm_eq_one (t : I) {x : Fin 4 → ℝ} (hx : ‖x‖ = 1) :
    sphereTwoProductRadial t x = x := by
  simp [sphereTwoProductRadial, hx]

/-- On the inner boundary the radial endpoint is the explicit normalization `x / ρ`. -/
theorem sphereTwoProductRadial_one_of_norm_eq {ρ : ℝ}
    {x : Fin 4 → ℝ} (hx : ‖x‖ = ρ) :
    sphereTwoProductRadial 1 x = ρ⁻¹ • x := by
  simp [sphereTwoProductRadial, hx, one_div]

/-- Radial expansion preserves every positive closed coordinate shell. -/
theorem sphereTwoProductRadial_mem_shell {ρ : ℝ} (hρ : 0 < ρ) (t : I)
    {x : Fin 4 → ℝ} (hx : x ∈ sphereTwoProductShell ρ) :
    sphereTwoProductRadial t x ∈ sphereTwoProductShell ρ := by
  have hxle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
  have hxge : ρ ≤ ‖x‖ := le_of_not_gt fun h ↦ hx.2 (mem_ball_zero_iff.2 h)
  have hxpos : 0 < ‖x‖ := hρ.trans_le hxge
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1
  have ht₁ : (t : ℝ) ≤ 1 := t.property.2
  rw [sphereTwoProductShell]
  constructor
  · rw [mem_closedBall_zero_iff, norm_sphereTwoProductRadial t hxpos]
    nlinarith
  · intro hball
    rw [mem_ball_zero_iff, norm_sphereTwoProductRadial t hxpos] at hball
    nlinarith

/-- Radial expansion as a self-map of the compact coordinate shell. -/
def sphereTwoProductShellRadial (ρ : ℝ) (hρ : 0 < ρ) (t : I) :
    sphereTwoProductShell ρ → sphereTwoProductShell ρ := fun x ↦
  ⟨sphereTwoProductRadial t x, sphereTwoProductRadial_mem_shell hρ t x.property⟩

/-- Radial expansion is jointly continuous in time and shell coordinate. -/
theorem continuous_sphereTwoProductShellRadial {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (fun p : I × sphereTwoProductShell ρ ↦
      sphereTwoProductShellRadial ρ hρ p.1 p.2) := by
  apply Continuous.subtype_mk
  have ht : Continuous (fun p : I × sphereTwoProductShell ρ ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hx : Continuous (fun p : I × sphereTwoProductShell ρ ↦ (p.2 : Fin 4 → ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  have hnorm : Continuous (fun p : I × sphereTwoProductShell ρ ↦ ‖(p.2 : Fin 4 → ℝ)‖) :=
    continuous_norm.comp hx
  change Continuous (fun p : I × sphereTwoProductShell ρ ↦
    (((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖(p.2 : Fin 4 → ℝ)‖) : ℝ) •
      (p.2 : Fin 4 → ℝ))
  exact ((continuous_const.sub ht).add (ht.div hnorm fun p ↦ by
      have hpge : ρ ≤ ‖(p.2 : Fin 4 → ℝ)‖ := le_of_not_gt fun hp ↦
        p.2.property.2 (mem_ball_zero_iff.2 hp)
      exact (hρ.trans_le hpge).ne')).smul hx

/-- Radial expansion respects precisely the boundary identifications made by the characteristic
map on a positive shell. -/
theorem sphereTwoProductCharacteristic_radial_eq_of_eq {ρ : ℝ} (t : I)
    {x y : Fin 4 → ℝ} (hx : x ∈ sphereTwoProductShell ρ)
    (hy : y ∈ sphereTwoProductShell ρ)
    (hxy : sphereTwoProductCharacteristic x = sphereTwoProductCharacteristic y) :
    sphereTwoProductCharacteristic (sphereTwoProductRadial t x) =
      sphereTwoProductCharacteristic (sphereTwoProductRadial t y) := by
  have hxle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
  have hyle : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy.1
  by_cases hxeq : ‖x‖ = 1
  · have hyeq : ‖y‖ = 1 := by
      by_contra hyne
      have hyball : y ∈ ball (0 : Fin 4 → ℝ) 1 :=
        mem_ball_zero_iff.2 (lt_of_le_of_ne hyle hyne)
      have hfacx := sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one hxeq
      have hfacy : sphereTwoProductCharacteristic y ∈ sphereTwoFactorUnion := hxy ▸ hfacx
      exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball hyball
        hfacy
    calc
      sphereTwoProductCharacteristic (sphereTwoProductRadial t x) =
          sphereTwoProductCharacteristic x :=
        congrArg sphereTwoProductCharacteristic
          (sphereTwoProductRadial_of_norm_eq_one t hxeq)
      _ = sphereTwoProductCharacteristic y := hxy
      _ = sphereTwoProductCharacteristic (sphereTwoProductRadial t y) :=
        congrArg sphereTwoProductCharacteristic
          (sphereTwoProductRadial_of_norm_eq_one t hyeq).symm
  · have hxball : x ∈ ball (0 : Fin 4 → ℝ) 1 :=
      mem_ball_zero_iff.2 (lt_of_le_of_ne hxle hxeq)
    have hyne : ‖y‖ ≠ 1 := by
      intro hyeq
      have hfacy := sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one hyeq
      have hfacx : sphereTwoProductCharacteristic x ∈ sphereTwoFactorUnion := hxy.symm ▸ hfacy
      exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball hxball
        hfacx
    have hyball : y ∈ ball (0 : Fin 4 → ℝ) 1 :=
      mem_ball_zero_iff.2 (lt_of_le_of_ne hyle hyne)
    have hxycoord := sphereTwoProductCharacteristic_injOn hxball hyball hxy
    subst y
    rfl

/-- Product of time with the compact shell presentation of the punctured product. -/
def sphereTwoProductTimeShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    I × sphereTwoProductShell ρ → I × puncturedSphereTwoProduct ρ := fun p ↦
  (p.1, sphereTwoProductShellMap ρ hρ₁ p.2)

/-- The time-product shell presentation is continuous. -/
theorem continuous_sphereTwoProductTimeShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Continuous (sphereTwoProductTimeShellMap ρ hρ₁) :=
  continuous_fst.prodMk ((continuous_sphereTwoProductShellMap ρ hρ₁).comp continuous_snd)

/-- The time-product shell presentation as a bundled continuous map. -/
def sphereTwoProductTimeShellMapCont (ρ : ℝ) (hρ₁ : ρ < 1) :
    C(I × sphereTwoProductShell ρ, I × puncturedSphereTwoProduct ρ) :=
  ⟨sphereTwoProductTimeShellMap ρ hρ₁, continuous_sphereTwoProductTimeShellMap ρ hρ₁⟩

/-- The time-product shell presentation is onto. -/
theorem surjective_sphereTwoProductTimeShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Function.Surjective (sphereTwoProductTimeShellMap ρ hρ₁) := by
  rintro ⟨t, y⟩
  obtain ⟨x, rfl⟩ := surjective_sphereTwoProductShellMap ρ hρ₁ y
  exact ⟨(t, x), rfl⟩

/-- The time-product presentation is again a compact-to-Hausdorff quotient map. -/
theorem isQuotientMap_sphereTwoProductTimeShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Topology.IsQuotientMap (sphereTwoProductTimeShellMap ρ hρ₁) := by
  let _ : CompactSpace (sphereTwoProductShell ρ) :=
    isCompact_iff_compactSpace.mp (isCompact_sphereTwoProductShell ρ)
  exact Topology.IsQuotientMap.of_surjective_continuous
    (surjective_sphereTwoProductTimeShellMap ρ hρ₁)
    (continuous_sphereTwoProductTimeShellMap ρ hρ₁)

/-- Bundled form of the time-product quotient presentation. -/
theorem isQuotientMap_sphereTwoProductTimeShellMapCont (ρ : ℝ) (hρ₁ : ρ < 1) :
    Topology.IsQuotientMap (sphereTwoProductTimeShellMapCont ρ hρ₁) :=
  isQuotientMap_sphereTwoProductTimeShellMap ρ hρ₁

/-- The radial shell homotopy before descending through the characteristic quotient. -/
def sphereTwoProductRadialAux (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    C(I × sphereTwoProductShell ρ, puncturedSphereTwoProduct ρ) where
  toFun p := sphereTwoProductShellMap ρ hρ₁
    (sphereTwoProductShellRadial ρ hρ p.1 p.2)
  continuous_toFun := (continuous_sphereTwoProductShellMap ρ hρ₁).comp
    (continuous_sphereTwoProductShellRadial hρ)

/-- The radial shell homotopy is constant on fibres of the time-product quotient. -/
theorem sphereTwoProductRadialAux_factorsThrough {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    Function.FactorsThrough (sphereTwoProductRadialAux ρ hρ hρ₁)
      (sphereTwoProductTimeShellMap ρ hρ₁) := by
  rintro ⟨t, x⟩ ⟨u, y⟩ h
  have htu : t = u := congrArg Prod.fst h
  have hxy : sphereTwoProductCharacteristic x = sphereTwoProductCharacteristic y := by
    exact congrArg (fun p ↦ p.2.val) h
  subst u
  apply Subtype.ext
  exact sphereTwoProductCharacteristic_radial_eq_of_eq t x.property y.property hxy

/-- Bundled version of the fibre compatibility used for quotient descent. -/
theorem sphereTwoProductRadialAux_factorsThrough_cont {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    Function.FactorsThrough (sphereTwoProductRadialAux ρ hρ hρ₁)
      (sphereTwoProductTimeShellMapCont ρ hρ₁) :=
  sphereTwoProductRadialAux_factorsThrough hρ hρ₁

/-- The descended radial homotopy of the actual punctured sphere product. -/
noncomputable def sphereTwoProductRadialHomotopy (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    C(I × puncturedSphereTwoProduct ρ, puncturedSphereTwoProduct ρ) :=
  (isQuotientMap_sphereTwoProductTimeShellMapCont ρ hρ₁).lift
    (sphereTwoProductRadialAux ρ hρ hρ₁)
    (sphereTwoProductRadialAux_factorsThrough_cont hρ hρ₁)

/-- Evaluation of the descended homotopy on a shell representative. -/
@[simp]
theorem sphereTwoProductRadialHomotopy_apply_shell (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (t : I) (x : sphereTwoProductShell ρ) :
    sphereTwoProductRadialHomotopy ρ hρ hρ₁
        (t, sphereTwoProductShellMap ρ hρ₁ x) =
      sphereTwoProductShellMap ρ hρ₁
        (sphereTwoProductShellRadial ρ hρ t x) := by
  exact DFunLike.congr_fun
    ((isQuotientMap_sphereTwoProductTimeShellMapCont ρ hρ₁).lift_comp
      (sphereTwoProductRadialAux ρ hρ hρ₁)
      (sphereTwoProductRadialAux_factorsThrough_cont hρ hρ₁)) (t, x)

/-- At time zero the descended homotopy is the identity. -/
@[simp]
theorem sphereTwoProductRadialHomotopy_zero (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (y : puncturedSphereTwoProduct ρ) :
    sphereTwoProductRadialHomotopy ρ hρ hρ₁ (0, y) = y := by
  obtain ⟨x, rfl⟩ := surjective_sphereTwoProductShellMap ρ hρ₁ y
  rw [sphereTwoProductRadialHomotopy_apply_shell]
  apply Subtype.ext
  simp [sphereTwoProductShellMap, sphereTwoProductShellRadial]

/-- The descended homotopy fixes both marked factor spheres at every time. -/
theorem sphereTwoProductRadialHomotopy_of_mem_factorUnion (ρ : ℝ) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) (t : I) (y : puncturedSphereTwoProduct ρ)
    (hy : y.val ∈ sphereTwoFactorUnion) :
    sphereTwoProductRadialHomotopy ρ hρ hρ₁ (t, y) = y := by
  obtain ⟨x, rfl⟩ := surjective_sphereTwoProductShellMap ρ hρ₁ y
  have hxle : ‖(x : Fin 4 → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property.1
  have hxeq : ‖(x : Fin 4 → ℝ)‖ = 1 := by
    apply le_antisymm hxle
    by_contra h
    have hxball : (x : Fin 4 → ℝ) ∈ ball 0 1 :=
      mem_ball_zero_iff.2 (lt_of_not_ge h)
    exact sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball hxball hy
  rw [sphereTwoProductRadialHomotopy_apply_shell]
  apply Subtype.ext
  simp [sphereTwoProductShellMap, sphereTwoProductShellRadial,
    sphereTwoProductRadial_of_norm_eq_one t hxeq]

/-- At time one every punctured point lands in the union of the two marked factors. -/
theorem sphereTwoProductRadialHomotopy_one_mem_factorUnion (ρ : ℝ) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) (y : puncturedSphereTwoProduct ρ) :
    (sphereTwoProductRadialHomotopy ρ hρ hρ₁ (1, y)).val ∈
      sphereTwoFactorUnion := by
  obtain ⟨x, rfl⟩ := surjective_sphereTwoProductShellMap ρ hρ₁ y
  rw [sphereTwoProductRadialHomotopy_apply_shell]
  exact sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one
    (norm_sphereTwoProductRadial_one (hρ.trans_le (le_of_not_gt fun hx ↦
      x.property.2 (mem_ball_zero_iff.2 hx))))

/-- On the inner boundary the endpoint is the explicit normalization `χ(x) ↦ χ(x / ρ)`. -/
theorem sphereTwoProductRadialHomotopy_one_innerBoundary {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) {x : Fin 4 → ℝ} (hx : x ∈ sphere (0 : Fin 4 → ℝ) ρ) :
    (sphereTwoProductRadialHomotopy ρ hρ hρ₁
      (1, ⟨sphereTwoProductCharacteristic x, by
        rw [← image_shell_sphereTwoProductCharacteristic hρ₁]
        exact ⟨x, ⟨mem_closedBall_zero_iff.2
          ((mem_sphere_zero_iff_norm.1 hx).le.trans hρ₁.le),
          fun hxb ↦ (mem_ball_zero_iff.1 hxb).ne (mem_sphere_zero_iff_norm.1 hx)⟩, rfl⟩⟩)).val =
      sphereTwoProductCharacteristic (ρ⁻¹ • x) := by
  let xs : sphereTwoProductShell ρ := ⟨x, ⟨mem_closedBall_zero_iff.2
    ((mem_sphere_zero_iff_norm.1 hx).le.trans hρ₁.le),
    fun hxb ↦ (mem_ball_zero_iff.1 hxb).ne (mem_sphere_zero_iff_norm.1 hx)⟩⟩
  change (sphereTwoProductRadialHomotopy ρ hρ hρ₁
    (1, sphereTwoProductShellMap ρ hρ₁ xs)).val = _
  rw [sphereTwoProductRadialHomotopy_apply_shell]
  change sphereTwoProductCharacteristic (sphereTwoProductRadial 1 x) = _
  rw [sphereTwoProductRadial_one_of_norm_eq (mem_sphere_zero_iff_norm.1 hx)]

end TauCeti
