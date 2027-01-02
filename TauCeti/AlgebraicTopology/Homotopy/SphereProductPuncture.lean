/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.SphereWedge
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
public import TauCeti.Topology.CWComplex.Abstract.OpenCell
public import TauCeti.Topology.CWComplex.Classical.Product
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.MetricSpace.Isometry.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Topology.Sphere.Suspension
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# A marked puncture of the standard sphere product

This file uses the top product cell of the native CW structures on two copies of the unit
two-sphere `TauCeti.Sphere2`.  Its characteristic map gives coordinates on the complement of the
two factor spheres.  Radial expansion in these coordinates retracts the complement of a smaller
coordinate ball onto the factor union.

The coordinates are assembled from the existing one-point-compactification description of the
top cell of a sphere: `TauCeti.unitBallToOnePoint` followed by
`TauCeti.onePointEquivSphereOfFinrankEq` is the factor chart
`TauCeti.sphereTwoPartialEquiv`, and the product chart is the product of two copies of it,
reindexed along the coordinate splitting of the product cell.

## Main definitions

* `TauCeti.sphereTwoPartialEquiv`: the open unit ball of `Fin 2 → ℝ` as coordinates on the
  complement of the pole of `S²`.
* `TauCeti.sphereTwoProductChart`: the resulting open chart of `S² × S²` on the complement of
  the two marked factor spheres.
* `TauCeti.sphereTwoProductInnerBicollar`: a two-sided collar of an inner coordinate sphere.
* `TauCeti.sphereWedgeHomeomorphSphereTwoFactorUnion`: the marked factor union is a wedge of two
  two-spheres.
* `TauCeti.sphereTwoProductRadialHomotopy`: the radial deformation of the punctured product onto
  the factor union, descended from `TauCeti.radialPush` on the coordinate shell.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology Topology.RelCWComplex
open scoped Topology.Homotopy unitInterval

namespace TauCeti

/-- Local notation for the underlying set of `TauCeti.Sphere2`: the CW complex API indexes
complexes by subsets rather than by types. -/
local notation "S²set" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The native CW structure on the unit two-sphere, with one zero-cell and one two-cell. -/
noncomputable local instance sphereTwoCWComplex : CWComplex S²set :=
  sphereCWComplex (n := 2) (Fintype.card_fin 3)

/-- The native CW structure on the unit two-sphere has exactly one two-cell. -/
noncomputable local instance sphereTwoUniqueTopCell : Unique (cell S²set 2) :=
  uniqueCellSphereCWComplex (n := 2) (Fintype.card_fin 3) (by omega)

/-- The unique two-cell of the native CW structure on the unit two-sphere. -/
def sphereTwoTopCell : cell S²set 2 := default

/-- The top product cell in the native product CW structure on `S² × S²`. -/
abbrev sphereTwoProductTopCell : ProdCell S²set S²set 4 :=
  ⟨⟨(2, 2), by simp⟩, sphereTwoTopCell, sphereTwoTopCell⟩

/-- Local notation for the native splitting of the four top-cell coordinates into the two
two-cell coordinate blocks. -/
local notation "coordSplit" =>
  prodCellIsometry (C := S²set) (D := S²set) sphereTwoProductTopCell

/-- The native characteristic map of the two-cell, with codomain restricted to the sphere. -/
def sphereTwoCharacteristic (x : Fin 2 → ℝ) : Sphere2 :=
  ⟨sphereTopCellMap (Fintype.card_fin 3) x, sphereTopCellMap_mem_sphere (Fintype.card_fin 3) x⟩

/-- The native top product characteristic map, with codomain restricted to the actual product of
the two unit spheres. -/
def sphereTwoProductCharacteristic (x : Fin 4 → ℝ) : Sphere2 × Sphere2 :=
  (sphereTwoCharacteristic (coordSplit x).1,
    sphereTwoCharacteristic (coordSplit x).2)

/-- The marked factor union `(S² × {q}) ∪ ({p} × S²)`, where `p` and `q` are the native CW
poles. -/
@[expose] def sphereTwoFactorUnion : Set (Sphere2 × Sphere2) :=
  {y | y.1 = spherePolePoint (Fintype.card_fin 3) ∨ y.2 = spherePolePoint (Fintype.card_fin 3)}

/-- The open coordinate ball of radius `ρ` in the top product cell. -/
def sphereTwoProductOpenBall (ρ : ℝ) : Set (Sphere2 × Sphere2) :=
  sphereTwoProductCharacteristic '' ball 0 ρ

/-- The actual complement of the open coordinate ball in `S² × S²`. -/
def puncturedSphereTwoProduct (ρ : ℝ) : Set (Sphere2 × Sphere2) :=
  (sphereTwoProductOpenBall ρ)ᶜ

/-- The inner boundary of the coordinate-ball complement. -/
def sphereTwoProductInnerBoundary (ρ : ℝ) : Set (Sphere2 × Sphere2) :=
  sphereTwoProductCharacteristic '' sphere 0 ρ

/-- The closed coordinate shell between radii `ρ` and `1`. -/
def sphereTwoProductShell (ρ : ℝ) : Set (Fin 4 → ℝ) :=
  closedBall 0 1 \ ball 0 ρ

/-- The native two-cell coordinates on one sphere factor: the boundary collapse
`TauCeti.unitBallToOnePoint` followed by the stereographic identification, as a partial
equivalence from the open unit ball of `Fin 2 → ℝ` onto the complement of the pole. -/
def sphereTwoPartialEquiv : PartialEquiv (Fin 2 → ℝ) Sphere2 :=
  unitBallToOnePoint.transEquiv
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := Fin 2 → ℝ) (by simp)).toEquiv

@[simp]
theorem coe_sphereTwoPartialEquiv :
    ⇑sphereTwoPartialEquiv = sphereTwoCharacteristic :=
  funext fun x ↦ Subtype.ext (sphereTopCellMap_apply (Fintype.card_fin 3) x).symm

theorem sphereTwoPartialEquiv_apply (x : Fin 2 → ℝ) :
    sphereTwoPartialEquiv x = sphereTwoCharacteristic x :=
  congrFun coe_sphereTwoPartialEquiv x

@[simp]
theorem sphereTwoPartialEquiv_source :
    sphereTwoPartialEquiv.source = ball (0 : Fin 2 → ℝ) 1 :=
  unitBallToOnePoint_source

@[simp]
theorem sphereTwoPartialEquiv_symm_apply (y : Sphere2) :
    sphereTwoPartialEquiv.symm y = (sphereTopCellMap (Fintype.card_fin 3)).symm y.val :=
  (sphereTopCellMap_symm_apply (Fintype.card_fin 3) y.property).symm

/-- The pole of `S²` is the image of `∞` under the stereographic identification. -/
theorem spherePolePoint_eq_apply_infty :
    spherePolePoint (Fintype.card_fin 3) =
      onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := Fin 2 → ℝ) (by simp)
        OnePoint.infty := by
  have hx : ‖(Pi.single 0 1 : Fin 2 → ℝ)‖ = 1 := by simp [Pi.norm_single]
  apply Subtype.ext
  rw [coe_spherePolePoint, ← sphereTopCellMap_apply_of_norm_eq_one (Fintype.card_fin 3) hx,
    sphereTopCellMap_apply, unitBallToOnePoint_apply_of_one_le_norm hx.ge]

/-- The native characteristic map collapses the boundary sphere of the two-cell to the pole. -/
theorem sphereTwoCharacteristic_of_norm_eq_one {x : Fin 2 → ℝ} (hx : ‖x‖ = 1) :
    sphereTwoCharacteristic x = spherePolePoint (Fintype.card_fin 3) :=
  Subtype.ext ((sphereTopCellMap_apply_of_norm_eq_one (Fintype.card_fin 3) hx).trans
    (coe_spherePolePoint (Fintype.card_fin 3)).symm)

@[simp]
theorem sphereTwoPartialEquiv_target :
    sphereTwoPartialEquiv.target = {spherePolePoint (Fintype.card_fin 3)}ᶜ := by
  ext y
  simp only [sphereTwoPartialEquiv, PartialEquiv.transEquiv_target, mem_preimage,
    unitBallToOnePoint_target, mem_compl_iff, mem_singleton_iff,
    spherePolePoint_eq_apply_infty]
  exact not_congr (Homeomorph.symm_apply_eq _)

/-- The inverse top-cell coordinates away from the marked factor union. -/
def sphereTwoProductCharacteristicInv (y : Sphere2 × Sphere2) : Fin 4 → ℝ :=
  (coordSplit).symm
    ((sphereTopCellMap (Fintype.card_fin 3)).symm y.1.val,
      (sphereTopCellMap (Fintype.card_fin 3)).symm y.2.val)

/-- The native top-cell coordinates as a partial equivalence between the open four-ball and the
complement of the two marked factors: the product of the two factor coordinates
`TauCeti.sphereTwoPartialEquiv`, reindexed along the coordinate splitting. -/
def sphereTwoProductPartialEquiv : PartialEquiv (Fin 4 → ℝ) (Sphere2 × Sphere2) :=
  ((coordSplit).toEquiv.transPartialEquiv
    (sphereTwoPartialEquiv.prod sphereTwoPartialEquiv)).copy
    sphereTwoProductCharacteristic (by
      funext x
      exact Prod.ext (sphereTwoPartialEquiv_apply _) (sphereTwoPartialEquiv_apply _))
    sphereTwoProductCharacteristicInv (by
      funext y
      exact congrArg (coordSplit).symm
        (Prod.ext (sphereTwoPartialEquiv_symm_apply y.1) (sphereTwoPartialEquiv_symm_apply y.2)))
    (ball 0 1) (by
      ext x
      simp only [Equiv.transPartialEquiv_source, mem_preimage, PartialEquiv.prod_source,
        sphereTwoPartialEquiv_source, mem_prod]
      exact (Fin.mem_ball_iff_appendIsometryOfEq_symm (by omega : 2 + 2 = 4)).symm)
    sphereTwoFactorUnionᶜ (by
      ext y
      simp [sphereTwoFactorUnion, not_or])

@[simp]
theorem coe_sphereTwoProductPartialEquiv :
    ⇑sphereTwoProductPartialEquiv = sphereTwoProductCharacteristic := by
  simp [sphereTwoProductPartialEquiv]

@[simp]
theorem coe_sphereTwoProductPartialEquiv_symm :
    ⇑sphereTwoProductPartialEquiv.symm = sphereTwoProductCharacteristicInv := by
  simp [sphereTwoProductPartialEquiv]

@[simp]
theorem sphereTwoProductPartialEquiv_source :
    sphereTwoProductPartialEquiv.source = ball (0 : Fin 4 → ℝ) 1 := by
  simp [sphereTwoProductPartialEquiv]

@[simp]
theorem sphereTwoProductPartialEquiv_target :
    sphereTwoProductPartialEquiv.target = sphereTwoFactorUnionᶜ := by
  simp [sphereTwoProductPartialEquiv]

/-- The restricted characteristic map really is the native product-cell characteristic map. -/
theorem sphereTwoProductCharacteristic_eq_prodCellMap (x : Fin 4 → ℝ) :
    ((sphereTwoProductCharacteristic x).1.val, (sphereTwoProductCharacteristic x).2.val) =
      prodCellMap sphereTwoProductTopCell x := by
  rw [prodCellMap_apply]
  simp only [sphereTwoProductCharacteristic, sphereTwoProductTopCell, sphereTwoTopCell,
    sphereTwoCharacteristic,
    map_sphereCWComplex_of_ne_zero (Fintype.card_fin 3) (by omega) default]
  congr 1

/-- Every point of the two-sphere has a preimage in the closed native characteristic disk. -/
theorem sphereTwoCharacteristic_surjective_closedBall (y : Sphere2) :
    ∃ x ∈ closedBall (0 : Fin 2 → ℝ) 1, sphereTwoCharacteristic x = y := by
  obtain ⟨x, hx, hxy⟩ := image_unitBallToOnePoint_closedBall.ge
    (mem_univ ((onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := Fin 2 → ℝ) (by simp)).symm y))
  refine ⟨x, hx, Subtype.ext ?_⟩
  rw [show (sphereTwoCharacteristic x : EuclideanSpace ℝ (Fin 3)) =
      sphereTopCellMap (Fintype.card_fin 3) x from rfl,
    sphereTopCellMap_apply, hxy, Homeomorph.apply_symm_apply]

/-- Every point of the actual sphere product has a preimage in the closed top product cell. -/
theorem sphereTwoProductCharacteristic_surjective_closedBall (y : Sphere2 × Sphere2) :
    ∃ x ∈ closedBall (0 : Fin 4 → ℝ) 1, sphereTwoProductCharacteristic x = y := by
  obtain ⟨a, ha, hya⟩ := sphereTwoCharacteristic_surjective_closedBall y.1
  obtain ⟨b, hb, hyb⟩ := sphereTwoCharacteristic_surjective_closedBall y.2
  let x := (coordSplit).symm (a, b)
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
  simpa using sphereTwoProductPartialEquiv.injOn

/-- The outer coordinate sphere maps into the two marked factors. -/
theorem sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one
    {x : Fin 4 → ℝ} (hx : ‖x‖ = 1) :
    sphereTwoProductCharacteristic x ∈ sphereTwoFactorUnion := by
  have hxs : x ∈ sphere (0 : Fin 4 → ℝ) 1 := mem_sphere_zero_iff_norm.2 hx
  rcases (Fin.mem_sphere_iff_appendIsometryOfEq_symm
    (by omega : 2 + 2 = 4)).1 hxs with h | h
  · exact Or.inl (by
      simpa [sphereTwoProductCharacteristic] using
        sphereTwoCharacteristic_of_norm_eq_one (mem_sphere_zero_iff_norm.1 h.1))
  · exact Or.inr (by
      simpa [sphereTwoProductCharacteristic] using
        sphereTwoCharacteristic_of_norm_eq_one (mem_sphere_zero_iff_norm.1 h.2))

/-- No point of the open top product cell lies in the marked factor union. -/
theorem sphereTwoProductCharacteristic_not_mem_factorUnion_of_mem_ball
    {x : Fin 4 → ℝ} (hx : x ∈ ball (0 : Fin 4 → ℝ) 1) :
    sphereTwoProductCharacteristic x ∉ sphereTwoFactorUnion := by
  simpa using sphereTwoProductPartialEquiv.map_source (by simpa using hx)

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
  simpa using sphereTwoProductPartialEquiv.image_source_eq_target

/-- The characteristic image of the closed top product cell is the whole actual product. -/
theorem image_closedBall_sphereTwoProductCharacteristic :
    sphereTwoProductCharacteristic '' closedBall (0 : Fin 4 → ℝ) 1 = univ := by
  rw [eq_univ_iff_forall]
  exact sphereTwoProductCharacteristic_surjective_closedBall

/-- The two marked factors form a closed subset of the actual sphere product. -/
theorem isClosed_sphereTwoFactorUnion : IsClosed sphereTwoFactorUnion := by
  apply (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

/-- The native two-cell characteristic map is continuous, including across the collapsed
boundary. -/
theorem continuous_sphereTwoCharacteristic : Continuous sphereTwoCharacteristic := by
  apply Continuous.subtype_mk
  have h := continuous_subtypeVal.comp
    ((onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := Fin 2 → ℝ) (by simp)).continuous.comp
      continuous_unitBallToOnePoint)
  exact h.congr fun x ↦ (sphereTopCellMap_apply (Fintype.card_fin 3) x).symm

/-- The native top product characteristic map is continuous. -/
theorem continuous_sphereTwoProductCharacteristic : Continuous sphereTwoProductCharacteristic :=
  (continuous_sphereTwoCharacteristic.comp
    ((coordSplit).continuous.fst)).prodMk
      (continuous_sphereTwoCharacteristic.comp (coordSplit).continuous.snd)

/-- The inverse factor coordinates are continuous away from the pole. -/
theorem continuousOn_sphereTwoPartialEquiv_symm :
    ContinuousOn sphereTwoPartialEquiv.symm {spherePolePoint (Fintype.card_fin 3)}ᶜ := by
  refine ContinuousOn.congr
    ((continuousOn_sphereTopCellMap_symm (Fintype.card_fin 3)).comp
      continuous_subtypeVal.continuousOn fun y hy ↦ ?_) fun y _ ↦
    sphereTwoPartialEquiv_symm_apply y
  rw [sphereTopCellMap_target]
  exact ⟨y.property, fun h ↦ hy (Subtype.ext (by simpa using mem_singleton_iff.1 h))⟩

/-- The inverse top-cell coordinates are continuous away from the marked factor union. -/
theorem continuousOn_sphereTwoProductCharacteristicInv :
    ContinuousOn sphereTwoProductCharacteristicInv sphereTwoFactorUnionᶜ := by
  have hfst : MapsTo Prod.fst (sphereTwoFactorUnionᶜ : Set (Sphere2 × Sphere2))
      {spherePolePoint (Fintype.card_fin 3)}ᶜ := fun _ hy h ↦ hy (Or.inl h)
  have hsnd : MapsTo Prod.snd (sphereTwoFactorUnionᶜ : Set (Sphere2 × Sphere2))
      {spherePolePoint (Fintype.card_fin 3)}ᶜ := fun _ hy h ↦ hy (Or.inr h)
  refine ((coordSplit).symm.continuous.comp_continuousOn
    ((continuousOn_sphereTwoPartialEquiv_symm.comp continuous_fst.continuousOn hfst).prodMk
      (continuousOn_sphereTwoPartialEquiv_symm.comp continuous_snd.continuousOn
        hsnd))).congr fun y _ ↦ ?_
  simp [sphereTwoProductCharacteristicInv]

/-- The open top product chart from the four-dimensional sup-norm ball onto the complement of the
two marked factors. -/
def sphereTwoProductChart : OpenPartialHomeomorph (Fin 4 → ℝ) (Sphere2 × Sphere2) where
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

/-- The top product chart acts by the native top product characteristic map. -/
@[simp]
theorem coe_sphereTwoProductChart :
    ⇑sphereTwoProductChart = sphereTwoProductCharacteristic :=
  coe_sphereTwoProductPartialEquiv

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
    sphere (0 : Fin 4 → ℝ) ρ × ℝ → Sphere2 × Sphere2 := fun p ↦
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
  have heq : sphereTwoProductInnerBicollar ρ hρ =
      ⇑sphereTwoProductChart ∘ sphereTwoProductCollarCoord ρ hρ := by
    funext p
    simp [sphereTwoProductInnerBicollar]
  rw [heq]
  exact sphereTwoProductChart.isOpenEmbedding_comp
    (isOpenEmbedding_sphereTwoProductCollarCoord ρ hρ) (Set.range_subset_iff.mpr hmem)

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
  ⟨(spherePolePoint (Fintype.card_fin 3), spherePolePoint (Fintype.card_fin 3)), Or.inl rfl⟩

/-- The characteristic disk of the factor `S² × {q}`. -/
@[expose] def sphereTwoFirstFactorDisk : TopCat.disk 2 ⟶ TopCat.of sphereTwoFactorUnion :=
  TopCat.ofHom ⟨fun z ↦
    ⟨(sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z), spherePolePoint (Fintype.card_fin 3)),
      Or.inr rfl⟩,
    Continuous.subtype_mk
      ((continuous_sphereTwoCharacteristic.comp
        (continuous_subtypeVal.comp (diskHomeomorphClosedBall 2).continuous)).prodMk
          continuous_const) _⟩

/-- The characteristic disk of the factor `{p} × S²`. -/
@[expose] def sphereTwoSecondFactorDisk : TopCat.disk 2 ⟶ TopCat.of sphereTwoFactorUnion :=
  TopCat.ofHom ⟨fun z ↦
    ⟨(spherePolePoint (Fintype.card_fin 3), sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z)),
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

/-- A point of the native characteristic disk maps to the pole exactly on its boundary. -/
theorem sphereTwoCharacteristic_disk_eq_pole_iff (z : TopCat.disk 2) :
    sphereTwoCharacteristic (diskHomeomorphClosedBall 2 z) =
        spherePolePoint (Fintype.card_fin 3) ↔
      z ∈ Set.range (TopCat.diskBoundaryInclusion 2) := by
  rw [← norm_diskHomeomorphClosedBall_eq_one_iff z]
  refine ⟨fun hz ↦ le_antisymm
    (mem_closedBall_zero_iff.1 (diskHomeomorphClosedBall 2 z).property)
    (le_of_not_gt fun h ↦ ?_), sphereTwoCharacteristic_of_norm_eq_one⟩
  have hmem := sphereTwoPartialEquiv.map_source
    (x := (diskHomeomorphClosedBall 2 z : Fin 2 → ℝ)) (by simpa using mem_ball_zero_iff.2 h)
  rw [sphereTwoPartialEquiv_target, sphereTwoPartialEquiv_apply] at hmem
  exact hmem hz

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

/-- Both characteristic-disk boundaries map to the common factor pole. -/
theorem sphereTwoFactorDisk_boundary (i : Fin 2) :
    TopCat.diskBoundaryInclusion 2 ≫ sphereTwoFactorDisk i =
      TopCat.ofHom (ContinuousMap.const _ sphereTwoFactorBase) := by
  ext s : 1
  rw [ConcreteCategory.comp_apply]
  exact (sphereTwoFactorDisk_eq_base_iff i _).2 ⟨s, rfl⟩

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
  simpa using sphereTwoPartialEquiv.injOn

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
  by_cases hx : x ∈ Set.range (cellAttachmentIncl φ)
  · obtain ⟨⟨⟩, rfl⟩ := hx
    exact Or.inl (sphereWedgeBase_def (Fin 2) 2).symm
  · obtain ⟨i, z, -, hz⟩ := Set.mem_iUnion.1
      ((cellAttachmentAttachCells φ).compl_range_eq_iUnion_image_cell.subset hx)
    exact Or.inr ⟨i, z, by rw [← cellAttachmentAttachCells_cell φ i]; exact hz.symm⟩

/-- Every boundary point of either wedge disk is the common wedge base. -/
theorem cellAttachmentCell_sphereWedge_of_mem_boundary (i : Fin 2) {z : TopCat.disk 2}
    (hz : z ∈ Set.range (TopCat.diskBoundaryInclusion 2)) :
    cellAttachmentCell (sphereWedgeAttachingMap (Fin 2) 2) i z =
      sphereWedgeBase (Fin 2) 2 := by
  obtain ⟨s, rfl⟩ := hz
  have h := ConcreteCategory.congr_hom
    (cellAttachment_boundary (sphereWedgeAttachingMap (Fin 2) 2) i) s
  simpa [sphereWedgeBase_def, ConcreteCategory.comp_apply] using h.symm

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

/-- The characteristic map from the compact coordinate shell onto the actual punctured
product. -/
def sphereTwoProductShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    C(sphereTwoProductShell ρ, puncturedSphereTwoProduct ρ) where
  toFun x :=
    ⟨sphereTwoProductCharacteristic x, by
      rw [← image_shell_sphereTwoProductCharacteristic hρ₁]
      exact ⟨x, x.property, rfl⟩⟩
  continuous_toFun :=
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
    (sphereTwoProductShellMap ρ hρ₁).continuous

/-- Radial expansion preserves every positive closed coordinate shell. -/
theorem radialPush_mem_sphereTwoProductShell {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (t : I)
    {x : Fin 4 → ℝ} (hx : x ∈ sphereTwoProductShell ρ) :
    radialPush ρ t x ∈ sphereTwoProductShell ρ := by
  have hxle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
  have hxge : ρ ≤ ‖x‖ := le_of_not_gt fun h ↦ hx.2 (mem_ball_zero_iff.2 h)
  exact ⟨mem_closedBall_zero_iff.2 (norm_radialPush_le_one t hxle),
    fun hball ↦ absurd (mem_ball_zero_iff.1 hball)
      (not_lt.2 (hxge.trans (norm_le_norm_radialPush hρ hρ₁ t hxle)))⟩

/-- Radial expansion as a self-map of the compact coordinate shell. -/
def sphereTwoProductShellRadial (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (t : I) :
    sphereTwoProductShell ρ → sphereTwoProductShell ρ := fun x ↦
  ⟨radialPush ρ t x, radialPush_mem_sphereTwoProductShell hρ hρ₁ t x.property⟩

/-- Radial expansion is jointly continuous in time and shell coordinate. -/
theorem continuous_sphereTwoProductShellRadial {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    Continuous (fun p : I × sphereTwoProductShell ρ ↦
      sphereTwoProductShellRadial ρ hρ hρ₁ p.1 p.2) :=
  Continuous.subtype_mk ((continuous_radialPush hρ.le).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))) _

/-- Radial expansion respects precisely the boundary identifications made by the characteristic
map on a positive shell. -/
theorem sphereTwoProductCharacteristic_radialPush_eq_of_eq {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (t : I) {x y : Fin 4 → ℝ} (hx : x ∈ sphereTwoProductShell ρ)
    (hy : y ∈ sphereTwoProductShell ρ)
    (hxy : sphereTwoProductCharacteristic x = sphereTwoProductCharacteristic y) :
    sphereTwoProductCharacteristic (radialPush ρ t x) =
      sphereTwoProductCharacteristic (radialPush ρ t y) := by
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
      sphereTwoProductCharacteristic (radialPush ρ t x) =
          sphereTwoProductCharacteristic x :=
        congrArg sphereTwoProductCharacteristic
          (radialPush_of_norm_eq_one hρ hρ₁ t hxeq)
      _ = sphereTwoProductCharacteristic y := hxy
      _ = sphereTwoProductCharacteristic (radialPush ρ t y) :=
        congrArg sphereTwoProductCharacteristic
          (radialPush_of_norm_eq_one hρ hρ₁ t hyeq).symm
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
    C(I × sphereTwoProductShell ρ, I × puncturedSphereTwoProduct ρ) :=
  (ContinuousMap.id I).prodMap (sphereTwoProductShellMap ρ hρ₁)

/-- The time-product shell presentation is onto. -/
theorem surjective_sphereTwoProductTimeShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Function.Surjective (sphereTwoProductTimeShellMap ρ hρ₁) :=
  Function.surjective_id.prodMap (surjective_sphereTwoProductShellMap ρ hρ₁)

/-- The time-product presentation is again a compact-to-Hausdorff quotient map. -/
theorem isQuotientMap_sphereTwoProductTimeShellMap (ρ : ℝ) (hρ₁ : ρ < 1) :
    Topology.IsQuotientMap (sphereTwoProductTimeShellMap ρ hρ₁) := by
  let _ : CompactSpace (sphereTwoProductShell ρ) :=
    isCompact_iff_compactSpace.mp (isCompact_sphereTwoProductShell ρ)
  exact Topology.IsQuotientMap.of_surjective_continuous
    (surjective_sphereTwoProductTimeShellMap ρ hρ₁)
    (sphereTwoProductTimeShellMap ρ hρ₁).continuous

/-- The radial shell homotopy before descending through the characteristic quotient. -/
def sphereTwoProductRadialAux (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    C(I × sphereTwoProductShell ρ, puncturedSphereTwoProduct ρ) where
  toFun p := sphereTwoProductShellMap ρ hρ₁
    (sphereTwoProductShellRadial ρ hρ hρ₁.le p.1 p.2)
  continuous_toFun := (sphereTwoProductShellMap ρ hρ₁).continuous.comp
    (continuous_sphereTwoProductShellRadial hρ hρ₁.le)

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
  exact sphereTwoProductCharacteristic_radialPush_eq_of_eq hρ hρ₁.le t x.property y.property hxy

/-- The descended radial homotopy of the actual punctured sphere product. -/
noncomputable def sphereTwoProductRadialHomotopy (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    C(I × puncturedSphereTwoProduct ρ, puncturedSphereTwoProduct ρ) :=
  (isQuotientMap_sphereTwoProductTimeShellMap ρ hρ₁).lift
    (sphereTwoProductRadialAux ρ hρ hρ₁)
    (sphereTwoProductRadialAux_factorsThrough hρ hρ₁)

/-- Evaluation of the descended homotopy on a shell representative. -/
@[simp]
theorem sphereTwoProductRadialHomotopy_apply_shell (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (t : I) (x : sphereTwoProductShell ρ) :
    sphereTwoProductRadialHomotopy ρ hρ hρ₁
        (t, sphereTwoProductShellMap ρ hρ₁ x) =
      sphereTwoProductShellMap ρ hρ₁
        (sphereTwoProductShellRadial ρ hρ hρ₁.le t x) := by
  exact DFunLike.congr_fun
    ((isQuotientMap_sphereTwoProductTimeShellMap ρ hρ₁).lift_comp
      (sphereTwoProductRadialAux ρ hρ hρ₁)
      (sphereTwoProductRadialAux_factorsThrough hρ hρ₁)) (t, x)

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
    radialPush_of_norm_eq_one hρ hρ₁.le t hxeq]

/-- At time one every punctured point lands in the union of the two marked factors. -/
theorem sphereTwoProductRadialHomotopy_one_mem_factorUnion (ρ : ℝ) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) (y : puncturedSphereTwoProduct ρ) :
    (sphereTwoProductRadialHomotopy ρ hρ hρ₁ (1, y)).val ∈
      sphereTwoFactorUnion := by
  obtain ⟨x, rfl⟩ := surjective_sphereTwoProductShellMap ρ hρ₁ y
  rw [sphereTwoProductRadialHomotopy_apply_shell]
  exact sphereTwoProductCharacteristic_mem_factorUnion_of_norm_eq_one
    (norm_radialPush_one hρ (le_of_not_gt fun hx ↦
      x.property.2 (mem_ball_zero_iff.2 hx)))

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
  change sphereTwoProductCharacteristic (radialPush ρ 1 x) = _
  rw [radialPush_one_of_le_norm hρ (mem_sphere_zero_iff_norm.1 hx).ge,
    mem_sphere_zero_iff_norm.1 hx]

end TauCeti
