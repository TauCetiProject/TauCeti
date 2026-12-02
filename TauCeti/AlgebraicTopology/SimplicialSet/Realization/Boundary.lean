/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.Geometry.Convex.ConvexSpace.CellBall
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-!
# Geometric realization of simplex boundaries

This file identifies the geometric realization of each simplex boundary inclusion
`|∂Δ[n].ι| : |∂Δ[n]| ⟶ |Δ[n]|` with the standard sphere-to-disk inclusion
`TopCat.diskBoundaryInclusion n : ∂𝔻 n ⟶ 𝔻 n` in `Arrow TopCat`.

Because `SSet.toTop` is a left adjoint, it preserves the multicoequalizer presentation
`SSet.boundary.isColimit` of `∂Δ[n + 1]` by its codimension-one faces. From this presentation we
deduce that `|∂Δ[n]|` is compact, that `|∂Δ[n].ι|` is a closed embedding, and that under
`SimplexCategory.toTopHomeo ⦋n⦌` its image is precisely the simplicial boundary of the ordered
standard `n`-simplex, i.e. the points with a vanishing barycentric weight. Composing with
`TauCeti.standardCellBallToOrderedSimplex` and `TauCeti.diskHomeomorphClosedBall` identifies the
realized boundary inclusion with `TopCat.diskBoundaryInclusion n`
(`SSet.toTopBoundaryInclusionArrowIso`).

## Main definitions and results

* `SSet.isClosedEmbedding_toTop_map_boundary_ι`: `|∂Δ[n].ι|` is a closed embedding.
* `SSet.range_toTopHomeo_comp_toTop_map_boundary_ι`: the image of `|∂Δ[n].ι|` in
  `StdSimplex ℝ (Fin (n + 1))` consists of the points with a vanishing barycentric weight.
* `SSet.toTopStdSimplexIsoDisk`: the isomorphism `|Δ[n]| ≅ 𝔻 n` in `TopCat` induced by
  `TauCeti.standardCellBallToOrderedSimplex n` and `TauCeti.diskHomeomorphClosedBall n`.
* `SSet.toTopBoundaryIsoDiskBoundary`: the restriction of `SSet.toTopStdSimplexIsoDisk` identifying
  `|∂Δ[n]| ≅ ∂𝔻 n` in `TopCat`.
* `SSet.toTopBoundaryInclusionArrowIso`: the induced arrow isomorphism
  `Arrow.mk |∂Δ[n].ι| ≅ Arrow.mk (TopCat.diskBoundaryInclusion n)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Convexity Metric

universe u

namespace SSet

/-- The geometric realization of `∂Δ[0]` is empty. -/
instance isEmpty_toTop_boundary_zero : IsEmpty |(∂Δ[0] : SSet.{u})| :=
  Concrete.empty_of_initial_of_preserves |(∂Δ[0] : SSet.{u})|
    ⟨(isInitialToTopBot (Δ[0] : SSet.{u})).ofIso
      (toTop.mapIso (Subcomplex.eqToIso boundary_zero).symm)⟩

/-- Every point of `|∂Δ[n + 1]|` lies in the image of one of the codimension-one faces
`|boundary.ι j| : |Δ[n]| ⟶ |∂Δ[n + 1]|`. -/
lemma exists_toTop_map_stdSimplex_boundary_ι_eq {n : ℕ} (x : |(∂Δ[n + 1] : SSet.{u})|) :
    ∃ (j : Fin (n + 2)) (z : |(Δ[n] : SSet.{u})|),
      toTop.map (boundary.ι j) z = x := by
  let c := (boundary.multicoequalizerDiagram.{u} (n + 1)).multicofork.toLinearOrder.map
    Subcomplex.toSSetFunctor
  have hc := isColimitOfPreserves (toTop ⋙ forget TopCat) (boundary.isColimit.{u} (n + 1))
  obtain ⟨s, y, hy⟩ := Types.jointly_surjective_of_isColimit hc x
  have hright (j : Fin (n + 2)) (y' : |(stdSimplex.face.{u} {j}ᶜ : SSet.{u})|)
      (hy' : toTop.map (boundary.faceι j) y' = x) :
      ∃ (j : Fin (n + 2)) (z : |(Δ[n] : SSet.{u})|), toTop.map (boundary.ι j) z = x := by
    refine ⟨j, toTop.map (stdSimplex.faceSingletonComplIso j).inv y', ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      boundary.faceSingletonComplIso_inv_ι]
    exact hy'
  cases s with
  | right j => exact hright j y hy
  | left a =>
    have hw := ((toTop ⋙ forget TopCat).mapCocone c).w (WalkingMultispan.Hom.fst a)
    have hval := congrArg (fun g ↦ g y) hw
    exact hright a.val.1 _ (hval.trans hy)

/-- The geometric realization of `∂Δ[n]` is compact. -/
instance compactSpace_toTop_boundary (n : ℕ) : CompactSpace |(∂Δ[n] : SSet.{u})| := by
  cases n with
  | zero => infer_instance
  | succ m =>
    let f : Fin (m + 2) × |(Δ[m] : SSet.{u})| → |(∂Δ[m + 1] : SSet.{u})| :=
      fun p ↦ toTop.map (boundary.ι p.1) p.2
    have hf_cont : Continuous f :=
      continuous_prod_of_discrete_left.2 fun j ↦ (toTop.map (boundary.ι j)).hom.continuous
    have hf_surj : Function.Surjective f := fun x ↦ by
      obtain ⟨j, z, rfl⟩ := exists_toTop_map_stdSimplex_boundary_ι_eq x
      exact ⟨(j, z), rfl⟩
    refine ⟨?_⟩
    rw [← hf_surj.range_eq, ← Set.image_univ]
    exact isCompact_univ.image hf_cont

private lemma toTopHomeo_toTop_map_boundary_ι_stdSimplex_boundary_ι {m : ℕ} (j : Fin (m + 2))
    (z : |(Δ[m] : SSet.{u})|) :
    ⦋m + 1⦌.toTopHomeo
        (toTop.map (∂Δ[m + 1].ι : (∂Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1])
          (toTop.map (boundary.ι j) z)) =
      (⦋m⦌.toTopHomeo z).map j.succAbove := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, boundary.ι_ι, toTopHomeo_toTop_map_δ]

private lemma toTop_map_stdSimplex_boundary_ι_eq_of_lt {m : ℕ} {j k : Fin (m + 2)} (hjk : j < k)
    {z₁ z₂ : |(Δ[m] : SSet.{u})|}
    (h : (⦋m⦌.toTopHomeo z₁).map j.succAbove = (⦋m⦌.toTopHomeo z₂).map k.succAbove) :
    toTop.map (boundary.ι j) z₁ = toTop.map (boundary.ι k) z₂ := by
  cases m with
  | zero =>
    set p : StdSimplex ℝ (Fin 2) := (⦋0⦌.toTopHomeo z₁).map j.succAbove
    have hj : p.weights j = 0 := StdSimplex.weights_map_succAbove_self j _
    have hk : p.weights k = 0 := h ▸ StdSimplex.weights_map_succAbove_self k _
    have htot := StdSimplex.total_of_fintype p
    rw [Fin.sum_univ_two] at htot
    fin_cases j <;> fin_cases k
    · exact absurd hjk (lt_irrefl _)
    · dsimp at hj hk
      linarith
    · exact absurd hjk (by decide)
    · exact absurd hjk (lt_irrefl _)
  | succ r =>
    obtain ⟨w, hw₁, hw₂⟩ := StdSimplex.exists_map_succAbove_of_map_succAbove_eq hjk h
    have hz₁ : z₁ = toTop.map (stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)))
        (⦋r⦌.toTopHomeo.symm w) := by
      apply ⦋r + 1⦌.toTopHomeo.injective
      rw [hw₁, toTopHomeo_toTop_map_δ, Homeomorph.apply_symm_apply]
    have hz₂ : z₂ = toTop.map (stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)))
        (⦋r⦌.toTopHomeo.symm w) := by
      apply ⦋r + 1⦌.toTopHomeo.injective
      rw [hw₂, toTopHomeo_toTop_map_δ, Homeomorph.apply_symm_apply]
    have hcompat := (boundary.IsCompatible.of_hom (𝟙 (∂Δ[r + 2] : SSet.{u}))).δ_pred_comp j k hjk
    simp only [Category.comp_id] at hcompat
    have hpt := ConcreteCategory.congr_hom (congrArg toTop.map hcompat) (⦋r⦌.toTopHomeo.symm w)
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hpt
    rw [hz₁, hz₂, hpt]

/-- The geometric realization of the boundary inclusion `∂Δ[n].ι : ∂Δ[n] ⟶ Δ[n]` is injective. -/
lemma toTop_map_boundary_ι_injective (n : ℕ) :
    Function.Injective (toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])) := by
  cases n with
  | zero => exact Function.injective_of_subsingleton _
  | succ m =>
    intro x₁ x₂ hx
    obtain ⟨j, z₁, rfl⟩ := exists_toTop_map_stdSimplex_boundary_ι_eq x₁
    obtain ⟨k, z₂, rfl⟩ := exists_toTop_map_stdSimplex_boundary_ι_eq x₂
    have hmap : (⦋m⦌.toTopHomeo z₁).map j.succAbove = (⦋m⦌.toTopHomeo z₂).map k.succAbove := by
      rw [← toTopHomeo_toTop_map_boundary_ι_stdSimplex_boundary_ι j z₁,
        ← toTopHomeo_toTop_map_boundary_ι_stdSimplex_boundary_ι k z₂, hx]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact toTop_map_stdSimplex_boundary_ι_eq_of_lt hjk hmap
    · have hz : z₁ = z₂ := ⦋m⦌.toTopHomeo.injective
        (StdSimplex.map_injective Fin.succAbove_right_injective hmap)
      rw [hz]
    · exact (toTop_map_stdSimplex_boundary_ι_eq_of_lt hkj hmap.symm).symm

/-- The geometric realization of the boundary inclusion `∂Δ[n].ι : ∂Δ[n] ⟶ Δ[n]` is a closed
embedding. -/
theorem isClosedEmbedding_toTop_map_boundary_ι (n : ℕ) :
    Topology.IsClosedEmbedding (toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])) :=
  (toTop.map ∂Δ[n].ι).hom.continuous.isClosedEmbedding (toTop_map_boundary_ι_injective n)

/-- Under `SimplexCategory.toTopHomeo ⦋n⦌`, the image of `|∂Δ[n].ι|` consists of the points of
the ordered standard `n`-simplex with a vanishing barycentric weight. -/
lemma range_toTopHomeo_comp_toTop_map_boundary_ι (n : ℕ) :
    Set.range (⦋n⦌.toTopHomeo ∘ toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])) =
      Set.ofPred fun y : StdSimplex ℝ (Fin (n + 1)) ↦ ∃ i, y.weights i = 0 := by
  cases n with
  | zero =>
    ext y
    simp only [Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq,
      IsEmpty.exists_iff, false_iff, not_exists]
    intro i
    fin_cases i
    have h := StdSimplex.total_of_fintype y
    rw [Fin.sum_univ_one] at h
    dsimp
    linarith
  | succ m =>
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j, z, rfl⟩ := exists_toTop_map_stdSimplex_boundary_ι_eq x
      refine ⟨j, ?_⟩
      simp only [Function.comp_apply, toTopHomeo_toTop_map_boundary_ι_stdSimplex_boundary_ι]
      exact StdSimplex.weights_map_succAbove_self j _
    · rintro ⟨j, hj⟩
      obtain ⟨w, rfl⟩ := (StdSimplex.mem_range_map_succAbove_iff j y).2 hj
      refine ⟨toTop.map (boundary.ι j) (⦋m⦌.toTopHomeo.symm w), ?_⟩
      simp only [Function.comp_apply, toTopHomeo_toTop_map_boundary_ι_stdSimplex_boundary_ι,
        Homeomorph.apply_symm_apply]

/-- The isomorphism `|Δ[n]| ≅ 𝔻 n` in `TopCat` obtained by composing
`SimplexCategory.toTopHomeo ⦋n⦌` with the inverses of the explicit radial homeomorphism
`TauCeti.standardCellBallToOrderedSimplex n` and the chosen homeomorphism
`TauCeti.diskHomeomorphClosedBall n`. -/
def toTopStdSimplexIsoDisk (n : ℕ) : |(Δ[n] : SSet.{u})| ≅ TopCat.disk.{u} n :=
  TopCat.isoOfHomeo <|
    (SimplexCategory.toTopHomeo.{u} ⦋n⦌).trans <|
      (TauCeti.standardCellBallToOrderedSimplex n).symm.trans
        (TauCeti.diskHomeomorphClosedBall.{u} n).symm

/-- Reading `(toTopStdSimplexIsoDisk n).hom x` through `TauCeti.diskHomeomorphClosedBall n`
applies `(standardCellBallToOrderedSimplex n).symm` to the barycentric coordinates of `x`. -/
@[simp]
lemma diskHomeomorphClosedBall_toTopStdSimplexIsoDisk_hom_apply (n : ℕ) (x : |(Δ[n] : SSet.{u})|) :
    TauCeti.diskHomeomorphClosedBall.{u} n ((toTopStdSimplexIsoDisk.{u} n).hom x) =
      (TauCeti.standardCellBallToOrderedSimplex n).symm (⦋n⦌.toTopHomeo x) := by
  simp [toTopStdSimplexIsoDisk]

/-- Reading the inverse of `toTopStdSimplexIsoDisk n` through `TauCeti.diskHomeomorphClosedBall n`
cancels the ball-to-disk comparison and recovers `standardCellBallToOrderedSimplex n`. -/
@[simp]
lemma toTopStdSimplexIsoDisk_inv_diskHomeomorphClosedBall_symm (n : ℕ)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    (toTopStdSimplexIsoDisk.{u} n).inv ((TauCeti.diskHomeomorphClosedBall.{u} n).symm x) =
      ⦋n⦌.toTopHomeo.symm (TauCeti.standardCellBallToOrderedSimplex n x) := by
  simp [toTopStdSimplexIsoDisk]

private lemma coe_homeoOfIso_toTopStdSimplexIsoDisk (n : ℕ) :
    ⇑(TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} n)) =
      ⇑((TauCeti.diskHomeomorphClosedBall.{u} n).trans
        (TauCeti.standardCellBallToOrderedSimplex n)).symm ∘
        ⇑(SimplexCategory.toTopHomeo.{u} ⦋n⦌) :=
  rfl

private lemma range_toTopBoundary_toDisk_eq (n : ℕ) :
    Set.range (⇑(TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} n)) ∘
        ⇑(toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n]))) =
      Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
  let h : TopCat.disk.{u} n ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
    (TauCeti.diskHomeomorphClosedBall.{u} n).trans (TauCeti.standardCellBallToOrderedSimplex n)
  let k : |(∂Δ[n] : SSet.{u})| → StdSimplex ℝ (Fin (n + 1)) :=
    ⦋n⦌.toTopHomeo ∘ toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])
  rw [coe_homeoOfIso_toTopStdSimplexIsoDisk, Function.comp_assoc]
  ext z
  rw [Set.range_comp, h.symm.image_eq_preimage_symm, Homeomorph.symm_symm, Set.mem_preimage]
  dsimp only [k]
  rw [range_toTopHomeo_comp_toTop_map_boundary_ι, Set.mem_ofPred_eq]
  simp only [h, Homeomorph.trans_apply,
    TauCeti.exists_weights_standardCellBallToOrderedSimplex_eq_zero_iff,
    TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff]

/-- The isomorphism `|∂Δ[n]| ≅ ∂𝔻 n` in `TopCat` obtained by restricting
`toTopStdSimplexIsoDisk n` to the simplicial and disk boundaries. -/
def toTopBoundaryIsoDiskBoundary (n : ℕ) :
    |(∂Δ[n] : SSet.{u})| ≅ TopCat.diskBoundary.{u} n :=
  TopCat.isoOfHomeo <|
    ((TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} n)).isEmbedding.comp
      (isClosedEmbedding_toTop_map_boundary_ι.{u} n).isEmbedding).toHomeomorph.trans <|
    (Homeomorph.setCongr (range_toTopBoundary_toDisk_eq.{u} n)).trans
      (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion.{u} n).isEmbedding.toHomeomorph.symm

/-- The boundary isomorphism `toTopBoundaryIsoDiskBoundary n` commutes with the boundary inclusions
into `|Δ[n]|` and `𝔻 n`. -/
@[reassoc (attr := simp)]
lemma toTopBoundaryIsoDiskBoundary_hom_comp_diskBoundaryInclusion (n : ℕ) :
    (toTopBoundaryIsoDiskBoundary.{u} n).hom ≫ TopCat.diskBoundaryInclusion.{u} n =
      toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n]) ≫ (toTopStdSimplexIsoDisk.{u} n).hom := by
  ext x
  have hι := (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion.{u} n).isEmbedding
  have hcomp := (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} n)).isEmbedding.comp
    (isClosedEmbedding_toTop_map_boundary_ι.{u} n).isEmbedding
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← hι.toHomeomorph_apply_coe]
  simp only [toTopBoundaryIsoDiskBoundary, TopCat.isoOfHomeo_hom, TopCat.hom_ofHom,
    Homeomorph.coe_toContinuousMap, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  -- `Homeomorph.setCongr` is backed by `Set.equivOfEq`, preserving `.val` definitionally,
  -- and `hcomp.toHomeomorph_apply_coe` unwraps the embedding's `.toHomeomorph` coercion.
  exact (hcomp.toHomeomorph_apply_coe x).trans rfl

/-- The isomorphism in `Arrow TopCat` identifying the realized simplex boundary inclusion
`|∂Δ[n].ι| : |∂Δ[n]| ⟶ |Δ[n]|` with the standard sphere-to-disk inclusion
`TopCat.diskBoundaryInclusion n : ∂𝔻 n ⟶ 𝔻 n`, induced by `toTopStdSimplexIsoDisk n`. -/
def toTopBoundaryInclusionArrowIso (n : ℕ) :
    Arrow.mk (toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])) ≅
      Arrow.mk (TopCat.diskBoundaryInclusion.{u} n) :=
  Arrow.isoMk (toTopBoundaryIsoDiskBoundary.{u} n) (toTopStdSimplexIsoDisk.{u} n)
    (toTopBoundaryIsoDiskBoundary_hom_comp_diskBoundaryInclusion.{u} n)

@[simp]
lemma toTopBoundaryInclusionArrowIso_hom_left (n : ℕ) :
    (toTopBoundaryInclusionArrowIso.{u} n).hom.left = (toTopBoundaryIsoDiskBoundary.{u} n).hom :=
  (rfl)

@[simp]
lemma toTopBoundaryInclusionArrowIso_hom_right (n : ℕ) :
    (toTopBoundaryInclusionArrowIso.{u} n).hom.right = (toTopStdSimplexIsoDisk.{u} n).hom :=
  (rfl)

@[simp]
lemma toTopBoundaryInclusionArrowIso_inv_left (n : ℕ) :
    (toTopBoundaryInclusionArrowIso.{u} n).inv.left = (toTopBoundaryIsoDiskBoundary.{u} n).inv :=
  (rfl)

@[simp]
lemma toTopBoundaryInclusionArrowIso_inv_right (n : ℕ) :
    (toTopBoundaryInclusionArrowIso.{u} n).inv.right = (toTopStdSimplexIsoDisk.{u} n).inv :=
  (rfl)

end SSet
