/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Nondegenerate
public import TauCeti.Geometry.Manifold.SmoothTriangulation.ClosedSimplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Simplicial maps between triangulated manifolds

Let `κ₁ : |K₁| ≃ₜ M` and `κ₂ : |K₂| ≃ₜ N` be triangulations and `s : K₁ → K₂` a simplicial map. The
simplicial map of manifolds is `p = κ₂ ∘ |s| ∘ κ₁⁻¹ : M → N` (`TauCeti.simplicialManifoldMap`). It
is continuous, and these maps compose as the simplicial maps do.

If `κ₁` and `κ₂` are smooth triangulations of class `Cⁿ`, `1 ≤ n ≤ ∞`, and `σ` is a top simplex of
`K₁`, one with `dim M + 1` vertices, then on the closed simplex `κ₁(σ)` the map `p` is the composite
of the barycentric coordinates of `κ₁⁻¹`, a linear map, and the immersion `κ₂` on the simplex
`s(σ)`. As the coordinates of `κ₁⁻¹` are `Cⁿ` up to the boundary of `κ₁(σ)`
(`TauCeti.IsSmoothTriangulation.contMDiffOn_coordinates_symm_image_range_faceInclusion`), so is `p`,
whether or not `s` is injective on `σ`. The derivative of `p` within `κ₁(σ)` has, at every point of
`κ₁(σ)`, the rank `|s(σ)| - 1`, the dimension of the image simplex. So for manifolds of the same
dimension it is invertible at every point, boundary points included, when `s` is injective on the
vertices of `σ`, and at no point otherwise. In particular it is invertible on every closed top
simplex when `s` is non-degenerate.

In general `p` has no derivative at the points of `κ₁(∂σ)`: the derivatives within the adjacent
closed simplices differ. All derivatives here are taken within a closed simplex, which has unique
derivatives (`TauCeti.IsSmoothTriangulation.uniqueMDiffOn_image_range_faceInclusion`).

## Main definitions

* `TauCeti.simplicialManifoldMap κ₁ κ₂ s`: the continuous map `κ₂ ∘ |s| ∘ κ₁⁻¹`.

## Main results

* `TauCeti.simplicialManifoldMap_comp`, `TauCeti.simplicialManifoldMap_id`: functoriality.
* `TauCeti.IsSmoothTriangulation.contMDiffOn_simplicialManifoldMap`: the map is `Cⁿ` on every closed
  top simplex.
* `TauCeti.IsSmoothTriangulation.finrank_range_mfderivWithin_simplicialManifoldMap`: the rank of its
  derivative within a closed top simplex.
* `TauCeti.IsSmoothTriangulation.isInvertible_mfderivWithin_simplicialManifoldMap_iff`,
  `TauCeti.IsSmoothTriangulation.isInvertible_mfderivWithin_simplicialManifoldMap`: invertibility of
  that derivative.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, Proposition B.1.
-/

public section

noncomputable section

open Set Function Module AbstractSimplicialComplex TauCeti.SetLike
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {K₁ : AbstractSimplicialComplex α} {K₂ : AbstractSimplicialComplex β}
  {K₃ : AbstractSimplicialComplex γ}

section Topological

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The map `κ₂ ∘ |s| ∘ κ₁⁻¹ : M → N` of triangulated spaces induced by a simplicial map `s` of
their triangulating complexes. -/
def simplicialManifoldMap (κ₁ : Realization K₁ ≃ₜ M) (κ₂ : Realization K₂ ≃ₜ N)
    (s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex) :
    C(M, N) where
  toFun y := κ₂ (s.realizationMap (κ₁.symm y))
  continuous_toFun := κ₂.continuous.comp (s.realizationMap.continuous.comp κ₁.symm.continuous)

variable {κ₁ : Realization K₁ ≃ₜ M} {κ₂ : Realization K₂ ≃ₜ N} {κ₃ : Realization K₃ ≃ₜ P}
  {s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}

/-- The simplicial map of triangulated spaces at a point of the source. -/
theorem simplicialManifoldMap_apply (y : M) :
    simplicialManifoldMap κ₁ κ₂ s y = κ₂ (s.realizationMap (κ₁.symm y)) := (rfl)

/-- The simplicial map of triangulated spaces at the point of the source triangulated by `x`. -/
@[simp]
theorem simplicialManifoldMap_apply_apply (x : Realization K₁) :
    simplicialManifoldMap κ₁ κ₂ s (κ₁ x) = κ₂ (s.realizationMap x) := by
  rw [simplicialManifoldMap_apply, κ₁.symm_apply_apply]

/-- The identity simplicial map induces the identity. -/
@[simp]
theorem simplicialManifoldMap_id [DecidableEq α] (κ₁ : Realization K₁ ≃ₜ M) :
    simplicialManifoldMap κ₁ κ₁ (.id K₁.toPreAbstractSimplicialComplex) = .id M := by
  ext y
  rw [simplicialManifoldMap_apply, SimplicialMap.realizationMap_id, ContinuousMap.id_apply,
    κ₁.apply_symm_apply, ContinuousMap.id_apply]

/-- The simplicial maps of triangulated spaces compose as the simplicial maps of complexes do. -/
theorem simplicialManifoldMap_comp (κ₁ : Realization K₁ ≃ₜ M) (κ₂ : Realization K₂ ≃ₜ N)
    (κ₃ : Realization K₃ ≃ₜ P)
    (t : SimplicialMap K₂.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex)
    (s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex) :
    simplicialManifoldMap κ₁ κ₃ (t.comp s) =
      (simplicialManifoldMap κ₂ κ₃ t).comp (simplicialManifoldMap κ₁ κ₂ s) := by
  ext y
  simp only [simplicialManifoldMap_apply, SimplicialMap.realizationMap_comp,
    ContinuousMap.comp_apply, κ₂.symm_apply_apply]

/-- A simplicial map sending every vertex to one vertex `b` induces the constant map at the point
triangulated by `b`. -/
theorem simplicialManifoldMap_eq_const {b : β} (hs : ∀ a, s a = b) :
    simplicialManifoldMap κ₁ κ₂ s = .const M (κ₂ (vertex K₂ b)) := by
  ext y
  rw [simplicialManifoldMap_apply, ContinuousMap.const_apply]
  refine congrArg κ₂ (Subtype.ext ?_)
  have hs' : (s : α → β) = fun _ ↦ b := funext hs
  rw [SimplicialMap.realizationMap_val, vertex_val, hs', Finsupp.mapDomain]
  -- The coordinates all add up at `b`, where they sum to one.
  exact (map_finsuppSum (Finsupp.singleAddHom b) _ fun _ r ↦ r).symm.trans
    (congrArg (Finsupp.single b) (Realization.sum_eq_one K₁ (κ₁.symm y)))

/-- A simplicial map of triangulated spaces sends the closed simplex on `σ` onto the closed simplex
on the image vertices. -/
theorem image_simplicialManifoldMap (σ : Face K₁) :
    simplicialManifoldMap κ₁ κ₂ s '' (κ₁ '' range (faceInclusion K₁ σ)) =
      κ₂ '' range (faceInclusion K₂ ⟨σ.val.image s, s.map_face σ.property⟩) := by
  rw [← s.image_realizationMap_range_faceInclusion σ, image_image, image_image]
  simp only [simplicialManifoldMap_apply_apply]

/-- A non-degenerate simplicial map of triangulated spaces maps every closed simplex bijectively
onto the closed simplex on the image vertices. -/
theorem bijOn_simplicialManifoldMap (hs : s.IsNondegenerate) (σ : Face K₁) :
    BijOn (simplicialManifoldMap κ₁ κ₂ s) (κ₁ '' range (faceInclusion K₁ σ))
      (κ₂ '' range (faceInclusion K₂ ⟨σ.val.image s, s.map_face σ.property⟩)) := by
  rw [← image_simplicialManifoldMap (κ₁ := κ₁)]
  refine InjOn.bijOn_image ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
  simp only [simplicialManifoldMap_apply_apply] at h
  exact congrArg κ₁ ((hs.bijOn_realizationMap σ).injOn hx hx' (κ₂.injective h))

end Topological

/-! ### The linear map of barycentric coordinates -/

section Coordinates

variable (σ : Finset α) (f : α → β)

/-- The vertex map from `σ` onto its image. -/
private def vertexMap (a : σ) : σ.image f := ⟨f a, Finset.mem_image_of_mem f a.property⟩

/-- The linear map adding the coordinates over the vertices with the same image under `f`. -/
private def sumFibers : (σ → ℝ) →ₗ[ℝ] (σ.image f → ℝ) :=
  Fintype.linearCombination ℝ fun a ↦ Pi.single (vertexMap σ f a) 1

variable {σ f}

private theorem sumFibers_apply (w : σ → ℝ) (b : σ.image f) :
    sumFibers σ f w b = ∑ a : σ, if f a = b then w a else 0 := by
  simp only [sumFibers, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [vertexMap, Subtype.ext_iff, eq_comm]

/-- In barycentric coordinates, the affine map of closed simplices is `sumFibers`. -/
private theorem sumFibers_coordinates (x : StandardSimplex σ) :
    sumFibers σ f (fun a : σ ↦ x.val a) = fun b : σ.image f ↦ (StandardSimplex.map x f).val b := by
  funext b
  rw [sumFibers_apply, StandardSimplex.map_apply,
    ← Finset.sum_coe_sort σ fun a ↦ if f a = b then x.val a else 0]

private theorem sum_sumFibers (w : σ → ℝ) : ∑ b, sumFibers σ f w b = ∑ a, w a := by
  simp only [sumFibers, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [← Finset.mul_sum]

/-- Adding coordinates over fibers maps the directions of a simplex onto those of its image. -/
private theorem map_sumFibers_singleParityCheckCode :
    (singleParityCheckCode ℝ σ).map (sumFibers σ f) = singleParityCheckCode ℝ (σ.image f) := by
  classical
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_singleParityCheckCode] at hw
    rw [mem_singleParityCheckCode, sum_sumFibers, hw]
  · -- Choose a vertex over each vertex of the image.
    have hsurj : Surjective (vertexMap σ f) := fun b ↦ by
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 b.property
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
    let c : σ.image f → σ := surjInv hsurj
    let w : σ → ℝ := ∑ b, u b • Pi.single (c b) 1
    have hw : sumFibers σ f w = u := by
      simp only [w, map_sum, map_smul, sumFibers, Fintype.linearCombination_apply_single, one_smul,
        c, surjInv_eq hsurj]
      exact (pi_eq_sum_univ' u).symm
    refine ⟨w, ?_, hw⟩
    rw [SetLike.mem_coe, mem_singleParityCheckCode, ← sum_sumFibers (f := f), hw]
    exact (mem_singleParityCheckCode ℝ _).1 hu

/-- If `G'` maps onto the directions of the simplex on `σ` and `F'` is injective on those of its
image, then the composite through `sumFibers` has the dimension of the image simplex as rank. -/
private theorem finrank_range_comp_sumFibers {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F' : (σ.image f → ℝ) →L[ℝ] E'}
    {G' : E →L[ℝ] (σ → ℝ)} (hF' : ∀ u, ∑ b, u b = 0 → F' u = 0 → u = 0)
    (hG' : G'.range = singleParityCheckCode ℝ σ) :
    finrank ℝ (F' ∘L (sumFibers σ f).toContinuousLinearMap ∘L G').range =
      (σ.image f).card - 1 := by
  -- The range is the image under `F'` of the directions of the image simplex.
  have hrange : (F' ∘L (sumFibers σ f).toContinuousLinearMap ∘L G').range =
      (F'.toLinearMap.domRestrict (singleParityCheckCode ℝ (σ.image f))).range := by
    rw [LinearMap.range_domRestrict, ← map_sumFibers_singleParityCheckCode, ← hG',
      ← LinearMap.range_comp, ← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun _ ↦ rfl)
  rw [hrange, LinearMap.finrank_range_of_inj, finrank_singleParityCheckCode, Fintype.card_coe]
  exact (injective_iff_map_eq_zero _).2 fun u hu ↦
    Subtype.ext (hF' u ((mem_singleParityCheckCode ℝ _).mp u.property) hu)

end Coordinates

/-! ### Regularity on closed top simplices -/

namespace IsSmoothTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞}
  {κ₁ : Realization K₁ ≃ₜ M} {κ₂ : Realization K₂ ≃ₜ N}
  {s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}

/-- The regularity of a simplicial map on a closed top simplex, with the rank of its derivative. -/
private theorem simplicialManifoldMap_aux [IsManifold I n M] (h₁ : IsSmoothTriangulation I n κ₁)
    (h₂ : IsSmoothTriangulation J n κ₂) (hn : 1 ≤ n) (σ : Face K₁)
    (hcard : σ.val.card = finrank ℝ E + 1) :
    ContMDiffOn I J n (simplicialManifoldMap κ₁ κ₂ s) (κ₁ '' range (faceInclusion K₁ σ)) ∧
      ∀ y ∈ κ₁ '' range (faceInclusion K₁ σ),
        finrank ℝ (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
          (κ₁ '' range (faceInclusion K₁ σ)) y).range = (σ.val.image s).card - 1 := by
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
  have : IsManifold I 1 M := .of_le hn'
  set A := κ₁ '' range (faceInclusion K₁ σ)
  let G : M → σ.val → ℝ := fun y a ↦ (κ₁.symm y).val a
  let L : (σ.val → ℝ) →L[ℝ] (σ.val.image s → ℝ) := (sumFibers σ.val s).toContinuousLinearMap
  have hG : ContMDiffOn I 𝓘(ℝ, σ.val → ℝ) n G A :=
    h₁.contMDiffOn_coordinates_symm_image_range_faceInclusion hn σ hcard
  obtain ⟨F, hFg, hF, hF'⟩ := isSimplexImmersion_iff.mp
    (isSmoothTriangulation_iff.mp h₂ ⟨σ.val.image s, s.map_face σ.property⟩)
  -- On `κ₁(σ)` the map is the coordinates of `κ₁⁻¹`, then `L`, then `F`.
  have hpt : ∀ y ∈ A, ∃ x : StandardSimplex σ.val,
      L (G y) = (fun b : σ.val.image s ↦ (StandardSimplex.map x s).val b) ∧
        simplicialManifoldMap κ₁ κ₂ s y = F (L (G y)) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have hx : L (G (κ₁ (faceInclusion K₁ σ x))) =
        fun b : σ.val.image s ↦ (StandardSimplex.map x s).val b := by
      rw [← sumFibers_coordinates]
      simp only [G, L, Homeomorph.symm_apply_apply, faceInclusion_val,
        LinearMap.coe_toContinuousLinearMap']
    refine ⟨x, hx, ?_⟩
    rw [hx, hFg, simplicialManifoldMap_apply_apply]
    exact congrArg κ₂ (congrFun (s.realizationMap_comp_faceInclusion σ) x)
  have hmaps : MapsTo (fun y ↦ L (G y)) A
      (range fun t : Convexity.StdSimplex ℝ (σ.val.image s) ↦ ⇑t.weights) := fun y hy ↦ by
    obtain ⟨x, hx, -⟩ := hpt y hy
    simp only [hx]
    exact Finset.standardSimplex_coordinates_mem_range_weights _
  have heq : EqOn (simplicialManifoldMap κ₁ κ₂ s) (F ∘ fun y ↦ L (G y)) A := fun y hy ↦ by
    obtain ⟨x, -, hx⟩ := hpt y hy
    exact hx
  have hLG : ContMDiffOn I 𝓘(ℝ, σ.val.image s → ℝ) n (fun y ↦ L (G y)) A :=
    L.contMDiff.comp_contMDiffOn hG
  refine ⟨(hF.comp hLG hmaps).congr heq, fun y hy ↦ ?_⟩
  obtain ⟨t, ht : ⇑t.weights = L (G y)⟩ := hmaps hy
  obtain ⟨F', hF'd, hF'inj⟩ := hF' t
  have hGd := (hG.mdifferentiableOn (one_pos.trans_le hn').ne' y hy).hasMFDerivWithinAt
  -- The three derivatives, as maps between the model spaces.
  let G' : E →L[ℝ] (σ.val → ℝ) := mfderivWithin I 𝓘(ℝ, σ.val → ℝ) G A y
  have hG' : G'.range = singleParityCheckCode ℝ σ.val :=
    h₁.range_mfderivWithin_coordinates_symm hn σ hcard hy
  let D : E →L[ℝ] E' := F' ∘L L ∘L G'
  have hd : HasMFDerivWithinAt I J (simplicialManifoldMap κ₁ κ₂ s) A y D :=
    (HasMFDerivWithinAt.comp (f := fun y ↦ L (G y)) y (ht ▸ hF'd)
      (L.hasMFDerivAt.comp_hasMFDerivWithinAt y hGd) hmaps.subset_preimage).congr_mono heq
        (heq hy) subset_rfl
  rw [hd.mfderivWithin (h₁.uniqueMDiffOn_image_range_faceInclusion hn' σ hcard y hy)]
  exact finrank_range_comp_sumFibers hF'inj hG'

/-- **A simplicial map of triangulated manifolds is as regular as the triangulations on every closed
top simplex.** Let `κ₁` and `κ₂` be `Cⁿ` triangulations of `M` and `N`, `1 ≤ n ≤ ∞`, and `σ` a
simplex of `K₁` with `dim M + 1` vertices. Then `κ₂ ∘ |s| ∘ κ₁⁻¹` is `Cⁿ` on `κ₁(σ)`, boundary
points included. The simplicial map `s` may identify vertices of `σ`. -/
theorem contMDiffOn_simplicialManifoldMap [IsManifold I n M] (h₁ : IsSmoothTriangulation I n κ₁)
    (h₂ : IsSmoothTriangulation J n κ₂) (hn : 1 ≤ n) (σ : Face K₁)
    (hcard : σ.val.card = finrank ℝ E + 1) :
    ContMDiffOn I J n (simplicialManifoldMap κ₁ κ₂ s) (κ₁ '' range (faceInclusion K₁ σ)) :=
  (simplicialManifoldMap_aux h₁ h₂ hn σ hcard).1

/-- **The rank of a simplicial map of triangulated manifolds.** At every point of the closed top
simplex `κ₁(σ)`, boundary points included, the derivative of `κ₂ ∘ |s| ∘ κ₁⁻¹` within `κ₁(σ)` has
the rank `|s(σ)| - 1`, the dimension of the image simplex. So identifying exactly one pair of
vertices drops the rank by one, and sending all vertices to one vertex gives rank `0`. -/
theorem finrank_range_mfderivWithin_simplicialManifoldMap [IsManifold I 1 M]
    (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂) (σ : Face K₁)
    (hcard : σ.val.card = finrank ℝ E + 1) {y : M} (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    finrank ℝ (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
      (κ₁ '' range (faceInclusion K₁ σ)) y).range = (σ.val.image s).card - 1 :=
  (simplicialManifoldMap_aux (n := 1) h₁ h₂ le_rfl σ hcard).2 y hy

/-- For manifolds of the same dimension, the derivative of `κ₂ ∘ |s| ∘ κ₁⁻¹` within the closed top
simplex `κ₁(σ)`, at any of its points, is invertible exactly when `s` is injective on the vertices
of `σ`. -/
theorem isInvertible_mfderivWithin_simplicialManifoldMap_iff [FiniteDimensional ℝ E']
    [IsManifold I 1 M] (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂)
    (hdim : finrank ℝ E = finrank ℝ E') (σ : Face K₁) (hcard : σ.val.card = finrank ℝ E + 1) {y : M}
    (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
      (κ₁ '' range (faceInclusion K₁ σ)) y).IsInvertible ↔ InjOn s (σ.val : Set α) := by
  have hrank := finrank_range_mfderivWithin_simplicialManifoldMap (s := s) h₁ h₂ σ hcard hy
  have hle : (σ.val.image s).card ≤ σ.val.card := Finset.card_image_le
  have : FiniteDimensional ℝ (TangentSpace I y) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace J (simplicialManifoldMap κ₁ κ₂ s y)) :=
    inferInstanceAs (FiniteDimensional ℝ E')
  have hdim' : finrank ℝ (TangentSpace I y) =
      finrank ℝ (TangentSpace J (simplicialManifoldMap κ₁ κ₂ s y)) := hdim
  have hy' : finrank ℝ (TangentSpace I y) = finrank ℝ E := rfl
  have hpos : 0 < (σ.val.image s).card :=
    Finset.card_pos.2 ((Finset.card_pos.1 (by omega)).image s)
  rw [ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim', ← Finset.card_image_iff]
  constructor
  · intro hinj
    rw [LinearMap.finrank_range_of_inj hinj] at hrank
    omega
  · intro hs
    refine LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 ?_)
    have := (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
      (κ₁ '' range (faceInclusion K₁ σ)) y).toLinearMap.finrank_range_add_finrank_ker
    omega

/-- **A non-degenerate simplicial map of triangulated manifolds has invertible derivative up to the
boundary of every top simplex.** For manifolds of the same dimension and a non-degenerate `s`, the
derivative of `κ₂ ∘ |s| ∘ κ₁⁻¹` within the closed top simplex `κ₁(σ)` is invertible at every point
of `κ₁(σ)`, boundary points included. -/
theorem isInvertible_mfderivWithin_simplicialManifoldMap [FiniteDimensional ℝ E']
    [IsManifold I 1 M] (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂)
    (hs : s.IsNondegenerate) (hdim : finrank ℝ E = finrank ℝ E') (σ : Face K₁)
    (hcard : σ.val.card = finrank ℝ E + 1) {y : M} (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
      (κ₁ '' range (faceInclusion K₁ σ)) y).IsInvertible :=
  (isInvertible_mfderivWithin_simplicialManifoldMap_iff h₁ h₂ hdim σ hcard hy).2
    (SimplicialMap.isNondegenerate_iff.1 hs _ σ.property)

end IsSmoothTriangulation

end TauCeti
