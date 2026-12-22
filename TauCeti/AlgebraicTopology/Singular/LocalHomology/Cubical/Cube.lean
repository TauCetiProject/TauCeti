/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The identity cube is a fundamental chain of the cube

The cube `Iᵐ⁺¹` is a compact manifold with corners whose boundary `∂Iᵐ⁺¹` consists of the points
with a coordinate equal to `0` or `1`. This file shows that the identity cube, the fundamental
relative cycle `TauCeti.cubeBoundaryPairCycle` of the cube pair `(Iᵐ⁺¹, ∂Iᵐ⁺¹)`, is a fundamental
chain of the cube relative to its boundary over every ring `k`: its class generates the local
homology `Hₘ₊₁(Iᵐ⁺¹, Iᵐ⁺¹ ∖ {r}; k)` at every interior point `r`
(`TauCeti.isFundamentalClassRel_homologyπ_cubeBoundaryPairCycle`), and the identity cube is a
relative cycle representing that class (`TauCeti.isCubicalRepresentative_ofCube_upCube`). Its
boundary is the signed sum
`∑ᵢ (-1)ⁱ (∂ᵢ⁰ - ∂ᵢ¹)` of the faces of the cube
(`TauCeti.cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle`). For `m = 0` this is the interval,
whose fundamental chain is the identity path with boundary `(0) - (1)`; for `m = 1` it is the
square, whose boundary is the signed sum of its four edges. These are the first cases of the
fundamental chains of manifolds with corners glued from the cross products of fundamental chains of
their faces (`TauCeti.exists_isFundamentalClassRel_isRepresentingChain_of_faces_euclideanQuadrant`);
the identity cube of a product of cubes is the cross product of their identity cubes
(`TauCeti.NormalizedCubicalChain.map_appendHomeomorph_crossProduct_ofCube_id`).

At an interior point `r` the class is read through the affine map `y ↦ 2 (y - r)` of the cube into
`ℝᵐ⁺¹`, which sends `r` to `0`, the boundary of the cube off `0`, and the interior of the cube onto
an open box around `0`. So it induces an isomorphism from the local homology of the cube at `r` to
`Hₘ₊₁(ℝᵐ⁺¹, ℝᵐ⁺¹ ∖ {0}; k)`
(`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp`). On the cube pair this map is
joined to the affine map `y ↦ 2y - 1` by the straight-line homotopy, which avoids `0` on the
boundary of the cube, and the affine map `y ↦ 2y - 1` carries the identity cube to a sign times
the standard generator of `Hₘ₊₁(ℝᵐ⁺¹, ℝᵐ⁺¹ ∖ {0}; k)`
(`TauCeti.singularHomologyMap_cubeBoundaryPairToComplZero_cubeBoundaryPairCycle`).

## Main results

* `TauCeti.isFundamentalClassRel_homologyπ_cubeBoundaryPairCycle`: the class of the identity cube
  is a fundamental class of the cube relative to its boundary.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), 657–722, Lemma 2.2, fundamental chains of manifolds with corners.
* W. S. Massey, *Singular Homology Theory*, Graduate Texts in Mathematics 70, Springer, 1980,
  Chapter II, the identity cube as a relative cycle of the cube pair.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Module Set Topology TopPair
open scoped unitInterval

universe u

namespace TauCeti

variable {m : ℕ}

/-- The affine map `y ↦ 2 (y - r)` of the lifted cube `Iᵐ` into `EuclideanSpace ℝ (ULift (Fin m))`,
centred at a point `r` of the cube. -/
private def cubeCentredMap (r : ULift.{u} (I^(Fin m))) :
    C(ULift.{u} (I^(Fin m)), EuclideanSpace ℝ (ULift.{u} (Fin m))) :=
  ⟨fun y ↦ (EuclideanSpace.equiv (ULift.{u} (Fin m)) ℝ).symm
      (fun i ↦ 2 * ((y.down i.down : ℝ) - r.down i.down)), by fun_prop⟩

private lemma cubeCentredMap_apply_ofLp (r y : ULift.{u} (I^(Fin m))) (i : ULift.{u} (Fin m)) :
    (cubeCentredMap r y).ofLp i = 2 * ((y.down i.down : ℝ) - r.down i.down) :=
  (rfl)

private lemma cubeCentredMap_self (r : ULift.{u} (I^(Fin m))) : cubeCentredMap r r = 0 := by
  ext i
  simp [cubeCentredMap_apply_ofLp]

private lemma cubeCentredMap_injective (r : ULift.{u} (I^(Fin m))) :
    Function.Injective (cubeCentredMap r) := by
  intro y y' h
  refine ULift.ext (funext fun i ↦ Subtype.ext ?_)
  have := congrArg (fun z : EuclideanSpace ℝ (ULift.{u} (Fin m)) ↦ z.ofLp ⟨i⟩) h
  simp only [cubeCentredMap_apply_ofLp] at this
  linarith

/-- The open box `∏ᵢ (-2 rᵢ, 2 (1 - rᵢ))`, the image of the interior of the cube under
`cubeCentredMap r`. -/
private def cubeCentredBox (r : ULift.{u} (I^(Fin m))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (ULift.{u} (Fin m))) :=
  ⟨{v | ∀ i, v.ofLp i ∈ Ioo (-2 * (r.down i.down : ℝ)) (2 * (1 - r.down i.down))}, by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)⟩

private lemma mem_cubeCentredBox {r : ULift.{u} (I^(Fin m))}
    {v : EuclideanSpace ℝ (ULift.{u} (Fin m))} :
    v ∈ cubeCentredBox r ↔
      ∀ i, v.ofLp i ∈ Ioo (-2 * (r.down i.down : ℝ)) (2 * (1 - r.down i.down)) :=
  Iff.rfl

/-- The inverse `v ↦ r + v / 2` of `cubeCentredMap r` on the box `cubeCentredBox r`. -/
private def cubeCentredBoxEmbedding (r : ULift.{u} (I^(Fin m))) :
    C(cubeCentredBox r, ULift.{u} (I^(Fin m))) :=
  ⟨fun v ↦ ⟨fun i ↦ ⟨r.down i + v.val.ofLp ⟨i⟩ / 2, by
      have := mem_cubeCentredBox.1 v.property ⟨i⟩
      constructor <;> linarith [this.1, this.2]⟩⟩, by
    refine continuous_uliftUp.comp (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _)
    exact continuous_const.add
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) _).comp continuous_subtypeVal |>.div_const _)⟩

private lemma cubeCentredMap_comp_cubeCentredBoxEmbedding (r : ULift.{u} (I^(Fin m))) :
    cubeCentredMap r ∘ cubeCentredBoxEmbedding r = Subtype.val := by
  funext v
  ext i
  simp only [Function.comp_apply, cubeCentredMap_apply_ofLp, cubeCentredBoxEmbedding,
    ContinuousMap.coe_mk]
  ring

private lemma isOpenEmbedding_cubeCentredBoxEmbedding (r : ULift.{u} (I^(Fin m))) :
    IsOpenEmbedding (cubeCentredBoxEmbedding r) := by
  have hc := cubeCentredMap_comp_cubeCentredBoxEmbedding r
  refine ⟨.of_comp (cubeCentredBoxEmbedding r).continuous (cubeCentredMap r).continuous
    (hc ▸ IsEmbedding.subtypeVal), ?_⟩
  -- Since `cubeCentredMap r` is injective, the range is the preimage of the box.
  have hrange : range (cubeCentredBoxEmbedding r) = cubeCentredMap r ⁻¹' cubeCentredBox r := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      have := congrFun hc v
      simp only [Function.comp_apply] at this
      rw [mem_preimage, SetLike.mem_coe, this]
      exact v.property
    · intro hy
      exact ⟨⟨_, hy⟩, cubeCentredMap_injective r (congrFun hc ⟨_, hy⟩)⟩
  rw [hrange]
  exact (cubeCentredBox r).isOpen.preimage (cubeCentredMap r).continuous

/-- The affine map `cubeCentredMap r` at an interior point `r` sends the boundary of the cube off
`0`. -/
private lemma cubeCentredMap_mapsTo {r : ULift.{u} (I^(Fin m))}
    (hr : ∀ i, 0 < (r.down i : ℝ) ∧ (r.down i : ℝ) < 1) :
    MapsTo (cubeCentredMap r) (ULift.down ⁻¹' Cube.boundary (Fin m)) {0}ᶜ := by
  rintro y ⟨i, hi⟩ h0
  have := congrArg (fun z : EuclideanSpace ℝ (ULift.{u} (Fin m)) ↦ z.ofLp ⟨i⟩)
    (mem_singleton_iff.1 h0)
  simp only [cubeCentredMap_apply_ofLp, PiLp.zero_apply] at this
  rcases hi with hi | hi <;> simp only [hi, Icc.coe_zero, Icc.coe_one] at this <;>
    linarith [hr i]

/-- The straight-line homotopy from the affine map `y ↦ 2y - 1` to `cubeCentredMap r` avoids `0`
on the boundary of the cube when `r` is an interior point. -/
private lemma lineMap_ne_zero {r : ULift.{u} (I^(Fin m))}
    (hr : ∀ i, 0 < (r.down i : ℝ) ∧ (r.down i : ℝ) < 1) (τ : I) {y : ULift.{u} (I^(Fin m))}
    (hy : y ∈ ULift.down ⁻¹' Cube.boundary (Fin m)) {a : EuclideanSpace ℝ (ULift.{u} (Fin m))}
    (ha : ∀ i, a.ofLp i = 2 * (y.down i.down : ℝ) - 1) :
    AffineMap.lineMap a (cubeCentredMap r y) (τ : ℝ) ≠ 0 := by
  obtain ⟨i, hi⟩ := hy
  intro h0
  have := congrArg (fun z : EuclideanSpace ℝ (ULift.{u} (Fin m)) ↦ z.ofLp ⟨i⟩) h0
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    ha, cubeCentredMap_apply_ofLp, smul_eq_mul,
    PiLp.zero_apply] at this
  have hτ := unitInterval.nonneg τ
  have hτ' := unitInterval.le_one τ
  obtain ⟨hr0, hr1⟩ := hr i
  rcases hi with hi | hi <;> simp only [hi, Icc.coe_zero, Icc.coe_one] at this
  · nlinarith [mul_nonneg hτ hr0.le]
  · nlinarith [mul_nonneg hτ (sub_nonneg.2 hr1.le)]

/-- At an interior point `r`, `cubeCentredMap r` induces an isomorphism from the local homology of
the cube at `r` to the local homology of `ℝᵐ` at `0`. -/
private lemma isIso_localHomologyMap_cubeCentredMap (k : Type u) [Ring k]
    {r : ULift.{u} (I^(Fin m))} (hr : ∀ i, 0 < (r.down i : ℝ) ∧ (r.down i : ℝ) < 1)
    (hpre : cubeCentredMap r ⁻¹' {0} ⊆ {r}) (n : ℕ) :
    IsIso (localHomologyMap (ModuleCat.of k k) (cubeCentredMap r) hpre n) := by
  have h0 : (0 : EuclideanSpace ℝ (ULift.{u} (Fin m))) ∈ cubeCentredBox r :=
    mem_cubeCentredBox.2 fun i ↦ by
      obtain ⟨h0, h1⟩ := hr i.down
      exact ⟨by simp only [PiLp.zero_apply]; linarith, by simp only [PiLp.zero_apply]; linarith⟩
  have hj0 : cubeCentredBoxEmbedding r ⟨0, h0⟩ = r := cubeCentredMap_injective r
    ((congrFun (cubeCentredMap_comp_cubeCentredBoxEmbedding r) ⟨0, h0⟩).trans
      (cubeCentredMap_self r).symm)
  -- The open-embedding criterion is stated at the points `j x` and `T (j x)`; generalize them.
  have key : ∀ z (_ : cubeCentredMap r (cubeCentredBoxEmbedding r ⟨0, h0⟩) = z) w
      (_ : cubeCentredBoxEmbedding r ⟨0, h0⟩ = w) (h : cubeCentredMap r ⁻¹' {z} ⊆ {w}),
      IsIso (localHomologyMap (ModuleCat.of k k) (cubeCentredMap r) h n) := by
    rintro z rfl w rfl h
    refine isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp (ModuleCat.of k k) _
      (isOpenEmbedding_cubeCentredBoxEmbedding r) _ ?_ ⟨0, h0⟩ h n
    rw [cubeCentredMap_comp_cubeCentredBoxEmbedding]
    exact (cubeCentredBox r).isOpen.isOpenEmbedding_subtypeVal
  exact key 0 (by rw [hj0, cubeCentredMap_self]) r hj0 hpre

/-- On the cube pair, `cubeCentredMap r` at an interior point `r` and the affine map `y ↦ 2y - 1`
induce the same map on relative homology: they are joined by the straight-line homotopy, which
avoids `0` on the boundary of the cube. -/
private lemma singularHomologyMap_cubeBoundaryPairToComplZero_eq_cubeCentredMap (k : Type u)
    [Ring k] {r : ULift.{u} (I^(Fin m))} (hr : ∀ i, 0 < (r.down i : ℝ) ∧ (r.down i : ℝ) < 1)
    (n : ℕ) :
    TopPair.singularHomologyMap (cubeBoundaryPairToComplZero.{u} m) (ModuleCat.of k k) n =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom (cubeCentredMap r))
        (cubeCentredMap_mapsTo hr)) (ModuleCat.of k k) n := by
  let f₀ : C(ULift.{u} (I^(Fin m)), EuclideanSpace ℝ (ULift.{u} (Fin m))) :=
    (TopPair.Hom.fst (cubeBoundaryPairToComplZero.{u} m)).hom
  have hf₀ : MapsTo (TopCat.ofHom f₀) (ULift.down ⁻¹' Cube.boundary (Fin m)) {0}ᶜ :=
    fun y hy ↦ TopPair.mapsTo_range_map_of_hom (cubeBoundaryPairToComplZero.{u} m)
      (by rwa [TopPair.range_ofSubset_map])
  have hφ : cubeBoundaryPairToComplZero.{u} m = TopPair.ofSubsetMap (TopCat.ofHom f₀) hf₀ :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  rw [hφ]
  refine (TopPair.ofSubsetHomotopy (ContinuousMap.Homotopy.affine f₀ (cubeCentredMap r))
    ?_).congr_singularHomologyMap _ _
  intro τ y hy h0
  exact lineMap_ne_zero hr τ hy (cubeBoundaryPairToComplZero_fst_apply_ofLp m y)
    ((ContinuousMap.Homotopy.affine_apply _ _ (τ, y)).symm.trans (mem_singleton_iff.1 h0))

/-- **The identity cube is a fundamental chain of the cube.** Over every ring `k`, the class of the
identity cube in the relative cubical homology `Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹; k)` is a fundamental class
relative to the boundary: its image generates the local homology `Hₘ₊₁(Iᵐ⁺¹, Iᵐ⁺¹ ∖ {r}; k)` at
every interior point `r`. -/
theorem isFundamentalClassRel_homologyπ_cubeBoundaryPairCycle (k : Type u) [Ring k] (m : ℕ) :
    IsFundamentalClassRel (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ
      (m + 1) (cubeBoundaryPairCycle k m)) := by
  rw [isFundamentalClassRel_iff]
  intro r hr
  -- An interior point has all its coordinates in `(0, 1)`.
  have hr' : ∀ i, 0 < (r.down i : ℝ) ∧ (r.down i : ℝ) < 1 := fun i ↦ by
    simp only [mem_preimage, Cube.boundary, mem_ofPred_eq, not_exists, not_or] at hr
    obtain ⟨h0, h1⟩ := hr i
    exact ⟨lt_of_le_of_ne (r.down i).property.1 fun e ↦ h0 (Subtype.ext e.symm),
      lt_of_le_of_ne (r.down i).property.2 fun e ↦ h1 (Subtype.ext e)⟩
  set T := cubeCentredMap.{u} (m := m + 1) r
  have hpre : T ⁻¹' {0} ⊆ {r} := fun y hy ↦
    cubeCentredMap_injective r (hy.trans (cubeCentredMap_self r).symm)
  -- `T` induces an isomorphism from the local homology of the cube at `r` to that of `ℝᵐ⁺¹` at `0`.
  have := isIso_localHomologyMap_cubeCentredMap k hr' hpre (m + 1)
  rw [← ModuleCat.span_singleton_apply_eq_top_iff (localHomologyMap (ModuleCat.of k k) T hpre
    (m + 1))]
  -- The composite of the restriction to the local pair at `r` with `T` is `T` on the cube pair.
  have hcomp : TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (ULift.{u} (I^(Fin (m + 1))))))
        (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) (m + 1) ≫
        localHomologyMap (ModuleCat.of k k) T hpre (m + 1) =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom T) (cubeCentredMap_mapsTo hr'))
        (ModuleCat.of k k) (m + 1) := by
    rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp]
    congr 1
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    -- The restriction map is stated with the inclusion `B ⊆ {r}ᶜ`, which is a `MapsTo` statement
    -- for the identity only after unfolding, so `rw` cannot match `TopPair.ofSubsetMap_fst`.
    erw [TopPair.ofSubsetMap_fst, Category.id_comp]
  -- `T` and the affine map `y ↦ 2y - 1`, which carries the identity cube to a sign times the
  -- standard generator, induce the same map on the cube pair.
  rw [← ConcreteCategory.comp_apply, hcomp,
    ← singularHomologyMap_cubeBoundaryPairToComplZero_eq_cubeCentredMap k hr',
    singularHomologyMap_cubeBoundaryPairToComplZero_cubeBoundaryPairCycle,
    Submodule.span_singleton_smul_eq ((isUnit_neg_one (α := k)).pow _), stdULiftGenerator,
    ModuleCat.span_singleton_apply_eq_top_iff]
  exact Ideal.span_singleton_one

end TauCeti
