/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.ClassifyingSpace.MapsToAspherical
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Desc
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Edge
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
public import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex

/-!
# Edge loops generate the fundamental group of a geometric realization

Let `X` be a simplicial set and `x₀` a vertex, and choose a path `γ x` in the geometric
realization `|X|` from `x₀` to every vertex `x`. Each edge `e` from `x` to `y` then gives a loop at
`x₀`: along `γ x`, along the edge, and back along `γ y`. These loops generate `π₁(|X|, x₀)`
(`SSet.subgroup_eq_top_of_edge_mem`).

The proof uses covering spaces instead of an induction over cells. A continuous map `f` out of
`|X|` lifts through a covering map `p` as soon as `f` lifts on the vertices in a way compatible with
the monodromy along the edges (`SSet.exists_continuousMap_lift_of_edge`): each simplex is simply
connected, so `f` lifts there uniquely once the first vertex is lifted, and the lifts agree on
faces because the edges from the first vertex determine the lifts of the other vertices. Take for
`f` a map from `|X|` to a `K(π₁(|X|, x₀), 1)` inducing an isomorphism on fundamental groups, and for
`p` the covering belonging to a subgroup `H` which contains the loops of the edges. The lift of `f`
shows that every loop fixes a point of the fibre, so a conjugate of every loop is in `H`.

## Main results

* `SSet.exists_continuousMap_lift_of_edge`: lifting a map out of `|X|` through a covering map, from
  a lift on vertices compatible with edges.
* `SSet.subgroup_eq_top_of_edge_mem`: a subgroup of `π₁(|X|, x₀)` containing the loops of all edges
  is the whole group.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3 and
  Proposition 1B.9.
-/

public section

open CategoryTheory Simplicial Convexity Opposite FundamentalGroup
open scoped unitInterval

universe w w' u

namespace SSet

variable {X : SSet.{u}}

/-! ### Lifting through a covering map -/

section Lift

variable {E : Type w} {B : Type w'} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- Let `φ` lift the restriction of `f` to a simplex `x` of `X` through a covering map. If `φ`
agrees with the lift `ℓ` on the first vertex of `x`, then it agrees with `ℓ` on every vertex. -/
private theorem lift_single_eq (hp : IsCoveringMap p) (f : C(|X|, B)) {ℓ : X _⦋0⦌ → E}
    (hℓ : ∀ v, p (ℓ v) = f (toTopPoint v))
    (hedge : ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y),
      (hp.monodromy (.mk (e.toTopPath.map f.continuous)) ⟨ℓ x, hℓ x⟩ : E) = ℓ y)
    {n : ℕ} (x : X _⦋n⦌) {φ : C(StdSimplex ℝ (Fin (n + 1)), E)}
    (h₀ : φ (.single 0) = ℓ (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x))
    (hφ : ∀ w, p (φ w) = f (toTopObjMk x w)) (j : Fin (n + 1)) :
    φ (.single j) = ℓ (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x) := by
  let θ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe 0 j (Fin.zero_le j)
  let e : X.Edge (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x) := .mk (X.map θ.op x)
    (by
      rw [SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
      exact congrArg (fun θ' : ⦋0⦌ ⟶ ⦋n⦌ ↦ X.map θ'.op x)
        (SimplexCategory.Hom.ext_zero_left _ _ rfl))
    (by
      rw [SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
      exact congrArg (fun θ' : ⦋0⦌ ⟶ ⦋n⦌ ↦ X.map θ'.op x)
        (SimplexCategory.Hom.ext_zero_left _ _ rfl))
  rw [← hedge e]
  -- The restriction of `φ` to the edge from vertex `0` to vertex `j` is the lift of the edge path.
  refine Eq.trans ?_ (hp.monodromy_eq_apply_one (e := ⟨_, hℓ _⟩)
    (Γ := φ.comp (StdSimplex.edgePath θ).toContinuousMap) (funext fun t ↦ ?_) ?_).symm
  · exact congrArg φ (StdSimplex.edgePath θ).target.symm
  · exact (hφ _).trans <| congrArg f <|
      (congrArg (toTopObjMk x) (StdSimplex.edgePath_apply θ t)).trans <|
        (toTopObjMk_map θ x _).symm.trans (e.toTopPath_apply t).symm
  · exact (congrArg φ (StdSimplex.edgePath θ).source).trans h₀

/-- **Lifting a map out of a geometric realization through a covering map.** Let `p : E → B` be a
covering map, `f : |X| → B` a continuous map, and `ℓ` a lift of `f` on the vertices of `X`. If
monodromy along the image of every edge from `x` to `y` carries `ℓ x` to `ℓ y`, then `ℓ` extends to
a continuous lift of `f`. -/
theorem exists_continuousMap_lift_of_edge (hp : IsCoveringMap p) (f : C(|X|, B)) (ℓ : X _⦋0⦌ → E)
    (hℓ : ∀ v, p (ℓ v) = f (toTopPoint v))
    (hedge : ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y),
      (hp.monodromy (.mk (e.toTopPath.map f.continuous)) ⟨ℓ x, hℓ x⟩ : E) = ℓ y) :
    ∃ F : C(|X|, E), p ∘ F = f ∧ ∀ v, F (toTopPoint v) = ℓ v := by
  have ex ⦃n : ℕ⦄ (x : X _⦋n⦌) : ∃ φ : C(StdSimplex ℝ (Fin (n + 1)), E),
      φ (.single 0) = ℓ (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) ∧
        ∀ w, p (φ w) = f (toTopObjMk x w) := by
    obtain ⟨φ, ⟨h₀, h⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      (f.comp ⟨toTopObjMk x, continuous_toTopObjMk x⟩) (.single 0)
      (ℓ (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x)) (by simp [hℓ])
    exact ⟨φ, h₀, congrFun h⟩
  choose φ h₀ hφ using ex
  have hcompat ⦃m n : ℕ⦄ (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
      φ (X.map θ.op x) = (φ x).comp ⟨StdSimplex.map θ, StdSimplex.continuous_map ℝ θ⟩ := by
    refine DFunLike.coe_injective <| hp.eq_of_comp_eq (map_continuous _) (map_continuous _)
      (funext fun w ↦ ?_) (.single 0) ?_
    · simp [hφ, toTopObjMk_map]
    · refine (h₀ _).trans (Eq.trans ?_ (congrArg (φ x) (StdSimplex.map_single ..)).symm)
      rw [lift_single_eq hp f hℓ hedge x (h₀ x) (hφ x), ← ConcreteCategory.comp_apply,
        ← X.map_comp, ← op_comp, SimplexCategory.const_comp]
      rfl
  refine ⟨toTopDesc φ fun m n θ x w ↦ DFunLike.congr_fun (hcompat θ x) w, funext fun q ↦ ?_,
    fun v ↦ ?_⟩
  · obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk q
    simp [hφ]
  · rw [toTopPoint_eq_toTopObjMk v (.single 0), toTopDesc_toTopObjMk, h₀]
    congr 1
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, X.map_id]
    rfl

end Lift

/-! ### Generation by edge loops -/

/-- Two path classes with the same endpoint define the same point of the cover belonging to a
subgroup `H` exactly when the loop along one and back along the other is in `H`. -/
private theorem mk_trans_eq_mk_iff {B : Type w} [TopologicalSpace B] {b x y : B}
    (H : Subgroup (FundamentalGroup B b)) (p : _root_.Path.Homotopic.Quotient b x)
    (q : _root_.Path.Homotopic.Quotient x y) (r : _root_.Path.Homotopic.Quotient b y) :
    (Quotient.mk'' (TauCeti.UniversalCover.mk y (p.trans q)) :
        TauCeti.UniversalCover.SubgroupQuotient b H) =
      Quotient.mk'' (TauCeti.UniversalCover.mk y r) ↔
    fromPath (p.trans (q.trans r.symm)) ∈ H := by
  rw [← TauCeti.UniversalCover.subgroupQuotientMap_apply,
    ← TauCeti.UniversalCover.subgroupQuotientMap_apply,
    TauCeti.UniversalCover.subgroupQuotientMap_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    have hg' : g.val⁻¹.toPath.trans r = p.trans q :=
      eq_of_heq ((TauCeti.UniversalCover.mk.injEq _ _ _ _).mp hg).2
    rw [← Path.Homotopic.Quotient.trans_assoc, ← hg', Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    exact H.inv_mem g.property
  · refine fun h ↦ ⟨⟨_, H.inv_mem h⟩, ?_⟩
    change (fromPath (p.trans (q.trans r.symm)))⁻¹ • TauCeti.UniversalCover.mk y r = _
    rw [TauCeti.UniversalCover.inv_smul_mk, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

/-- The homomorphism induced by a pointed map on the class of a loop written as `p · q · r⁻¹`. -/
private theorem mapOfEq_fromPath_trans_symm {A : Type w} {B : Type w'} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) {a a₁ a₂ : A} {b : B} (hf : f a = b)
    (p : _root_.Path.Homotopic.Quotient a a₁) (q : _root_.Path.Homotopic.Quotient a₁ a₂)
    (r : _root_.Path.Homotopic.Quotient a a₂) :
    mapOfEq f hf (fromPath (p.trans (q.trans r.symm))) =
      fromPath (((p.map f).cast hf.symm rfl).trans
        ((q.map f).trans ((r.map f).cast hf.symm rfl).symm)) := by
  subst hf
  induction p, q using Path.Homotopic.Quotient.ind₂ with | mk p q => ?_
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  rw [mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.map_symm]

variable {x₀ : X _⦋0⦌}

/-- **Edge loops generate the fundamental group.** Choose a path `γ x` in `|X|` from the vertex `x₀`
to every vertex `x`. A subgroup of `π₁(|X|, x₀)` which contains, for every edge from `x` to `y`, the
class of the loop along `γ x`, along the edge and back along `γ y`, is the whole group. -/
theorem subgroup_eq_top_of_edge_mem (γ : ∀ x : X _⦋0⦌, _root_.Path (toTopPoint x₀) (toTopPoint x))
    (H : Subgroup (FundamentalGroup |X| (toTopPoint x₀)))
    (hH : ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y),
      fromPath (.mk ((γ x).trans (e.toTopPath.trans (γ y).symm))) ∈ H) : H = ⊤ := by
  have : PathConnectedSpace |X| := ⟨⟨toTopPoint x₀⟩, fun p q ↦ by
    obtain ⟨x, hx⟩ := exists_joined_toTopPoint p
    obtain ⟨y, hy⟩ := exists_joined_toTopPoint q
    exact hx.symm.trans ((Joined.symm ⟨γ x⟩).trans (Joined.trans ⟨γ y⟩ hy))⟩
  have := cwType_toTop X
  -- A map `f` to a `K(π₁, 1)` which is an isomorphism `φ` on fundamental groups.
  let π := FundamentalGroup |X| (toTopPoint x₀)
  let φ := (TauCeti.classifyingSpaceFundamentalGroupMulEquiv π).symm
  obtain ⟨f, hf, hφ⟩ := TauCeti.exists_mapOfEq_of_cwType (x := toTopPoint x₀)
    (fun n ↦ TauCeti.subsingleton_homotopyGroup_classifyingSpace π n _) φ.toMonoidHom
  -- The covering of the `K(π₁, 1)` belonging to the image of `H`.
  let H' := H.map φ.toMonoidHom
  let b := TauCeti.classifyingSpaceBasepoint π
  let c (x : X _⦋0⦌) : Path.Homotopic.Quotient b (f (toTopPoint x)) :=
    ((Path.Homotopic.Quotient.mk (γ x)).map f).cast hf.symm rfl
  have hp := TauCeti.UniversalCover.isCoveringMap_subgroupQuotientProj b H'
  have hℓ (x : X _⦋0⦌) := TauCeti.UniversalCover.subgroupQuotientProj_mk b H' (.mk _ (c x))
  have hH' (g : π) : mapOfEq f hf g ∈ H' ↔ g ∈ H := by
    rw [hφ]
    exact Subgroup.mem_map_iff_mem φ.injective
  -- Since `H` contains the edge loops, `f` lifts to this covering.
  obtain ⟨F, hpF, hF⟩ := exists_continuousMap_lift_of_edge hp f
    (fun x ↦ Quotient.mk'' (.mk _ (c x))) hℓ fun x y e ↦ by
      rw [TauCeti.UniversalCover.monodromy_subgroupQuotientProj_mk, mk_trans_eq_mk_iff]
      have h := (hH' _).2 (hH e)
      rwa [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, mapOfEq_fromPath_trans_symm] at h
  -- So the monodromy of a loop fixes the point over `x₀`, and the loop is in `H` up to conjugation.
  have key (δ : Path.Homotopic.Quotient (toTopPoint x₀) (toTopPoint x₀)) :
      fromPath ((Path.Homotopic.Quotient.mk (γ x₀)).trans
        (δ.trans (Path.Homotopic.Quotient.mk (γ x₀)).symm)) ∈ H := by
    rw [← hH', mapOfEq_fromPath_trans_symm, ← mk_trans_eq_mk_iff,
      ← TauCeti.UniversalCover.monodromy_subgroupQuotientProj_mk]
    induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
    have hδ := hp.monodromy_eq_apply_one (γ := δ.map f.continuous) (e := ⟨_, hℓ x₀⟩)
      (Γ := F.comp δ.toContinuousMap) (funext fun t ↦ congrFun hpF (δ t))
      ((congrArg F δ.source).trans (hF x₀))
    rw [← Path.Homotopic.Quotient.mk_map]
    exact hδ.trans ((congrArg F δ.target).trans (hF x₀))
  refine (Subgroup.eq_top_iff' H).2 fun g ↦ ?_
  have h := key ((Path.Homotopic.Quotient.mk (γ x₀)).symm.trans
    (g.toPath.trans (Path.Homotopic.Quotient.mk (γ x₀))))
  rwa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans] at h

end SSet
