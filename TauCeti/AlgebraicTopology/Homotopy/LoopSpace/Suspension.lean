/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Cubical.Cone
public import TauCeti.Topology.PathSpace.Moore.From

/-!
# The homology suspension of the based Moore path fibration

Let `b` be a point of a space `X`. The Moore paths from `b` form a contractible space `P_b X`
(`TauCeti.MoorePathFrom`), which contains the Moore loops `Ω_b X` as the paths ending at `b`, and
the end point is a map of pairs `(P_b X, Ω_b X) ⟶ (X, {b})`
(`TauCeti.MoorePathFrom.endpointPairHom`). Since `P_b X` is contractible, the connecting morphism
`H_{q+2}(P_b X, Ω_b X) ⟶ H_{q+1}(Ω_b X)` of normalized cubical homology is an isomorphism, and
its inverse followed by the end point gives the **homology suspension**

`s : H_{q+1}(Ω_b X; k) ⟶ H_{q+2}(X, {b}; k)`

(`TauCeti.MoorePathFrom.cubicalHomologySuspension`), Serre's suspension of the path fibration, on
normalized cubical homology of Moore loops.

It is computed on representatives. If a chain `c` of `P_b X` has as boundary the image of a cycle
`z` of loops, then the end points of `c` represent `s[z]`
(`TauCeti.MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension_of_boundary_eq`). The
truncation contraction of `P_b X` (`TauCeti.MoorePathFrom.truncateHomotopy`) provides such a chain:
the cone on the image of `z`, whose cubes are the families of truncations of the loops of `z`, has
boundary minus that image (`TauCeti.NormalizedCubicalChain.boundary_cone_add_cone_boundary`). Read
through the end point, a cube of this cone is the **sweep** of a family `ω` of loops,
`(t, d) ↦ ω d (t · length (ω d))`, which runs along each loop `ω d` as `t` goes from `0` to `1`
(`TauCeti.MoorePathFrom.endpoint_cone_apply`). So `s[z]` is minus the class of the sweep of `z`
(`TauCeti.MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension`).

For the sphere `Sⁿ`, the suspension of the attaching cycle of its top cell is the class of the
characteristic cube, a generator of `Hₙ(Sⁿ, {b})`; this is computed in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Suspension`, where it identifies the
coefficient of an `(n - 1)`-cycle of loops on the attaching cycle with the coordinate of its
suspension.

## Main definitions

* `TauCeti.MoorePathFrom.endpointPairHom X b`: the end point `(P_b X, Ω_b X) ⟶ (X, {b})`.
* `TauCeti.MoorePathFrom.cubicalHomologySuspension X b k q`: the homology suspension
  `H_{q+1}(Ω_b X; k) ⟶ H_{q+2}(X, {b}; k)`.

## Main results

* `TauCeti.MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension_of_boundary_eq`: the
  suspension of `[z]` is represented by the end points of any chain of `P_b X` bounding `z`.
* `TauCeti.MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension`: it is minus the class
  of the sweep of `z`, the end points of the cone on `z` along the truncation contraction.
* `TauCeti.MoorePathFrom.endpoint_cone_apply`: the cubes of that cone, read through the end point,
  are the sweeps of the families of loops.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  Chapter IV (the suspension `H_{q}(ΩX) → H_{q+1}(X)` of the path fibration).
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer GTM 61, 1978, Chapter VIII.
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex
open scoped unitInterval

universe u

namespace TauCeti

namespace MoorePathFrom

variable (X : Type u) [TopologicalSpace X] (b : X)

/-- The **end point as a map of pairs** `(P_b X, Ω_b X) ⟶ (X, {b})`: a Moore path from `b` goes to
its end point, and a Moore loop at `b` ends at `b`. -/
def endpointPairHom : loopPair X b ⟶ TopPair.ofSubset ({b} : Set (TopCat.of X)) :=
  TopPair.ofHom (TopCat.ofHom (endpoint X b))
    (TopCat.ofHom ⟨fun _ ↦ ⟨b, rfl⟩, continuous_const⟩) (by
      ext ω
      exact (MooreLoopSpace.endpoint_toMoorePathFrom ω).symm)

/-- On the ambient spaces, `TauCeti.MoorePathFrom.endpointPairHom` is the end point. -/
@[simp]
theorem endpointPairHom_fst_apply (γ : (loopPair X b).fst) :
    TopPair.Hom.fst (endpointPairHom X b) γ = endpoint X b γ :=
  (rfl)

variable (k : Type u) [Ring k]

/-- The connecting morphism `H_{q+2}(P_b X, Ω_b X) ≅ H_{q+1}(Ω_b X)` of the pair of the based path
space and the Moore loops, an isomorphism since the based path space is contractible. -/
def loopPairCubicalHomologyδIso (q : ℕ) :
    ((loopPair X b).cubicalChainComplex k).homology (q + 2) ≅
      ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homology (q + 1) :=
  -- The stated codomain names `MooreLoopSpace X b` rather than `(loopPair X b).snd`, so instance
  -- search does not find the `IsIso` instance; it is passed explicitly.
  @asIso _ _ _ _ ((loopPair X b).cubicalHomologyδ k (q + 2) (q + 1) rfl)
    (TopPair.isIso_cubicalHomologyδ_of_contractibleSpace k _ q)

/-- `TauCeti.MoorePathFrom.loopPairCubicalHomologyδIso` is the connecting morphism of the pair. -/
@[simp]
theorem loopPairCubicalHomologyδIso_hom (q : ℕ) :
    (loopPairCubicalHomologyδIso X b k q).hom =
      (loopPair X b).cubicalHomologyδ k (q + 2) (q + 1) rfl :=
  (rfl)

/-- **The homology suspension** `H_{q+1}(Ω_b X; k) ⟶ H_{q+2}(X, {b}; k)` of the based Moore path
fibration: the inverse of the connecting isomorphism `H_{q+2}(P_b X, Ω_b X) ≅ H_{q+1}(Ω_b X)`,
followed by the end point `(P_b X, Ω_b X) ⟶ (X, {b})`. -/
def cubicalHomologySuspension (q : ℕ) :
    ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homology (q + 1) ⟶
      ((TopPair.ofSubset ({b} : Set (TopCat.of X))).cubicalChainComplex k).homology (q + 2) :=
  (loopPairCubicalHomologyδIso X b k q).inv ≫
    homologyMap (TopPair.cubicalChainComplexMap k (endpointPairHom X b)) (q + 2)

/-- `TauCeti.MoorePathFrom.cubicalHomologySuspension` is the inverse of the connecting isomorphism
followed by the map induced by the end point. -/
theorem cubicalHomologySuspension_def (q : ℕ) :
    cubicalHomologySuspension X b k q = (loopPairCubicalHomologyδIso X b k q).inv ≫
      homologyMap (TopPair.cubicalChainComplexMap k (endpointPairHom X b)) (q + 2) :=
  (rfl)

variable {X b k}

/-- **The homology suspension on representatives.** If a chain `c` of `P_b X` has as boundary the
image of a cycle `z` of the Moore loops at `b`, the end points of `c` represent the suspension of
the class of `z` in `H_{q+2}(X, {b})`. -/
theorem isCubicalRepresentative_cubicalHomologySuspension_of_boundary_eq {q : ℕ}
    (z : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).cycles (q + 1))
    {c : NormalizedCubicalChain (MoorePathFrom X b) k (q + 2)}
    (hc : NormalizedCubicalChain.boundary (MoorePathFrom X b) k (q + 1) c =
      NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := b)) (q + 1)
        ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles
          (q + 1)).hom z)) :
    (TopPair.ofSubset ({b} : Set (TopCat.of X))).IsCubicalRepresentative k
      (NormalizedCubicalChain.map k (endpoint X b) (q + 2) c)
      ((cubicalHomologySuspension X b k q).hom
        ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homologyπ
          (q + 1)).hom z)) := by
  -- The chain `c` is a relative cycle of `(P_b X, Ω_b X)`, since its boundary lies in the loops.
  have hmem : ((normalizedCubicalChainComplex k).obj (loopPair X b).fst).d (q + 2) (q + 1) c ∈
      LinearMap.range (((normalizedCubicalChainComplex k).map (loopPair X b).map).f (q + 1)).hom :=
    ⟨(((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles
      (q + 1)).hom z, (normalizedCubicalChainComplex_map_f_apply _ _ _).trans
        (hc.symm.trans
          (normalizedCubicalChainComplex_obj_d_apply (loopPair X b).fst (q + 1) c).symm)⟩
  obtain ⟨μ, hμ⟩ := (loopPair X b).exists_isCubicalRepresentative_of_d_mem (k := k)
    (n := q + 2) c hmem
  -- The connecting morphism sends its class to the class of `z`.
  have hδ := hμ.cubicalHomologyδ_eq z hc.symm
  have hμ' : μ = (loopPairCubicalHomologyδIso X b k q).inv.hom
      ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homologyπ
        (q + 1)).hom z) :=
    calc μ = (loopPairCubicalHomologyδIso X b k q).inv.hom
          ((loopPairCubicalHomologyδIso X b k q).hom.hom μ) := by
            rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
      _ = _ := congrArg _ hδ
  rw [hμ'] at hμ
  exact hμ.map (endpointPairHom X b)

/-- Read through the end point, the cone on a cube `c` of `P_b X` along the truncation contraction
**sweeps the paths of `c`**: at `(t, d)` it is the point of the path `c d` at the time
`t · length (c d)`. -/
theorem endpoint_cone_apply {n : ℕ} (c : SingularCube (MoorePathFrom X b) n)
    (d : Fin (n + 1) → I) :
    endpoint X b (SingularCube.cone truncateHomotopy c d) =
      (c (Fin.tail d)).toMoorePath (unitInterval.toNNReal (d 0) *
        (c (Fin.tail d)).toMoorePath.length) := by
  rw [SingularCube.cone_apply, endpoint_apply, toMoorePath_truncateHomotopy,
    MoorePath.target_truncate]

/-- **The homology suspension is minus the class of the sweep.** For a cycle `z` of the Moore loops
at `b`, of positive degree `q + 1`, let `w` be its image in `P_b X`. The cone on `w` along the
truncation contraction `TauCeti.MoorePathFrom.truncateHomotopy` bounds `-w`, so the end points of
minus this cone, the sweep of the loops of `z` with the opposite sign
(`TauCeti.MoorePathFrom.endpoint_cone_apply`), represent the suspension of the class of `z`. -/
theorem isCubicalRepresentative_cubicalHomologySuspension {q : ℕ}
    (z : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).cycles
      (q + 1)) :
    (TopPair.ofSubset ({b} : Set (TopCat.of X))).IsCubicalRepresentative k
      (-NormalizedCubicalChain.map k (endpoint X b) (q + 2)
        (NormalizedCubicalChain.cone k truncateHomotopy (q + 1)
          (NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := b)) (q + 1)
            ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles
              (q + 1)).hom z))))
      ((cubicalHomologySuspension X b k q).hom
        ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homologyπ
          (q + 1)).hom z)) := by
  -- The image of the cycle `z` in `P_b X` is a cycle.
  have hw : NormalizedCubicalChain.boundary (MoorePathFrom X b) k q
      (NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := b)) (q + 1)
        ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles
          (q + 1)).hom z)) = 0 := by
    have hz : NormalizedCubicalChain.boundary (MooreLoopSpace X b) k q
        ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles
          (q + 1)).hom z) = 0 :=
      (congrArg _ (NormalizedCubicalChain.cast_rfl k _).symm).trans
        (NormalizedCubicalChain.boundary_cast_iCycles_eq_zero z q rfl)
    exact (NormalizedCubicalChain.map_boundary_apply k _ _).symm.trans
      ((congrArg _ hz).trans (map_zero _))
  have hcone := NormalizedCubicalChain.boundary_cone_add_cone_boundary k
    (truncateHomotopy (X := X) (b := b))
    (NormalizedCubicalChain.map k (MooreLoopSpace.toMoorePathFrom (b := b)) (q + 1)
      ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles
        (q + 1)).hom z))
  rw [hw, map_zero, add_zero] at hcone
  rw [← map_neg]
  exact isCubicalRepresentative_cubicalHomologySuspension_of_boundary_eq z
    ((map_neg _ _).trans ((congrArg Neg.neg hcone).trans (neg_neg _)))

end MoorePathFrom

end TauCeti
