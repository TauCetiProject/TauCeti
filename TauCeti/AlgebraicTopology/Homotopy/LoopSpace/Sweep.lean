/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Suspension
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Chains

/-!
# The sweep of a family of Moore paths

Let `f : A → P_b X` be a continuous family of Moore paths from `b`. Its **sweep**
(`TauCeti.MoorePathFrom.sweep`) is the map

`I × A → X`,  `(t, a) ↦ f a (t · length (f a))`,

which runs along the path `f a` as `t` goes from `0` to `1`. The interval is read as the lifted
one-dimensional cube `ULift (I^(Fin 1))`, the ambient space of the cube pair of dimension one, so
that its identity cube is `TauCeti.upCube 1`.

The homology suspension of the based path fibration is computed by sweeps
(`TauCeti.MoorePathFrom.isCubicalRepresentative_cubicalHomologySuspension`): read through the end
point, the cone on a chain of `P_b X` along the truncation contraction is the chain of its sweeps
(`TauCeti.MoorePathFrom.endpoint_cone_apply`). This file makes that statement global on chains of
the parameter space: for a chain `z` of `A`, the end points of the cone on the push-forward of `z`
are the push-forward along the sweep of the cross product of the identity cube of the interval
with `z`, reindexed along `1 + q = q + 1` (`TauCeti.MoorePathFrom.sweepChain`,
`TauCeti.MoorePathFrom.map_endpoint_cone_map_eq_sweepChain`). The cone puts the new coordinate
first, as the cross product with a factor of dimension one on the left does, so no sign appears.

So the suspension of the class of a cycle of loops pushed forward from `A` is minus the class of
its swept cross product, a chain of `X` built from `A` and the interval alone
(`TauCeti.MoorePathFrom.isCubicalRepresentative_sweepChain_neg_cubicalHomologySuspension`). This
is how the suspension of the evaluated chain of a space of trajectories is compared with the
fundamental class of the space the trajectories sweep out.

## Main definitions

* `TauCeti.MoorePathFrom.sweep f`: the sweep `I × A → X` of a family `f` of Moore paths. It
  starts at `b` and ends at the end points of the paths (`TauCeti.MoorePathFrom.sweep_apply_zero`,
  `TauCeti.MoorePathFrom.sweep_apply_one`), so a family of loops is swept from `b` to `b`.
* `TauCeti.MoorePathFrom.sweepChain k f q`: the swept cross product `z ↦ (sweep f)_*([I] × z)` on
  chains of `A`.

## Main results

* `TauCeti.MoorePathFrom.map_endpoint_cone_map_eq_sweepChain`: the end points of the cone on a
  pushed-forward chain are its swept cross product.
* `TauCeti.MoorePathFrom.isCubicalRepresentative_sweepChain_neg_cubicalHomologySuspension`: the
  swept cross product of a pushed-forward cycle of loops represents minus its suspension.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  Chapter IV.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval Topology

universe u

namespace TauCeti

namespace MoorePathFrom

variable {X : Type u} [TopologicalSpace X] {b : X} {A : Type u} [TopologicalSpace A]

/-- **The sweep of a family of Moore paths** `f : A → P_b X`: at `(t, a)` it is the point of the
path `f a` at the time `t · length (f a)`, the interval being read as the lifted one-cube. -/
def sweep (f : C(A, MoorePathFrom X b)) : C(ULift.{u} (I^(Fin 1)) × A, X) where
  toFun q := (f q.2).toMoorePath
    (unitInterval.toNNReal (q.1.down 0) * (f q.2).toMoorePath.length)
  continuous_toFun := by
    have h₁ : Continuous fun q : ULift.{u} (I^(Fin 1)) × A ↦ (f q.2).toMoorePath :=
      continuous_toMoorePath.comp (f.continuous.comp continuous_snd)
    have h₂ : Continuous fun q : ULift.{u} (I^(Fin 1)) × A ↦
        unitInterval.toNNReal (q.1.down 0) * (f q.2).toMoorePath.length := by
      have := MoorePath.continuous_length.comp h₁
      fun_prop
    exact MoorePath.continuous_eval.comp (h₁.prodMk h₂)

@[simp]
theorem sweep_apply (f : C(A, MoorePathFrom X b)) (y : ULift.{u} (I^(Fin 1))) (a : A) :
    sweep f (y, a) =
      (f a).toMoorePath (unitInterval.toNNReal (y.down 0) * (f a).toMoorePath.length) :=
  (rfl)

/-- At the start of the interval, the sweep is at the base point `b` of the paths. -/
theorem sweep_apply_zero (f : C(A, MoorePathFrom X b)) (a : A) : sweep f (⟨0⟩, a) = b := by
  simp only [sweep_apply, Pi.zero_apply, unitInterval.toNNReal_zero, zero_mul]
  exact ((f a).toMoorePath.source_def.symm).trans (f a).source

/-- At the end of the interval, the sweep is at the end point of the path. -/
theorem sweep_apply_one (f : C(A, MoorePathFrom X b)) (a : A) :
    sweep f (⟨1⟩, a) = endpoint X b (f a) := by
  simp only [sweep_apply, Pi.one_apply, unitInterval.toNNReal_one, one_mul]
  exact ((f a).toMoorePath.target_def.symm).trans (endpoint_apply (f a)).symm

/-- The sweep of a family of loops ends at the base point `b`, as it starts. -/
theorem sweep_toMoorePathFrom_comp_apply_one (g : C(A, MooreLoopSpace X b)) (a : A) :
    sweep (MooreLoopSpace.toMoorePathFrom.comp g) (⟨1⟩, a) = b := by
  rw [sweep_apply_one, ContinuousMap.comp_apply, MooreLoopSpace.endpoint_toMoorePathFrom]

/-- On a cube, the end points of the cone along the truncation contraction are the sweep of the
cross product with the identity cube of the interval, reindexed along `1 + q = q + 1`. -/
private theorem endpoint_comp_cone_comp_eq_cast_sweep_comp_crossProduct
    (f : C(A, MoorePathFrom X b)) {q : ℕ} (c : SingularCube A q) :
    (endpoint X b).comp (SingularCube.cone truncateHomotopy (f.comp c)) =
      SingularCube.cast (add_comm 1 q)
        ((sweep f).comp (SingularCube.crossProduct (upCube.{u} 1) c)) := by
  ext d
  -- The first coordinate is the cone coordinate and the others are the coordinates of `c`.
  have h₀ : (d ∘ Fin.cast (add_comm 1 q)) (Fin.castAdd q (0 : Fin 1)) = d 0 :=
    congrArg d (Fin.ext rfl)
  have h₁ : (fun j : Fin q ↦ (d ∘ Fin.cast (add_comm 1 q)) (Fin.natAdd 1 j)) = Fin.tail d :=
    funext fun j ↦ congrArg d (Fin.ext (by simp))
  simp only [ContinuousMap.comp_apply, endpoint_cone_apply, SingularCube.cast_apply,
    SingularCube.crossProduct_apply, sweep_apply, h₁, upCube, ContinuousMap.coe_mk, h₀]

variable (k : Type u) [CommRing k]

/-- **The swept cross product** of a family `f : A → P_b X` of Moore paths, on chains of `A`: the
push-forward along the sweep of `f` of the cross product `[I] × z` of the identity cube of the
interval with a chain `z` of dimension `q`, reindexed along `1 + q = q + 1`. -/
def sweepChain (f : C(A, MoorePathFrom X b)) (q : ℕ) :
    NormalizedCubicalChain A k q →ₗ[k] NormalizedCubicalChain X k (q + 1) :=
  NormalizedCubicalChain.cast k (add_comm 1 q) ∘ₗ NormalizedCubicalChain.map k (sweep f) (1 + q) ∘ₗ
    NormalizedCubicalChain.crossProduct _ A k 1 q (NormalizedCubicalChain.ofCube _ k (upCube.{u} 1))

/-- The swept cross product of `z` is the push-forward along the sweep of `[I] × z`, reindexed. -/
theorem sweepChain_apply (f : C(A, MoorePathFrom X b)) {q : ℕ} (z : NormalizedCubicalChain A k q) :
    sweepChain k f q z =
      NormalizedCubicalChain.cast k (add_comm 1 q)
        (NormalizedCubicalChain.map k (sweep f) (1 + q)
          (NormalizedCubicalChain.crossProduct _ A k 1 q
            (NormalizedCubicalChain.ofCube _ k (upCube.{u} 1)) z)) :=
  (rfl)

/-- On a cube `c`, the swept cross product is the class of the cube
`(t, d) ↦ f (c d) (t · length (f (c d)))`, the end points of the cone on `f ∘ c`. -/
@[simp]
theorem sweepChain_ofCube (f : C(A, MoorePathFrom X b)) {q : ℕ} (c : SingularCube A q) :
    sweepChain k f q (NormalizedCubicalChain.ofCube A k c) =
      NormalizedCubicalChain.ofCube X k
        ((endpoint X b).comp (SingularCube.cone truncateHomotopy (f.comp c))) := by
  rw [sweepChain_apply, NormalizedCubicalChain.crossProduct_ofCube,
    NormalizedCubicalChain.map_ofCube, NormalizedCubicalChain.cast_ofCube,
    endpoint_comp_cone_comp_eq_cast_sweep_comp_crossProduct]

/-- **The end points of the cone on a pushed-forward chain are its swept cross product.** For a
family `f : A → P_b X` of Moore paths and a chain `z` of `A` of dimension `q`, the end points of the
cone on `f_* z` along the truncation contraction of `P_b X` are the push-forward along the sweep of
`f` of the cross product `[I] × z` of the identity cube of the interval with `z`. -/
theorem map_endpoint_cone_map_eq_sweepChain (f : C(A, MoorePathFrom X b)) {q : ℕ}
    (z : NormalizedCubicalChain A k q) :
    NormalizedCubicalChain.map k (endpoint X b) (q + 1)
        (NormalizedCubicalChain.cone k truncateHomotopy q (NormalizedCubicalChain.map k f q z)) =
      sweepChain k f q z := by
  induction z using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, ha, ha']
  | smul r a ha => simp only [map_smul, ha]
  | ofCube c =>
    rw [sweepChain_ofCube, NormalizedCubicalChain.map_ofCube, NormalizedCubicalChain.cone_ofCube,
      NormalizedCubicalChain.map_ofCube]

/-- **The swept cross product of a pushed-forward cycle of loops represents minus its suspension.**
For a family `g : A → Ω_b X` of Moore loops and a chain `z` of `A` of dimension `q + 1` whose
push-forward is a cycle `w` of the loops, the swept cross product of `z` for the corresponding
family of paths represents minus the homology suspension of the class of `w` in
`H_{q+2}(X, {b})`. -/
theorem isCubicalRepresentative_sweepChain_neg_cubicalHomologySuspension
    (g : C(A, MooreLoopSpace X b)) {q : ℕ} (z : NormalizedCubicalChain A k (q + 1))
    (w : ((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).cycles (q + 1))
    (hw : (((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).iCycles
      (q + 1)).hom w = NormalizedCubicalChain.map k g (q + 1) z) :
    (TopPair.ofSubset ({b} : Set (TopCat.of X))).IsCubicalRepresentative k
      (sweepChain k (MooreLoopSpace.toMoorePathFrom.comp g) (q + 1) z)
      (-(cubicalHomologySuspension X b k q).hom
        ((((normalizedCubicalChainComplex k).obj (TopCat.of (MooreLoopSpace X b))).homologyπ
          (q + 1)).hom w)) := by
  have h := isCubicalRepresentative_cubicalHomologySuspension w
  rw [hw, ← LinearMap.comp_apply (NormalizedCubicalChain.map k _ (q + 1)),
    ← NormalizedCubicalChain.map_comp, map_endpoint_cone_map_eq_sweepChain] at h
  -- The two negations live on the chains and on the term of the chain complex.
  refine (Iff.of_eq (congrArg
    (TopPair.IsCubicalRepresentative k (TopPair.ofSubset ({b} : Set (TopCat.of X))) · _)
    (neg_neg (sweepChain k (MooreLoopSpace.toMoorePathFrom.comp g) (q + 1) z)))).1 h.neg

end MoorePathFrom

end TauCeti
