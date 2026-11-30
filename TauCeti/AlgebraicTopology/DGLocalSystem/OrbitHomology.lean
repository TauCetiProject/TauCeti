/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Action
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
public import TauCeti.Topology.PathSpace.Moore.Replacement.Orbit

/-!
# The action of the loop chains on a point of the fibre of a fibration

Let `p : E → B` be a continuous map and `F'` the fibre over `b` of its Moore-path replacement, whose
normalized cubical chains, acted on by the chains of the Moore loops `Ω_b B`, are the DG local
system of `p` (`TauCeti.fibrationLocalSystem`). This file computes the action of the loop chains on
the `0`-cube at a point `x` of `F'`.

A point acts by its orbit map: the action of a chain `a` of a monoid `G` on the `0`-cube at a point
`y` of a space with a right `G`-action is the push-forward of `a` along `g ↦ y · g`
(`TauCeti.NormalizedCubicalChain.cast_act_ofCube_point_left`). On `F'` this is the orbit map
`Ω_b B → F'`, `ω ↦ x · ω` (`TauCeti.MooreReplacement.Fiber.orbitMap`), so `[x] · a` is the
push-forward of `a` along it (`TauCeti.MooreReplacement.Fiber.cast_act_ofCube_point_left`).

The orbit map is as connected as the total space `E`
(`TauCeti.MooreReplacement.Fiber.isNConnected_orbitMap`). So when `π_k(E, e)` vanishes for every
`k ≤ n`, at the point `e` of `E` under `x`, the orbit map induces isomorphisms on normalized cubical
homology in every degree `q < n`, with coefficients in any commutative ring
(`TauCeti.MooreReplacement.Fiber.isIso_homologyMap_orbitMap`): the action on the class of `x` is an
isomorphism `H_q(Ω_b B) ≅ H_q(F')` in these degrees. For a fibration over a sphere whose total space
is highly connected, such as the Hopf fibration `S³ → S²`, this computes the action of the attaching
class of the top cell of the base on the homology of `F'`, the connecting map of the Wang sequence
of the DG local system.

## Main results

* `TauCeti.NormalizedCubicalChain.cast_act_ofCube_point_left`: a point acts by push-forward along
  its orbit map.
* `TauCeti.MooreReplacement.Fiber.cast_act_ofCube_point_left`: on the fibre of the Moore-path
  replacement, along `TauCeti.MooreReplacement.Fiber.orbitMap`.
* `TauCeti.MooreReplacement.Fiber.isIso_homologyMap_orbitMap`: the orbit map of a point over an
  `n`-connected total space induces isomorphisms on homology below degree `n`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter IV.8.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped Topology

universe u

namespace TauCeti

namespace NormalizedCubicalChain

variable {Y G : Type*} [TopologicalSpace Y] [TopologicalSpace G] [SMul Gᵐᵒᵖ Y]
  [ContinuousSMul Gᵐᵒᵖ Y] {R : Type*} [CommRing R]

/-- **A point acts by its orbit map**: the action of a chain `a` of `G` on the `0`-cube at `y` is
the push-forward of `a` along the orbit map `g ↦ y · g`. -/
theorem cast_act_ofCube_point_left (y : Y) {q : ℕ} (a : NormalizedCubicalChain G R q) :
    cast R (Nat.zero_add q) (act Y G R 0 q (ofCube Y R (SingularCube.point y)) a) =
      map R ((actMap Y G).comp ((ContinuousMap.const G y).prodMk (ContinuousMap.id G))) q a := by
  rw [act_def, ← map_cast, crossProduct_point_left, ← LinearMap.comp_apply (map R (actMap Y G) q),
    ← map_comp]

end NormalizedCubicalChain

namespace MooreReplacement.Fiber

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b : B}
  {R : Type u} [CommRing R]

/-- **The loop chains act on a point of `F'` through its orbit map**: the action of a chain `a` of
the Moore loops on the `0`-cube at `x` is the push-forward of `a` along `ω ↦ x · ω`. -/
theorem cast_act_ofCube_point_left (x : Fiber p b) {q : ℕ}
    (a : NormalizedCubicalChain (MooreLoopSpace B b) R q) :
    NormalizedCubicalChain.cast R (Nat.zero_add q)
        (NormalizedCubicalChain.act (Fiber p b) (MooreLoopSpace B b) R 0 q
          (NormalizedCubicalChain.ofCube (Fiber p b) R (SingularCube.point x)) a) =
      NormalizedCubicalChain.map R (orbitMap x) q a := by
  rw [NormalizedCubicalChain.cast_act_ofCube_point_left]
  congr 2
  exact ContinuousMap.ext fun ω ↦ by simp [actMap_apply]

/-- **The orbit map of a point over an `n`-connected total space is a homology isomorphism below
degree `n`.** If `π_k(E, e)` is trivial for every `k ≤ n`, at the point `e = x.val.point` under `x`,
then the orbit map `Ω_b B → F'`, `ω ↦ x · ω`, induces isomorphisms on normalized cubical homology
`H_q(Ω_b B; R) ≅ H_q(F'; R)` for every `q < n`. -/
theorem isIso_homologyMap_orbitMap (x : Fiber p b) {n q : ℕ}
    (hE : ∀ k ≤ n, Subsingleton (π_ k E x.val.point)) (hq : q < n) :
    IsIso (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex R).map (TopCat.ofHom (orbitMap x))) q) :=
  have := (isNConnected_orbitMap x hE).isIso_singularHomologyMap R hq
  (NatIso.isIso_map_iff (singularCubicalHomologyNatIso R q) (TopCat.ofHom (orbitMap x))).1 this

end MooreReplacement.Fiber

end TauCeti
