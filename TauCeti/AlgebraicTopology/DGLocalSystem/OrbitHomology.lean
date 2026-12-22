/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Action
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.HomologyZero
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
`Ω_b B → F'`, `ω ↦ x · ω` (`TauCeti.MooreReplacement.Fiber.orbitMap`), so the orbit map sends a
cycle `z` to the cycle `[x] · z` (`TauCeti.MooreReplacement.Fiber.iCycles_cyclesMap_orbitMap`). On
homology, the orbit map therefore sends the class of a cycle `z` to the class `[x] · [z]` of the
cycle `[x] · z` (`TauCeti.MooreReplacement.Fiber.homologyMap_orbitMap_homologyπ`), and the unit of
`H₀(Ω_b B)` to the class of the point `x`
(`TauCeti.MooreReplacement.Fiber.homologyMap_orbitMap_one`).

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

* `TauCeti.MooreReplacement.Fiber.iCycles_cyclesMap_orbitMap`: the orbit map
  `TauCeti.MooreReplacement.Fiber.orbitMap` of a point of the fibre of the Moore-path replacement
  sends a cycle `z` to the cycle `[x] · z`.
* `TauCeti.MooreReplacement.Fiber.homologyMap_orbitMap_homologyπ`,
  `TauCeti.MooreReplacement.Fiber.homologyMap_orbitMap_one`: on homology, the orbit map is the
  action on the class of the point.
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

namespace MooreReplacement.Fiber

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b : B}
  {R : Type u} [CommRing R]

/-- **The orbit map on cycles is the action on the point.** For a `q`-cycle `z` of the Moore loops,
the chain of the image of `z` under the orbit map `ω ↦ x · ω` is the action of `z` on the
`0`-cube at `x`. -/
theorem iCycles_cyclesMap_orbitMap (x : Fiber p b) {q : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace B b))).cycles q) :
    (((normalizedCubicalChainComplex R).obj (TopCat.of (Fiber p b))).iCycles q).hom
        ((HomologicalComplex.cyclesMap
          ((normalizedCubicalChainComplex R).map (TopCat.ofHom (orbitMap x))) q).hom z) =
      NormalizedCubicalChain.cast R (Nat.zero_add q)
        (NormalizedCubicalChain.act (Fiber p b) (MooreLoopSpace B b) R 0 q
          (NormalizedCubicalChain.ofCube (Fiber p b) R (SingularCube.point x))
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace B b))).iCycles
            q).hom z)) :=
  (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ q) z).trans
    (NormalizedCubicalChain.cast_act_ofCube_point_left x _ (orbitMap x)
      fun ω ↦ by rw [orbitMap_apply, op_smul_eq_act]).symm

/-- **The orbit map on homology is the action on the class of the point.** For a `q`-cycle `z` of
the Moore loops, the orbit map `ω ↦ x · ω` sends the class of `z` to the class of `[x] · z`, given
as any cycle `w` of `F'` whose chain is the action of `z` on the `0`-cube at `x`. -/
theorem homologyMap_orbitMap_homologyπ (x : Fiber p b) {q : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace B b))).cycles q)
    (w : ((normalizedCubicalChainComplex R).obj (TopCat.of (Fiber p b))).cycles q)
    (hw : (((normalizedCubicalChainComplex R).obj (TopCat.of (Fiber p b))).iCycles q).hom w =
      NormalizedCubicalChain.cast R (Nat.zero_add q)
        (NormalizedCubicalChain.act (Fiber p b) (MooreLoopSpace B b) R 0 q
          (NormalizedCubicalChain.ofCube (Fiber p b) R (SingularCube.point x))
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace B b))).iCycles
            q).hom z))) :
    (HomologicalComplex.homologyMap
        ((normalizedCubicalChainComplex R).map (TopCat.ofHom (orbitMap x))) q).hom
        ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace B b))).homologyπ
          q).hom z) =
      (((normalizedCubicalChainComplex R).obj (TopCat.of (Fiber p b))).homologyπ q).hom w := by
  let φ := (normalizedCubicalChainComplex R).map (TopCat.ofHom (orbitMap x))
  -- The cycle map sends `z` to `w`, since both have the chain `[x] · z`.
  have hz : (HomologicalComplex.cyclesMap φ q).hom z = w :=
    (ModuleCat.mono_iff_injective (HomologicalComplex.iCycles _ q)).1 inferInstance
      ((iCycles_cyclesMap_orbitMap x z).trans hw.symm)
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply, hz]

/-- **The orbit map sends the unit to the class of the point.** In degree `0`, the orbit map
`ω ↦ x · ω` sends the unit of `H₀(Ω_b B; R)`, the class of the constant loop, to the class of the
`0`-cube at `x`. -/
theorem homologyMap_orbitMap_one (x : Fiber p b) :
    (HomologicalComplex.homologyMap
        ((normalizedCubicalChainComplex R).map (TopCat.ofHom (orbitMap x))) 0).hom
        (1 : loopHomologyZero B b R) =
      (((normalizedCubicalChainComplex R).obj (TopCat.of (Fiber p b))).homologyπ 0).hom
        (((normalizedCubicalChainComplex R).obj (TopCat.of (Fiber p b))).cycles₀Iso.inv
          (NormalizedCubicalChain.ofCube (Fiber p b) R (SingularCube.point x))) := by
  rw [← loopHomologyZeroπ_one, loopHomologyZeroπ_apply]
  refine homologyMap_orbitMap_homologyπ x _ _
    ((ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply _ _).trans ?_)
  -- The unit is the `0`-cube at the constant loop, which acts trivially on the `0`-cube at `x`.
  rw [NormalizedCubicalChain.cast_rfl, ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply
      ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace B b)))
      (NormalizedCubicalChain.one (MooreLoopSpace B b) R),
    NormalizedCubicalChain.one_def, NormalizedCubicalChain.act_ofCube_point, op_one, one_smul]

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
