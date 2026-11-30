/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.OrbitHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.HomologyZero
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.ComplexProjectiveSpace.Sphere2
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space

/-!
# The attaching class of `S²` acting on the fibre of the Hopf fibration

Let `h : S³ → S²` be the Hopf map (`TauCeti.hopfSphere2`) and `F'` the fibre over the pole `b` of
`S²` of its Moore-path replacement (`TauCeti.MooreReplacement.Fiber`). The normalized cubical
chains of `F'`, acted on by the chains of the Moore loops `Ω_b S²`, are the DG local system of the
Hopf fibration (`TauCeti.fibrationLocalSystem`). Brown's model of `S²` attaches its top cell along
the attaching cycle `x` of `Ω_b S²` (`TauCeti.sphereAttachingCycle`), a `1`-cycle, so the Wang
sequence of the twisted complex with coefficients in this DG local system has, as connecting map,
the right action of the class of `x` on the homology of `F'`. This file computes that action on
`H₀(F')`.

Let `x₀` be a point of `F'`. Its orbit map `Ω_b S² → F'`, `ω ↦ x₀ · ω`
(`TauCeti.MooreReplacement.Fiber.orbitMap`), is `2`-connected, since `S³` is `2`-connected
(`TauCeti.MooreReplacement.Fiber.isNConnected_orbitMap`), so it induces isomorphisms on homology in
degrees `0` and `1` (`TauCeti.MooreReplacement.Fiber.isIso_homologyMap_orbitMap`). In degree `0`,
`H₀(Ω_b S²)` is free of rank one on the class of the constant loop, since `S²` is simply connected
(`TauCeti.loopHomologyZeroAlgEquiv`); its image is the class of the point `x₀`. In degree `1`,
right multiplication by `[x]` is an isomorphism `H₀(Ω_b S²) ≅ H₁(Ω_b S²)`
(`TauCeti.sphereLoopHomologyMulRightEquiv`), so `H₁(Ω_b S²)` is free of rank one on `[x]`; its
image is the class of `x₀ · x`, the action of the attaching cycle on the `0`-cube at `x₀`
(`TauCeti.MooreReplacement.Fiber.cast_act_ofCube_point_left`). Hence, with coefficients in any
commutative ring `k`:

* `H₀(F'; k)` is free of rank one on the class of `x₀`
  (`TauCeti.bijective_smul_homologyMap_orbitMap_hopfSphere2_one`);
* `H₁(F'; k)` is free of rank one on the class of `x₀ · x`
  (`TauCeti.bijective_smul_homologyMap_orbitMap_hopfSphere2_sphereAttachingCycle`).

So the action of the attaching class sends a generator of `H₀(F')` to a generator of `H₁(F')`: it
is an isomorphism `H₀(F') ≅ H₁(F')`. This is the input of the Wang sequence that makes the twisted
homology of `S²` with coefficients in the DG local system of the Hopf fibration the homology of
`S³`, concentrated in degrees `0` and `3`.

## Main results

* `TauCeti.bijective_smul_homologyMap_orbitMap_hopfSphere2_one`: `H₀(F')` is free of rank one on
  the class of a point.
* `TauCeti.bijective_smul_homologyMap_orbitMap_hopfSphere2_sphereAttachingCycle`: `H₁(F')` is free
  of rank one on the class of the attaching cycle acting on that point.

## References

* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and Chapter 7 (the
  fibration theorem).
-/

public section

noncomputable section

open CategoryTheory Metric
open scoped Topology

namespace TauCeti

variable {h : Fintype.card (Fin 3) = 0 + 3} (k : Type) [CommRing k]
  (x₀ : MooreReplacement.Fiber hopfSphere2 (spherePolePoint h))

/-- The total space `S³` of the Hopf fibration is `2`-connected. -/
private theorem subsingleton_homotopyGroup_sphere_complex {j : ℕ} (hj : j ≤ 2)
    (e : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Subsingleton (π_ j (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) e) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := 3) (finrank_real_euclideanSpace_complex 1)
    (by simpa using hj.trans_lt (by norm_num : 2 < 3)) e

/-- The orbit map of a point of the fibre of the Hopf fibration induces isomorphisms on homology in
degrees `0` and `1`. -/
private theorem isIso_homologyMap_orbitMap_hopfSphere2 {q : ℕ} (hq : q < 2) :
    IsIso (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex k).map (TopCat.ofHom (x₀.orbitMap))) q) :=
  x₀.isIso_homologyMap_orbitMap (fun _ hj ↦ subsingleton_homotopyGroup_sphere_complex hj _) hq

/-- `H₀(Ω_b S²; k)` is free of rank one on the class of the constant loop. -/
private theorem bijective_smul_one_loopHomologyZero :
    Function.Bijective fun r : k ↦ r • (1 : loopHomologyZero Sphere2 (spherePolePoint h) k) := by
  have : SimplyConnectedSpace Sphere2 :=
    simplyConnectedSpace_sphere_of_lt_finrank (by simp [finrank_euclideanSpace]) 0 zero_le_one
  -- `H₀(Ω_b S²) ≃ k[π₁(S², b)] ≃ (π₁(S², b) →₀ k) ≃ k`, sending the unit to `1`.
  let e := (loopHomologyZeroAlgEquiv Sphere2 (spherePolePoint h) k).toLinearEquiv ≪≫ₗ
    MonoidAlgebra.coeffLinearEquiv k ≪≫ₗ Finsupp.uniqueLinearEquiv k k (1 : FundamentalGroup _ _)
  have he : (fun r : k ↦ r • (1 : loopHomologyZero Sphere2 (spherePolePoint h) k)) = e.symm := by
    ext r
    rw [LinearEquiv.eq_symm_apply, map_smul]
    simp [e, MonoidAlgebra.one_def]
  rw [he]
  exact e.symm.bijective

/-- **`H₀` of the fibre of the Hopf fibration is free of rank one on the class of a point.** For a
point `x₀` of the fibre `F'` over the pole of the Moore-path replacement of the Hopf map `S³ → S²`,
`r ↦ r • [x₀]` is a bijection `k ≃ H₀(F'; k)`, where `[x₀]`, the image of the class of the constant
loop under the orbit map `ω ↦ x₀ · ω`, is the class of the `0`-cube at `x₀`. -/
theorem bijective_smul_homologyMap_orbitMap_hopfSphere2_one :
    Function.Bijective fun r : k ↦ r • (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex k).map (TopCat.ofHom x₀.orbitMap)) 0).hom
        (1 : loopHomologyZero Sphere2 (spherePolePoint h) k) := by
  have := isIso_homologyMap_orbitMap_hopfSphere2 k x₀ (q := 0) (by norm_num)
  have hf := (ConcreteCategory.isIso_iff_bijective _).1 this
  simp_rw [← map_smul]
  exact hf.comp (bijective_smul_one_loopHomologyZero k)

/-- **`H₁` of the fibre of the Hopf fibration is free of rank one on the attaching cycle acting on a
point.** For a point `x₀` of the fibre `F'` over the pole of the Moore-path replacement of the Hopf
map `S³ → S²` and the attaching cycle `x` of the top cell of `S²`, `r ↦ r • [x₀ · x]` is a
bijection `k ≃ H₁(F'; k)`. Here the class `[x₀ · x]` is the image of `[x]` under the orbit map
`ω ↦ x₀ · ω`, whose push-forward of `x` is the action of `x` on the `0`-cube at `x₀`
(`TauCeti.MooreReplacement.Fiber.cast_act_ofCube_point_left`). Together with
`TauCeti.bijective_smul_homologyMap_orbitMap_hopfSphere2_one`, the right action of the attaching
class is an isomorphism `H₀(F'; k) ≅ H₁(F'; k)`. -/
theorem bijective_smul_homologyMap_orbitMap_hopfSphere2_sphereAttachingCycle :
    Function.Bijective fun r : k ↦ r • (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex k).map (TopCat.ofHom x₀.orbitMap)) 1).hom
        ((((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreLoopSpace Sphere2 (spherePolePoint h)))).homologyπ 1).hom
            (sphereAttachingCycle h k)) := by
  have := isIso_homologyMap_orbitMap_hopfSphere2 k x₀ (q := 1) (by norm_num)
  have hf := (ConcreteCategory.isIso_iff_bijective _).1 this
  simp_rw [← map_smul]
  refine hf.comp ?_
  -- Right multiplication by the attaching class sends the class of the constant loop to `[x]`.
  let K := (normalizedCubicalChainComplex k).obj
    (TopCat.of (MooreLoopSpace Sphere2 (spherePolePoint h)))
  have hone : (K.homologyπ 0).hom (K.cycles₀Iso.inv
      (NormalizedCubicalChain.one (MooreLoopSpace Sphere2 (spherePolePoint h)) k)) = 1 :=
    (loopHomologyZeroπ_apply _).symm.trans loopHomologyZeroπ_one
  have hx := sphereLoopHomologyMulRightEquiv_homologyπ h k 0 (K.cycles₀Iso.inv
      (NormalizedCubicalChain.one (MooreLoopSpace Sphere2 (spherePolePoint h)) k))
    (sphereAttachingCycle h k) (by
      have h1 : (K.iCycles 0).hom (K.cycles₀Iso.inv
          (NormalizedCubicalChain.one (MooreLoopSpace Sphere2 (spherePolePoint h)) k)) =
          NormalizedCubicalChain.one (MooreLoopSpace Sphere2 (spherePolePoint h)) k :=
        -- `cycles₀Iso` is `iCycles 0`, as an isomorphism.
        Iso.inv_hom_id_apply K.cycles₀Iso _
      rw [h1]
      let X := (K.iCycles (0 + 1)).hom (sphereAttachingCycle h k)
      let Y := NormalizedCubicalChain.mul (MooreLoopSpace Sphere2 (spherePolePoint h)) k 0 (0 + 1)
        (NormalizedCubicalChain.one (MooreLoopSpace Sphere2 (spherePolePoint h)) k) X
      -- The degrees `0 + (0 + 1)` and `0 + 1` agree, so the reindexing in the unit law is the
      -- identity.
      have hY : NormalizedCubicalChain.cast k (Nat.zero_add (0 + 1)) Y = Y :=
        NormalizedCubicalChain.cast_rfl k Y
      exact (NormalizedCubicalChain.one_mul X).symm.trans hY)
  rw [hone] at hx
  have he : (fun r : k ↦ r • (K.homologyπ 1).hom (sphereAttachingCycle h k)) =
      (sphereLoopHomologyMulRightEquiv h k 0) ∘ fun r ↦ r • (1 : loopHomologyZero Sphere2
        (spherePolePoint h) k) := by
    ext r
    rw [Function.comp_apply, map_smul, hx]
  rw [he]
  exact (sphereLoopHomologyMulRightEquiv h k 0).bijective.comp
    (bijective_smul_one_loopHomologyZero k)

end TauCeti
