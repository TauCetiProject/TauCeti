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
the right action of the class of `x` on the homology of `F'`. This file computes `H₀(F')` and
`H₁(F')`, with their generators the class of a point `x₀` and the class of `x₀ · x`.

Let `x₀` be a point of `F'`. Its orbit map `Ω_b S² → F'`, `ω ↦ x₀ · ω`
(`TauCeti.MooreReplacement.Fiber.orbitMap`), is `2`-connected, since `S³` is `2`-connected
(`TauCeti.MooreReplacement.Fiber.isNConnected_orbitMap`), so it induces isomorphisms on homology in
degrees `0` and `1` (`TauCeti.MooreReplacement.Fiber.isIso_homologyMap_orbitMap`). In degree `0`,
`H₀(Ω_b S²)` is free of rank one on the class of the constant loop, since `S²` is simply connected
(`TauCeti.bijective_smul_one_loopHomologyZero`), and the orbit map sends this class to the class
of the `0`-cube at `x₀` (`TauCeti.MooreReplacement.Fiber.homologyMap_orbitMap_one`). In degree `1`,
`H₁(Ω_b S²)` is free of rank one on `[x]` (`TauCeti.bijective_smul_homologyπ_sphereAttachingCycle`),
and the orbit map sends `[x]` to the class of `x₀ · x`, the action of `x` on the `0`-cube at `x₀`
(`TauCeti.MooreReplacement.Fiber.homologyMap_orbitMap_homologyπ`). Hence, with coefficients in any
commutative ring `k`:

* `H₀(F'; k)` is free of rank one on the class `[x₀]` of the point `x₀`
  (`TauCeti.bijective_smul_homologyπ_point_hopfSphere2`);
* `H₁(F'; k)` is free of rank one on the class `[x₀ · x]`
  (`TauCeti.bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2`).

So the action of the attaching cycle sends the generator `[x₀]` of `H₀(F')` to a generator of
`H₁(F')`. These results are meant as the input of the Wang sequence, which should make the twisted
homology of `S²` with coefficients in the DG local system of the Hopf fibration the homology of
`S³`. That conclusion still needs the identification of the cohomology of the DG module
`TauCeti.fibrationLocalSystem` with the cubical homology of `F'`, and the vanishing of `H_q(F')`
for `q ≥ 2`; neither is proved here.

## Main results

* `TauCeti.bijective_smul_homologyπ_point_hopfSphere2`: `H₀(F')` is free of rank one on the class
  of a point.
* `TauCeti.bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2`: `H₁(F')` is free of rank
  one on the class of the attaching cycle acting on that point.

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

/-- **`H₀` of the fibre of the Hopf fibration is free of rank one on the class of a point.** For a
point `x₀` of the fibre `F'` over the pole of the Moore-path replacement of the Hopf map `S³ → S²`,
`r ↦ r • [x₀]` is a bijection `k ≃ H₀(F'; k)`, where `[x₀]` is the class of the `0`-cube at
`x₀`. -/
theorem bijective_smul_homologyπ_point_hopfSphere2 :
    Function.Bijective fun r : k ↦ r • (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)))).homologyπ 0).hom
        (((normalizedCubicalChainComplex k).obj
          (TopCat.of (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)))).cycles₀Iso.inv
            (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀))) := by
  have : SimplyConnectedSpace Sphere2 :=
    simplyConnectedSpace_sphere_of_lt_finrank (by simp [finrank_euclideanSpace]) 0 zero_le_one
  have := isIso_homologyMap_orbitMap_hopfSphere2 k x₀ (q := 0) (by norm_num)
  have hf := (ConcreteCategory.isIso_iff_bijective _).1 this
  rw [← x₀.homologyMap_orbitMap_one]
  simp_rw [← map_smul]
  exact hf.comp bijective_smul_one_loopHomologyZero

/-- **`H₁` of the fibre of the Hopf fibration is free of rank one on the attaching cycle acting on a
point.** For a point `x₀` of the fibre `F'` over the pole of the Moore-path replacement of the Hopf
map `S³ → S²` and the attaching cycle `x` of the top cell of `S²`, `r ↦ r • [x₀ · x]` is a
bijection `k ≃ H₁(F'; k)`. Here `[x₀ · x]` is the class of any cycle `w` of `F'` whose chain is the
action of `x` on the `0`-cube at `x₀`; the image of `x` under the orbit map `ω ↦ x₀ · ω` is such a
cycle (`TauCeti.MooreReplacement.Fiber.cast_act_ofCube_point_left`). -/
theorem bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2
    (w : ((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)))).cycles 1)
    (hw : (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)))).iCycles 1).hom w =
      NormalizedCubicalChain.cast k (Nat.zero_add 1)
        (NormalizedCubicalChain.act _ (MooreLoopSpace Sphere2 (spherePolePoint h)) k 0 1
          (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀))
          ((((normalizedCubicalChainComplex k).obj
            (TopCat.of (MooreLoopSpace Sphere2 (spherePolePoint h)))).iCycles 1).hom
              (sphereAttachingCycle h k)))) :
    Function.Bijective fun r : k ↦ r • (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)))).homologyπ 1).hom w := by
  have := isIso_homologyMap_orbitMap_hopfSphere2 k x₀ (q := 1) (by norm_num)
  have hf := (ConcreteCategory.isIso_iff_bijective _).1 this
  rw [← x₀.homologyMap_orbitMap_homologyπ _ w hw]
  simp_rw [← map_smul]
  exact hf.comp (bijective_smul_homologyπ_sphereAttachingCycle h k)

end TauCeti
