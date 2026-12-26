/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.OrbitHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Cohomology
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.HomologyZero
public import TauCeti.Topology.ComplexProjectiveSpace.Sphere2
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact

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
`H₁(F')`. Read in the DG local system `C_*(F')`, whose cohomology in degree `-n` is `H_n(F')`
(`TauCeti.cubicalChainModuleCohomologyEquiv`), this says that every element of degree `0` is a
multiple of the point `x₀` up to a boundary, and every cycle of degree `-1` a multiple of `x₀ · x`
(`TauCeti.exists_smul_point_add_eq_hopfSphere2`,
`TauCeti.exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2`), and that no nonzero
multiple of either is a boundary (`TauCeti.eq_zero_of_smul_point_mem_range_hopfSphere2`,
`TauCeti.eq_zero_of_smul_op_sphereAttachingChain_smul_point_mem_range_hopfSphere2`).

These results are the input of the Wang sequence which, together with the vanishing of `H_q(F')`
for `q ≥ 2` (`TauCeti.fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot`), makes the
twisted homology of `S²` with coefficients in the DG local system of the Hopf fibration the
homology of `S³` (`TauCeti.isZero_sphereCellCocycle_hopfSphere2_homology`), and likewise its DG
Morse homology; see `TauCeti.Geometry.Manifold.Morse.DG.Sphere.Hopf.Basic`.

## Main results

* `TauCeti.bijective_smul_homologyπ_point_hopfSphere2`: `H₀(F')` is free of rank one on the class
  of a point.
* `TauCeti.bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2`: `H₁(F')` is free of rank
  one on the class of the attaching cycle acting on that point.
* `TauCeti.exists_smul_point_add_eq_hopfSphere2`,
  `TauCeti.eq_zero_of_smul_point_mem_range_hopfSphere2`: the elements of degree `0` of `C_*(F')`
  are the multiples of the point up to boundaries, and only the zero multiple is a boundary.
* `TauCeti.exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2`,
  `TauCeti.eq_zero_of_smul_op_sphereAttachingChain_smul_point_mem_range_hopfSphere2`: the same in
  degree `-1` for the attaching cycle acting on the point.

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

open CategoryTheory

namespace TauCeti

variable {h : Fintype.card (Fin 3) = 0 + 3} (k : Type) [CommRing k]
  (x₀ : MooreReplacement.Fiber hopfSphere2 (spherePolePoint h))

/-- The orbit map of a point of the fibre of the Hopf fibration induces isomorphisms on homology in
degrees `0` and `1`. -/
private theorem isIso_homologyMap_orbitMap_hopfSphere2 {q : ℕ} (hq : q < 2) :
    IsIso (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex k).map (TopCat.ofHom (x₀.orbitMap))) q) :=
  -- The total space `S³` of the Hopf fibration is `2`-connected.
  x₀.isIso_homologyMap_orbitMap (fun _ hj ↦ ComplexProjectiveSpace.subsingleton_homotopyGroup_sphere
    (n := 1) (by simpa using hj.trans_lt (by norm_num : 2 < 3)) _) hq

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
action of `x` on the `0`-cube at `x₀`; the image of `x` under the cycle map of the orbit map
`ω ↦ x₀ · ω` is such a cycle (`TauCeti.MooreReplacement.Fiber.iCycles_cyclesMap_orbitMap`). -/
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
  exact hf.comp (by simpa only [map_smul] using bijective_smul_homologyπ_sphereAttachingCycle h k)

/-! ### Cycles of the DG local system in degrees `0` and `-1` -/

/-- The fibre `F'` over the pole of the Moore-path replacement of the Hopf map. -/
local notation "F'" => MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)

/-- The Moore loops of `S²` at the pole. -/
local notation "Ω" => MooreLoopSpace Sphere2 (spherePolePoint h)

/-- The point `x₀`, as an element of degree `0` of the DG local system `C_*(F')`. -/
local notation "α₀" => cubicalChainModuleLof F' Ω k 0
  (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀))

/-- The point `x₀` is the `0`-cycle it defines. This is
`ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply` with `iCycles` applied through the coercion
of morphisms, the form of the conclusion of `TauCeti.exists_smul_cubicalChainModuleLof_add_eq`. -/
private theorem iCycles_cycles₀Iso_inv_point :
    ((normalizedCubicalChainComplex k).obj (TopCat.of F')).iCycles 0
        (((normalizedCubicalChainComplex k).obj (TopCat.of F')).cycles₀Iso.inv.hom
          (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀))) =
      NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀) :=
  ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply _ _

/-- The attaching cycle acting on the point `x₀` is the image of the attaching cycle under the
orbit map of `x₀`. -/
private theorem op_sphereAttachingChain_smul_point_eq :
    MulOpposite.op (sphereAttachingChain h k) • α₀ =
      cubicalChainModuleLof F' Ω k 1
        (((normalizedCubicalChainComplex k).obj (TopCat.of F')).iCycles 1
          ((HomologicalComplex.cyclesMap ((normalizedCubicalChainComplex k).map
            (TopCat.ofHom x₀.orbitMap)) 1).hom (sphereAttachingCycle h k))) := by
  rw [sphereAttachingChain_def]
  exact (op_lof_smul_cubicalChainModuleLof (G := Ω) _ _).trans <|
    (cubicalChainModuleLof_cast (Nat.zero_add 1) _).symm.trans
      (congrArg _ (x₀.iCycles_cyclesMap_orbitMap (sphereAttachingCycle h k)).symm)

/-- **The elements of degree `0` of the DG local system of the Hopf fibration are multiples of a
point up to boundaries.** Every element `α` of degree `0` of `C_*(F')` is `r x₀ + d e`. -/
theorem exists_smul_point_add_eq_hopfSphere2 {α : cubicalChainModule F' Ω k}
    (hα : α ∈ cubicalChainModuleGrading F' Ω k 0) :
    ∃ (r : k) (e : cubicalChainModule F' Ω k),
      r • α₀ + cubicalChainModuleDifferential F' Ω k e = α := by
  obtain ⟨c, rfl⟩ := exists_cubicalChainModuleLof_eq hα 0 (by simp)
  have := exists_smul_cubicalChainModuleLof_add_eq (G := Ω) _
    (bijective_smul_homologyπ_point_hopfSphere2 k x₀).2 (cubicalChainModuleLof_mem c)
    (cubicalChainModuleDifferential_lof_zero c)
  rwa [iCycles_cycles₀Iso_inv_point] at this

/-- **No nonzero multiple of a point is a boundary** in the DG local system of the Hopf fibration:
if `r x₀` is a boundary of `C_*(F')`, then `r = 0`. -/
theorem eq_zero_of_smul_point_mem_range_hopfSphere2 {r : k}
    (hr : r • α₀ ∈ LinearMap.range (cubicalChainModuleDifferential F' Ω k)) : r = 0 :=
  eq_zero_of_smul_cubicalChainModuleLof_mem_range (G := Ω) _
    (bijective_smul_homologyπ_point_hopfSphere2 k x₀).1
    (by rwa [iCycles_cycles₀Iso_inv_point])

/-- **The cycles of degree `-1` of the DG local system of the Hopf fibration are multiples of the
attaching cycle acting on a point, up to boundaries.** Every cycle `α` of degree `-1` of `C_*(F')`
is `r (x₀ · x) + d e`, where `x` is the attaching cycle of the top cell of `S²`. -/
theorem exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2
    {α : cubicalChainModule F' Ω k} (hα : α ∈ cubicalChainModuleGrading F' Ω k (-1))
    (hdα : cubicalChainModuleDifferential F' Ω k α = 0) :
    ∃ (r : k) (e : cubicalChainModule F' Ω k),
      r • MulOpposite.op (sphereAttachingChain h k) • α₀ +
        cubicalChainModuleDifferential F' Ω k e = α := by
  rw [op_sphereAttachingChain_smul_point_eq]
  exact exists_smul_cubicalChainModuleLof_add_eq _
    (bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2 k x₀ _
      (x₀.iCycles_cyclesMap_orbitMap _)).2 (by simpa using hα) hdα

/-- **No nonzero multiple of the attaching cycle acting on a point is a boundary** in the DG local
system of the Hopf fibration: if `r (x₀ · x)` is a boundary of `C_*(F')`, then `r = 0`. -/
theorem eq_zero_of_smul_op_sphereAttachingChain_smul_point_mem_range_hopfSphere2 {r : k}
    (hr : r • MulOpposite.op (sphereAttachingChain h k) • α₀ ∈
      LinearMap.range (cubicalChainModuleDifferential F' Ω k)) : r = 0 := by
  rw [op_sphereAttachingChain_smul_point_eq] at hr
  exact eq_zero_of_smul_cubicalChainModuleLof_mem_range _
    (bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2 k x₀ _
      (x₀.iCycles_cyclesMap_orbitMap _)).1 hr

end TauCeti
