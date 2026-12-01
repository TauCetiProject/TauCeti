/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Intrinsic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit

/-!
# Heights of central elements and heights on central orbits

Let `G` be a real Lie group with finite-dimensional boundaryless model and Lie algebra `𝔤`, fix
`ν ∈ 𝔤*`, and let `O = G ⧸ G_ν` be its coadjoint orbit with orbit map `μ : O → 𝔤*`, so that the
height of `X ∈ 𝔤` is `f_X = ⟨μ, X⟩`. This file treats the two degenerate ends of the Morse theory
of heights: central elements `X`, and central labels `ν`.

**Central elements.** If `Ad_g Z = Z` for every `g ∈ G`, for instance if `Z` lies in the centre of
`𝔤` and `G` is connected, then `f_Z` is the constant `ν(Z)`
(`Module.Dual.orbitMap_coadjointRepresentation_apply_of_mem_invariants`),
since `(Ad*_g ν)(Z) = ν(Ad_(g⁻¹) Z)`. So central components only add a constant to a height,
`f_(X + Z) = f_X + ν(Z)`
(`Module.Dual.orbitMap_coadjointRepresentation_add_apply_of_mem_invariants`).
The height of a central element, for instance `X = 0`, has the whole orbit as critical set, with
Morse index `0` everywhere; it is always Morse–Bott, and it is Morse exactly when the orbit is
zero-dimensional, that is when `𝔤_ν = 𝔤`
(`Module.Dual.isMorse_orbitMap_coadjointRepresentation_apply_iff_lieAnnihilator_eq_top`).

**Central labels.** The orbit is zero-dimensional exactly when the infinitesimal stabilizer
`𝔤_ν = {ξ | ⁅ξ, ν⁆ = 0}` is all of `𝔤`
(`Module.Dual.subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top`). This holds when `ν` is
fixed by the coadjoint action, for instance `ν = 0`
(`Module.Dual.lieAnnihilator_eq_top_of_mem_invariants`), and then the orbit is a single point. On a
zero-dimensional orbit every height is a Morse function, with Morse index `0` at each point. A
commutative Lie group, such as a torus, has trivial coadjoint action, so all its coadjoint orbits
are points
(`Module.Dual.subsingleton_quotient_stabilizer_coadjointRepresentation_of_isMulCommutative`) and
all its heights are Morse functions of index `0`. These facts about orbits and stabilizers, which
do not involve heights, are in `TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit` and
`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer`; this file proves the Morse
statements.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (ν : Module.Dual ℝ (GroupLieAlgebra I G))

/-! ### Heights of central elements -/

section Central

variable {X Z : GroupLieAlgebra I G}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The height of a central element is constant.** If `Z ∈ 𝔤` is fixed by the adjoint action of
`G`, its height takes the value `ν(Z)` at every point of the coadjoint orbit of `ν`. -/
theorem orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    (coadjointRepresentation ℝ I G).orbitMap ν x Z = ν Z := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [Representation.orbitMap_mk, coadjointRepresentation_apply,
      ← adjointRepresentation_apply (𝕜 := ℝ), (Representation.mem_invariants _ Z).1 hZ]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **Central components add a constant to a height.** If `Z ∈ 𝔤` is fixed by the adjoint action
of `G`, then `f_(X + Z) = f_X + ν(Z)` on the coadjoint orbit of `ν`. -/
theorem orbitMap_coadjointRepresentation_add_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    (coadjointRepresentation ℝ I G).orbitMap ν x (X + Z) =
      (coadjointRepresentation ℝ I G).orbitMap ν x X + ν Z := by
  rw [map_add, ν.orbitMap_coadjointRepresentation_apply_of_mem_invariants hZ]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The height of an element fixed by the adjoint action is the constant function `ν(Z)`. -/
private theorem orbitMap_coadjointRepresentation_apply_eq_const
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) = fun _ ↦ ν Z :=
  funext (ν.orbitMap_coadjointRepresentation_apply_of_mem_invariants hZ)

/-- **The critical set of the height of a central element** is the whole coadjoint orbit. -/
theorem criticalPoints_orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) = Set.univ := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ, criticalPoints_const]

/-- **The Morse index of the height of a central element** is `0` at every point of the coadjoint
orbit. -/
theorem manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) x = 0 := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ, manifoldMorseIndex_const]

/-- **The height of a central element is Morse–Bott**, with the whole coadjoint orbit as its
critical manifold. -/
theorem isMorseBott_orbitMap_coadjointRepresentation_apply_of_mem_invariants
    (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    IsMorseBott 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ]
  exact isMorseBott_const _

end Central

/-! ### Zero-dimensional orbits -/

/-- **The height of a central element is Morse exactly on zero-dimensional orbits.** If `Z ∈ 𝔤`
is fixed by the adjoint action of `G`, its height is a Morse function on the coadjoint orbit of
`ν` exactly when the infinitesimal stabilizer `𝔤_ν` is all of `𝔤`. -/
theorem isMorse_orbitMap_coadjointRepresentation_apply_iff_lieAnnihilator_eq_top
    {Z : GroupLieAlgebra I G} (hZ : Z ∈ (adjointRepresentation ℝ I G).invariants) :
    IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x Z) ↔
      lieAnnihilator ℝ (GroupLieAlgebra I G) ν = ⊤ := by
  rw [ν.orbitMap_coadjointRepresentation_apply_eq_const hZ, isMorse_const_iff,
    subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top]

variable {ν}

/-- **Heights on a zero-dimensional orbit are Morse.** If the infinitesimal stabilizer `𝔤_ν` is
all of `𝔤`, every height is a Morse function on the coadjoint orbit of `ν`. -/
theorem isMorse_orbitMap_coadjointRepresentation_apply_of_lieAnnihilator_eq_top
    (hν : lieAnnihilator ℝ (GroupLieAlgebra I G) ν = ⊤) (X : GroupLieAlgebra I G) :
    IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x X) :=
  have := (subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top ν).2 hν
  isMorse_of_subsingleton

/-- **Heights on a zero-dimensional orbit have Morse index `0`.** If the infinitesimal stabilizer
`𝔤_ν` is all of `𝔤`, every height has Morse index `0` at every point of the coadjoint orbit of
`ν`. -/
theorem manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_of_lieAnnihilator_eq_top
    (hν : lieAnnihilator ℝ (GroupLieAlgebra I G) ν = ⊤) (X : GroupLieAlgebra I G)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun x ↦ (coadjointRepresentation ℝ I G).orbitMap ν x X) x = 0 :=
  have := (subsingleton_quotientModelSpace_iff_lieAnnihilator_eq_top ν).2 hν
  manifoldMorseIndex_eq_zero_of_subsingleton

end Module.Dual
