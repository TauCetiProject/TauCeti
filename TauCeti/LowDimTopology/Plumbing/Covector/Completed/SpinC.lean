/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Plumbing.Covector.Completed

/-!
# The completed lattice complex splits over the spin^c structures

Let `P` be a plumbing graph. The completed lattice complex on characteristic covectors
(`TauCeti.PlumbingGraph.completedCovectorDifferential`) has as chains the arbitrary functions
from the generators `[K, E]` to `𝔽₂⟦U⟧`. The characteristic covectors `K` modulo `2 A (V → ℤ)`
form the characteristic orbits `TauCeti.PlumbingGraph.characteristicOrbits`, which for a
negative-definite plumbing index the (torsion) spin^c structures of the boundary three-manifold.
Zemke's comparison of lattice homology with Heegaard Floer homology identifies the two theories
one spin^c structure at a time, so it needs the completed lattice complex and its homology as a
product of one summand for each orbit. This file constructs that splitting.

* **The differential preserves the orbits.** A generator `D` occurs in the differential of a
  generator `C` only when the covectors of `C` and `D` lie in the same orbit
  (`characteristicOrbit_covector_eq_of_covectorDifferentialOnGenerator_apply_ne_zero`
  in the namespace `TauCeti.PlumbingGraph`): the faces of `[K, E]` are `[K, E ∖ v]` and
  `[K + 2 v*, E ∖ v]`.
* **The summand of an orbit.** The completed chains of the orbit `o` are the arbitrary functions
  from the generators whose covector lies in `o` to `𝔽₂⟦U⟧`
  (`TauCeti.PlumbingGraph.CompletedCovectorOrbitChain`), with the restricted differential
  (`TauCeti.PlumbingGraph.completedCovectorOrbitDifferential`), whose components are the same
  finite sums as those of the completed differential
  (`TauCeti.PlumbingGraph.completedCovectorOrbitDifferential_apply`). It squares to zero
  (`TauCeti.PlumbingGraph.completedCovectorOrbitDifferential_comp_self`).
* **The splitting of the chains.** Restricting a completed chain to each orbit is an isomorphism
  of `𝔽₂⟦U⟧`-modules from the completed chains onto the product of the summands
  (`TauCeti.PlumbingGraph.completedCovectorChainEquivPi`), and it carries the completed
  differential to the product of the restricted differentials
  (`TauCeti.PlumbingGraph.completedCovectorChainEquivPi_comp_completedCovectorDifferential`).
* **The splitting of the homology.** Hence the completed lattice homology is, as an
  `𝔽₂⟦U⟧`-module, the product over the orbits of the homologies of the summands
  (`TauCeti.PlumbingGraph.completedCovectorHomologyEquivPiOrbit`), the class of a completed cycle
  going to the family of the classes of its restrictions
  (`TauCeti.PlumbingGraph.completedCovectorHomologyEquivPiOrbit_mk`).

On the generators of one orbit the absolute grading of the lattice complex is integral up to a
constant (`TauCeti.PlumbingGraph.exists_intCast_eq_covectorGrading_sub_covectorGrading`), so each
summand carries an integral relative grading with a rational absolute lift, as `HF⁻` of one spin^c
structure does.

The product is over all orbits; no finiteness is assumed. For a negative-definite plumbing there
are `|det A|` orbits (`TauCeti.PlumbingGraph.natCard_characteristicOrbits`), finitely many, and the
product is a finite one. Since the completed chains are a full direct product over the
generators, no completion argument is involved: the splitting is a regrouping of the generators by
orbit, and the content is that the differential respects it.

## Main definitions

* `TauCeti.PlumbingGraph.CompletedCovectorOrbitChain`: the completed chains of one orbit.
* `TauCeti.PlumbingGraph.completedCovectorChainEquivPi`: the completed chains as the product of
  the completed chains of the orbits.
* `TauCeti.PlumbingGraph.completedCovectorOrbitDifferential`: the completed differential of one
  orbit.
* `TauCeti.PlumbingGraph.completedCovectorHomologyEquivPiOrbit`: the completed lattice homology as
  the product of the homologies of the orbits.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3 (the complex on the generators
  `[K, E]` over `𝔽[[U]]`, and its decomposition over the spin^c structures).
* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §2.2.2 (characteristic covectors modulo
  `2 L` as the spin^c structures of the boundary).
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

/-! ### The differential preserves the orbits -/

/-- **The differential preserves the characteristic orbits.** If the generator `D` occurs in the
differential of the generator `C`, then the covectors of `C` and `D` lie in the same orbit. -/
theorem characteristicOrbit_covector_eq_of_covectorDifferentialOnGenerator_apply_ne_zero
    {C D : P.CovectorCube} (h : P.covectorDifferentialOnGenerator C D ≠ 0) :
    P.characteristicOrbit D.covector = P.characteristicOrbit C.covector := by
  have hC : Finsupp.single C (1 : PlumbingCoefficient) ∈
      P.covectorOrbitPart (P.characteristicOrbit C.covector) :=
    P.mem_covectorOrbitPart_iff.mpr fun B hB => by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hB)]
  have hD := P.mem_covectorOrbitPart_iff.mp (P.covectorDifferential_mem_covectorOrbitPart hC) D
  rw [covectorDifferential_single, one_smul] at hD
  exact hD (Finsupp.mem_support_iff.mpr h)

/-! ### The completed chains of one orbit -/

/-- The completed chains of the characteristic orbit `o`: the arbitrary functions to `𝔽₂⟦U⟧` from
the generators `[K, E]` whose covector `K` lies in `o`. -/
abbrev CompletedCovectorOrbitChain (o : P.characteristicOrbits) : Type _ :=
  {C : P.CovectorCube // P.characteristicOrbit C.covector = o} → PowerSeries (ZMod 2)

/-- **The completed chains split over the orbits.** A completed chain is the family of its
restrictions to the generators of each characteristic orbit
(`completedCovectorChainEquivPi_apply`). -/
noncomputable def completedCovectorChainEquivPi :
    P.CompletedCovectorChain ≃ₗ[PowerSeries (ZMod 2)] ∀ o, P.CompletedCovectorOrbitChain o :=
  (LinearEquiv.piCongrLeft (PowerSeries (ZMod 2)) (fun _ => PowerSeries (ZMod 2))
      (Equiv.sigmaFiberEquiv fun C : P.CovectorCube => P.characteristicOrbit C.covector)).symm.trans
    (LinearEquiv.piCurry (PowerSeries (ZMod 2)) fun _ _ => PowerSeries (ZMod 2))

/-- The component of the orbit `o` of a completed chain is its restriction to the generators of
`o`. -/
@[simp]
theorem completedCovectorChainEquivPi_apply (c : P.CompletedCovectorChain)
    (o : P.characteristicOrbits)
    (C : {C : P.CovectorCube // P.characteristicOrbit C.covector = o}) :
    P.completedCovectorChainEquivPi c o C = c C :=
  (rfl)

/-- A family of completed chains of the orbits is reassembled into the completed chain whose
value at a generator is the value of the chain of its orbit. -/
@[simp]
theorem completedCovectorChainEquivPi_symm_apply (c : ∀ o, P.CompletedCovectorOrbitChain o)
    (C : P.CovectorCube) :
    P.completedCovectorChainEquivPi.symm c C = c (P.characteristicOrbit C.covector) ⟨C, rfl⟩ :=
  (rfl)

/-- The completed differential of the orbit `o`: extend a completed chain of `o` by zero to the
other orbits, apply the completed differential, and restrict to `o` again. Its components are the
finite sums of `completedCovectorOrbitDifferential_apply`. -/
noncomputable def completedCovectorOrbitDifferential (o : P.characteristicOrbits) :
    P.CompletedCovectorOrbitChain o →ₗ[PowerSeries (ZMod 2)] P.CompletedCovectorOrbitChain o := by
  classical
  exact LinearMap.proj o ∘ₗ P.completedCovectorChainEquivPi.toLinearMap ∘ₗ
    P.completedCovectorDifferential ∘ₗ P.completedCovectorChainEquivPi.symm.toLinearMap ∘ₗ
      LinearMap.single (PowerSeries (ZMod 2)) _ o

/-- The component at a generator `D` of the completed differential of a chain is a sum over the
generators of the orbit of `D` only: by
`characteristicOrbit_covector_eq_of_covectorDifferentialOnGenerator_apply_ne_zero` the other terms
vanish. -/
private theorem completedCovectorDifferential_apply_eq_finsum_orbit
    (c : P.CompletedCovectorChain) {o : P.characteristicOrbits}
    (D : {C : P.CovectorCube // P.characteristicOrbit C.covector = o}) :
    P.completedCovectorDifferential c D =
      ∑ᶠ C : {C : P.CovectorCube // P.characteristicOrbit C.covector = o},
        (P.covectorDifferentialOnGenerator C D : PowerSeries (ZMod 2)) * c C := by
  rw [completedCovectorDifferential_apply, finsum_subtype_eq_finsum_cond
    (f := fun C => (P.covectorDifferentialOnGenerator C D : PowerSeries (ZMod 2)) * c C),
    ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq _ _
    {C : P.CovectorCube | P.characteristicOrbit C.covector = o}
    (Set.ext fun C => ⟨fun ⟨_, hC⟩ => ⟨?_, hC⟩, fun ⟨_, hC⟩ => ⟨Set.mem_univ C, hC⟩⟩)
  have hCD : P.covectorDifferentialOnGenerator C D ≠ 0 := fun h0 => hC (by simp [h0])
  exact (P.characteristicOrbit_covector_eq_of_covectorDifferentialOnGenerator_apply_ne_zero
    hCD).symm.trans D.property

/-- **The components of the completed differential of an orbit.** The component at a generator
`D` of the orbit `o` is the sum, over the generators `C` of `o`, of the coefficient of `D` in the
differential of `C` times the component of the chain at `C`; only finitely many terms are
nonzero. -/
theorem completedCovectorOrbitDifferential_apply {o : P.characteristicOrbits}
    (c : P.CompletedCovectorOrbitChain o)
    (D : {C : P.CovectorCube // P.characteristicOrbit C.covector = o}) :
    P.completedCovectorOrbitDifferential o c D =
      ∑ᶠ C : {C : P.CovectorCube // P.characteristicOrbit C.covector = o},
        (P.covectorDifferentialOnGenerator C D : PowerSeries (ZMod 2)) * c C := by
  classical
  simp only [completedCovectorOrbitDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.proj_apply, completedCovectorChainEquivPi_apply]
  rw [completedCovectorDifferential_apply_eq_finsum_orbit]
  refine finsum_congr fun C => ?_
  obtain ⟨C, rfl⟩ := C
  rw [completedCovectorChainEquivPi_symm_apply, LinearMap.single_apply, Pi.single_eq_same]

/-- **The completed differential splits over the orbits.** Restricting to the orbits carries the
completed differential to the product of the completed differentials of the orbits. -/
theorem completedCovectorChainEquivPi_comp_completedCovectorDifferential :
    P.completedCovectorChainEquivPi.toLinearMap ∘ₗ P.completedCovectorDifferential =
      LinearMap.piMap P.completedCovectorOrbitDifferential ∘ₗ
        P.completedCovectorChainEquivPi.toLinearMap :=
  LinearMap.ext fun c => funext fun o => funext fun D => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_piMap, Pi.map_apply,
      completedCovectorChainEquivPi_apply, completedCovectorOrbitDifferential_apply,
      completedCovectorDifferential_apply_eq_finsum_orbit]

/-- The completed differential of an orbit, applied to the restriction of a completed chain to
the orbit, is the restriction of the completed differential of the chain. -/
theorem completedCovectorOrbitDifferential_completedCovectorChainEquivPi
    (c : P.CompletedCovectorChain) (o : P.characteristicOrbits) :
    P.completedCovectorOrbitDifferential o (P.completedCovectorChainEquivPi c o) =
      P.completedCovectorChainEquivPi (P.completedCovectorDifferential c) o :=
  (congr_fun
    (LinearMap.congr_fun P.completedCovectorChainEquivPi_comp_completedCovectorDifferential c)
    o).symm

/-- **The completed differential of each orbit squares to zero**, since it is the restriction of
the completed differential to the generators of the orbit. -/
theorem completedCovectorOrbitDifferential_comp_self (o : P.characteristicOrbits) :
    P.completedCovectorOrbitDifferential o ∘ₗ P.completedCovectorOrbitDifferential o = 0 := by
  classical
  refine LinearMap.ext fun c => ?_
  obtain ⟨y, hy⟩ := P.completedCovectorChainEquivPi.surjective (Pi.single o c)
  have hc : c = P.completedCovectorChainEquivPi y o := by rw [hy, Pi.single_eq_same]
  rw [LinearMap.comp_apply, hc, completedCovectorOrbitDifferential_completedCovectorChainEquivPi,
    completedCovectorOrbitDifferential_completedCovectorChainEquivPi,
    completedCovectorDifferential_completedCovectorDifferential, map_zero, Pi.zero_apply,
    LinearMap.zero_apply]

/-! ### The splitting of the completed lattice homology -/

/-- **The completed lattice homology splits over the spin^c structures.** The homology of the
completed lattice complex is, as an `𝔽₂⟦U⟧`-module, the product over the characteristic orbits of
the homologies of the completed complexes of the orbits. The class of a completed cycle goes to the
family of the classes of its restrictions to the orbits
(`completedCovectorHomologyEquivPiOrbit_mk`). -/
noncomputable def completedCovectorHomologyEquivPiOrbit :
    P.completedCovectorDifferential.homology P.completedCovectorDifferential_comp_self ≃ₗ[
        PowerSeries (ZMod 2)]
      ∀ o, (P.completedCovectorOrbitDifferential o).homology
        (P.completedCovectorOrbitDifferential_comp_self o) :=
  (P.completedCovectorChainEquivPi.homologyEquiv P.completedCovectorDifferential_comp_self
      (LinearMap.piMap_comp_piMap_eq_zero _ P.completedCovectorOrbitDifferential_comp_self)
      P.completedCovectorChainEquivPi_comp_completedCovectorDifferential).trans
    (LinearMap.homologyPiEquiv _ P.completedCovectorOrbitDifferential_comp_self)

/-- The component at the orbit `o` of the class of a completed cycle is the class of its
restriction to the generators of `o`. -/
@[simp]
theorem completedCovectorHomologyEquivPiOrbit_mk
    (z : LinearMap.ker P.completedCovectorDifferential) (o : P.characteristicOrbits) :
    P.completedCovectorHomologyEquivPiOrbit (Submodule.Quotient.mk z) o =
      Submodule.Quotient.mk ⟨P.completedCovectorChainEquivPi z o, by
        rw [LinearMap.mem_ker, completedCovectorOrbitDifferential_completedCovectorChainEquivPi,
          LinearMap.mem_ker.mp z.property, map_zero, Pi.zero_apply]⟩ := by
  simp [completedCovectorHomologyEquivPiOrbit]

end PlumbingGraph

end TauCeti
