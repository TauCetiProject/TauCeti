/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.JoinBasepoints
public import TauCeti.LowDimTopology.Heegaard.MapRegion.CurveHomology

/-!
# Joining the basepoint regions does not change curve homology or the `ε`-classes

Let `(Σ, α, β, z₁, …, z_b)` be a multipointed Heegaard diagram of `Y`. Attaching tubes between the
regions containing the basepoints gives a singly pointed diagram of
`Y_b = Y # (S¹ × S²) # ⋯ # (S¹ × S²)`, which on the incidence data is the system
`TauCeti.HeegaardRegionSystem.joinBasepoints`. The two systems have the same generators, and this
file shows that, when the basepoints lie in distinct components of `Σ - α` (as they do in a
balanced diagram), they also have the same classes `ε(x, y)`, in the same group.

**Curve homology.** The relations of the joined system are the boundaries of the domains with
the same multiplicity at all the basepoints, plus combinations of whole curves. Every domain `D`
of the multipointed system differs from such a domain by a combination
`∑ᵢ D(R_{zᵢ}) A(R_{zᵢ})` of the domains `A(R_{zᵢ})` of the components of `Σ - α` containing the
basepoints, and the boundary of each `A(R_{zᵢ})` is a combination of whole `α`-curves. So the
boundary of every domain of the multipointed system is a relation of the joined system
(`TauCeti.HeegaardRegionSystem.domainBoundary_mem_arcRelations_joinBasepoints`), and the
identity of `1`-chains identifies the two curve homology groups
(`TauCeti.HeegaardRegionSystem.joinBasepointsCurveHomologyEquiv`). Geometrically, the meridian of
each tube is homologous on the joined surface to a combination of `α`-curves, which bound
compressing discs in `Y_b`; the group is the image of `H₁(α ∪ β)` in `H₁(Y_b; ℤ)`, which misses the
classes of the `S¹`-factors of the `S¹ × S²` summands, each of which runs once through a tube.

**The classes `ε`.** The identification carries `ε(x, y)` of the joined system to `ε(x, y)` of the
multipointed one (`TauCeti.HeegaardRegionSystem.joinBasepointsCurveHomologyEquiv_epsilon`), so the
two systems have the same `ε`-classes
(`TauCeti.HeegaardRegionSystem.joinBasepointsEpsilonClassEquiv`), with the same differences
(`TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_joinBasepointsEpsilonClassEquiv`). On actual
diagrams the `ε`-classes are the spin^c structures represented by generators, and these
statements are the incidence-level form of the correspondence `s ↦ s # s₀` between the spin^c
structures of `Y` and those of `Y_b` that restrict to the torsion structure `s₀` on each
`S¹ × S²` summand, along which Ozsváth, Stipsicz and Szabó compare the sectors of the
multipointed and the twisted complexes.

## Main definitions

* `TauCeti.HeegaardRegionSystem.joinBasepointsCurveHomologyEquiv`: the identification of the
  curve homology groups of the joined and the multipointed systems.
* `TauCeti.HeegaardRegionSystem.joinBasepointsEpsilonClassEquiv`: the identification of their
  `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.domainBoundary_mem_arcRelations_joinBasepoints`: the boundary of
  every domain of the multipointed system is a relation of the joined system.
* `TauCeti.HeegaardRegionSystem.arcRelations_joinBasepoints`: the two systems have the same
  relations.
* `TauCeti.HeegaardRegionSystem.joinBasepointsCurveHomologyEquiv_epsilon`: the identification
  carries `ε(x, y)` to `ε(x, y)`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_joinBasepoints_eq_iff`: the two systems have the
  same `ε`-classes.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §10
  (the comparison of a multipointed diagram with `Y # (S¹ × S²) # ⋯ # (S¹ × S²)`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} [Nonempty Basepoint] [Finite Basepoint]

/-- **Every boundary of a domain is a relation of the joined system** when the basepoints lie in
distinct components of `Σ - α`: subtracting the domains of the components of the basepoints,
weighted by the multiplicities at the basepoints, leaves a domain vanishing at all the
basepoints, which is a domain of the joined system, and the boundaries of the component domains
are combinations of whole `α`-curves. -/
theorem domainBoundary_mem_arcRelations_joinBasepoints
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (D : Region → ℤ) : H.domainBoundary D ∈ H.joinBasepoints.arcRelations := by
  have := Fintype.ofFinite Basepoint
  -- the combination of the component domains with the multiplicities of `D` at the basepoints
  set E := ∑ z, D (H.basepoint z) • H.alphaComponentDomain (H.basepoint z)
  have hEz (z : Basepoint) : E (H.basepoint z) = D (H.basepoint z) :=
    H.sum_smul_alphaComponentDomain_basepoint_apply_basepoint (ι := id) hz D z
  obtain ⟨D', hD'⟩ := H.exists_comp_joinRegion_eq_iff (D := D - E).2 fun z z' => by
    simp [hEz]
  have hE : H.domainBoundary E ∈ H.joinBasepoints.arcRelations := by
    refine H.joinBasepoints.curveCycles_le_arcRelations ?_
    rw [curveCycles_mapRegion, map_sum]
    exact sum_mem fun z _ => by
      rw [map_zsmul]
      exact zsmul_mem (mem_curveCycles_iff.mpr ⟨by simp, by simp⟩) _
  have h := add_mem (H.joinBasepoints.domainBoundary_mem_arcRelations D') hE
  rwa [domainBoundary_mapRegion, hD', ← map_add, sub_add_cancel] at h

/-- When the basepoints lie in distinct components of `Σ - α`, the joined and the multipointed
systems have the same relations. -/
theorem arcRelations_joinBasepoints
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z') :
    H.joinBasepoints.arcRelations = H.arcRelations :=
  (H.arcRelations_mapRegion_eq_iff _ _).mpr (domainBoundary_mem_arcRelations_joinBasepoints hz)

variable (H) in
/-- **Joining the basepoint regions does not change curve homology.** When the basepoints lie in
distinct components of `Σ - α`, the identity of `1`-chains identifies the group in which the
classes `ε` of the joined system live with that of the multipointed system. -/
noncomputable def joinBasepointsCurveHomologyEquiv
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z') :
    H.joinBasepoints.CurveHomology ≃+ H.CurveHomology :=
  H.mapRegionCurveHomologyEquiv _ _ (domainBoundary_mem_arcRelations_joinBasepoints hz)

/-- The identification sends the class of a cycle to the class of the same cycle. -/
@[simp]
theorem joinBasepointsCurveHomologyEquiv_mk
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (c : H.joinBasepoints.arcCycles) :
    H.joinBasepointsCurveHomologyEquiv hz (CurveHomology.mk _ c) =
      CurveHomology.mk H ⟨c, by simpa using c.property⟩ :=
  by simp [joinBasepointsCurveHomologyEquiv]

/-- **Joining the basepoint regions transports the classes `ε`**: the identification sends
`ε(x, y)` of the joined system to `ε(x, y)` of the multipointed system. -/
@[simp]
theorem joinBasepointsCurveHomologyEquiv_epsilon
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (x y : H.Generator) :
    H.joinBasepointsCurveHomologyEquiv hz (H.joinBasepoints.epsilon x y) = H.epsilon x y :=
  mapRegionCurveHomologyEquiv_epsilon _ x y

/-- The inverse identification sends the class of a cycle to the class of the same cycle. -/
@[simp]
theorem joinBasepointsCurveHomologyEquiv_symm_mk
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (c : H.arcCycles) :
    (H.joinBasepointsCurveHomologyEquiv hz).symm (CurveHomology.mk H c) =
      CurveHomology.mk _ ⟨c, by simp⟩ :=
  mapRegionCurveHomologyEquiv_symm_mk _ c

/-- The inverse identification sends `ε(x, y)` of the multipointed system to `ε(x, y)` of the
joined system. -/
@[simp]
theorem joinBasepointsCurveHomologyEquiv_symm_epsilon
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (x y : H.Generator) :
    (H.joinBasepointsCurveHomologyEquiv hz).symm (H.epsilon x y) = H.joinBasepoints.epsilon x y :=
  mapRegionCurveHomologyEquiv_symm_epsilon _ x y

/-- When the basepoints lie in distinct components of `Σ - α`, two generators lie in the same
`ε`-class of the joined system exactly when they lie in the same `ε`-class of the multipointed
system. -/
theorem epsilonClass_joinBasepoints_eq_iff
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    {x y : H.Generator} :
    H.joinBasepoints.epsilonClass x = H.joinBasepoints.epsilonClass y ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_mapRegion_eq_iff (domainBoundary_mem_arcRelations_joinBasepoints hz)

variable (H) in
/-- The identification of the `ε`-classes of the joined system with those of the multipointed
system, when the basepoints lie in distinct components of `Σ - α`. -/
noncomputable def joinBasepointsEpsilonClassEquiv
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z') :
    H.joinBasepoints.EpsilonClass ≃ H.EpsilonClass :=
  H.mapRegionEpsilonClassEquiv _ _ (domainBoundary_mem_arcRelations_joinBasepoints hz)

/-- The identification sends the class of a generator to its class. -/
@[simp]
theorem joinBasepointsEpsilonClassEquiv_epsilonClass
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (x : H.Generator) :
    H.joinBasepointsEpsilonClassEquiv hz (H.joinBasepoints.epsilonClass x) = H.epsilonClass x :=
  mapRegionEpsilonClassEquiv_epsilonClass _ x

/-- The inverse identification sends the class of a generator to its class. -/
@[simp]
theorem joinBasepointsEpsilonClassEquiv_symm_epsilonClass
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (x : H.Generator) :
    (H.joinBasepointsEpsilonClassEquiv hz).symm (H.epsilonClass x) =
      H.joinBasepoints.epsilonClass x :=
  mapRegionEpsilonClassEquiv_symm_epsilonClass _ x

/-- **Joining the basepoint regions transports the differences of `ε`-classes**: the difference
of the images of two `ε`-classes is the image of their difference. -/
@[simp]
theorem EpsilonClass.epsilon_joinBasepointsEpsilonClassEquiv
    (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (c d : H.joinBasepoints.EpsilonClass) :
    EpsilonClass.epsilon H (H.joinBasepointsEpsilonClassEquiv hz c)
        (H.joinBasepointsEpsilonClassEquiv hz d) =
      H.joinBasepointsCurveHomologyEquiv hz (EpsilonClass.epsilon _ c d) :=
  EpsilonClass.epsilon_mapRegionEpsilonClassEquiv _ c d

end HeegaardRegionSystem

end TauCeti
