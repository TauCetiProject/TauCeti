/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.MapRegion
public import TauCeti.LowDimTopology.Heegaard.Summand

/-!
# Curve homology and the classes `ε` under a relabelling of the regions

Relabelling the regions of a Heegaard region system along a surjective map `f : Region → Region'`
(`TauCeti.HeegaardRegionSystem.mapRegion`) models a move that joins complementary regions, such as
attaching a tube between them. The curves and their intersection points are unchanged, so the two
systems have the same `1`-chains on `α ∪ β`, the same cycles, the same combinations of whole curves
and the same generators. They differ in their domains: a domain `D'` of the relabelled system is
read on the original one as `D' ∘ f`, so its boundary is the boundary of `D' ∘ f`
(`TauCeti.HeegaardRegionSystem.domainBoundary_mapRegion`), and the relations defining
`TauCeti.HeegaardRegionSystem.CurveHomology` can only shrink
(`TauCeti.HeegaardRegionSystem.arcRelations_mapRegion_le`). This file compares the two curve
homology groups, in which the classes `ε(x, y)` live.

* **The comparison map.** The identity of `1`-chains induces a surjection from the curve homology
  of the relabelled system onto that of the original one
  (`TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyHom`). Its kernel consists of the classes of
  boundaries of domains of the original system
  (`TauCeti.HeegaardRegionSystem.mem_ker_mapRegionCurveHomologyHom_iff`). A chain connects two
  generators in one system exactly when it does in the other, so the map carries `ε(x, y)` to
  `ε(x, y)` (`TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyHom_epsilon`), and generators in
  the same `ε`-class of the relabelled system lie in the same `ε`-class of the original one.
* **When nothing is lost.** If the boundary of every domain of the original system is a relation
  of the relabelled one, the map is an isomorphism, whose inverse identifies the curve homology of
  the original system with that of the relabelled one
  (`TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyEquiv`), and the two systems have the same
  `ε`-classes (`TauCeti.HeegaardRegionSystem.mapRegionEpsilonClassEquiv`), with the same
  differences. The condition is also necessary
  (`TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyHom_injective_iff`).

Geometrically, attaching a tube adds a meridian of the tube to the first homology of the surface;
the comparison map kills its class. For the diagrams obtained by joining the basepoint regions and
by the connected sum with `S¹ × S²`, the meridian is homologous to a combination of attaching
curves, and the condition above holds
(`TauCeti.LowDimTopology.Heegaard.JoinBasepoints.CurveHomology`,
`TauCeti.LowDimTopology.Heegaard.ConnectedSum.CurveHomology`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyHom`: the surjection from the curve homology
  of the relabelled system onto that of the original one.
* `TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyEquiv`: the identification of the curve
  homology of the original system with that of the relabelled one when every boundary of a domain
  of the original system is a relation of the relabelled one.
* `TauCeti.HeegaardRegionSystem.mapRegionEpsilonClassEquiv`: the corresponding identification of
  `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyHom_surjective` and
  `TauCeti.HeegaardRegionSystem.mem_ker_mapRegionCurveHomologyHom_iff`: the comparison map is onto,
  with kernel the classes of boundaries of domains of the original system.
* `TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyHom_epsilon`: it carries `ε(x, y)` to
  `ε(x, y)`.
* `TauCeti.HeegaardRegionSystem.mapRegionCurveHomologyHom_injective_iff`: it is injective exactly
  when every boundary of a domain of the original system is a relation of the relabelled one.
* `TauCeti.HeegaardRegionSystem.epsilonClass_mapRegion_eq_iff`: under that condition, the two
  systems have the same `ε`-classes.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v v' w w'

variable {n : ℕ} {Point : Type u} {Region : Type v} {Region' : Type v'} {Basepoint : Type w}
  {Basepoint' : Type w'} (H : HeegaardRegionSystem n Point Region Basepoint)

open Function

variable {f : Region → Region'} (hf : Surjective f) (b : Basepoint' → Region')

/-! ### Chains, cycles and relations -/

section Chains

/-- The boundary of a `1`-chain does not see the relabelling. -/
@[simp]
theorem arcBoundary_mapRegion : (H.mapRegion hf b).arcBoundary = H.arcBoundary := by
  ext c q
  simp

/-- The boundary of a domain of the relabelled system is the boundary of its pullback. -/
theorem domainBoundary_mapRegion (D : Region' → ℤ) :
    (H.mapRegion hf b).domainBoundary D = H.domainBoundary (D ∘ f) := by
  simp only [domainBoundary_apply, alphaBoundary_mapRegion, betaBoundary_mapRegion]

/-- The two systems have the same `1`-cycles. -/
@[simp]
theorem arcCycles_mapRegion : (H.mapRegion hf b).arcCycles = H.arcCycles := by
  ext c
  simp

/-- The two systems have the same combinations of whole curves. -/
@[simp]
theorem curveCycles_mapRegion : (H.mapRegion hf b).curveCycles = H.curveCycles := by
  ext c
  simp

variable {H hf b} in
/-- A `1`-chain is a relation of the relabelled system exactly when it differs from the boundary
of the pullback of one of its domains by a combination of whole curves. -/
theorem mem_arcRelations_mapRegion_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ (H.mapRegion hf b).arcRelations ↔
      ∃ D : Region' → ℤ, c - H.domainBoundary (D ∘ f) ∈ H.curveCycles := by
  simp only [mem_arcRelations_iff, domainBoundary_mapRegion, curveCycles_mapRegion]

/-- Every relation of the relabelled system is a relation of the original one: a domain of the
relabelled system pulls back to a domain of the original one with the same boundary. -/
theorem arcRelations_mapRegion_le : (H.mapRegion hf b).arcRelations ≤ H.arcRelations :=
  fun _ hc => by
    obtain ⟨D, hD⟩ := mem_arcRelations_mapRegion_iff.mp hc
    exact mem_arcRelations_iff.mpr ⟨_, hD⟩

/-- The two systems have the same relations exactly when the boundary of every domain of the
original system is a relation of the relabelled one. -/
theorem arcRelations_mapRegion_eq_iff :
    (H.mapRegion hf b).arcRelations = H.arcRelations ↔
      ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations := by
  refine ⟨fun h D => h ▸ H.domainBoundary_mem_arcRelations D, fun h => ?_⟩
  refine le_antisymm (H.arcRelations_mapRegion_le hf b) fun c hc => ?_
  obtain ⟨D, hD⟩ := mem_arcRelations_iff.mp hc
  rw [← H.curveCycles_mapRegion hf b] at hD
  simpa using add_mem ((H.mapRegion hf b).curveCycles_le_arcRelations hD) (h D)

variable {H hf b} in
/-- A chain connects two generators in the relabelled system exactly when it connects them in the
original one. -/
theorem isConnectingChain_mapRegion_iff {x y : H.Generator} {c : (Point → ℤ) × (Point → ℤ)} :
    (H.mapRegion hf b).IsConnectingChain x y c ↔ H.IsConnectingChain x y c := by
  simp only [isConnectingChain_iff, alphaArcBoundary_mapRegion, betaArcBoundary_mapRegion]

end Chains

/-! ### The comparison of curve homology groups -/

section CurveHomology

/-- **The comparison of curve homology groups.** The identity of `1`-chains induces a homomorphism
from the curve homology of the relabelled system to that of the original one, since the two systems
have the same cycles and the relations can only shrink. -/
def mapRegionCurveHomologyHom : (H.mapRegion hf b).CurveHomology →+ H.CurveHomology :=
  CurveHomology.map _ H (AddMonoidHom.id _) (fun c hc => by simpa using hc)
    fun _ hc => H.arcRelations_mapRegion_le hf b hc

/-- The comparison sends the class of a cycle to the class of the same cycle. -/
@[simp]
theorem mapRegionCurveHomologyHom_mk (c : (H.mapRegion hf b).arcCycles) :
    H.mapRegionCurveHomologyHom hf b (CurveHomology.mk _ c) =
      CurveHomology.mk H ⟨c, by simpa using c.property⟩ :=
  CurveHomology.map_mk _ _ _ _ _ c

/-- The comparison of curve homology groups is onto: every cycle of the original system is a cycle
of the relabelled one. -/
theorem mapRegionCurveHomologyHom_surjective :
    Surjective (H.mapRegionCurveHomologyHom hf b) := by
  intro a
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H a
  exact ⟨CurveHomology.mk _ ⟨c, by simp⟩, mapRegionCurveHomologyHom_mk _ _ _ _⟩

/-- **The kernel of the comparison** consists of the classes of the boundaries of the domains of
the original system, which are cycles of the relabelled system. -/
theorem mem_ker_mapRegionCurveHomologyHom_iff {a : (H.mapRegion hf b).CurveHomology} :
    a ∈ (H.mapRegionCurveHomologyHom hf b).ker ↔
      ∃ D : Region → ℤ, a = CurveHomology.mk _
        ⟨H.domainBoundary D, by simpa using H.domainBoundary_mem_arcCycles D⟩ := by
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective _ a
  simp only [AddMonoidHom.mem_ker, mapRegionCurveHomologyHom_mk, CurveHomology.mk_eq_zero_iff,
    CurveHomology.mk_eq_mk_iff]
  constructor
  · intro hc
    obtain ⟨D, hD⟩ := mem_arcRelations_iff.mp hc
    refine ⟨D, (H.mapRegion hf b).curveCycles_le_arcRelations ?_⟩
    rwa [curveCycles_mapRegion]
  · rintro ⟨D, hD⟩
    simpa using add_mem (H.arcRelations_mapRegion_le hf b hD) (H.domainBoundary_mem_arcRelations D)

/-- The comparison is injective exactly when the boundary of every domain of the original system
is a relation of the relabelled one. -/
theorem mapRegionCurveHomologyHom_injective_iff :
    Injective (H.mapRegionCurveHomologyHom hf b) ↔
      ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations := by
  constructor
  · intro h D
    refine (CurveHomology.mk_eq_zero_iff _).mp <| (injective_iff_map_eq_zero _).mp h
      (CurveHomology.mk _
        ⟨H.domainBoundary D, by simpa using H.domainBoundary_mem_arcCycles D⟩) ?_
    rw [mapRegionCurveHomologyHom_mk, CurveHomology.mk_eq_zero_iff]
    exact H.domainBoundary_mem_arcRelations D
  · exact fun h => CurveHomology.map_injective _ _ _ _ _ fun c _ hc => by
      rwa [(H.arcRelations_mapRegion_eq_iff hf b).mpr h]

variable {H} in
/-- **The comparison transports the classes `ε`**: it sends `ε(x, y)` of the relabelled system to
`ε(x, y)` of the original one, since a chain connecting `x` to `y` in one system connects them in
the other. -/
@[simp]
theorem mapRegionCurveHomologyHom_epsilon (x y : H.Generator) :
    H.mapRegionCurveHomologyHom hf b ((H.mapRegion hf b).epsilon x y) = H.epsilon x y := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [(isConnectingChain_mapRegion_iff.mpr hc).epsilon_eq, mapRegionCurveHomologyHom_mk,
    hc.epsilon_eq]

end CurveHomology

/-! ### Relabellings losing no relation -/

section Equiv

variable {H hf b}

variable (H hf b) in
/-- **The identification of curve homology groups.** When the boundary of every domain of the
original system is a relation of the relabelled one, the two systems have the same cycles and the
same relations, so the identity of `1`-chains identifies their curve homology groups. -/
def mapRegionCurveHomologyEquiv
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) :
    H.CurveHomology ≃+ (H.mapRegion hf b).CurveHomology :=
  CurveHomology.mapEquiv H (H.mapRegion hf b) (AddEquiv.refl _) (fun c => by simp)
    fun c => by rw [(H.arcRelations_mapRegion_eq_iff hf b).mpr h, AddEquiv.refl_apply]

/-- The inverse identification is the comparison map. -/
@[simp]
theorem coe_mapRegionCurveHomologyEquiv_symm
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) :
    ⇑(H.mapRegionCurveHomologyEquiv hf b h).symm = H.mapRegionCurveHomologyHom hf b := by
  funext a
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective _ a
  rw [mapRegionCurveHomologyEquiv, CurveHomology.mapEquiv_symm_mk, mapRegionCurveHomologyHom_mk]
  simp only [AddEquiv.refl_symm, AddEquiv.refl_apply]

/-- The identification sends the class of a cycle to the class of the same cycle. -/
@[simp]
theorem mapRegionCurveHomologyEquiv_mk
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) (c : H.arcCycles) :
    H.mapRegionCurveHomologyEquiv hf b h (CurveHomology.mk H c) =
      CurveHomology.mk _ ⟨c, by simp⟩ :=
  CurveHomology.mapEquiv_mk _ _ _ _ _ c

/-- The inverse identification sends the class of a cycle to the class of the same cycle. -/
theorem mapRegionCurveHomologyEquiv_symm_mk
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations)
    (c : (H.mapRegion hf b).arcCycles) :
    (H.mapRegionCurveHomologyEquiv hf b h).symm (CurveHomology.mk _ c) =
      CurveHomology.mk H ⟨c, by simpa using c.property⟩ :=
  CurveHomology.mapEquiv_symm_mk _ _ _ _ _ c

/-- The inverse identification sends `ε(x, y)` of the relabelled system to `ε(x, y)` of the
original one. -/
theorem mapRegionCurveHomologyEquiv_symm_epsilon
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) (x y : H.Generator) :
    (H.mapRegionCurveHomologyEquiv hf b h).symm ((H.mapRegion hf b).epsilon x y) =
      H.epsilon x y := by
  simp

/-- The identification sends `ε(x, y)` of the original system to `ε(x, y)` of the relabelled
one. -/
@[simp]
theorem mapRegionCurveHomologyEquiv_epsilon
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) (x y : H.Generator) :
    H.mapRegionCurveHomologyEquiv hf b h (H.epsilon x y) = (H.mapRegion hf b).epsilon x y := by
  rw [← AddEquiv.eq_symm_apply, mapRegionCurveHomologyEquiv_symm_epsilon]

/-- **The relabelled system has the same `ε`-classes** when the boundary of every domain of the
original system is a relation of the relabelled one. -/
theorem epsilonClass_mapRegion_eq_iff
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) {x y : H.Generator} :
    (H.mapRegion hf b).epsilonClass x = (H.mapRegion hf b).epsilonClass y ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq (H := H) (H' := H.mapRegion hf b) (f := id)
    (H.mapRegionCurveHomologyEquiv hf b h).injective
    fun x y => (mapRegionCurveHomologyEquiv_epsilon h x y).symm

variable (H hf b) in
/-- The identification of the `ε`-classes of the original system with those of the relabelled
one, when the boundary of every domain of the original system is a relation of the relabelled
one. -/
noncomputable def mapRegionEpsilonClassEquiv
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) :
    H.EpsilonClass ≃ (H.mapRegion hf b).EpsilonClass :=
  EpsilonClass.equivOfSurjective (H := H) (H' := H.mapRegion hf b) id
    (fun _ _ => epsilonClass_mapRegion_eq_iff h) (epsilonClass_surjective _)

/-- The identification sends the class of a generator to its class. -/
@[simp]
theorem mapRegionEpsilonClassEquiv_epsilonClass
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) (x : H.Generator) :
    H.mapRegionEpsilonClassEquiv hf b h (H.epsilonClass x) = (H.mapRegion hf b).epsilonClass x :=
  EpsilonClass.equivOfSurjective_epsilonClass (H := H) (H' := H.mapRegion hf b) id _ _ x

/-- The inverse identification sends the class of a generator to its class. -/
@[simp]
theorem mapRegionEpsilonClassEquiv_symm_epsilonClass
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) (x : H.Generator) :
    (H.mapRegionEpsilonClassEquiv hf b h).symm ((H.mapRegion hf b).epsilonClass x) =
      H.epsilonClass x := by
  rw [Equiv.symm_apply_eq, mapRegionEpsilonClassEquiv_epsilonClass]

/-- The identification of `ε`-classes carries the differences of classes to their images under the
identification of curve homology groups. -/
@[simp]
theorem EpsilonClass.epsilon_mapRegionEpsilonClassEquiv
    (h : ∀ D, H.domainBoundary D ∈ (H.mapRegion hf b).arcRelations) (c d : H.EpsilonClass) :
    EpsilonClass.epsilon _ (H.mapRegionEpsilonClassEquiv hf b h c)
        (H.mapRegionEpsilonClassEquiv hf b h d) =
      H.mapRegionCurveHomologyEquiv hf b h (EpsilonClass.epsilon H c d) :=
  EpsilonClass.epsilon_equivOfSurjective (H := H) (H' := H.mapRegion hf b) _ _
    (fun x y => (mapRegionCurveHomologyEquiv_epsilon h x y).symm) c d

end Equiv

end HeegaardRegionSystem

end TauCeti
