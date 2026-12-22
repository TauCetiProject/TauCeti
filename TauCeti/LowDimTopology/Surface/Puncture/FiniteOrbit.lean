/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.LowDimTopology.Surface.Puncture.OuterAction
public import TauCeti.LowDimTopology.Surface.Puncture.Permutation

/-!
# Finite mapping class orbits of representations of a punctured surface group

The orientation-preserving mapping class group `Mod_{g,n}` of a punctured surface `S` acts on
`π₁(S, x)` by outer automorphisms, through `Ψ_x` (`TauCeti.PuncturedSurface.outerAction`), and
hence on conjugacy classes of representations of `π₁(S, x)`. The automorphisms of `π₁(S, x)`
whose outer classes come from `Mod_{g,n}`, respectively from the pure subgroup `PMod_{g,n}`,
form subgroups `TauCeti.PuncturedSurface.mappingClassAut` and
`TauCeti.PuncturedSurface.pureMappingClassAut` of `MulAut (π₁(S, x))`.

A representation `ρ` has finite conjugacy orbit (`TauCeti.HasFiniteConjugacyOrbitUnder`) under
these subgroups exactly when its conjugacy class has finite orbit under `Mod_{g,n}`, respectively
`PMod_{g,n}`. Since `PMod_{g,n}` has finite index in `Mod_{g,n}`, the two conditions agree. This
is the comparison of the group-theoretic predicate of MCG-finiteness with the orbit formulation
of Landesman and Litt.

## Main declarations

* `TauCeti.PuncturedSurface.mappingClassAut`, `TauCeti.PuncturedSurface.pureMappingClassAut`:
  the automorphisms of `π₁(S, x)` representing `Mod_{g,n}` and `PMod_{g,n}`.
* `TauCeti.PuncturedSurface.hasFiniteConjugacyOrbitUnder_mappingClassAut_iff`: finiteness for
  `mappingClassAut` is finiteness of the `Mod_{g,n}`-orbit of the class.
* `TauCeti.PuncturedSurface.hasFiniteConjugacyOrbitUnder_pureMappingClassAut_iff`: finiteness
  for `pureMappingClassAut` is finiteness of the `PMod_{g,n}`-orbit of the class.
* `TauCeti.PuncturedSurface.hasFiniteConjugacyOrbitUnder_pureMappingClassAut_iff_mappingClassAut`:
  the pure and full conditions agree.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Definition 1.1.1 (MCG-finite representations).
-/

public noncomputable section

open MonoidHom _root_.MulAction
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X) {K : Type*} [Group K]

/-- The automorphisms of `π₁(S, x)` whose outer classes come from `Mod_{g,n}` under `Ψ_x`. -/
def mappingClassAut (x : S.carrier) : Subgroup (MulAut (FundamentalGroup S.carrier x)) :=
  (S.outerAction x).range.comap OuterAut.mk

/-- The automorphisms of `π₁(S, x)` whose outer classes come from the pure mapping classes
`PMod_{g,n}` under `Ψ_x`. -/
def pureMappingClassAut (x : S.carrier) : Subgroup (MulAut (FundamentalGroup S.carrier x)) :=
  (S.pureOrientationPreservingMappingClasses.map (S.outerAction x)).comap OuterAut.mk

/-- An automorphism lies in `mappingClassAut` exactly when its outer class is `Ψ_x` of a class
of `Mod_{g,n}`. -/
@[simp]
theorem mem_mappingClassAut {x : S.carrier} {φ : MulAut (FundamentalGroup S.carrier x)} :
    φ ∈ S.mappingClassAut x ↔ ∃ a, S.outerAction x a = OuterAut.mk φ :=
  Iff.rfl

/-- An automorphism lies in `pureMappingClassAut` exactly when its outer class is `Ψ_x` of a
pure class. -/
@[simp]
theorem mem_pureMappingClassAut {x : S.carrier} {φ : MulAut (FundamentalGroup S.carrier x)} :
    φ ∈ S.pureMappingClassAut x ↔
      ∃ a ∈ S.pureOrientationPreservingMappingClasses, S.outerAction x a = OuterAut.mk φ :=
  Iff.rfl

/-- The pure automorphisms are among those representing `Mod_{g,n}`. -/
theorem pureMappingClassAut_le_mappingClassAut (x : S.carrier) :
    S.pureMappingClassAut x ≤ S.mappingClassAut x := fun _ ⟨a, _, ha⟩ ↦ ⟨a, ha⟩

/-- **Finite `Mod_{g,n}`-orbits.** A representation has finite conjugacy orbit under the
automorphisms representing `Mod_{g,n}` exactly when its class has finite `Mod_{g,n}`-orbit. -/
theorem hasFiniteConjugacyOrbitUnder_mappingClassAut_iff {x : S.carrier}
    (ρ : FundamentalGroup S.carrier x →* K) :
    HasFiniteConjugacyOrbitUnder (S.mappingClassAut x) ρ ↔
      (orbit S.orientationPreservingCarrierMappingClasses ρ.conjugacyClass).Finite := by
  rw [mappingClassAut, range_eq_map (S.outerAction x), hasFiniteConjugacyOrbitUnder_comap_map_iff,
    orbit]
  simp only [Subgroup.smul_def, S.coe_smul_eq_outerAction_smul]
  rw [← Subgroup.topEquiv.symm.surjective.range_comp]
  simp [Function.comp_def]

/-- **Finite `PMod_{g,n}`-orbits.** A representation has finite conjugacy orbit under the
automorphisms representing `PMod_{g,n}` exactly when its class has finite `PMod_{g,n}`-orbit. -/
theorem hasFiniteConjugacyOrbitUnder_pureMappingClassAut_iff {x : S.carrier}
    (ρ : FundamentalGroup S.carrier x →* K) :
    HasFiniteConjugacyOrbitUnder (S.pureMappingClassAut x) ρ ↔
      (orbit S.pureOrientationPreservingMappingClasses ρ.conjugacyClass).Finite := by
  rw [pureMappingClassAut, hasFiniteConjugacyOrbitUnder_comap_map_iff, orbit]
  simp only [Subgroup.smul_def, S.coe_smul_eq_outerAction_smul]

/-- **Pure and full mapping classes give the same finite orbits.** Since `PMod_{g,n}` has finite
index in `Mod_{g,n}`, a representation has finite conjugacy orbit under the automorphisms
representing `PMod_{g,n}` exactly when it has one under those representing `Mod_{g,n}`. -/
theorem hasFiniteConjugacyOrbitUnder_pureMappingClassAut_iff_mappingClassAut {x : S.carrier}
    (ρ : FundamentalGroup S.carrier x →* K) :
    HasFiniteConjugacyOrbitUnder (S.pureMappingClassAut x) ρ ↔
      HasFiniteConjugacyOrbitUnder (S.mappingClassAut x) ρ := by
  rw [hasFiniteConjugacyOrbitUnder_pureMappingClassAut_iff,
    hasFiniteConjugacyOrbitUnder_mappingClassAut_iff,
    finite_orbit_subgroup_iff_of_finiteIndex]

end TauCeti.PuncturedSurface
