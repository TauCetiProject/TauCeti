/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.RootGroups
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.ChevalleySystem.Basic

/-!
# The Chevalley system of a Chevalley group scheme

The root subgroups `x_γ` of a Chevalley group scheme `G_D` over `ℤ` are a Chevalley system: for the
Weyl elements `n_β = x_β(1) x_{-β}(-1) x_β(1)` one has `n_β x_γ(a) n_β⁻¹ = x_{s_β γ}(± a)` for all
roots `β` and `γ`. For a simple root `β` this is the computation with the Chevalley basis of the Lie
algebra (`TauCeti.DynkinType.ChevalleyDatum.weylElement_conj_rootSubgroupPoints`), and the
condition for the simple roots implies it for all roots. By base change the same holds over every
commutative ring.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_rootGroups_weylElement`: on points, the Weyl elements
  of the system of root groups are Steinberg's Weyl elements.
* `TauCeti.DynkinType.ChevalleyDatum.isChevalleySystem_rootGroups`: the root groups of a Chevalley
  group scheme are a Chevalley system.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, §6 (Chevalley systems).
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemmas 19 and 20.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- On points, the Weyl element of `γ` for the system of root groups of a Chevalley group scheme is
Steinberg's Weyl element `n_γ(u)`. -/
@[simp]
theorem mulEquiv_rootGroups_weylElement (γ : Fin t.numRoots) (A : Type*) [CommRing A] [Algebra ℤ A]
    (u : Aˣ) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (D.rootGroups.weylElement γ u) =
      D.weylElement γ A u := by
  rw [SplitMaximalTorus.RootGroups.weylElement_def, weylElement_def, map_mul, map_mul,
    mulEquiv_rootGroups_rootPoints, mulEquiv_rootGroups_rootPoints,
    coordinateRootDatum_reflectionPerm]

/-- **The root groups of a Chevalley group scheme over `ℤ` are a Chevalley system.** -/
theorem isChevalleySystem_rootGroups : D.rootGroups.IsChevalleySystem := by
  refine D.rootGroups.isChevalleySystem_of_base D.coordinateRootDatumBase fun i' hi γ ↦ ?_
  rw [coordinateRootDatumBase_support, mem_support_simplyConnectedBase] at hi
  obtain ⟨i, rfl⟩ : ∃ i, t.simpleIndex ht i = i' := ⟨⟨i', hi⟩, Fin.ext (val_simpleIndex t ht _)⟩
  refine ⟨t.chevalleyWeylSign ht (t.simpleIndex ht i) γ, fun A _ _ a ↦ ?_⟩
  apply ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).injective
  rw [map_mul, map_mul, mulEquiv_rootGroups_weylElement, mulEquiv_rootGroups_rootPoints,
    mulEquiv_rootGroups_rootPoints, coordinateRootDatum_reflectionPerm, ← mul_inv_eq_iff_eq_mul,
    weylElement_conj_rootSubgroupPoints]

end TauCeti.DynkinType.ChevalleyDatum
