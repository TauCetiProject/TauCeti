/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.RestrictedLocalization
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Finite
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The global localisation image is discrete and closed

For an isogeny `φ` of elliptic curves over a number field, the image of global kernel cohomology
in the restricted product of local kernel cohomology is discrete and closed. The local groups
are finite and carry their pointwise quotient topologies, which are discrete because the kernel
coefficients are finite. The everywhere-integral subgroup is therefore open. Its preimage under
localisation is the finite isogeny Selmer group, giving discreteness of the image.

Closedness is needed when comparing the global localisation image with its annihilator in
Poitou–Tate duality: taking the closure of the image does not enlarge it. No finiteness of the
full Shafarevich–Tate group or injectivity of localisation is assumed.

The same conclusions hold for `restrictedDualKerLocalization`, whose local coefficients are
the kernels of the duals of the base changes of `φ`, as used in the global Tate pairing.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4.
-/

public noncomputable section

namespace TauCeti.Isogeny

variable {K : Type} [Field K] [NumberField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ v : GlobalNumberFields.Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)

private local instance : Fact (∀ v : GlobalNumberFields.Place K,
    IsOpen (SetLike.coe (φ.baseChange v.Completion).localKummerCondition)) :=
  ⟨fun _ ↦ isOpen_discrete _⟩

private local instance : Fact (∀ v : GlobalNumberFields.Place K,
    IsOpen (SetLike.coe (φ.baseChange v.Completion).dual.localKummerCondition)) :=
  ⟨fun _ ↦ isOpen_discrete _⟩

/-- The global localisation image in the restricted product of local isogeny cohomology is
discrete, without assuming finiteness of Sha. -/
theorem discreteTopology_range_restrictedKerLocalization :
    DiscreteTopology (φ.restrictedKerLocalization τ).range := by
  have := φ.finite_selmerGroup_place τ
  refine (φ.restrictedKerLocalization τ).discreteTopology_range_of_finite_preimage
    ((isOpen_integralAddSubgroup
      (fun v : GlobalNumberFields.Place K ↦ (φ.baseChange v.Completion).localKummerCondition)
      (fun _ ↦ isOpen_discrete _)).mem_nhds (AddSubgroup.zero_mem _)) ?_
  rw [← AddSubgroup.coe_comap, ← φ.selmerGroup_eq_comap_restrictedKerLocalization τ]
  exact Set.toFinite _

/-- The global localisation image is closed in the restricted product of local isogeny
cohomology, so its closure is the image itself. -/
theorem isClosed_range_restrictedKerLocalization :
    IsClosed (Set.range (φ.restrictedKerLocalization τ)) := by
  have := φ.discreteTopology_range_restrictedKerLocalization τ
  exact AddSubgroup.isClosed_of_discreteTopology (U := (φ.restrictedKerLocalization τ).range)

/-- The dual global localisation image, with the local coefficients used in the global Tate
pairing, is discrete. -/
theorem discreteTopology_range_restrictedDualKerLocalization :
    DiscreteTopology (φ.restrictedDualKerLocalization τ).range := by
  have := φ.dual.finite_selmerGroup_place τ
  refine (φ.restrictedDualKerLocalization τ).discreteTopology_range_of_finite_preimage
    ((isOpen_integralAddSubgroup
      (fun v : GlobalNumberFields.Place K ↦ (φ.baseChange v.Completion).dual.localKummerCondition)
      (fun _ ↦ isOpen_discrete _)).mem_nhds (AddSubgroup.zero_mem _)) ?_
  rw [← AddSubgroup.coe_comap, ← φ.selmerGroup_dual_eq_comap_restrictedDualKerLocalization τ]
  exact Set.toFinite _

/-- The dual global localisation image is closed in the restricted product paired with the
local cohomology of the kernel of `φ`. -/
theorem isClosed_range_restrictedDualKerLocalization :
    IsClosed (Set.range (φ.restrictedDualKerLocalization τ)) := by
  have := φ.discreteTopology_range_restrictedDualKerLocalization τ
  exact AddSubgroup.isClosed_of_discreteTopology (U := (φ.restrictedDualKerLocalization τ).range)

end TauCeti.Isogeny
