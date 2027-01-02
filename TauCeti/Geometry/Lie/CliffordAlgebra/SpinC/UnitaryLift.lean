/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Orthogonal
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitaryLift
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# Smoothness of the lift `U(2) → Spinᶜ(4)` and of the canonical character

Let `J₀` be an orthogonal complex structure on `ℝ⁴`. Its unitary group `U(ℝ⁴, J₀)` is the
centralizer of `J₀` in the orthogonal group, and `TauCeti.unitarySpinCLift` is the homomorphism
from it to `Spinᶜ(4)` lifting the inclusion into the special orthogonal group. The inverse complex
determinant `TauCeti.canonicalLineCharacter` is its composite with the inverse determinant character
of `Spinᶜ(4)`. Being continuous homomorphisms of Lie groups, both are smooth, for the smooth
structure of `U(ℝ⁴, J₀)` given by any data of an embedded Lie subgroup of the orthogonal group.

## Main definitions

* `TauCeti.centralizerEmbeddedLieSubgroupData`: the centralizer `U(ℝ⁴, J₀)` as an embedded Lie
  subgroup.

## Main results

* `TauCeti.contMDiff_unitarySpinCLift`: the lift `U(ℝ⁴, J₀) → Spinᶜ(4)` is smooth.
* `TauCeti.contMDiff_canonicalLineCharacter`: the inverse complex determinant `U(ℝ⁴, J₀) → U(1)` is
  smooth.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
-/

public section

open Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
open scoped ContDiff Manifold

namespace TauCeti

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "IO" => Unitary.model (ℝ⁴ →L[ℝ] ℝ⁴)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 0) = e 1) (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (e 2) = e 3)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (d : Lie.EmbeddedLieSubgroupData IO (Subgroup.centralizer {J₀}) E')

variable (J₀) in
/-- The unitary group `U(ℝ⁴, J₀)`, the centralizer of `J₀` in the orthogonal group of `ℝ⁴`, is
closed, hence an embedded Lie subgroup. -/
noncomputable def centralizerEmbeddedLieSubgroupData :
    Lie.EmbeddedLieSubgroupData IO (Subgroup.centralizer {J₀})
      (Lie.lieSubalgebraOfSubgroup (I := IO) (Subgroup.centralizer {J₀})).toSubmodule :=
  .ofIsClosed (Set.isClosed_centralizer _)

/-- **The lift `U(ℝ⁴, J₀) → Spinᶜ(4)` is smooth**, being a continuous homomorphism of Lie groups,
for the smooth structure of the centralizer of `J₀` as an embedded Lie subgroup of the orthogonal
group. -/
theorem contMDiff_unitarySpinCLift :
    letI := d.chartedSpace
    ContMDiff 𝓘(ℝ, E') IC ∞ (unitarySpinCLift hJ₀ e h₀ h₂) := by
  let := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  exact Lie.contMDiff_of_continuous_monoidHom _ (continuous_unitarySpinCLift hJ₀ e h₀ h₂)

/-- **The inverse complex determinant `U(ℝ⁴, J₀) → U(1)` is smooth**, being a continuous
homomorphism of Lie groups, for the smooth structure of the centralizer of `J₀` as an embedded Lie
subgroup of the orthogonal group. -/
theorem contMDiff_canonicalLineCharacter :
    letI := d.chartedSpace
    ContMDiff 𝓘(ℝ, E') (𝓡 1) ∞ (canonicalLineCharacter hJ₀ e h₀ h₂) := by
  let := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  exact Lie.contMDiff_of_continuous_monoidHom
    (canonicalLineCharacter hJ₀ e h₀ h₂).toMonoidHom (canonicalLineCharacter hJ₀ e h₀ h₂).continuous

end TauCeti
