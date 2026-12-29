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
# Smoothness of the lift `U(2) → Spinᶜ(4)`

Let `J₀` be an orthogonal complex structure on `ℝ⁴`. Its unitary group `U(ℝ⁴, J₀)` is the
centralizer of `J₀` in the orthogonal group, and `TauCeti.unitarySpinCLift` is the homomorphism
from it to `Spinᶜ(4)` lifting the inclusion into the special orthogonal group. Being a continuous
homomorphism of Lie groups, it is smooth, for the smooth structure of `U(ℝ⁴, J₀)` given by any
data of an embedded Lie subgroup of the orthogonal group.

## Main results

* `TauCeti.contMDiff_unitarySpinCLift`: the lift `U(ℝ⁴, J₀) → Spinᶜ(4)` is smooth.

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

end TauCeti
