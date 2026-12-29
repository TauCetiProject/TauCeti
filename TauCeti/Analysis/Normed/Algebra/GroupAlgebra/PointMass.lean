/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
public import TauCeti.MeasureTheory.Measure.Count.Topology

/-!
# Point masses in the convolution algebra of a discrete group

For a discrete group `G` the convolution algebra `ℓ¹(G)` is `TauCeti.L1GroupAlgebra 𝕜 count`, for
the counting measure on `G`. This file defines the point mass `δ_g`, the indicator function of
`{g}`, as the element `TauCeti.L1GroupAlgebra.pointMass 𝕜 g` of this algebra. It has norm `1`
(`TauCeti.L1GroupAlgebra.norm_pointMass`), and `δ_g * δ_h = δ_(g * h)`
(`TauCeti.L1GroupAlgebra.pointMass_mul_pointMass`).

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, Clarendon Press (2000), §3.3.
-/

public section

open MeasureTheory MeasureTheory.Measure Set

namespace TauCeti.L1GroupAlgebra

variable {G 𝕜 : Type*} [MeasurableSpace G] [RCLike 𝕜]

section MeasurableSingletonClass

variable [MeasurableSingletonClass G]

/-- The indicator function of a point is integrable for the counting measure. -/
private theorem integrable_indicator_singleton (g : G) :
    Integrable (indicator {g} 1 : G → 𝕜) count :=
  (integrable_indicator_iff (measurableSet_singleton _)).2 <|
    integrableOn_const (by simp) (by simp)

variable (𝕜) in
/-- The point mass `δ_g` in `ℓ¹(G)`: the class of the indicator function of `{g}`. -/
noncomputable def pointMass (g : G) : L1GroupAlgebra 𝕜 (count : Measure G) :=
  ofIntegrable (integrable_indicator_singleton g)

/-- The point mass at `g` is the indicator function of `{g}`. This is an equality of functions, as
only the empty set is null for the counting measure. -/
@[simp]
theorem coeFn_ofConv_pointMass (g : G) : ⇑(pointMass 𝕜 g).ofConv = indicator {g} 1 :=
  funext (ae_count_iff.1 (coeFn_ofConv_ofIntegrable (integrable_indicator_singleton g)))

/-- Point masses have norm `1`. -/
@[simp]
theorem norm_pointMass (g : G) : ‖pointMass 𝕜 g‖ = 1 := by
  simp only [norm_eq_integral_norm, coeFn_ofConv_pointMass, norm_indicator_eq_indicator_norm,
    Pi.one_apply, norm_one]
  rw [integral_indicator (measurableSet_singleton _)]
  simp

end MeasurableSingletonClass

/-- The convolution of the point masses at `g` and `h` is the point mass at `g * h`. -/
@[simp]
theorem pointMass_mul_pointMass [Group G] [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (g h : G) : pointMass 𝕜 g * pointMass 𝕜 h = pointMass 𝕜 (g * h) := by
  ext1
  refine Lp.ext ((ofConv_mul_ae_eq _ _).trans (.of_forall fun x ↦ ?_))
  have key (y : G) :
      indicator {g} (1 : G → 𝕜) y * indicator {h} (1 : G → 𝕜) (y⁻¹ * x) =
        indicator {g} (fun y ↦ indicator {h} (1 : G → 𝕜) (y⁻¹ * x)) y := by
    by_cases hy : y = g <;> simp [hy]
  simp only [coeFn_ofConv_pointMass, key]
  rw [integral_indicator (measurableSet_singleton _)]
  classical simp [indicator_apply, inv_mul_eq_iff_eq_mul]

end TauCeti.L1GroupAlgebra
