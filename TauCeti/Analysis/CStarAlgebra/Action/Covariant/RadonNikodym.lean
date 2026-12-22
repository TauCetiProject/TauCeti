/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.GNS
public import TauCeti.Analysis.CStarAlgebra.GNS.RadonNikodym

/-!
# Equivariance of the GNS Radon–Nikodym operator

For a point-norm continuous action `α` of a topological group `G` on a possibly nonunital
C⋆-algebra `A` and an `α`-invariant positive functional `f`, the GNS Radon–Nikodym operator
`f.gnsRadonNikodym g` of any `α`-invariant positive functional `g` dominated by a scalar multiple
of `f` commutes with the GNS implementing unitary group `α.gnsImplementingGroup hf`
(`TauCeti.CStarAction.gnsImplementingGroup_commute_gnsRadonNikodym`).

## Main statements

* `TauCeti.CStarAction.gnsImplementingGroup_commute_gnsRadonNikodym`: equivariance of the GNS
  Radon–Nikodym operator under the implementing unitary group.
-/

public section

noncomputable section

open PositiveLinearMap
open scoped ComplexOrder InnerProductSpace

namespace TauCeti.CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] (α : CStarAction G A) {f : A →ₚ[ℂ] ℂ}
  (hf : ∀ g a, f (α g a) = f a)

/-- The GNS Radon–Nikodym operator of an `α`-invariant dominated functional commutes with the
GNS implementing unitary group. -/
theorem gnsImplementingGroup_commute_gnsRadonNikodym
    {g : A →ₚ[ℂ] ℂ} {C : ℝ} (hfg : ∀ a, 0 ≤ a → g a ≤ (C : ℂ) * f a)
    (hg : ∀ t a, g (α t a) = g a) (t : G) :
    Commute (α.gnsImplementingGroup hf t) (f.gnsRadonNikodym g) := by
  let U := α.gnsImplementingGroup hf
  have hU := α.isUnitary_gnsImplementingGroup hf
  rw [commute_iff_eq]
  refine f.eq_of_inner_toGNS_eq fun a b => ?_
  calc ⟪f.toGNS a, (U t * f.gnsRadonNikodym g) (f.toGNS b)⟫_ℂ
      = ⟪U t⁻¹ (f.toGNS a), f.gnsRadonNikodym g (f.toGNS b)⟫_ℂ := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left (U t),
          hU.adjoint_eq_inv t]
    _ = g (star (α t⁻¹ a) * b) := by
        rw [α.gnsImplementingGroup_apply_toGNS hf, inner_gnsRadonNikodym_toGNS hfg]
    _ = g (α t⁻¹ (star a * α t b)) := by
        rw [map_mul (α t⁻¹), map_star (α t⁻¹), ← CStarAction.mul_apply, inv_mul_cancel,
          CStarAction.one_apply]
    _ = g (star a * α t b) := hg t⁻¹ _
    _ = ⟪f.toGNS a, (f.gnsRadonNikodym g * U t) (f.toGNS b)⟫_ℂ := by
        rw [mul_apply_eq_comp, α.gnsImplementingGroup_apply_toGNS hf,
          inner_gnsRadonNikodym_toGNS hfg]

end TauCeti.CStarAction
