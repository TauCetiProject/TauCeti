/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
import Mathlib.Tactic.TypeStar

/-!
# Dilations of discrete submodule quotients

`Submodule.orbitRelQuotientDilation` descends multiplication by a unit to the quotients by
two discrete submodules related by that unit. The same linear quotient construction
gives the inverse, induced by multiplication by the inverse unit.

## References

* The complex-torus descent is based on
  [TorusAffineDescent.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusAffineDescent.lean#L26)
  in shuxuezhuyi/lean-low-dimensional-topology, under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open scoped ContDiff Manifold Pointwise

namespace Submodule

variable {𝕜 R E : Type*} [NontriviallyNormedField 𝕜] [Ring R] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Module R E] [SMulCommClass 𝕜 R E] [LocallyCompactSpace E]
  (L L' : Submodule R E)
  [DiscreteTopology L] [DiscreteTopology L'] {n : ℕ∞ω}

/-- A unit `u` carrying one discrete submodule onto another induces the `C^n` diffeomorphism
`[x] ↦ [u • x]` of the two quotients. -/
def orbitRelQuotientDilation (u : 𝕜ˣ) (h : u • L = L') :
    AddAction.orbitRel.Quotient L E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ AddAction.orbitRel.Quotient L' E :=
  -- The image under the scalar-multiplication linear map is the pointwise scalar action.
  L.orbitRelQuotientDiffeomorph L' (DistribMulAction.toLinearEquiv R E u) h
    (contDiff_const_smul (u : 𝕜)) (contDiff_const_smul (↑u⁻¹ : 𝕜))

/-- The dilation sends the class of `x` to the class of `u • x`. -/
@[simp]
theorem orbitRelQuotientDilation_mk (u : 𝕜ˣ) (h : u • L = L') (x : E) :
    L.orbitRelQuotientDilation L' (n := n) u h (_root_.Quotient.mk (AddAction.orbitRel L E) x) =
      _root_.Quotient.mk (AddAction.orbitRel L' E) (u • x) := by
  let e := DistribMulAction.toLinearEquiv R E u
  exact (congrFun (L.coe_orbitRelQuotientDiffeomorph L' e h
      (contDiff_const_smul (u : 𝕜)) (contDiff_const_smul (↑u⁻¹ : 𝕜))) _).trans
    (L.orbitRelQuotientCongr_mk L' e h x)

/-- The inverse dilation sends the class of `x` to the class of `u⁻¹ • x`. -/
@[simp]
theorem orbitRelQuotientDilation_symm_mk (u : 𝕜ˣ) (h : u • L = L') (x : E) :
    (L.orbitRelQuotientDilation L' (n := n) u h).symm
        (_root_.Quotient.mk (AddAction.orbitRel L' E) x) =
      _root_.Quotient.mk (AddAction.orbitRel L E) (u⁻¹ • x) := by
  apply (L.orbitRelQuotientDilation L' (n := n) u h).toEquiv.symm_apply_eq.mpr
  simpa only [Diffeomorph.coe_toEquiv, smul_inv_smul] using
    (L.orbitRelQuotientDilation_mk L' (n := n) u h (u⁻¹ • x)).symm

end Submodule
