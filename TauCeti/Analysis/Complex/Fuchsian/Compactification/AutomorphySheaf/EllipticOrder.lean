/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite

/-!
# Orders of local automorphic forms at elliptic points

Let `τ` lie over `x` on the compactified quotient, with stabilizer of order `e` in the
effective group. A local section of the automorphy line bundle of order `m` at `x`
gives a form of order `m * e + r` at `τ`, where `r` is the order of the local frame
viewed as an automorphic form on the upper half-plane. This last order can be positive
even though the frame generates the sheaf on the quotient.

* `Subgroup.CompactifiedQuotient.IsAutomorphyFrame.analyticOrderAt_section` gives the formula
  in terms of the coefficient of a local form.
* `Subgroup.CompactifiedQuotient.analyticOrderAt_automorphyBundleSectionsEquiv` gives it
  directly for a section in the preferred trivialization of the automorphy line bundle.
* `Subgroup.CompactifiedQuotient.le_analyticOrderAt_automorphyBundleSectionsEquiv_iff`
  detects an arbitrary vanishing condition on the section by testing the form.

The formulas allow the zero germ, whose order is infinite.
-/

public section

open Filter MulAction Opposite TopologicalSpace UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Topology
open TauCeti (preferredChartReading extendSectionByZero holomorphicSectionSheaf)
open TauCeti.RiemannSurface

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

variable {Γ' : _root_.Subgroup SL(2, ℝ)} {k : ℤ}
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hk : -1 ∈ Γ' → Even k) {U : Opens Γ.CompactifiedQuotient}

/-- Vanishing order of the local form associated to a holomorphic section of the automorphy
line bundle. The preferred chart reading uses the section extended by zero outside `U`. -/
theorem analyticOrderAt_automorphyBundleSectionsEquiv
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    analyticOrderAt ((automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) ∘
          (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) =
      analyticOrderAt
        (preferredChartReading ℂ ℂ (extendSectionByZero ⇑s)
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)))
        (chartAt ℂ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
        Nat.card (stabilizer Γ τ) +
      analyticOrderAt (automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          ∘ (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) := by
  let x := ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)
  have hG := mem_automorphySections_iff.mp (automorphyBundleSectionsEquiv hΓ hk U s).property
  have heq : preferredChartReading ℂ ℂ (extendSectionByZero ⇑s) x =
      automorphyCoeff hΓ hk hG x ∘ (chartAt ℂ x).symm := by
    funext y
    rw [TauCeti.preferredChartReading_apply]
    exact trivializationAt_extendSectionByZero_eq_automorphyCoeff hΓ hk s x _
  rw [heq, automorphyCoeff_def]
  exact (isAutomorphyFrame_automorphyFrameAt hΓ hk x).analyticOrderAt_section hΓ.le hG
    ⟨hτ, mem_automorphyFrameDomain hΓ hk x⟩

/-- A section vanishes to order at least `n` precisely when the order of its associated
form is at least the ramification-weighted prescription plus the order of the frame.
Taking `n = ⊤` detects vanishing of the germ. -/
theorem le_analyticOrderAt_automorphyBundleSectionsEquiv_iff
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) (n : ℕ∞) :
    n * Nat.card (stabilizer Γ τ) +
        analyticOrderAt (automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          ∘ (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) ≤
      analyticOrderAt ((automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) ∘
          (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) ↔
      n ≤ analyticOrderAt
        (preferredChartReading ℂ ℂ (extendSectionByZero ⇑s)
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)))
        (chartAt ℂ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) := by
  have ho := analyticOrderAt_automorphyBundleSectionsEquiv hΓ hk s hτ
  let x := ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)
  have hf := (isAutomorphyFrame_automorphyFrameAt hΓ hk x).analyticOrderAt_ne_top hΓ.ge
    (τ := τ) (mem_automorphyFrameDomain hΓ hk x)
  rw [ho, ENat.add_le_add_iff_right hf,
    ENat.mul_le_mul_right_iff (Nat.cast_ne_zero.mpr (card_stabilizer_pos Γ τ).ne')
      (ENat.natCast_ne_top _)]

end Subgroup.CompactifiedQuotient
