/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.Integral
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator

/-!
# The normalised idempotent of a compact group

Let `G` be a compact Hausdorff topological group (more precisely, `G` itself is a compact open
subgroup) and `μ` an `A`-valued Haar measure with `μ(G)` a unit, so that `e_G = μ(G)⁻¹ 1_G` is
defined (`TauCeti.HeckeAlgebra.normalizedIndicator`). Then `e_G * f = (∫ f) e_G` for every `f` in
the Hecke algebra.

The function `F = e_G * f` satisfies `e_G * F = F`, as `e_G` is idempotent, so it is left
`G`-invariant (`TauCeti.HeckeAlgebra.normalizedIndicator_mul_eq_iff`), hence constant, `F = c e_G`.
Integrating, `c = c ∫ e_G = ∫ F = (∫ e_G)(∫ f) = ∫ f`
(`TauCeti.HeckeAlgebra.integral_mul`).

This is the third Check of `SmoothRepresentationsOfLocalGroups` SR.1.1 *hecke-idempotent*.
-/

public section

open LocallyConstant

namespace TauCeti.Examples.CompactHeckeIdempotent

open HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {μ : HaarMeasureWithValues A G} {hG : IsCompact ((⊤ : OpenSubgroup G) : Set G)}
  (h : IsUnit (μ ((⊤ : OpenSubgroup G).toCompactOpens hG)))

/-- The normalised idempotent `e_G` of a compact group has integral `1`. -/
theorem integral_normalizedIndicator_top :
    μ.integral (normalizedIndicator μ ⊤ hG h).toCompactlySupported = 1 := by
  rw [normalizedIndicator_eq_smul, toCompactlySupported_smul, map_smul,
    CompactOpensAddContent.integral_compactOpenIndicator, smul_eq_mul, smul_eq_mul, mul_one]
  exact Units.inv_mul_of_eq h.unit_spec

/-- A function on a compact group fixed by `e_G` is constant: it is `F(1) μ(G) e_G`. -/
theorem eq_smul_normalizedIndicator_top {F : HeckeAlgebra μ}
    (hF : normalizedIndicator μ ⊤ hG h * F = F) :
    F = (F.toCompactlySupported.val 1 * μ ((⊤ : OpenSubgroup G).toCompactOpens hG)) •
      normalizedIndicator μ ⊤ hG h := by
  ext x
  have hx := (normalizedIndicator_mul_eq_iff h F).1 hF x trivial 1
  rw [mul_one] at hx
  rw [hx, toCompactlySupported_smul, Submodule.coe_smul, LocallyConstant.coe_smul, Pi.smul_apply,
    normalizedIndicator_apply, Set.indicator_of_mem (by simp), smul_eq_mul]
  -- `h.unit` is `μ(G)` as a unit
  exact (Units.mul_inv_cancel_right _ h.unit).symm

/-- **`e_G * f = (∫ f) e_G`** for the normalised idempotent `e_G` of a compact group. -/
theorem normalizedIndicator_top_mul (f : HeckeAlgebra μ) :
    normalizedIndicator μ ⊤ hG h * f =
      μ.integral f.toCompactlySupported • normalizedIndicator μ ⊤ hG h := by
  set e := normalizedIndicator μ ⊤ hG h
  have he : IsIdempotentElem e := isIdempotentElem_normalizedIndicator h
  have hF : e * (e * f) = e * f := by rw [← mul_assoc, he.eq]
  have hc := eq_smul_normalizedIndicator_top h hF
  -- integrate both sides of `e * f = c • e`
  have hint := integral_mul e f
  rw [integral_normalizedIndicator_top, one_mul] at hint
  conv_lhs at hint => rw [hc, toCompactlySupported_smul, map_smul,
    integral_normalizedIndicator_top, smul_eq_mul, mul_one]
  rw [← hint]
  exact hc

end TauCeti.Examples.CompactHeckeIdempotent
