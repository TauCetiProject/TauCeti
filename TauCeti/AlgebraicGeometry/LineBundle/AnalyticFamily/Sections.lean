/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Trivialization
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Coefficient
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Holomorphic trivializations of a line bundle and families of sections

Let `φ : V → X(ℂ)` be a holomorphic family of complex points of a scheme `X`, let `M` be a line
bundle on `X` and let `T` be a holomorphic trivialization of `M` along `φ`. This file proves that
the value `T.value s z` of a section `s` is nonzero where `s` does not vanish at `φ z`, and that `T`
can be compared with functions given only on a family of sections: if `q i` are sections of `M`,
over opens `U i`, that have no common zero along `φ`, and `w i` are holomorphic functions such that
at each `z` the values of the sections `q i` are one multiple `c` of the numbers `w i z`, then
`c` is an entire function of `z` without zeros.

This is how a trivialization is computed in practice, for instance from products of sections of two
line bundles, from pull-backs of sections, or from theta functions.

## Main results

* `TauCeti.SchemePointTopology.AnalyticTrivialization.value_ne_zero_of_mem_nonvanishingLocus`: the
  value of a section is nonzero where the section does not vanish.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_differentiable_value_eq_mul_of_family`:
  the comparison of a trivialization with a family of functions.
-/

public section

open AlgebraicGeometry CategoryTheory Filter IsLocalRing Topology

namespace TauCeti.SchemePointTopology.AnalyticTrivialization

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → Points (R := ℂ) f}
  {M : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- The value of a section of a line bundle is nonzero at every parameter `z` such that the section
does not vanish at the point `φ z`. -/
theorem value_ne_zero_of_mem_nonvanishingLocus (T : AnalyticTrivialization M φ) {U : X.Opens}
    (s : Γ(M, U)) {z : V} (hz : (φ z).val (closedPoint ℂ) ∈ M.nonvanishingLocus s) :
    T.value s z ≠ 0 := by
  obtain ⟨W, hW, t, ht⟩ := T.exists_value_ne_zero z
  intro h0
  let i : W ⊓ M.nonvanishingLocus s ⟶ W := homOfLE inf_le_left
  let j : W ⊓ M.nonvanishingLocus s ⟶ U :=
    homOfLE (inf_le_right.trans (Scheme.Modules.nonvanishingLocus_le s))
  have hzW : (φ z).val (closedPoint ℂ) ∈ W ⊓ M.nonvanishingLocus s := ⟨hW, hz⟩
  -- Near `φ z`, the section `t` is a multiple of `s`.
  obtain ⟨r, hr⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
    (s := s) inf_le_right j (M.presheaf.map i.op t)
  refine ht ?_
  rw [← T.value_res i t hzW, ← hr, T.value_smul, T.value_res j s hzW, h0, mul_zero]

/-- **Comparison of a holomorphic trivialization with a family of functions.** Let `q i` be sections
of a line bundle over opens `U i`, not all vanishing at any point `φ z`, and let `w i` be functions
on `V`, holomorphic at the parameters `z` with `φ z ∈ U i`. If at every `z` the values of the
sections `q i` with `φ z ∈ U i` are one multiple of the numbers `w i z`, then they differ by an
entire function without zeros. -/
theorem exists_differentiable_value_eq_mul_of_family (T : AnalyticTrivialization M φ)
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) {ι : Type*} {U : ι → X.Opens} (q : ∀ i, Γ(M, U i))
    {w : ι → V → ℂ}
    (hw : ∀ i z, (φ z).val (closedPoint ℂ) ∈ U i → AnalyticAt ℂ (w i) z)
    (hq : ∀ z, ∃ i, (φ z).val (closedPoint ℂ) ∈ M.nonvanishingLocus (q i))
    (hc : ∀ z, ∃ c : ℂ, ∀ i, (φ z).val (closedPoint ℂ) ∈ U i → T.value (q i) z = c * w i z) :
    ∃ u : V → ℂˣ, (Differentiable ℂ fun z ↦ (u z : ℂ)) ∧
      ∀ i z, (φ z).val (closedPoint ℂ) ∈ U i → T.value (q i) z = u z * w i z := by
  choose c hc using hc
  have hc₀ (z : V) : c z ≠ 0 := fun h0 ↦ by
    obtain ⟨i, hi⟩ := hq z
    refine T.value_ne_zero_of_mem_nonvanishingLocus (q i) hi ?_
    rw [hc z i (Scheme.Modules.nonvanishingLocus_le _ hi), h0, zero_mul]
  refine ⟨fun z ↦ Units.mk0 (c z) (hc₀ z), fun z ↦ ?_, fun i z hz ↦ by
    simpa only [Units.val_mk0] using hc z i hz⟩
  -- Near `z`, the function `c` is the quotient of the value of some `q i` by `w i`.
  obtain ⟨i, hi⟩ := hq z
  have hU := Scheme.Modules.nonvanishingLocus_le _ hi
  have hwz : w i z ≠ 0 := fun h0 ↦ T.value_ne_zero_of_mem_nonvanishingLocus (q i) hi <| by
    rw [hc z i hU, h0, mul_zero]
  refine AnalyticAt.differentiableAt (𝕜 := ℂ)
    (((T.analyticAt_value (q i) hU).div (hw i z hU) hwz).congr ?_)
  filter_upwards [(hφ z).eventually_mem hU, (hw i z hU).continuousAt.eventually_ne hwz]
    with y hy hy'
  rw [Pi.div_apply, hc y i hy, mul_div_cancel_right₀ _ hy', Units.val_mk0]

end TauCeti.SchemePointTopology.AnalyticTrivialization
