/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Restriction.Lp
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Restriction.Continuity
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Gauge transformations with Maurer–Cartan form in `ℓ¹W^{1,d/2}` are continuous

Let `G` be a closed subgroup of `U(n)` and let `d` be the dimension of `E`. A gauge transformation
of the critical class `G^{2,d/2}(Ω)` need not be continuous, and the one-form `O;x = dO O⁻¹` is in
general only in `W^{1,d/2}(Ω)`. If this form lies in the smaller space
`ℓ¹W^{1,d/2}(Ω) = B¹_{d/2,1}(Ω)` of restrictions (`TauCeti.BesovSpaceOn`), then `O` has a continuous
representative on `Ω`, and its values lie in `G` at every point of `Ω`.

Since `O` is unitary, `‖dO‖ ≤ √n ‖O;x‖` in the Frobenius norm. So the statement follows from
`TauCeti.BesovSpaceOn.continuousOn_preciseRepresentative_of_ae_norm_le`, which needs no regularity
of `dO` itself.

## Main declarations

* `ClosedSubgroup.exists_continuousOn_ae_eq_of_rightMaurerCartan_memBesov`: the criterion for
  `O;x ∈ B^s_{p,1}(Ω)` with `1 < d / p ≤ s + 1`.
* `ClosedSubgroup.MemWkpLoc.exists_continuousOn_ae_eq_of_rightMaurerCartan`: the case `s = 1`,
  `p = d / 2`, for gauge transformations of class `G^{2,d/2}_loc(Ω)`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemma 3.17).
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

-- As in `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`, weak derivatives of matrix-valued maps are
-- bound without a type ascription, so that their codomain carries the topology of the norm. For the
-- same reason the space of values of the Besov functions is written out.

variable {n E : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : ClosedSubgroup (Matrix.unitaryGroup n ℂ)} {Ω : Opens E} {O : E → Matrix n n ℂ}
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If `b * a = 1`, then multiplying the values of a linear map `D` on the right by `b` divides its
norm by at most `‖a‖`. -/
private theorem norm_le_norm_precompL_mul_of_mul_eq_one {V 𝔸 : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (D : V →L[ℝ] 𝔸) {a b : 𝔸}
    (h : b * a = 1) : ‖D‖ ≤ ‖a‖ * ‖(ContinuousLinearMap.mul ℝ 𝔸).precompL V D b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set A := (ContinuousLinearMap.mul ℝ 𝔸).precompL V D b
  calc ‖D v‖ = ‖A v * a‖ := by simp [A, mul_assoc, h]
    _ ≤ ‖A v‖ * ‖a‖ := norm_mul_le _ _
    _ ≤ ‖A‖ * ‖v‖ * ‖a‖ := by gcongr; exact A.le_opNorm v
    _ = ‖a‖ * ‖A‖ * ‖v‖ := by ring

/-- **Continuity of gauge transformations with Maurer–Cartan form at the Besov endpoint.** Let
`O` take values in `G` almost everywhere on `Ω`, with weak derivative `D`, and let
`1 < d / p ≤ s + 1`, where `d` is the dimension of `E`. If the one-form `v ↦ (∂ᵥO) O⁻¹` is an
element of `B^s_{p,1}(Ω)`, then `O` agrees almost everywhere on `Ω` with a function
continuous on `Ω` whose values on `Ω` lie in `G`. -/
theorem exists_continuousOn_ae_eq_of_rightMaurerCartan_memBesov (hs : 0 < s)
    (hp : 1 < finrank ℝ E * p.toReal⁻¹) (hsp : finrank ℝ E * p.toReal⁻¹ ≤ s + 1)
    (hO : ∀ᵐ x ∂volume.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' G)
    {D} (hD : TauCeti.HasWeakFDerivOn volume Ω O D)
    (a : TauCeti.BesovSpaceOn (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n ℂ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _) φ s p 1 Ω)
    (ha : TauCeti.BesovSpaceOn.toLpCLM _ φ p 1 Ω hs a =ᵐ[volume.restrict Ω]
      fun x ↦ (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompL E (D x) (O x)⁻¹) :
    ∃ g : E → Matrix n n ℂ, ContinuousOn g Ω ∧
      (∀ x ∈ Ω, g x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' G) ∧
      O =ᵐ[volume.restrict Ω] g := by
  have hbound : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖D x‖ ≤ √(Fintype.card n) * ‖TauCeti.BesovSpaceOn.toLpCLM _ φ p 1 Ω hs a x‖ := by
    filter_upwards [hO, ha] with x ⟨g, _, hg⟩ hax
    have hunit : (O x)⁻¹ * O x = 1 := by
      rw [← hg, Matrix.UnitaryGroup.coe_nonsing_inv]
      exact Matrix.UnitaryGroup.star_mul_self g
    have hnorm : ‖O x‖ = √(Fintype.card n) :=
      hg ▸ Matrix.frobenius_norm_of_mem_unitaryGroup _ g.property
    rw [hax, ← hnorm]
    exact norm_le_norm_precompL_mul_of_mul_eq_one (D x) hunit
  have hcont := TauCeti.BesovSpaceOn.continuousOn_preciseRepresentative_of_ae_norm_le hs hp hsp hD a
    hbound
  have hae := TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative (μ := volume) Ω.isOpen
    hD.locallyIntegrableOn
  refine ⟨_, hcont, ContinuousOn.mapsTo_of_ae_mem (μ := volume) Ω.isOpen hcont
    G.isCompact_image_coe_matrix.isClosed ?_, hae⟩
  filter_upwards [hae, hO] with x hx hOx
  rwa [← hx]

/-- **Continuity of critical gauge transformations with Maurer–Cartan form in `ℓ¹W^{1,d/2}`**
(Oh and Tataru, Lemma 3.17). Let `O ∈ G^{2,d/2}_loc(Ω)` have weak derivative `D`, where `d` is the
dimension of `E`. If the one-form `O;v = (∂ᵥO) O⁻¹` is an element of
`ℓ¹W^{1,d/2}(Ω) = B¹_{d/2,1}(Ω)`, then `O` agrees almost everywhere on `Ω` with a function
continuous on `Ω` whose values on `Ω` lie in `G`. By `ClosedSubgroup.MemWkp.memWkpLoc` this
applies to `O ∈ G^{2,d/2}(Ω)`. -/
theorem MemWkpLoc.exists_continuousOn_ae_eq_of_rightMaurerCartan
    [Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E / 2)] (hO : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O)
    {D} (hD : TauCeti.HasWeakFDerivOn volume Ω O D)
    (a : TauCeti.BesovSpaceOn (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n ℂ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _) φ 1 (finrank ℝ E / 2) 1 Ω)
    (ha : TauCeti.BesovSpaceOn.toLpCLM _ φ (finrank ℝ E / 2) 1 Ω one_pos a =ᵐ[volume.restrict Ω]
      fun x ↦ (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompL E (D x) (O x)⁻¹) :
    ∃ g : E → Matrix n n ℂ, ContinuousOn g Ω ∧
      (∀ x ∈ Ω, g x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' G) ∧
      O =ᵐ[volume.restrict Ω] g := by
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := Fact.out
    rw [Nat.cast_eq_zero.1 h0] at h1
    simp at h1
  have hexp : finrank ℝ E * ((finrank ℝ E / 2 : ℝ≥0∞)).toReal⁻¹ = (2 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    field_simp
  exact exists_continuousOn_ae_eq_of_rightMaurerCartan_memBesov one_pos (by rw [hexp]; norm_num)
    (by rw [hexp]; norm_num) hO.ae_mem hD a ha

end ClosedSubgroup
