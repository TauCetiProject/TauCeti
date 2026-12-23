/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.ComplexLineCone
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Mass control of approximately positive fields by a taming form

Let `ξ` be a field of two-vectors on a measure space `X`, for instance the density of a current
of degree two on a four-manifold, and let `J x` be an almost complex structure at each point, not
necessarily orthogonal, with `‖J x v‖ ≤ K ‖v‖`. If a two-form `Ω` tames every `J x`,
`Ω(v, J v) ≥ c₀ ‖v‖²`, and is bounded by `B`, then the pointwise estimate
`TauCeti.AlmostComplexStructure.mul_norm_le_mul_inner_add_mul_infDist_complexLineCone` integrates
to

`c₀ ∫ ‖ξ‖ ≤ K ∫ ⟪Ω, ξ⟫ + (K B + c₀) ∫ dist(ξ, cone(J))`

(`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`):
the total norm is controlled by the pairing with `Ω` and the integrated distance to the cone of
complex lines of `J`, its cone of positive `(1,1)` two-vectors. For an orthogonal `J`, this is the
cone of positive `(1,1)`-forms and `K = 1`.

**The Kähler form.** For a fixed orthogonal `J` on a four-dimensional space, the Kähler two-vector
`ω` tames `J` with `c₀ = 1` and has norm `√2`, so

`∫ ‖ξ‖ ≤ ∫ ⟪ω, ξ⟫ + (√2 + 1) ∫ dist(ξ, positiveCone)`

(`integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist`, in the namespace
`TauCeti.AlmostComplexStructure`), and, since the distance to the cone is at most the norm, the
pairing with `ω` is almost nonnegative, `-(√2 ∫ dist(ξ, positiveCone)) ≤ ∫ ⟪ω, ξ⟫`
(`TauCeti.AlmostComplexStructure.neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm`).
Hence if that pairing is at most `-a < 0` while the integrated distance is at most `K / √r`, then
`r ≤ 2 K² / a²` (`TauCeti.AlmostComplexStructure.le_two_mul_sq_div_sq_of_integral_infDist_le`).
The integrability of the distance to the cone used here holds along any integrable field and for
any set containing `0` (`MeasureTheory.Integrable.infDist_of_zero_mem`).

In Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic curve, the dilated
curvature currents are approximately positive for the normal linearization `J_N` of the almost
complex structure along the curve, which is in general not orthogonal for the fixed rescaled
metric, and their pairing with a taming form `Ω = k π^*ω_C + dλ` of `J_N`
(`TauCeti.exists_forall_div_two_mul_norm_sq_le_normalLinearization`) is a topological quantity,
`k m area(C)` for a current of transverse flux `m`. Its product-chart form is
`TauCeti.integral_wedge_smul_compContinuousLinearMap_fst_add_extDeriv`, and its global form over a
σ-compact preconnected surface with trivial normal line is
`TauCeti.integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ`. The cone defect is bounded by a
small error plus a small multiple of the mass itself. A second theorem absorbs that multiple: if
`∫ dist(ξ, cone(J)) ≤ ε + δ ∫ ‖ξ‖` with `(K B + c₀) δ < c₀` and `K B + c₀ ≥ 0`, then

`∫ ‖ξ‖ ≤ (K ∫ ⟪Ω, ξ⟫ + (K B + c₀) ε) / (c₀ - (K B + c₀) δ)`

(`TauCeti.AlmostComplexStructure.integral_norm_le_div_of_integral_infDist_le`).

**Changing the almost complex structure.** The taming form is a form for the limit structure
`J'`, such as `J_N`, while the cone defect is estimated for nearby structures `J`, such as the
normal dilations `J_a`. If `Ω` tames `J'` with constant `c₀`, `‖Ω‖ ≤ B` and
`‖J v - J' v‖ ≤ ε ‖v‖` with `ε B ≤ c₀`, then `Ω` tames `J` with constant `c₀ - ε B`, and

`(c₀ - ε B) ∫ dist(ξ, cone(J')) ≤ c₀ ∫ dist(ξ, cone(J)) + ε B ∫ ‖ξ‖`

(`TauCeti.AlmostComplexStructure.sub_mul_mul_integral_infDist_complexLineCone_le`). When `ε` is
small compared with `c₀ / B` and `c₀² / ((K B + c₀) B)`, this gives

`∫ dist(ξ, cone(J')) ≤ (1 + (2 B / c₀) ε) ∫ dist(ξ, cone(J)) + (2 B / c₀) ε ∫ ‖ξ‖`,
`(c₀ / 2) ∫ ‖ξ‖ ≤ K ∫ ⟪Ω, ξ⟫ + 2 (K B + c₀) ∫ dist(ξ, cone(J))`

(`TauCeti.AlmostComplexStructure.integral_infDist_complexLineCone_le_add_mul_integral_norm`,
`TauCeti.AlmostComplexStructure.`
`div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`), the second by
absorbing a small multiple of the mass. The constants depend only on `c₀`, `K` and `B`, so they
are uniform along a family of structures `Jᵢ i` converging to `J'` at a rate `ε i → 0` along a
filter: both estimates then hold eventually, for every `ξ`
(`TauCeti.AlmostComplexStructure.`
`eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm`,
`TauCeti.AlmostComplexStructure.`
`eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`). For the
normal dilations of an almost complex structure along a curve, with `ε = O(a)`, see
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect`.

**Currents given by two-forms.** A current of degree two with a density is a field `T` of
two-forms, and its pairing with `Ω` is the integral of the top form `T ∧ Ω`, not of an inner
product. On an oriented four-dimensional space let `ξ_T` be the two-vector representing `T`,
`T(u, w) = ⟪ξ_T, u ∧ w⟫`. On a positively oriented orthonormal basis `b`,
`(T ∧ Ω)(b) = ⟪ξ_Ω, ⋆ξ_T⟫` (`Orientation.wedge_apply_orthonormalBasis_eq_inner`), so `⋆ξ_T` is the
two-vector density of the current `φ ↦ ∫ T ∧ φ`. The Hodge star is an isometry, so the two
estimates above, applied to `⋆ξ_T`, hold with the wedge pairing:

`c₀ ∫ ‖ξ_T‖ ≤ K ∫ (T ∧ Ω)(b) + (K B + c₀) ∫ dist(⋆ξ_T, cone(J))`

(`mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar`, in the namespace
`TauCeti.AlmostComplexStructure` like the other results here), and the absorbed form
`integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le`. These are the
forms in which the integral of `T ∧ Ω` can be replaced by its topological value `k m area(C)`.
For a family `Tᵢ` whose pairing is at most `P` and whose cone defect is at most
`εᵢ + δᵢ ∫ ‖ξ_(Tᵢ)‖` with `εᵢ, δᵢ → 0`, the absorbed form gives eventually
`∫ ‖ξ_(Tᵢ)‖ ≤ 2 (K P + (K B + c₀)) / c₀`, a bound depending on the family only through `P`
(`eventually_integral_norm_le_of_integral_infDist_hodgeStar_le`).
When `J` has a positively oriented unitary frame, the Hodge star moreover preserves the cone of
positive `(1,1)`-forms (`TauCeti.AlmostComplexStructure.infDist_hodgeStar_positiveCone`), and the
cone defect may be read on `ξ_T` itself, the representation in which the cone defect of the cutoff
current is estimated:

`c₀ ∫ ‖ξ_T‖ ≤ ∫ (T ∧ Ω)(b) + (B + c₀) ∫ dist(ξ_T, positiveCone)`

(`TauCeti.AlmostComplexStructure.mul_integral_norm_le_integral_wedge_add_mul_integral_infDist`),
with the absorbed form
`TauCeti.AlmostComplexStructure.integral_norm_le_integral_wedge_add_mul_div_of_integral_infDist_le`.

The norm here is the inner product norm of two-vectors, which bounds the mass norm of the
corresponding current up to a constant depending only on the dimension. The pointwise mass of a
current is the mass norm of its two-vector density (here `⋆ξ_T`, which has the same inner product
norm as `ξ_T`), the norm dual to the comass of forms. On an `n`-dimensional space the comass is
at most the inner product norm (`ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self`)
and at least `1 / √(n choose 2)` times it
(`ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le`), so dually the mass norm lies
between the inner product norm and `√(n choose 2)` times it.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory Metric Module exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : X → AlmostComplexStructure V} {c₀ K B : ℝ}

section TwoVector

variable {Ω ξ : X → ⋀[ℝ]^2 V}

/-- **Mass control by a taming form and the cone defect.** If, almost everywhere, `Ω x` tames the
almost complex structure `J x` with constant `c₀ ≥ 0`, `‖J x v‖ ≤ K ‖v‖` and `‖Ω x‖ ≤ B`, then a
field `ξ` of two-vectors satisfies

`c₀ ∫ ‖ξ‖ ≤ K ∫ ⟪Ω, ξ⟫ + (K B + c₀) ∫ dist(ξ, cone(J))`,

where `cone(J x)` is the cone of complex lines of `J x`. No orthogonality of `J x` is needed. -/
theorem mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist (hc₀ : 0 ≤ c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J x v]⟫)
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖) (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) (hP : Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ * ∫ x, ‖ξ x‖ ∂μ ≤ K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ +
      (K * B + c₀) * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hP.const_mul _) (hD.const_mul _)]
  refine integral_mono_ae (hξ.const_mul _) ((hP.const_mul _).add (hD.const_mul _)) ?_
  filter_upwards [hΩ, hK, hB] with x hΩx hKx hBx
  exact mul_norm_le_mul_inner_add_mul_infDist_complexLineCone hc₀ hΩx hKx hBx (ξ x)

/-- **Absorption of a small multiple of the mass.** Under the hypotheses of
`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`,
with `K B + c₀ ≥ 0`, suppose the cone defect is at most `ε` plus a small multiple `δ` of the total
norm, `∫ dist(ξ, cone(J)) ≤ ε + δ ∫ ‖ξ‖`, where `(K B + c₀) δ < c₀`. Then

`∫ ‖ξ‖ ≤ (K ∫ ⟪Ω, ξ⟫ + (K B + c₀) ε) / (c₀ - (K B + c₀) δ)`. -/
theorem integral_norm_le_div_of_integral_infDist_le (hc₀ : 0 ≤ c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J x v]⟫)
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖) (hA : 0 ≤ K * B + c₀) (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) (hP : Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    {ε δ : ℝ}
    (hDle : ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε + δ * ∫ x, ‖ξ x‖ ∂μ)
    (hδ : (K * B + c₀) * δ < c₀) :
    ∫ x, ‖ξ x‖ ∂μ ≤ (K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ + (K * B + c₀) * ε) / (c₀ - (K * B + c₀) * δ) := by
  have h := mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist hc₀ hΩ hK hB hξ hP hD
  have h' := mul_le_mul_of_nonneg_left hDle hA
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-! ### Changing the almost complex structure -/

section Change

variable {J' : X → AlmostComplexStructure V} {ε : ℝ}

/-- The pointwise form of
`TauCeti.AlmostComplexStructure.sub_mul_mul_integral_infDist_complexLineCone_le`. -/
private theorem sub_mul_mul_infDist_complexLineCone_le {J J' : AlmostComplexStructure V}
    {Ω : ⋀[ℝ]^2 V} (hΩ : ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω, ιMulti ℝ 2 ![v, J' v]⟫) (hB : ‖Ω‖ ≤ B)
    (hε : ∀ v, ‖J v - J' v‖ ≤ ε * ‖v‖) (hc : ε * B ≤ c₀) (η : ⋀[ℝ]^2 V) :
    (c₀ - ε * B) * infDist η (J'.complexLineCone : Set (⋀[ℝ]^2 V)) ≤
      c₀ * infDist η (J.complexLineCone : Set (⋀[ℝ]^2 V)) + ε * B * ‖η‖ := by
  have h := mul_infDist_complexLineCone_le (J := J) (J' := J') (sub_nonneg.2 hc)
    (sub_mul_mul_norm_sq_le_inner_ιMulti hΩ hB hε) hB
    (fun v ↦ norm_sub_rev (J' v) (J v) ▸ hε v) η
  linarith

/-- **The cone defect for a tamed almost complex structure through that of a nearby one.** Let
`Ω x` tame `J' x` with constant `c₀`, `Ω x (v, J' x v) ≥ c₀ ‖v‖²`, with `‖Ω x‖ ≤ B`, and let `J x`
be almost complex structures with `‖J x v - J' x v‖ ≤ ε ‖v‖` and `ε B ≤ c₀`, the three bounds
holding almost everywhere. Then

`(c₀ - ε B) ∫ dist(ξ, cone(J')) ≤ c₀ ∫ dist(ξ, cone(J)) + ε B ∫ ‖ξ‖`.

Here `Ω` tames the structures `J x` with constant `c₀ - ε B`
(`TauCeti.AlmostComplexStructure.sub_mul_mul_norm_sq_le_inner_ιMulti`), and the cone defect moves
by `TauCeti.AlmostComplexStructure.mul_integral_infDist_complexLineCone_le`. -/
theorem sub_mul_mul_integral_infDist_complexLineCone_le
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hε : ∀ᵐ x ∂μ, ∀ v, ‖J x v - J' x v‖ ≤ ε * ‖v‖) (hc : ε * B ≤ c₀)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) :
    (c₀ - ε * B) * ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      c₀ * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
        ε * B * ∫ x, ‖ξ x‖ ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hD.const_mul _) (hξ.const_mul _)]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (sub_nonneg.2 hc) infDist_nonneg)
    ((hD.const_mul _).add (hξ.const_mul _)) ?_
  filter_upwards [hΩ, hB, hε] with x hΩx hBx hεx
  exact sub_mul_mul_infDist_complexLineCone_le hΩx hBx hεx hc (ξ x)

/-- **The cone defect for a tamed almost complex structure, up to `1 + O(ε)` and `O(ε)` times the
mass.** Let `Ω x` tame `J' x` with constant `c₀ > 0`, with `‖Ω x‖ ≤ B`, and let `J x` be almost
complex structures with `‖J x v - J' x v‖ ≤ ε ‖v‖` and `ε B ≤ c₀ / 2`, the three bounds holding
almost everywhere. Then

`∫ dist(ξ, cone(J')) ≤ (1 + (2 B / c₀) ε) ∫ dist(ξ, cone(J)) + (2 B / c₀) ε ∫ ‖ξ‖`. -/
theorem integral_infDist_complexLineCone_le_add_mul_integral_norm (hc₀ : 0 < c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hε : ∀ᵐ x ∂μ, ∀ v, ‖J x v - J' x v‖ ≤ ε * ‖v‖) (hc : ε * B ≤ c₀ / 2)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) :
    ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      (1 + 2 * B / c₀ * ε) * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
        2 * B / c₀ * ε * ∫ x, ‖ξ x‖ ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hD.const_mul _) (hξ.const_mul _)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ infDist_nonneg)
    ((hD.const_mul _).add (hξ.const_mul _)) ?_
  filter_upwards [hΩ, hB, hε] with x hΩx hBx hεx
  rcases TauCeti.subsingleton_or_nonneg_of_norm_le hεx with _ | hε₀
  · simp [exteriorPower.eq_zero_of_finrank_lt 2 (by simp [finrank_zero_of_subsingleton]) (ξ x),
      infDist_zero_of_mem (zero_mem _)]
  have h := sub_mul_mul_infDist_complexLineCone_le hΩx hBx hεx (by linarith) (ξ x)
  set d := infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))
  set d' := infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V))
  have hd' : 0 ≤ d' := infDist_nonneg
  have hεB : 0 ≤ ε * B := mul_nonneg hε₀ ((norm_nonneg _).trans hBx)
  -- From `(c₀ - ε B) d' ≤ c₀ d + ε B ‖ξ‖`: `c₀ d' ≤ c₀ d + ε B (d' + ‖ξ‖)` and
  -- `d' ≤ 2 d + ‖ξ‖`, so `c₀ d' ≤ c₀ d + 2 ε B (d + ‖ξ‖)`.
  have hd'le : d' ≤ 2 * d + ‖ξ x‖ := by
    nlinarith [mul_le_mul_of_nonneg_right (show c₀ / 2 ≤ c₀ - ε * B by linarith) hd',
      norm_nonneg (ξ x)]
  rw [show (1 + 2 * B / c₀ * ε) * d + 2 * B / c₀ * ε * ‖ξ x‖ =
      (c₀ * d + 2 * (ε * B) * (d + ‖ξ x‖)) / c₀ by field_simp; ring, le_div_iff₀ hc₀]
  nlinarith [mul_le_mul_of_nonneg_left hd'le hεB]

/-- **Mass control through the cone defect of a nearby almost complex structure.** Let `Ω x` tame
`J' x` with constant `c₀ > 0`, with `‖J' x v‖ ≤ K ‖v‖` and `‖Ω x‖ ≤ B`, and let `J x` be almost
complex structures with `‖J x v - J' x v‖ ≤ ε ‖v‖`, the four bounds holding almost everywhere,
where `ε` is small: `ε B ≤ c₀ / 2` and `4 (K B + c₀) ε B ≤ c₀²`. Then a field `ξ` of two-vectors
satisfies

`(c₀ / 2) ∫ ‖ξ‖ ≤ K ∫ ⟪Ω, ξ⟫ + 2 (K B + c₀) ∫ dist(ξ, cone(J))`.

The taming form is one for `J'`, while the cone defect is that for `J`. The proof inserts the
comparison of the two cone defects into
`TauCeti.AlmostComplexStructure.mul_norm_le_mul_inner_add_mul_infDist_complexLineCone` for `J'` at
each point, and integrates. -/
theorem div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist (hc₀ : 0 < c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J' x v‖ ≤ K * ‖v‖) (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hε : ∀ᵐ x ∂μ, ∀ v, ‖J x v - J' x v‖ ≤ ε * ‖v‖) (hc : ε * B ≤ c₀ / 2)
    (hc' : 4 * (K * B + c₀) * (ε * B) ≤ c₀ ^ 2)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) (hP : Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ / 2 * ∫ x, ‖ξ x‖ ∂μ ≤ K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ +
      2 * (K * B + c₀) * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hP.const_mul _) (hD.const_mul _)]
  refine integral_mono_ae (hξ.const_mul _) ((hP.const_mul _).add (hD.const_mul _)) ?_
  filter_upwards [hΩ, hK, hB, hε] with x hΩx hKx hBx hεx
  rcases TauCeti.subsingleton_or_nonneg_of_norm_le hKx with _ | hK₀
  · simp [exteriorPower.eq_zero_of_finrank_lt 2 (by simp [finrank_zero_of_subsingleton]) (ξ x),
      infDist_zero_of_mem (zero_mem _)]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hBx
  have hcone := sub_mul_mul_infDist_complexLineCone_le hΩx hBx hεx (by linarith) (ξ x)
  have h := mul_norm_le_mul_inner_add_mul_infDist_complexLineCone hc₀.le hΩx hKx hBx (ξ x)
  set d := infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))
  set d' := infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V))
  have hd' : 0 ≤ d' := infDist_nonneg
  -- From `(c₀ - ε B) d' ≤ c₀ d + ε B ‖ξ‖` and `c₀ - ε B ≥ c₀ / 2`:
  -- `d' ≤ 2 d + (2 ε B / c₀) ‖ξ‖`.
  have hd'le : d' ≤ 2 * d + 2 * (ε * B) / c₀ * ‖ξ x‖ := by
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith [mul_le_mul_of_nonneg_right (show c₀ / 2 ≤ c₀ - ε * B by linarith) hd']
  -- The absorbed multiple of the mass is small: `(K B + c₀) (2 ε B / c₀) ≤ c₀ / 2`.
  have hδ : (K * B + c₀) * (2 * (ε * B) / c₀) ≤ c₀ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hc₀]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hd'le (show 0 ≤ K * B + c₀ by positivity),
    mul_le_mul_of_nonneg_right hδ (norm_nonneg (ξ x))]

section Eventually

open Filter Topology

variable {ι : Type*} {l : Filter ι} {Jᵢ : ι → X → AlmostComplexStructure V} {ε : ι → ℝ}

/-- **The cone defect for a tamed almost complex structure along converging structures.** Let
`Ω x` tame `J' x` with constant `c₀ > 0`, with `‖Ω x‖ ≤ B`, and let `Jᵢ i x` be almost complex
structures, indexed along a filter `l`, with eventually `‖Jᵢ i x v - J' x v‖ ≤ ε i ‖v‖`, where
`ε i → 0` and the bounds hold almost everywhere in `x`. Then eventually, for every field `ξ`,

`∫ dist(ξ, cone(J')) ≤ (1 + (2 B / c₀) ε i) ∫ dist(ξ, cone(Jᵢ i)) + (2 B / c₀) ε i ∫ ‖ξ‖`.

Applied to `ε a = C |a|` along `𝓝[≠] 0`, this is a `1 + O(a)`, `O(a)` estimate. -/
theorem eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm (hc₀ : 0 < c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B) (hε : Tendsto ε l (𝓝 0))
    (hJ : ∀ᶠ i in l, ∀ᵐ x ∂μ, ∀ v, ‖Jᵢ i x v - J' x v‖ ≤ ε i * ‖v‖) :
    ∀ᶠ i in l, ∀ ξ : X → ⋀[ℝ]^2 V,
      Integrable (fun x ↦ infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ ‖ξ x‖) μ →
      ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
        (1 + 2 * B / c₀ * ε i) *
            ∫ x, infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
          2 * B / c₀ * ε i * ∫ x, ‖ξ x‖ ∂μ := by
  have hεB : Tendsto (fun i ↦ ε i * B) l (𝓝 0) := by simpa using hε.mul_const B
  filter_upwards [hJ, hεB.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2))]
    with i hJi hεi ξ hD hξ
  exact integral_infDist_complexLineCone_le_add_mul_integral_norm hc₀ hΩ hB hJi hεi hD hξ

/-- **Mass control through the cone defect of converging almost complex structures.** Let `Ω x`
tame `J' x` with constant `c₀ > 0`, with `‖J' x v‖ ≤ K ‖v‖` and `‖Ω x‖ ≤ B`, and let
`Jᵢ i x` be almost complex structures, indexed along a filter `l`, with eventually
`‖Jᵢ i x v - J' x v‖ ≤ ε i ‖v‖`, where `ε i → 0` and the bounds hold almost everywhere in `x`. Then
eventually, for every field `ξ`,

`(c₀ / 2) ∫ ‖ξ‖ ≤ K ∫ ⟪Ω, ξ⟫ + 2 (K B + c₀) ∫ dist(ξ, cone(Jᵢ i))`. -/
theorem eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (hc₀ : 0 < c₀) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J' x v‖ ≤ K * ‖v‖) (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hε : Tendsto ε l (𝓝 0))
    (hJ : ∀ᶠ i in l, ∀ᵐ x ∂μ, ∀ v, ‖Jᵢ i x v - J' x v‖ ≤ ε i * ‖v‖) :
    ∀ᶠ i in l, ∀ ξ : X → ⋀[ℝ]^2 V, Integrable (fun x ↦ ‖ξ x‖) μ →
      Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ →
      Integrable (fun x ↦ infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      c₀ / 2 * ∫ x, ‖ξ x‖ ∂μ ≤ K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ +
        2 * (K * B + c₀) * ∫ x, infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  have hεB : Tendsto (fun i ↦ ε i * B) l (𝓝 0) := by simpa using hε.mul_const B
  have hεB' : Tendsto (fun i ↦ 4 * (K * B + c₀) * (ε i * B)) l (𝓝 0) := by
    simpa using hεB.const_mul (4 * (K * B + c₀))
  filter_upwards [hJ, hεB.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2)),
    hεB'.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ ^ 2))]
    with i hJi hεi hε'i ξ hξ hP hD
  exact div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist hc₀ hΩ hK hB
    hJi hεi hε'i hξ hP hD

end Eventually

end Change

end TwoVector

/-! ### The Kähler form as taming form -/

section KahlerForm

variable {ξ : X → ⋀[ℝ]^2 V} [Fact (finrank ℝ V = 4)]

/-- **Mass control by the Kähler form.** For an orthogonal almost complex structure `J₀` on a
four-dimensional space, the Kähler two-vector `ω` tames `J₀` with constant one,
`ω(v, J₀ v) = ‖v‖²`, and has norm `√2`, so an integrable field `ξ` of two-vectors satisfies

`∫ ‖ξ‖ ≤ ∫ ⟪ω, ξ⟫ + (√2 + 1) ∫ dist(ξ, positiveCone)`.

This is the taming estimate
`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`
for `Ω = ω`, with the cone of complex lines of `J₀` identified with its positive cone. -/
theorem integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist
    {J₀ : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) (hξ : Integrable ξ μ) :
    ∫ x, ‖ξ x‖ ∂μ ≤ ∫ x, ⟪J₀.kahlerForm, ξ x⟫ ∂μ +
      (√2 + 1) * ∫ x, infDist (ξ x) (J₀.positiveCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  have hω : ‖J₀.kahlerForm‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_kahlerForm_sq_eq_two hJ]
  have h := mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (J := fun _ ↦ J₀) (Ω := fun _ ↦ J₀.kahlerForm) (c₀ := 1) (K := 1) (B := √2) zero_le_one
    (ae_of_all _ fun _ v ↦ by
      rw [one_mul, inner_kahlerForm_ιMulti hJ, hJ, real_inner_self_eq_norm_sq])
    (ae_of_all _ fun _ v ↦ by simp [norm_apply hJ]) (ae_of_all _ fun _ ↦ hω.le) hξ.norm
    (by simpa using (innerSL ℝ J₀.kahlerForm).integrable_comp hξ)
    (by simpa only [complexLineCone_eq_positiveCone hJ] using
      hξ.infDist_of_zero_mem (zero_mem J₀.positiveCone))
  simpa only [one_mul, complexLineCone_eq_positiveCone hJ] using h

/-- **The pairing with the Kähler form is almost nonnegative.** For an orthogonal almost complex
structure `J₀` on a four-dimensional space and an integrable field `ξ` of two-vectors, the pairing
with the Kähler two-vector `ω` is bounded below by the integrated distance to the positive cone:

`-(√2 ∫ dist(ξ, positiveCone)) ≤ ∫ ⟪ω, ξ⟫`. -/
theorem neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm
    {J₀ : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) (hξ : Integrable ξ μ) :
    -(√2 * ∫ x, infDist (ξ x) (J₀.positiveCone : Set (⋀[ℝ]^2 V)) ∂μ) ≤
      ∫ x, ⟪J₀.kahlerForm, ξ x⟫ ∂μ := by
  -- The distance to the cone is at most the norm, so it absorbs the `+ 1` of the mass bound.
  have hD := integral_mono (hξ.infDist_of_zero_mem (zero_mem J₀.positiveCone)) hξ.norm
    fun x ↦ infDist_le_norm_of_zero_mem (zero_mem J₀.positiveCone) (ξ x)
  linarith [integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist hJ hξ]

/-- **No large parameters for negative pairing.** Let `J₀` be orthogonal and let `ξ` be an
integrable field of two-vectors whose integrated distance to the positive cone is at most `K / √r`.
If the pairing of `ξ` with the Kähler two-vector is at most `-a` with `a > 0`, then
`r ≤ 2 K² / a²`. -/
theorem le_two_mul_sq_div_sq_of_integral_infDist_le {J₀ : AlmostComplexStructure V} {r a : ℝ}
    (hJ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) (hξ : Integrable ξ μ) (hr : 0 < r) (ha : 0 < a)
    (hD : ∫ x, infDist (ξ x) (J₀.positiveCone : Set (⋀[ℝ]^2 V)) ∂μ ≤ K / √r)
    (harea : ∫ x, ⟪J₀.kahlerForm, ξ x⟫ ∂μ ≤ -a) :
    r ≤ 2 * K ^ 2 / a ^ 2 := by
  have h := neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm hJ hξ
  have hq : 0 < √r := Real.sqrt_pos.2 hr
  -- From `-(√2 K) / √r ≤ -a`: `a √r ≤ √2 K`, and squaring gives `a² r ≤ 2 K²`.
  have hle : a * √r ≤ √2 * K :=
    (le_div_iff₀ hq).1 (by rw [mul_div_assoc]; nlinarith [Real.sqrt_nonneg 2])
  have hsq : (a * √r) ^ 2 ≤ (√2 * K) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le hq.le) hle 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt zero_le_two] at hsq
  rw [le_div_iff₀ (by positivity)]
  linarith

end KahlerForm

/-! ### Currents given by fields of two-forms -/

section Form

variable [Fact (finrank ℝ V = 4)] {o : Orientation ℝ V (Fin 4)} (hkl : 2 + 2 = finrank ℝ V)
  {b : OrthonormalBasis (Fin 4) ℝ V} (hb : b.toBasis.orientation = o)
  {T Ω : X → V [⋀^Fin 2]→L[ℝ] ℝ}

include hkl hb in
/-- The two-vector of `Ω` pairs with `⋆ξ_T` to `(T ∧ Ω)(b)`. -/
private theorem inner_hodgeStar_eq_wedge (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ⟪(alternatingFormEquiv V 2).symm β, o.hodgeStar hkl ((alternatingFormEquiv V 2).symm α)⟫ =
      α.wedge β b :=
  (o.wedge_apply_orthonormalBasis_eq_inner even_two hkl b hb α β).symm

omit [Fact (finrank ℝ V = 4)] in
/-- A field of two-forms that tames `J` almost everywhere, read on two-vectors. -/
private theorem ae_le_inner_ιMulti (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v]) :
    ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪(alternatingFormEquiv V 2).symm (Ω x), ιMulti ℝ 2 ![v, J x v]⟫ :=
  hΩ.mono fun _ hx v ↦ by rw [inner_alternatingFormEquiv_symm_ιMulti]; exact hx v

include hkl hb in
/-- **Mass control of a field of two-forms by its wedge pairing with a taming form.** Let `T` and
`Ω` be fields of two-forms on an oriented four-dimensional real inner product space, and write
`ξ_T` for the two-vector representing `T`, `T(u, w) = ⟪ξ_T, u ∧ w⟫`, so that `⋆ξ_T` is the
two-vector density of the current `φ ↦ ∫ T ∧ φ`. Suppose that, almost everywhere, `Ω x` tames the
almost complex structure `J x` with constant `c₀ ≥ 0`, `‖J x v‖ ≤ K ‖v‖`, and the two-vector
representing `Ω x` has norm at most `B`. Then, for a positively oriented orthonormal basis `b`,

`c₀ ∫ ‖ξ_T‖ ≤ K ∫ (T ∧ Ω)(b) + (K B + c₀) ∫ dist(⋆ξ_T, cone(J))`,

where `cone(J x)` is the cone of complex lines of `J x`. No orthogonality of `J x` is needed. -/
theorem mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar (hc₀ : 0 ≤ c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v]) (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
      ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤ K * ∫ x, (T x).wedge (Ω x) b ∂μ +
      (K * B + c₀) * ∫ x, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  -- Apply the two-vector estimate to `⋆ξ_T`, which pairs with the two-vector of `Ω` to `T ∧ Ω`.
  have h := mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (ξ := fun x ↦ o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x))) hc₀
    (ae_le_inner_ιMulti hΩ) hK hB (by simpa only [o.norm_hodgeStar] using hT)
    (by simpa only [inner_hodgeStar_eq_wedge hkl hb] using hP) hD
  simpa only [o.norm_hodgeStar, inner_hodgeStar_eq_wedge hkl hb] using h

include hkl hb in
/-- **Absorption of a small multiple of the mass, for the wedge pairing.** Under the hypotheses of
`mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar`, with
`K B + c₀ ≥ 0`, suppose the cone defect is at most `ε` plus a small multiple `δ` of the total norm,
`∫ dist(⋆ξ_T, cone(J)) ≤ ε + δ ∫ ‖ξ_T‖`, where `(K B + c₀) δ < c₀`. Then

`∫ ‖ξ_T‖ ≤ (K ∫ (T ∧ Ω)(b) + (K B + c₀) ε) / (c₀ - (K B + c₀) δ)`. -/
theorem integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le
    (hc₀ : 0 ≤ c₀) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v])
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖) (hA : 0 ≤ K * B + c₀)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
      ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) {ε δ : ℝ}
    (hDle : ∫ x, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε + δ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ)
    (hδ : (K * B + c₀) * δ < c₀) :
    ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤
      (K * ∫ x, (T x).wedge (Ω x) b ∂μ + (K * B + c₀) * ε) / (c₀ - (K * B + c₀) * δ) := by
  -- Apply the two-vector absorption to `⋆ξ_T`, which pairs with the two-vector of `Ω` to `T ∧ Ω`.
  have h := integral_norm_le_div_of_integral_infDist_le
    (ξ := fun x ↦ o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x))) hc₀
    (ae_le_inner_ιMulti hΩ) hK hA hB (by simpa only [o.norm_hodgeStar] using hT)
    (by simpa only [inner_hodgeStar_eq_wedge hkl hb] using hP) hD
    (by simpa only [o.norm_hodgeStar] using hDle) hδ
  simpa only [o.norm_hodgeStar, inner_hodgeStar_eq_wedge hkl hb] using h

open Filter Topology in
include hkl hb in
/-- **Mass absorption along a family.** Under the hypotheses of
`mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar`, with `c₀ > 0`,
`K ≥ 0` and `B ≥ 0`, let `Tᵢ` be fields of two-forms, indexed along a filter, whose wedge pairing
with `Ω` is eventually at most `P`, and whose cone defect is eventually at most
`εᵢ + δᵢ ∫ ‖ξ_(Tᵢ)‖`, with `εᵢ → 0` and `δᵢ → 0`. Then eventually

`∫ ‖ξ_(Tᵢ)‖ ≤ 2 (K P + (K B + c₀)) / c₀`.

The bound depends on the family only through `P`. -/
theorem eventually_integral_norm_le_of_integral_infDist_hodgeStar_le {ι : Type*} {l : Filter ι}
    {T : ι → X → V [⋀^Fin 2]→L[ℝ] ℝ} {ε δ : ι → ℝ} {P : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K)
    (hB₀ : 0 ≤ B) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v])
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : ∀ᶠ i in l, Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T i x)‖) μ)
    (hP : ∀ᶠ i in l, Integrable (fun x ↦ (T i x).wedge (Ω x) b) μ)
    (hPle : ∀ᶠ i in l, ∫ x, (T i x).wedge (Ω x) b ∂μ ≤ P)
    (hD : ∀ᶠ i in l, Integrable (fun x ↦ infDist (o.hodgeStar hkl
      ((alternatingFormEquiv V 2).symm (T i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    (hDle : ∀ᶠ i in l, ∫ x, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T i x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε i + δ i * ∫ x, ‖(alternatingFormEquiv V 2).symm (T i x)‖ ∂μ)
    (hε : Tendsto ε l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᶠ i in l, ∫ x, ‖(alternatingFormEquiv V 2).symm (T i x)‖ ∂μ ≤
      2 * (K * P + (K * B + c₀)) / c₀ := by
  have hA : 0 ≤ K * B + c₀ := by positivity
  -- Eventually `εᵢ ≤ 1` and the absorbed multiple `(K B + c₀) δᵢ` of the mass is at most `c₀ / 2`.
  have hδ' : ∀ᶠ i in l, (K * B + c₀) * δ i ≤ c₀ / 2 := by
    have h := hδ.const_mul (K * B + c₀)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hT, hP, hPle, hD, hDle, hδ', hε.eventually (ge_mem_nhds one_pos)]
    with i hTi hPi hPlei hDi hDlei hδi hεi
  have h := integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le hkl hb
    hc₀.le hΩ hK hA hB hTi hPi hDi hDlei (by linarith)
  set M := ∫ x, ‖(alternatingFormEquiv V 2).symm (T i x)‖ ∂μ
  have hM₀ : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  rw [le_div_iff₀ (by linarith)] at h
  rw [le_div_iff₀ hc₀]
  nlinarith [mul_le_mul_of_nonneg_left hPlei hK₀, mul_le_mul_of_nonneg_left hεi hA,
    mul_le_mul_of_nonneg_left hδi hM₀]

omit [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] in
/-- An almost complex structure with a unitary frame is orthogonal, so `K = 1` bounds it. -/
private theorem ae_norm_apply_le_one_mul
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o) :
    ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ 1 * ‖v‖ :=
  hJ.mono fun _ ⟨_, h₀, h₂, _⟩ v ↦
    (norm_apply (inner_apply_apply_of_orthonormalBasis h₀ h₂) v).trans_le (one_mul _).ge

include hkl in
/-- For an almost complex structure with a positively oriented unitary frame, the cone of complex
lines is the positive cone, and the Hodge star preserves the distance to it. -/
private theorem ae_infDist_hodgeStar_complexLineCone_eq
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o) :
    ∀ᵐ x ∂μ, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) =
      infDist ((alternatingFormEquiv V 2).symm (T x)) ((J x).positiveCone : Set (⋀[ℝ]^2 V)) := by
  filter_upwards [hJ] with x ⟨e, h₀, h₂, he⟩
  rw [complexLineCone_eq_positiveCone (inner_apply_apply_of_orthonormalBasis h₀ h₂)]
  exact infDist_hodgeStar_positiveCone h₀ h₂ hkl he _

include hkl hb in
/-- **Mass control of a field of two-forms by its wedge pairing with a taming form, for unitary
frames.** Let `T` and `Ω` be fields of two-forms on an oriented four-dimensional real inner product
space, and write `ξ_T` for the two-vector representing `T`, `T(u, w) = ⟪ξ_T, u ∧ w⟫`. Suppose
that, almost everywhere, `J x` has a positively oriented unitary frame, `Ω x` tames `J x` with
constant `c₀ ≥ 0` and the two-vector representing `Ω x` has norm at most `B`. Then, for a
positively oriented orthonormal basis `b`,

`c₀ ∫ ‖ξ_T‖ ≤ ∫ (T ∧ Ω)(b) + (B + c₀) ∫ dist(ξ_T, positiveCone)`. -/
theorem mul_integral_norm_le_integral_wedge_add_mul_integral_infDist
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o)
    (hc₀ : 0 ≤ c₀) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v])
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist ((alternatingFormEquiv V 2).symm (T x))
      ((J x).positiveCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤ ∫ x, (T x).wedge (Ω x) b ∂μ +
      (B + c₀) * ∫ x, infDist ((alternatingFormEquiv V 2).symm (T x))
        ((J x).positiveCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  have hdist := ae_infDist_hodgeStar_complexLineCone_eq hkl (T := T) hJ
  have h := mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar hkl hb hc₀
    hΩ (ae_norm_apply_le_one_mul hJ) hB hT hP (hD.congr (hdist.mono fun _ hx ↦ hx.symm))
  rwa [integral_congr_ae hdist, one_mul, one_mul] at h

include hkl hb in
/-- **Absorption of a small multiple of the mass, for the wedge pairing and unitary frames.**
Under the hypotheses of
`TauCeti.AlmostComplexStructure.mul_integral_norm_le_integral_wedge_add_mul_integral_infDist`,
with `0 ≤ B`, suppose the cone defect is at most `ε` plus a small multiple `δ` of the total norm,
`∫ dist(ξ_T, positiveCone) ≤ ε + δ ∫ ‖ξ_T‖`, where `(B + c₀) δ < c₀`. Then

`∫ ‖ξ_T‖ ≤ (∫ (T ∧ Ω)(b) + (B + c₀) ε) / (c₀ - (B + c₀) δ)`. -/
theorem integral_norm_le_integral_wedge_add_mul_div_of_integral_infDist_le
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o)
    (hc₀ : 0 ≤ c₀) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v]) (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist ((alternatingFormEquiv V 2).symm (T x))
      ((J x).positiveCone : Set (⋀[ℝ]^2 V))) μ) {ε δ : ℝ}
    (hDle : ∫ x, infDist ((alternatingFormEquiv V 2).symm (T x))
        ((J x).positiveCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε + δ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ)
    (hδ : (B + c₀) * δ < c₀) :
    ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤
      (∫ x, (T x).wedge (Ω x) b ∂μ + (B + c₀) * ε) / (c₀ - (B + c₀) * δ) := by
  have hdist := ae_infDist_hodgeStar_complexLineCone_eq hkl (T := T) hJ
  have h := integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le hkl hb
    hc₀ hΩ (ae_norm_apply_le_one_mul hJ) (by linarith) hB hT hP
    (hD.congr (hdist.mono fun _ hx ↦ hx.symm)) (by rwa [integral_congr_ae hdist])
    (by rwa [one_mul])
  simpa only [one_mul] using h

end Form

end TauCeti.AlmostComplexStructure
