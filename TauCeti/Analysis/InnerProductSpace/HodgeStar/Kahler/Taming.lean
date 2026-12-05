/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.ComplexLineCone
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

/-- **The distance to a set containing `0` is integrable** along an integrable field `ξ`, since it
is at most `‖ξ‖`. -/
theorem MeasureTheory.Integrable.infDist_of_zero_mem {F X : Type*} [NormedAddCommGroup F]
    [MeasurableSpace X] {μ : Measure X} {ξ : X → F} {s : Set F} (hs : (0 : F) ∈ s)
    (hξ : Integrable ξ μ) : Integrable (fun x ↦ infDist (ξ x) s) μ :=
  hξ.mono ((continuous_infDist_pt _).comp_aestronglyMeasurable hξ.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg infDist_nonneg]
      exact infDist_le_norm_of_zero_mem hs (ξ x))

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
