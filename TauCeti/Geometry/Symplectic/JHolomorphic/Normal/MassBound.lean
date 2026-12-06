/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.CouplingForm

/-!
# Mass control by the coupling form for the normal dilations

Let `C` be a pseudoholomorphic curve in an almost complex four-manifold, read in coordinates
`(z, w) ∈ E × ℂ` in which `C` is the zero section, let `J` be the almost complex structure in these
coordinates, and let `ω` be a two-form on the base taming the complex structure of the curve. For a
connection form `A` on the normal line, the coupling form `Ω_K = K π^* ω + dλ`
(`TauCeti.normalCouplingForm (K • ω) A`) tames the normal linearization `J_N` of `J` along `C` on
every disk bundle over a compact set of base points, for all large `K`
(`TauCeti.exists_forall_div_two_mul_norm_sq_le_normalCouplingForm`). When `ω` is closed and `A` is
`C²`, it is closed (`TauCeti.extDeriv_normalCouplingForm_eq_zero`), so its pairing with a closed
current of compact support in the disk bundle is topological: `K m area(C)` for a current of
transverse flux `m`. The theorems of this file do not assume closedness.

The estimates of `TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect` compare the cone
defects for the normal dilations `δ_a^* J` and for `J_N`, and bound the mass of a field of
two-vectors on a space `V`, identified with the tangent spaces of the chart by
`e : V ≃L[ℝ] E × ℂ`, by its pairing with a field of two-vectors `Ω x` taming `J_N` and by its cone
defect. This file supplies that taming field from the coupling form: for a field of points `φ x` in
the disk bundle of radius `R` over a compact set `B`, the two-vector `Ω x ∈ ⋀² V` representing the
pulled-back form `e^* Ω_K (φ x)`, so that `⟪Ω x, v ∧ v'⟫ = Ω_K (φ x) (e v, e v')`, tames `J_N x`
with a positive constant and is bounded uniformly in `x`
(`TauCeti.exists_forall_mul_norm_sq_le_inner_normalCouplingForm`). The constant is that of the
coupling form, divided by `(‖e⁻¹‖ + 1)²` to pass from the norm of `E × ℂ` to that of `V`, and the
bound comes from the continuity of the coupling form on the compact disk bundle
(`TauCeti.continuousOn_normalCouplingForm`).

With it, the cone defect for `J_N` is at most `1 + O(a)` times the cone defect for `δ_a^* J` plus
`O(a)` times the mass, for all small `a ≠ 0`, with no taming field in the hypotheses
(`TauCeti.exists_eventually_integral_infDist_complexLineCone_le_of_forall_mul_norm_sq_le`). And
the mass is bounded by the pairing with the coupling form and the cone defect for `δ_a^* J`:

`(c₀ / 2) ∫ ‖ξ‖ ≤ K₁ ∫ ⟪Ω, ξ⟫ + C ∫ dist(ξ, cone(δ_a^* J))`

for all small `a ≠ 0` and every field `ξ` of two-vectors, with constants independent of `a` and
`ξ` (`TauCeti.`
`exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_normalCouplingForm`).
When `Ω` is closed, the pairing with it of the dilated curvature currents of a Seiberg–Witten
solution near `C` is the topological quantity above, so their mass is bounded by it once their
cone defect is small.

## Main results

* `TauCeti.exists_forall_mul_norm_sq_le_inner_normalCouplingForm`: the coupling form, read as a
  field of two-vectors through `e`, tames the normal linearization with a positive constant and is
  bounded.
* `TauCeti.exists_eventually_integral_infDist_complexLineCone_le_of_forall_mul_norm_sq_le`: the
  cone defect for the normal linearization through that for the normal dilations.
* `TauCeti.exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_normalCouplingForm`:
  mass control by the pairing with the coupling form and the cone defect for the normal dilations.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Topology exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : E × ℂ → E × ℂ →L[ℝ] E × ℂ} {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {A : E → E [⋀^Fin 1]→L[ℝ] ℝ}
  {B : Set E} {m R : ℝ} {e : V ≃L[ℝ] E × ℂ} {φ : X → E × ℂ} {J_N : X → AlmostComplexStructure V}

/-- **The coupling form tames the normal linearization as a field of two-vectors.** Let `B` be a
compact set of base points, along which `z ↦ J(z, 0)` and `z ↦ dJ(z, 0)` are continuous, `J(z, 0)`
acts by multiplication by `i` on the normal fibre, `ω` is continuous and tames the structure of
the zero section, `ω(v, j(z) v) ≥ m |v|²` with `m > 0`, and `A` is `C¹`. Let the points `φ x` lie
in the disk bundle of radius `R` over `B`, and let `J_N x` be the normal linearization at `φ x`
read through `e : V ≃L[ℝ] E × ℂ`. Then for every large `K` the two-vectors representing the
pulled-back coupling forms `e^* (K π^* ω + dλ) (φ x)` tame the structures `J_N x` with a positive
constant `c₀` and are bounded by a constant `M ≥ 0`, both independent of `x`. -/
theorem exists_forall_mul_norm_sq_le_inner_normalCouplingForm (hB : IsCompact B)
    (hJ : ContinuousOn (fun z ↦ J (z, 0)) B) (hdJ : ContinuousOn (fun z ↦ fderiv ℝ J (z, 0)) B)
    (hω : ContinuousOn ω B) (hA : ∀ z ∈ B, ContDiffAt ℝ 1 A z) (hm : 0 < m)
    (hωm : ∀ z ∈ B, ∀ v, m * ‖v‖ ^ 2 ≤ ω z ![v, (J (z, 0) (v, 0)).1])
    (hJI : ∀ z ∈ B, ∀ n, (J (z, 0) (0, n)).2 = I * n)
    (hφ : ∀ x, φ x ∈ B ×ˢ closedBall (0 : ℂ) R)
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∃ c₀ M, 0 < c₀ ∧ 0 ≤ M ∧ ∀ x,
      (∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪(alternatingFormEquiv V 2).symm
        ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ)),
          ιMulti ℝ 2 ![v, J_N x v]⟫) ∧
      ‖(alternatingFormEquiv V 2).symm
        ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ))‖ ≤
          M := by
  obtain ⟨K₀, hK₀⟩ := exists_forall_div_two_mul_norm_sq_le_normalCouplingForm (A := A) (R := R)
    hB hJ hdJ hA hm hωm hJI
  refine ⟨K₀, fun K hK ↦ ?_⟩
  -- The coupling form of `K ω` is continuous, hence bounded, on the compact disk bundle.
  obtain ⟨S, hS⟩ := (hB.prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn
    (continuousOn_normalCouplingForm (hω.const_smul K) hA _)
  set T := ((alternatingFormEquiv V 2).symm.toContinuousLinearEquiv :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^2 V)
  set Ce := ‖(e.symm : E × ℂ →L[ℝ] V)‖ + 1
  refine ⟨min m 1 / 2 / Ce ^ 2, ‖T‖ * (max S 0 * ‖(e : V →L[ℝ] E × ℂ)‖ ^ 2),
    div_pos (by positivity) (by positivity), by positivity, fun x ↦ ⟨fun v ↦ ?_, ?_⟩⟩
  · obtain ⟨hz, hw⟩ := hφ x
    have h := hK₀ K hK (φ x).1 hz (φ x).2 (mem_closedBall_zero_iff.1 hw) (e v)
    rw [Prod.mk.eta] at h
    -- Passing from the norm of `E × ℂ` to that of `V` costs `Ce = ‖e⁻¹‖ + 1`.
    have hv : ‖v‖ ≤ Ce * ‖e v‖ := by
      calc ‖v‖ = ‖(e.symm : E × ℂ →L[ℝ] V) (e v)‖ := by simp
        _ ≤ ‖(e.symm : E × ℂ →L[ℝ] V)‖ * ‖e v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Ce * ‖e v‖ := by gcongr; exact le_add_of_nonneg_right zero_le_one
    have hvec : e ∘ ![v, J_N x v] = ![e v, normalLinearization J (φ x) (e v)] := by
      ext i : 1
      fin_cases i <;> simp [hJ_N]
    rw [inner_alternatingFormEquiv_symm_ιMulti,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe, hvec]
    refine le_trans ?_ h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hv2 : ‖v‖ ^ 2 ≤ Ce ^ 2 * ‖e v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg v) hv 2
    have hm' : 0 ≤ min m 1 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hv2 hm']
  · have hβ : ‖(normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap
        (e : V →L[ℝ] E × ℂ)‖ ≤ max S 0 * ‖(e : V →L[ℝ] E × ℂ)‖ ^ 2 := by
      refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Fintype.card_fin]
      gcongr
      exact (hS _ (hφ x)).trans (le_max_left _ _)
    calc _ = ‖T ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap
          (e : V →L[ℝ] E × ℂ))‖ := by simp [T]
      _ ≤ ‖T‖ * ‖(normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap
          (e : V →L[ℝ] E × ℂ)‖ := T.le_opNorm _
      _ ≤ _ := by gcongr

variable {U : Set (E × ℂ)} {Jₐ : ℝ → X → AlmostComplexStructure V} [MeasurableSpace X]
  {μ : Measure X}

/-- Along a compact set `B` of base points with `(z, 0) ∈ U`, a structure `J` that is `C²` on an
open set `U` has `z ↦ J(z, 0)` and `z ↦ dJ(z, 0)` continuous. -/
private theorem continuousOn_apply_zero_and_fderiv_apply_zero (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (hBU : ∀ z ∈ B, (z, 0) ∈ U) :
    ContinuousOn (fun z ↦ J (z, 0)) B ∧ ContinuousOn (fun z ↦ fderiv ℝ J (z, 0)) B :=
  ⟨hJ.continuousOn.comp (by fun_prop) hBU,
    (hJ.continuousOn_fderiv_of_isOpen hU one_le_two).comp (by fun_prop) hBU⟩

/-- **The cone defect for the normal linearization through that for the normal dilations, for a
taming form on the base.** Let `J` be `C²` on an open set `U` with the zero section
`J`-holomorphic where it meets `U`, and let `B` be a compact set of base points with `(z, 0) ∈ U`,
along which `J(z, 0)` acts by `i` on the normal fibre and a continuous two-form `ω` tames the
structure of the zero section, `ω(v, j(z) v) ≥ m |v|²` with `m > 0`. Let the points `φ x` lie
in the disk bundle of radius `R` over `B`, and let `Jₐ a x` and `J_N x` be `δ_a^* J (φ x)` and
`J_N (φ x)` read through `e : V ≃L[ℝ] E × ℂ`. Then there is a constant `C` such that for all
small `a ≠ 0` and every field `ξ` of two-vectors,

`∫ dist(ξ, cone(J_N)) ≤ (1 + C |a|) ∫ dist(ξ, cone(Jₐ a)) + C |a| ∫ ‖ξ‖`.

This is `TauCeti.exists_eventually_integral_infDist_complexLineCone_le` without a taming field
among the hypotheses. -/
theorem exists_eventually_integral_infDist_complexLineCone_le_of_forall_mul_norm_sq_le
    (hU : IsOpen U) (hJ : ContDiffOn ℝ 2 J U)
    (hJ₀ : ∀ z, (z, 0) ∈ U → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hB : IsCompact B)
    (hBU : ∀ z ∈ B, (z, 0) ∈ U) (hω : ContinuousOn ω B) (hm : 0 < m)
    (hωm : ∀ z ∈ B, ∀ v, m * ‖v‖ ^ 2 ≤ ω z ![v, (J (z, 0) (v, 0)).1])
    (hJI : ∀ z ∈ B, ∀ n, (J (z, 0) (0, n)).2 = I * n)
    (hφ : ∀ x, φ x ∈ B ×ˢ closedBall (0 : ℂ) R)
    (hJₐ : ∀ᶠ a in 𝓝[≠] 0, ∀ x v, e (Jₐ a x v) = normalDilation J a (φ x) (e v))
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) :
    ∃ C, ∀ᶠ a in 𝓝[≠] 0, ∀ ξ : X → ⋀[ℝ]^2 V,
      Integrable (fun x ↦ infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ ‖ξ x‖) μ →
      ∫ x, infDist (ξ x) ((J_N x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
        (1 + C * |a|) * ∫ x, infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
          C * |a| * ∫ x, ‖ξ x‖ ∂μ := by
  obtain ⟨hJc, hdJ⟩ := continuousOn_apply_zero_and_fderiv_apply_zero hU hJ hBU
  -- Any connection form serves; take `A = 0`.
  obtain ⟨K₀, hK₀⟩ := exists_forall_mul_norm_sq_le_inner_normalCouplingForm (A := 0) hB hJc hdJ
    hω (fun _ _ ↦ contDiffAt_const) hm hωm hJI hφ hJ_N
  obtain ⟨c₀, M, hc₀, hM, hΩ⟩ := hK₀ K₀ le_rfl
  exact exists_eventually_integral_infDist_complexLineCone_le hU hJ hJ₀
    (hB.prod (isCompact_closedBall (0 : ℂ) R)) (fun p hp ↦ hBU p.1 hp.1) hφ hJₐ hJ_N hc₀ hM
    (fun x ↦ (hΩ x).1) fun x ↦ (hΩ x).2

/-- **Mass control by the coupling form and the cone defect for the normal dilations.** Under the
hypotheses of
`TauCeti.exists_eventually_integral_infDist_complexLineCone_le_of_forall_mul_norm_sq_le`, and for a
connection form `A` that is `C¹` along `B`, for every large `K` let `Ω x` be the two-vector
representing the coupling form `K π^* ω + dλ` at `φ x`, read through `e`. Then there are constants
`c₀ > 0`, `K₁ ≥ 0` and `C` such that for all small `a ≠ 0` and every field `ξ` of two-vectors,

`(c₀ / 2) ∫ ‖ξ‖ ≤ K₁ ∫ ⟪Ω, ξ⟫ + C ∫ dist(ξ, cone(Jₐ a))`. -/
theorem exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_normalCouplingForm
    (hU : IsOpen U) (hJ : ContDiffOn ℝ 2 J U)
    (hJ₀ : ∀ z, (z, 0) ∈ U → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hB : IsCompact B)
    (hBU : ∀ z ∈ B, (z, 0) ∈ U) (hω : ContinuousOn ω B) (hA : ∀ z ∈ B, ContDiffAt ℝ 1 A z)
    (hm : 0 < m) (hωm : ∀ z ∈ B, ∀ v, m * ‖v‖ ^ 2 ≤ ω z ![v, (J (z, 0) (v, 0)).1])
    (hJI : ∀ z ∈ B, ∀ n, (J (z, 0) (0, n)).2 = I * n)
    (hφ : ∀ x, φ x ∈ B ×ˢ closedBall (0 : ℂ) R)
    (hJₐ : ∀ᶠ a in 𝓝[≠] 0, ∀ x v, e (Jₐ a x v) = normalDilation J a (φ x) (e v))
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∃ c₀ K₁ C, 0 < c₀ ∧ 0 ≤ K₁ ∧ ∀ᶠ a in 𝓝[≠] 0,
      ∀ ξ : X → ⋀[ℝ]^2 V,
      Integrable (fun x ↦ ‖ξ x‖) μ →
      Integrable (fun x ↦ ⟪(alternatingFormEquiv V 2).symm
        ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ)),
          ξ x⟫) μ →
      Integrable (fun x ↦ infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ infDist (ξ x) ((J_N x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      c₀ / 2 * ∫ x, ‖ξ x‖ ∂μ ≤ K₁ * ∫ x, ⟪(alternatingFormEquiv V 2).symm
          ((normalCouplingForm (K • ω) A (φ x)).compContinuousLinearMap (e : V →L[ℝ] E × ℂ)),
            ξ x⟫ ∂μ +
        C * ∫ x, infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  obtain ⟨hJc, hdJ⟩ := continuousOn_apply_zero_and_fderiv_apply_zero hU hJ hBU
  obtain ⟨K₀, hK₀⟩ := exists_forall_mul_norm_sq_le_inner_normalCouplingForm (A := A) hB hJc hdJ
    hω hA hm hωm hJI hφ hJ_N
  refine ⟨K₀, fun K hK ↦ ?_⟩
  obtain ⟨c₀, M, hc₀, hM, hΩ⟩ := hK₀ K hK
  obtain ⟨K₁, C, hK₁, h⟩ :=
    exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
      (μ := μ) hU hJ hJ₀ (hB.prod (isCompact_closedBall (0 : ℂ) R)) (fun p hp ↦ hBU p.1 hp.1) hφ
      hJₐ hJ_N hc₀ hM (fun x ↦ (hΩ x).1) fun x ↦ (hΩ x).2
  exact ⟨c₀, K₁, C, hc₀, hK₁, h⟩

end TauCeti
