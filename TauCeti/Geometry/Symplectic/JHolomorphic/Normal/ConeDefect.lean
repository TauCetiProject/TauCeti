/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Taming
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Rescaling

/-!
# Cone defects for the normal dilations and the normal linearization

Let `C` be a pseudoholomorphic curve in an almost complex four-manifold, read in coordinates
`(z, W) ∈ E × N` in which `C` is the zero section, and let `J` be the almost complex structure in
these coordinates. In Taubes's analysis of Seiberg–Witten solutions concentrating along `C`, the
currents are dilated in the normal direction by a small factor `a`, and the dilated currents are
approximately positive for the normal dilation `δ_a^* J` (`TauCeti.normalDilation`). Their weak
limits are positive for the normal linearization `J_N` of `J` along `C`
(`TauCeti.normalLinearization`), and their mass is controlled by their pairing with a form taming
`J_N`. Neither `δ_a^* J` nor `J_N` is in general orthogonal for the fixed metric of the chart.

This file compares the cone defects for the two structures. The tangent spaces of the chart are
identified with a finite-dimensional real inner product space `V` by a continuous linear
equivalence `e : V ≃L[ℝ] E × N`, the cone of positive `(1,1)` two-vectors of a structure on `V` is
its cone of complex lines (`TauCeti.AlmostComplexStructure.complexLineCone`), and a field of
two-vectors `ξ` over a measure space `X` sits over the points `φ x` of a compact set `K`. If
`δ_a^* J (φ x)` and `J_N (φ x)` are almost complex structures `J_a x` and `J_N x` on `V` through
`e`, then:

* **rate**: when `J` is `C²` near the relevant points of the zero section and the zero section is
  `J`-holomorphic, `‖J_a x - J_N x‖ ≤ C |a|` for all small `a ≠ 0`, uniformly in `x`
  (`TauCeti.exists_forall_norm_sub_le_mul_abs_of_normalDilation`), by the rate of
  `TauCeti.exists_forall_norm_normalDilation_sub_normalLinearization_le_of_isOpen`;
* **cone defects**: if a field of two-vectors `Ω x` tames `J_N x` with constant `c₀ > 0` and
  `‖Ω x‖ ≤ B`, then for every field `ξ`

  `∫ dist(ξ, cone(J_N)) ≤ (1 + C |a|) ∫ dist(ξ, cone(J_a)) + C |a| ∫ ‖ξ‖`

  for all small `a ≠ 0` (`TauCeti.exists_eventually_integral_infDist_complexLineCone_le`);
* **mass**: for all small `a ≠ 0` and every field `ξ`,

  `(c₀ / 2) ∫ ‖ξ‖ ≤ K₀ ∫ ⟪Ω, ξ⟫ + C ∫ dist(ξ, cone(J_a))`

  with constants `K₀ ≥ 0` and `C` independent of `a` and `ξ`
  (`TauCeti.`
  `exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`).

The constants are uniform in `a` and in `ξ`, so these apply to a family of dilated currents `ξ_a`
depending on `a`: the cone defect for `J_N` of the dilated currents is `1 + O(a)` times their cone
defect for `δ_a^* J` plus `O(a)` times their mass, and their mass is bounded by their pairing with
the taming form plus their cone defect for `δ_a^* J`. The estimates for a single pair of nearby
almost complex structures, with explicit smallness conditions, are
`TauCeti.AlmostComplexStructure.integral_infDist_complexLineCone_le_add_mul_integral_norm` and
`TauCeti.AlmostComplexStructure.`
`div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`.

The taming form is a hypothesis here. Taming forms of `J_N` on a disc bundle are constructed as
bilinear forms on `E × N` by `TauCeti.exists_forall_div_two_mul_norm_sq_le_normalLinearization`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*,
  J. Differential Geom. 52 (1999), 453–609.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Topology exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti

variable {E N V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An endomorphism `g` of `V` read through `e : V ≃L[ℝ] E × N` as `L` is bounded by
`‖e⁻¹‖ ‖L‖ ‖e‖`. -/
private theorem norm_apply_le_of_conj (e : V ≃L[ℝ] E × N) {g : V → V}
    {L : E × N →L[ℝ] E × N} (hg : ∀ v, e (g v) = L (e v)) (v : V) :
    ‖g v‖ ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * ‖L‖ * ‖(e : V →L[ℝ] E × N)‖ * ‖v‖ := by
  have hv : g v = e.symm (L (e v)) := by rw [← hg, ContinuousLinearEquiv.symm_apply_apply]
  calc ‖g v‖ ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * ‖L (e v)‖ := by
        rw [hv]; exact (e.symm : E × N →L[ℝ] V).le_opNorm _
    _ ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * (‖L‖ * (‖(e : V →L[ℝ] E × N)‖ * ‖v‖)) := by
        gcongr
        exact (L.le_opNorm _).trans (by gcongr; exact (e : V →L[ℝ] E × N).le_opNorm v)
    _ = _ := by ring

variable {J : E × N → E × N →L[ℝ] E × N} {U K : Set (E × N)} {e : V ≃L[ℝ] E × N}
  {φ : X → E × N} {Jₐ : ℝ → X → AlmostComplexStructure V} {J_N : X → AlmostComplexStructure V}

/-- **The normal dilations converge to the normal linearization at rate `O(a)`, through a linear
identification.** Let `J` be `C²` on an open set `U` with the zero section `J`-holomorphic where it
meets `U`, let `K` be a compact set with `(z, 0) ∈ U` for `(z, W) ∈ K`, and let `φ x ∈ K`. If, for
small `a ≠ 0`, the almost complex structures `Jₐ a x` and `J_N x` of `V` are `δ_a^* J (φ x)` and
`J_N (φ x)` read through `e : V ≃L[ℝ] E × N`, then there is `C ≥ 0` with
`‖Jₐ a x v - J_N x v‖ ≤ C |a| ‖v‖` for all small `a ≠ 0`, all `x` and all `v`. -/
theorem exists_forall_norm_sub_le_mul_abs_of_normalDilation (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (hJ₀ : ∀ z, (z, 0) ∈ U → ∀ v, (J (z, 0) (v, 0)).2 = 0)
    (hK : IsCompact K) (hKU : ∀ p ∈ K, (p.1, 0) ∈ U) (hφ : ∀ x, φ x ∈ K)
    (hJₐ : ∀ᶠ a in 𝓝[≠] 0, ∀ x v, e (Jₐ a x v) = normalDilation J a (φ x) (e v))
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝[≠] 0, ∀ x v, ‖Jₐ a x v - J_N x v‖ ≤ C * |a| * ‖v‖ := by
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_normalDilation_sub_normalLinearization_le_of_isOpen hU hJ hJ₀ hK hKU
  refine ⟨‖(e.symm : E × N →L[ℝ] V)‖ * max C 0 * ‖(e : V →L[ℝ] E × N)‖, by positivity, ?_⟩
  filter_upwards [hC, hJₐ] with a hCa hJₐa x v
  -- The difference is `δ_a^* J (φ x) - J_N (φ x)` read through `e`.
  have h := norm_apply_le_of_conj e (g := fun w ↦ Jₐ a x w - J_N x w)
    (L := normalDilation J a (φ x) - normalLinearization J (φ x))
    (fun w ↦ by simp [hJₐa, hJ_N]) v
  have hL : ‖normalDilation J a (φ x) - normalLinearization J (φ x)‖ ≤ max C 0 * |a| :=
    (hCa (φ x) (hφ x)).trans (by gcongr; exact le_max_left _ _)
  refine h.trans ?_
  calc ‖(e.symm : E × N →L[ℝ] V)‖ *
          ‖normalDilation J a (φ x) - normalLinearization J (φ x)‖ *
            ‖(e : V →L[ℝ] E × N)‖ * ‖v‖
      ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * (max C 0 * |a|) * ‖(e : V →L[ℝ] E × N)‖ * ‖v‖ := by
        gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ V] [MeasurableSpace X] {μ : Measure X}

/-- **The cone defect for the normal linearization through that for the normal dilations.** Under
the hypotheses of `TauCeti.exists_forall_norm_sub_le_mul_abs_of_normalDilation`, let two-vectors
`Ω x` tame `J_N x` with constant `c₀ > 0`, `Ω x (v, J_N x v) ≥ c₀ ‖v‖²`, with `‖Ω x‖ ≤ B` and
`B ≥ 0`. Then there is a constant `C` such that for all small `a ≠ 0` and every field `ξ` of
two-vectors,

`∫ dist(ξ, cone(J_N)) ≤ (1 + C |a|) ∫ dist(ξ, cone(Jₐ a)) + C |a| ∫ ‖ξ‖`. -/
theorem exists_eventually_integral_infDist_complexLineCone_le (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (hJ₀ : ∀ z, (z, 0) ∈ U → ∀ v, (J (z, 0) (v, 0)).2 = 0)
    (hK : IsCompact K) (hKU : ∀ p ∈ K, (p.1, 0) ∈ U) (hφ : ∀ x, φ x ∈ K)
    (hJₐ : ∀ᶠ a in 𝓝[≠] 0, ∀ x v, e (Jₐ a x v) = normalDilation J a (φ x) (e v))
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) {Ω : X → ⋀[ℝ]^2 V}
    {c₀ B : ℝ} (hc₀ : 0 < c₀) (hB₀ : 0 ≤ B)
    (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J_N x v]⟫) (hB : ∀ x, ‖Ω x‖ ≤ B) :
    ∃ C, ∀ᶠ a in 𝓝[≠] 0, ∀ ξ : X → ⋀[ℝ]^2 V,
      Integrable (fun x ↦ infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ ‖ξ x‖) μ →
      ∫ x, infDist (ξ x) ((J_N x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
        (1 + C * |a|) * ∫ x, infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
          C * |a| * ∫ x, ‖ξ x‖ ∂μ := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_forall_norm_sub_le_mul_abs_of_normalDilation hU hJ hJ₀ hK hKU hφ hJₐ hJ_N
  have hε : Tendsto (fun a : ℝ ↦ C * |a| * B) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun a : ℝ ↦ C * |a| * B).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine ⟨2 * B / c₀ * C, ?_⟩
  filter_upwards [hC, hε.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2))]
    with a hCa hεa ξ hD hξ
  simpa only [mul_assoc] using
    AlmostComplexStructure.integral_infDist_complexLineCone_le_add_mul_integral_norm hc₀ hB₀ hΩ hB
      (by positivity) hCa hεa hD hξ

open AlmostComplexStructure in
/-- **Mass control by a taming form of the normal linearization and the cone defect for the normal
dilations.** Under the hypotheses of `TauCeti.exists_forall_norm_sub_le_mul_abs_of_normalDilation`,
let two-vectors `Ω x` tame `J_N x` with constant `c₀ > 0`, `Ω x (v, J_N x v) ≥ c₀ ‖v‖²`, with
`‖Ω x‖ ≤ B` and `B ≥ 0`. Then there are constants `K₀ ≥ 0` and `C` such that for all small `a ≠ 0`
and every field `ξ` of two-vectors,

`(c₀ / 2) ∫ ‖ξ‖ ≤ K₀ ∫ ⟪Ω, ξ⟫ + C ∫ dist(ξ, cone(Jₐ a))`.

The constant `K₀` bounds the operator norms of the structures `J_N x`, since the normal
linearization is continuous, hence bounded, on the compact set `K`. -/
theorem exists_eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (hU : IsOpen U) (hJ : ContDiffOn ℝ 2 J U)
    (hJ₀ : ∀ z, (z, 0) ∈ U → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hK : IsCompact K)
    (hKU : ∀ p ∈ K, (p.1, 0) ∈ U) (hφ : ∀ x, φ x ∈ K)
    (hJₐ : ∀ᶠ a in 𝓝[≠] 0, ∀ x v, e (Jₐ a x v) = normalDilation J a (φ x) (e v))
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v)) {Ω : X → ⋀[ℝ]^2 V}
    {c₀ B : ℝ} (hc₀ : 0 < c₀) (hB₀ : 0 ≤ B)
    (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J_N x v]⟫) (hB : ∀ x, ‖Ω x‖ ≤ B) :
    ∃ K₀ C, 0 ≤ K₀ ∧ ∀ᶠ a in 𝓝[≠] 0, ∀ ξ : X → ⋀[ℝ]^2 V, Integrable (fun x ↦ ‖ξ x‖) μ →
      Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ →
      Integrable (fun x ↦ infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ infDist (ξ x) ((J_N x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      c₀ / 2 * ∫ x, ‖ξ x‖ ∂μ ≤ K₀ * ∫ x, ⟪Ω x, ξ x⟫ ∂μ +
        C * ∫ x, infDist (ξ x) ((Jₐ a x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_forall_norm_sub_le_mul_abs_of_normalDilation hU hJ hJ₀ hK hKU hφ hJₐ hJ_N
  -- The normal linearization is continuous, hence bounded, on the compact set `K`.
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_normalLinearization (m := 0) hU hJ (by norm_num)).continuousOn.mono
      fun p hp ↦ hKU p hp)
  set K₀ := ‖(e.symm : E × N →L[ℝ] V)‖ * max M 0 * ‖(e : V →L[ℝ] E × N)‖ with hK₀
  have hJ_NK (x : X) (v : V) : ‖J_N x v‖ ≤ K₀ * ‖v‖ := by
    refine (norm_apply_le_of_conj e (hJ_N x) v).trans ?_
    rw [hK₀]
    gcongr
    exact (hM _ (hφ x)).trans (le_max_left _ _)
  have hε : Tendsto (fun a : ℝ ↦ C * |a| * B) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun a : ℝ ↦ C * |a| * B).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hε' : Tendsto (fun a : ℝ ↦ 4 * (K₀ * B + c₀) * (C * |a| * B)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hε.const_mul (4 * (K₀ * B + c₀))
  refine ⟨K₀, 2 * (K₀ * B + c₀), by positivity, ?_⟩
  filter_upwards [hC, hε.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2)),
    hε'.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ ^ 2))] with a hCa hεa hε'a
    ξ hξ hP hD hD'
  exact div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist hc₀ hΩ hJ_NK
    (by positivity) hB (by positivity) hCa hεa hε'a hξ hP hD hD'

end TauCeti
