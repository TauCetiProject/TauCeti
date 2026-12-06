/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Taming
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Rescaling
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Taming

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
the taming form plus their cone defect for `δ_a^* J`. The last two estimates use only the rate:
they are the case `ε a = C |a|` of the estimates for any family of almost complex structures
converging to a tamed one,
`TauCeti.AlmostComplexStructure.`
`eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm` and
`TauCeti.AlmostComplexStructure.`
`eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`, which
apply as well to other replacements with a rate tending to zero.

**Taming two-vectors.** The last two estimates take a field of two-vectors `Ω` taming `J_N` as
input. Taming forms of `J_N` on a disc bundle are constructed as bilinear forms `k π^*ω + σ` on
`E × N`, with `π` the projection to `E`, by
`TauCeti.exists_forall_div_two_mul_norm_sq_le_normalLinearization`. Read at `φ x` through `e` and
alternated, a bilinear form `b` gives the two-vector `Ω x` with
`⟪Ω x, v ∧ w⟫ = b(e v, e w) - b(e w, e v)`, which tames `J_N x` with the constant of `b` up to the
factor `(‖e⁻¹‖ + 1)⁻²` (`TauCeti.AlmostComplexStructure.mul_norm_sq_le_inner_alternatizeBilinCLM`).
So a bounded family of bilinear forms taming `J_N` on `K` gives bounded two-vectors taming the
structures `J_N x` with one positive constant
(`TauCeti.exists_pos_forall_mul_norm_sq_le_inner_alternatizeBilinCLM_and_norm_le`), and for the
forms `k π^*ω + σ` this holds for every large `k`
(`TauCeti.eventually_exists_pos_forall_mul_norm_sq_le_inner_alternatizeBilinCLM_and_norm_le`).
These are the hypotheses on `Ω` of the cone-defect and mass estimates above. Closedness of the
forms, which makes the pairing `∫ ⟪Ω, ξ⟫` topological, is not treated here.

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
  have hv (w : V) : e (Jₐ a x w - J_N x w) =
      (normalDilation J a (φ x) - normalLinearization J (φ x)) (e w) := by
    simp [hJₐa, hJ_N]
  have hL : ‖normalDilation J a (φ x) - normalLinearization J (φ x)‖ ≤ max C 0 * |a| :=
    (hCa (φ x) (hφ x)).trans (by gcongr; exact le_max_left _ _)
  calc _ ≤ _ := ContinuousLinearEquiv.norm_apply_le_of_apply_eq hv v
    _ ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * (max C 0 * |a|) * ‖(e : V →L[ℝ] E × N)‖ * ‖v‖ := by gcongr
    _ = _ := by ring

section TamingTwoVector

variable [FiniteDimensional ℝ V]

open AlmostComplexStructure in
/-- **Taming two-vectors from bilinear taming forms of the normal linearization.** Let `b p` be
continuous bilinear forms on `E × N` which tame the normal linearization with constant `c > 0`,
`b p (u, J_N p u) ≥ c ‖u‖²`, and are bounded by `M`, at every `p ∈ K`. Read at `φ x` through `e`
and alternated, they give the two-vectors `Ω x` with
`⟪Ω x, v ∧ w⟫ = b (φ x) (e v) (e w) - b (φ x) (e w) (e v)`. If `J_N x` is `J_N (φ x)` read through
`e`, these tame the structures `J_N x` with one positive constant and are bounded, uniformly in
`x`. -/
theorem exists_pos_forall_mul_norm_sq_le_inner_alternatizeBilinCLM_and_norm_le
    (hφ : ∀ x, φ x ∈ K) (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v))
    {b : E × N → E × N →L[ℝ] E × N →L[ℝ] ℝ} {c M : ℝ} (hc : 0 < c)
    (hb : ∀ p ∈ K, ∀ u, c * ‖u‖ ^ 2 ≤ b p u (normalLinearization J p u))
    (hM : ∀ p ∈ K, ‖b p‖ ≤ M) :
    ∃ c₀ B, 0 < c₀ ∧ 0 ≤ B ∧ ∀ x,
      (∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪(alternatingFormEquiv V 2).symm
        (ContinuousAlternatingMap.alternatizeBilinCLM ℝ V ℝ
          ((b (φ x)).bilinearComp (e : V →L[ℝ] E × N) (e : V →L[ℝ] E × N))),
          ιMulti ℝ 2 ![v, J_N x v]⟫) ∧
      ‖(alternatingFormEquiv V 2).symm (ContinuousAlternatingMap.alternatizeBilinCLM ℝ V ℝ
        ((b (φ x)).bilinearComp (e : V →L[ℝ] E × N) (e : V →L[ℝ] E × N)))‖ ≤ B := by
  set D := ‖(e.symm : E × N →L[ℝ] V)‖ + 1
  refine ⟨c / D ^ 2, √((Module.finrank ℝ V).choose 2) * (2 * (max M 0 * ‖(e : V →L[ℝ] E × N)‖ *
    ‖(e : V →L[ℝ] E × N)‖)), by positivity, by positivity,
    fun x ↦ ⟨mul_norm_sq_le_inner_alternatizeBilinCLM (by positivity) fun v ↦ ?_, ?_⟩⟩
  · -- The pulled-back form tames `J_N x`, losing the factor `D⁻²` from `‖v‖ ≤ D ‖e v‖`.
    have hv : ‖v‖ ≤ D * ‖e v‖ :=
      calc ‖v‖ = ‖(e.symm : E × N →L[ℝ] V) (e v)‖ := by simp
        _ ≤ ‖(e.symm : E × N →L[ℝ] V)‖ * ‖e v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ D * ‖e v‖ := by gcongr; linarith
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe, hJ_N]
    refine le_trans ?_ (hb _ (hφ x) (e v))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hsq : ‖v‖ ^ 2 ≤ (D * ‖e v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
    nlinarith
  · -- The two-vector is bounded by the comass of the form, which is at most `2 ‖b (φ x)‖ ‖e‖²`.
    set f := (b (φ x)).bilinearComp (e : V →L[ℝ] E × N) (e : V →L[ℝ] E × N)
    have hf : ‖f‖ ≤ max M 0 * ‖(e : V →L[ℝ] E × N)‖ * ‖(e : V →L[ℝ] E × N)‖ :=
      (ContinuousLinearMap.norm_bilinearComp_le _ _ _).trans <| by
        gcongr
        exact (hM _ (hφ x)).trans (le_max_left _ _)
    have halt : ‖ContinuousAlternatingMap.alternatizeBilinCLM ℝ V ℝ f‖ ≤ 2 * ‖f‖ :=
      ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        rw [ContinuousAlternatingMap.alternatizeBilinCLM_apply, Fin.prod_univ_two]
        calc ‖f (v 0) (v 1) - f (v 1) (v 0)‖ ≤ ‖f (v 0) (v 1)‖ + ‖f (v 1) (v 0)‖ :=
              norm_sub_le _ _
          _ ≤ ‖f‖ * ‖v 0‖ * ‖v 1‖ + ‖f‖ * ‖v 1‖ * ‖v 0‖ :=
              add_le_add (f.le_opNorm₂ _ _) (f.le_opNorm₂ _ _)
          _ = 2 * ‖f‖ * (‖v 0‖ * ‖v 1‖) := by ring
    refine (norm_le_sqrt_choose_mul_norm_alternatingFormEquiv _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    gcongr
    exact halt.trans (by gcongr)

/-- **Taming two-vectors of the form `k π^*ω + σ` on a disc bundle.** Let `J` be `C¹` on an open
set `U` containing `(z, 0)` for every `z` in a compact set `S`, and let every `φ x` lie in the disc
bundle `{(z, W) | z ∈ S, ‖W‖ ≤ R}`. Let forms `ω z` on `E`, bounded by `A`, tame the structure
`j(z)` of the zero section, and let bilinear forms `σ (z, W)` on `E × N`, bounded by `S'`, tame the
normal block of `J(z, 0)` over the disc bundle, both with constant `m > 0`. Then, for all large
`k`, the two-vectors `Ω x` of the alternatizations of `k π^*ω + σ` at `φ x`, read through `e`,
tame the structures `J_N x` with one positive constant and are bounded, uniformly in `x`. Here
`π` is the projection `E × N → E` and `J_N x` is `J_N (φ x)` read through `e`. -/
theorem eventually_exists_pos_forall_mul_norm_sq_le_inner_alternatizeBilinCLM_and_norm_le
    (hU : IsOpen U) (hJ : ContDiffOn ℝ 1 J U) {S : Set E} {R m A S' : ℝ} (hS : IsCompact S)
    (hSU : ∀ z ∈ S, (z, 0) ∈ U) (hφ : ∀ x, (φ x).1 ∈ S ∧ ‖(φ x).2‖ ≤ R)
    (hJ_N : ∀ x v, e (J_N x v) = normalLinearization J (φ x) (e v))
    {ω : E → E →L[ℝ] E →L[ℝ] ℝ} {σ : E × N → E × N →L[ℝ] E × N →L[ℝ] ℝ} (hm : 0 < m)
    (hω : ∀ z ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ω z v (J (z, 0) (v, 0)).1) (hA : ∀ z ∈ S, ‖ω z‖ ≤ A)
    (hσ : ∀ z ∈ S, ∀ W : N, ‖W‖ ≤ R → ∀ n,
      m * ‖n‖ ^ 2 ≤ σ (z, W) (0, n) (0, (J (z, 0) (0, n)).2))
    (hS' : ∀ z ∈ S, ∀ W : N, ‖W‖ ≤ R → ‖σ (z, W)‖ ≤ S') :
    ∀ᶠ k : ℝ in atTop, ∃ c₀ B, 0 < c₀ ∧ 0 ≤ B ∧ ∀ x,
      (∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪(alternatingFormEquiv V 2).symm
        (ContinuousAlternatingMap.alternatizeBilinCLM ℝ V ℝ
          ((k • (ω (φ x).1).bilinearComp (ContinuousLinearMap.fst ℝ E N)
            (ContinuousLinearMap.fst ℝ E N) + σ (φ x)).bilinearComp
              (e : V →L[ℝ] E × N) (e : V →L[ℝ] E × N))),
          ιMulti ℝ 2 ![v, J_N x v]⟫) ∧
      ‖(alternatingFormEquiv V 2).symm (ContinuousAlternatingMap.alternatizeBilinCLM ℝ V ℝ
        ((k • (ω (φ x).1).bilinearComp (ContinuousLinearMap.fst ℝ E N)
          (ContinuousLinearMap.fst ℝ E N) + σ (φ x)).bilinearComp
            (e : V →L[ℝ] E × N) (e : V →L[ℝ] E × N)))‖ ≤ B := by
  -- The structure and its derivative along the zero section are continuous over `S`.
  have hmaps : Set.MapsTo (fun z : E ↦ ((z, 0) : E × N)) S U := hSU
  have hcont : Continuous fun z : E ↦ ((z, 0) : E × N) := continuous_id.prodMk continuous_const
  obtain ⟨k₀, hk₀⟩ := exists_forall_div_two_mul_norm_sq_le_normalLinearization hS
    (hJ.continuousOn.comp hcont.continuousOn hmaps)
    ((hJ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hcont.continuousOn hmaps) hm hω hσ hS'
  filter_upwards [eventually_ge_atTop (max k₀ 0)] with k hk
  have hk₀k : k₀ ≤ k := le_of_max_le_left hk
  have hk0 : 0 ≤ k := le_of_max_le_right hk
  refine exists_pos_forall_mul_norm_sq_le_inner_alternatizeBilinCLM_and_norm_le
    (K := {p | p.1 ∈ S ∧ ‖p.2‖ ≤ R}) (M := k * max A 0 + S')
    (b := fun p ↦ k • (ω p.1).bilinearComp (ContinuousLinearMap.fst ℝ E N)
      (ContinuousLinearMap.fst ℝ E N) + σ p) hφ hJ_N (half_pos hm) (fun p hp u ↦ ?_)
    fun p hp ↦ ?_
  · simpa using hk₀ k hk₀k p.1 hp.1 p.2 hp.2 u
  -- `‖k π^*ω + σ‖ ≤ k ‖ω‖ + ‖σ‖`, since the projection `π` has norm at most one.
  set π := (ω p.1).bilinearComp (ContinuousLinearMap.fst ℝ E N) (ContinuousLinearMap.fst ℝ E N)
  have hπ : ‖π‖ ≤ max A 0 :=
    (ContinuousLinearMap.norm_bilinearComp_le _ _ _).trans <| by
      calc ‖ω p.1‖ * ‖ContinuousLinearMap.fst ℝ E N‖ * ‖ContinuousLinearMap.fst ℝ E N‖
          ≤ max A 0 * 1 * 1 := by
            gcongr
            · exact (hA _ hp.1).trans (le_max_left _ _)
            · exact ContinuousLinearMap.norm_fst_le ℝ E N
            · exact ContinuousLinearMap.norm_fst_le ℝ E N
        _ = max A 0 := by ring
  calc ‖k • π + σ p‖ ≤ ‖k • π‖ + ‖σ p‖ := norm_add_le (k • π) (σ p)
    _ ≤ ‖k‖ * ‖π‖ + ‖σ p‖ := by gcongr; exact ContinuousLinearMap.opNorm_smul_le k π
    _ ≤ k * max A 0 + S' := by
      rw [Real.norm_of_nonneg hk0]
      gcongr
      exact hS' _ hp.1 _ hp.2

end TamingTwoVector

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
  refine ⟨2 * B / c₀ * C, ?_⟩
  simpa only [mul_assoc] using
    AlmostComplexStructure.eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm
      (μ := μ) hc₀ hB₀ hΩ hB
      (by simpa using (tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds).const_mul C)
      (.of_forall fun a ↦ by positivity) hC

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
    refine (ContinuousLinearEquiv.norm_apply_le_of_apply_eq (hJ_N x) v).trans ?_
    rw [hK₀]
    gcongr
    exact (hM _ (hφ x)).trans (le_max_left _ _)
  exact ⟨K₀, 2 * (K₀ * B + c₀), by positivity,
    eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist hc₀ hΩ
      hJ_NK (by positivity) hB
      (by simpa using (tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds).const_mul C)
      (.of_forall fun a ↦ by positivity) hC⟩

end TauCeti
