/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Order

/-!
# The leading line of a vector-valued analytic germ

Removing the power that accounts for the vanishing order of a vector-valued germ gives a
nonzero vector at its center. Its line transforms by the fibre map when changing frame, and
is preserved by a local change of parameter. This is the local comparison used to extend the
tangent line of a pseudoholomorphic curve across a critical point.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Two analytic factorizations with nonzero residual values have the same order and
leading vector. -/
theorem analyticFactor_eq_order_and_value {a : 𝕜} {f u v : 𝕜 → E} {m n : ℕ}
    (hf : AnalyticAt 𝕜 f a) (hu : AnalyticAt 𝕜 u a) (hv : AnalyticAt 𝕜 v a)
    (hu₀ : u a ≠ 0) (hv₀ : v a ≠ 0)
    (hfu : f =ᶠ[𝓝 a] fun z ↦ (z - a) ^ m • u z)
    (hfv : f =ᶠ[𝓝 a] fun z ↦ (z - a) ^ n • v z) :
    m = n ∧ u a = v a := by
  have hm := hf.analyticOrderAt_eq_natCast.mpr ⟨u, hu, hu₀, hfu⟩
  have hn := hf.analyticOrderAt_eq_natCast.mpr ⟨v, hv, hv₀, hfv⟩
  have hmn : m = n := ENat.natCast_inj.mp (hm.symm.trans hn)
  subst n
  refine ⟨rfl, tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] a)
    hu.continuousAt.continuousWithinAt hv.continuousAt.continuousWithinAt ?_⟩
  filter_upwards [self_mem_nhdsWithin, (hfu.symm.trans hfv).filter_mono nhdsWithin_le_nhds]
    with z hz heq
  have hza : z ≠ a := hz
  have hpow := pow_ne_zero m (sub_ne_zero.mpr hza)
  simpa only [smul_smul, inv_mul_cancel₀ hpow, one_smul] using
    congrArg (fun w : E ↦ ((z - a) ^ m)⁻¹ • w) heq

/-- Under a change of parameter with nonzero derivative and an analytic fibre map injective
at the center, a finite-order germ keeps its order. The new leading line is the image of
the original leading line under the fibre map at the center. -/
theorem analyticOrderAt_and_leadingLine_comp_clm_apply
    {a : 𝕜} {φ : 𝕜 → 𝕜} {f u : 𝕜 → E} {B : 𝕜 → E →L[𝕜] F} {k : ℕ}
    (hφ : AnalyticAt 𝕜 φ a) (hφ' : deriv φ a ≠ 0)
    (hf : AnalyticAt 𝕜 f (φ a)) (hu : AnalyticAt 𝕜 u (φ a))
    (hu₀ : u (φ a) ≠ 0)
    (hfu : f =ᶠ[𝓝 (φ a)] fun z ↦ (z - φ a) ^ k • u z)
    (hB : AnalyticAt 𝕜 B a) (hB₀ : Function.Injective (B a)) :
    analyticOrderAt (fun z ↦ B z (f (φ z))) a = k ∧
      ∃ v : 𝕜 → F, AnalyticAt 𝕜 v a ∧ v a ≠ 0 ∧
        (fun z ↦ B z (f (φ z))) =ᶠ[𝓝 a] (fun z ↦ (z - a) ^ k • v z) ∧
        𝕜 ∙ v a = Submodule.map (B a).toLinearMap (𝕜 ∙ u (φ a)) := by
  have hsub : AnalyticAt 𝕜 (fun z ↦ φ z - φ a) a := hφ.sub analyticAt_const
  have horder : analyticOrderAt (fun z ↦ φ z - φ a) a = (1 : ℕ) :=
    (hφ.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).mpr hφ'
  obtain ⟨d, hd, hd₀, hd_fact⟩ := hsub.analyticOrderAt_eq_natCast.mp horder
  let v : 𝕜 → F := fun z ↦ d z ^ k • B z (u (φ z))
  have h_eval {g : 𝕜 → E} (hg : AnalyticAt 𝕜 g a) :
      AnalyticAt 𝕜 (fun z ↦ B z (g z)) a :=
    ((ContinuousLinearMap.apply 𝕜 F : E →L[𝕜] (E →L[𝕜] F) →L[𝕜] F).analyticAt_bilinear _).comp
      (hg.prod hB)
  have hv : AnalyticAt 𝕜 v a := (hd.pow k).smul (h_eval (hu.comp hφ))
  have hv₀ : v a ≠ 0 :=
    smul_ne_zero (pow_ne_zero _ hd₀) (fun h ↦ hu₀ (hB₀ (h.trans (map_zero _).symm)))
  have hv_fact : (fun z ↦ B z (f (φ z))) =ᶠ[𝓝 a] fun z ↦ (z - a) ^ k • v z := by
    filter_upwards [hfu.comp_tendsto hφ.continuousAt, hd_fact] with z hz hzφ
    dsimp only [Function.comp_apply] at hz
    rw [hz, map_smul]
    simp only [pow_one, smul_eq_mul] at hzφ
    rw [hzφ, mul_pow, mul_smul]
  refine ⟨(h_eval (hf.comp hφ)).analyticOrderAt_eq_natCast.mpr ⟨v, hv, hv₀, hv_fact⟩,
    v, hv, hv₀, hv_fact, ?_⟩
  rw [Submodule.map_span, Set.image_singleton]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (pow_ne_zero k hd₀)) _

end TauCeti
