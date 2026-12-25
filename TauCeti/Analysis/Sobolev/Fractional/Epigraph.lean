/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Basic
public import TauCeti.Analysis.Sobolev.Fractional.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Fractional.Reflection

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv

/-!
# Extension of fractional Sobolev functions from the region above a Lipschitz graph

Let `φ : E → ℝ` be continuous and `Ω = TauCeti.normalEpigraph φ = {x | φ x.snd < x.fst}` the open
region above its graph in the Euclidean product `ℝ × E`. The graph-flattening homeomorphism
`Φ = TauCeti.graphFlattening φ`, `(t, y) ↦ (t - φ y, y)`, preserves Lebesgue measure and carries
`Ω` onto the half-space `H = {0 < t}`. Flattening, even reflection across `{0} × E`
(`TauCeti.extendByReflectionLp`) and unflattening give the bounded linear extension

`TauCeti.normalEpigraphExtensionLp 𝕜 φ : Lᵖ(Ω) →L[𝕜] Lᵖ(ℝ × E)`.

It sends `u` to the class equal to `u` above the graph and to `u (2 φ y - t, y)` at a point
`(t, y)` below it (`TauCeti.coeFn_normalEpigraphExtensionLp`), so it is a right inverse of
restriction to `Ω`, and it at most doubles the `Lᵖ` norm.

If `φ` is `K`-Lipschitz, so are `Φ` and its inverse up to the constant `1 + K`
(`TauCeti.lipschitzWith_graphFlattening`). A measure-preserving `(1 + K)`-Lipschitz map distorts
the Gagliardo–Slobodeckij energy by at most `(1 + K) ^ (d + s p)`
(`MeasureTheory.MeasurePreserving.slobodeckijEnergy_comp_le`), and even reflection at most
quadruples it, so for `d + s p ≥ 0`

`[E u]ᵖ_{s,p,ℝ × E} ≤ 4 (1 + K) ^ (2 (d + s p)) [u]ᵖ_{s,p,Ω}`

(`TauCeti.slobodeckijEnergy_normalEpigraphExtensionLp_le`). For `0 < s < 1` and `1 ≤ p < ∞` the
extension is therefore bounded from `W^{s,p}(Ω)` to `W^{s,p}(ℝ × E)`, with a constant depending only
on `d`, `s`, `p` and `K` (`TauCeti.enorm_add_slobodeckijEnergy_rpow_normalEpigraphExtensionLp_le`).
These regions are the local models of Lipschitz domains: after a rigid motion and a cutoff, the
pieces of a function on a bounded Lipschitz domain near its boundary live on such regions.

## Main declarations

* `TauCeti.normalEpigraphExtensionLp`: the extension `Lᵖ(Ω) → Lᵖ(ℝ × E)`, with its value
  `TauCeti.coeFn_normalEpigraphExtensionLp`, the right-inverse property
  `TauCeti.coeFn_normalEpigraphExtensionLp_restrict` and the bound
  `TauCeti.norm_normalEpigraphExtensionLp_le`.
* `TauCeti.slobodeckijEnergy_normalEpigraphExtensionLp_le`: the energy bound above.
* `TauCeti.enorm_add_slobodeckijEnergy_rpow_normalEpigraphExtensionLp_le`: the bound for
  `‖·‖ₚ + [·]_{s,p}`, the fractional Sobolev norm when `0 < s < 1` and `p < ∞`.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, Lemma 5.2 and the proof of Theorem 5.4.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] (𝕜 : Type*) [NormedRing 𝕜]
  [Module 𝕜 X] [IsBoundedSMul 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Extension from the region above a graph**, from `Lᵖ` of `TauCeti.normalEpigraph φ` to `Lᵖ`
of the whole space: flatten the graph by `TauCeti.graphFlattening φ`, extend by even reflection
across `{0} × E`, and unflatten. The extension of `u` equals `u` above the graph and
`u (2 φ y - t, y)` at a point `(t, y)` below it (`TauCeti.coeFn_normalEpigraphExtensionLp`). -/
def normalEpigraphExtensionLp (φ : C(E, ℝ)) :
    Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E)))) →L[𝕜]
      Lp X p (volume : Measure (WithLp 2 (ℝ × E))) :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 (graphFlattening φ φ.continuous)
      (measurePreserving_graphFlattening φ φ.continuous)).toContinuousLinearMap.comp
    ((extendByReflectionLp 𝕜 0).comp
      (Lp.compMeasurePreservingₗᵢ 𝕜 (graphFlattening φ φ.continuous).symm
        (measurePreserving_graphFlattening_symm_restrict φ)).toContinuousLinearMap)

/-- The extension above a graph is the even reflection of the flattened class, unflattened. -/
theorem normalEpigraphExtensionLp_apply (φ : C(E, ℝ))
    (u : Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E))))) :
    normalEpigraphExtensionLp 𝕜 φ u =
      Lp.compMeasurePreservingₗᵢ 𝕜 (graphFlattening φ φ.continuous)
        (measurePreserving_graphFlattening φ φ.continuous)
        (extendByReflectionLp 𝕜 0
          (Lp.compMeasurePreservingₗᵢ 𝕜 (graphFlattening φ φ.continuous).symm
            (measurePreserving_graphFlattening_symm_restrict φ) u)) :=
  (rfl)

/-- The extension above a graph is the even reflection of the flattened class composed with the
flattening, almost everywhere. -/
private theorem normalEpigraphExtensionLp_ae_eq_comp (φ : C(E, ℝ))
    (u : Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E))))) :
    normalEpigraphExtensionLp 𝕜 φ u =ᵐ[volume]
      extendByReflectionLp 𝕜 0 (Lp.compMeasurePreserving (graphFlattening φ φ.continuous).symm
        (measurePreserving_graphFlattening_symm_restrict φ) u) ∘
          graphFlattening φ φ.continuous := by
  rw [normalEpigraphExtensionLp_apply]
  simp only [Lp.compMeasurePreservingₗᵢ_apply]
  exact Lp.coeFn_compMeasurePreserving _ (measurePreserving_graphFlattening φ φ.continuous)

/-- The extension of `u` is `u` above the graph and `u (2 φ y - t, y)` at a point `(t, y)` below
it, almost everywhere. -/
theorem coeFn_normalEpigraphExtensionLp (φ : C(E, ℝ))
    (u : Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E))))) :
    normalEpigraphExtensionLp 𝕜 φ u =ᵐ[volume] fun x ↦
      (normalEpigraph φ : Set (WithLp 2 (ℝ × E))).indicator u x +
        (normalEpigraph φ : Set (WithLp 2 (ℝ × E))).indicator u
          (WithLp.toLp 2 (2 * φ x.snd - x.fst, x.snd)) := by
  set Φ := graphFlattening φ φ.continuous
  set v := Lp.compMeasurePreserving Φ.symm (measurePreserving_graphFlattening_symm_restrict φ) u
  have hΦ := measurePreserving_graphFlattening φ φ.continuous
  have hρ := measurePreserving_normalReflection (E := E) 0
  -- On the half-space, the flattened class is the extension by zero of `u`, flattened.
  have hv : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator v =ᵐ[volume]
      (normalEpigraph φ : Set (WithLp 2 (ℝ × E))).indicator u ∘ Φ.symm := by
    refine ((ae_eq_restrict_iff_indicator_ae_eq
      (normalHalfSpace (E := E) 0).isOpen.measurableSet).mp
      (Lp.coeFn_compMeasurePreserving u _)).trans (Eventually.of_forall fun x ↦ ?_)
    rw [coe_normalHalfSpace_eq_preimage_graphFlattening_symm φ]
    by_cases hx : Φ.symm x ∈ normalEpigraph φ
    · rw [indicator_of_mem (mem_preimage.2 hx), Function.comp_apply, Function.comp_apply,
        indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h ↦ hx (mem_preimage.1 h)), Function.comp_apply,
        indicator_of_notMem hx]
  -- Unflattening is precomposition with `Φ`; then expand the reflection and the flattening.
  filter_upwards [normalEpigraphExtensionLp_ae_eq_comp 𝕜 φ u,
    hΦ.quasiMeasurePreserving.ae_eq_comp (coeFn_extendByReflectionLp 𝕜 0 v),
    hΦ.quasiMeasurePreserving.ae_eq_comp hv,
    (hρ.comp hΦ).quasiMeasurePreserving.ae_eq_comp hv] with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, Homeomorph.symm_apply_apply]
  congr 2
  simp only [Φ, graphFlattening_apply, graphFlattening_symm_apply, normalReflection_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]
  congr 2
  ring

/-- **The extension above a graph extends.** On the region above the graph, the extension of `u`
is `u` almost everywhere: it is a right inverse of restriction. -/
theorem coeFn_normalEpigraphExtensionLp_restrict (φ : C(E, ℝ))
    (u : Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E))))) :
    normalEpigraphExtensionLp 𝕜 φ u =ᵐ[volume.restrict (normalEpigraph φ : Set _)] u := by
  filter_upwards [ae_restrict_of_ae (coeFn_normalEpigraphExtensionLp 𝕜 φ u),
    ae_restrict_mem (normalEpigraph φ).isOpen.measurableSet] with x h hx
  have hx' : WithLp.toLp 2 (2 * φ x.snd - x.fst, x.snd) ∉ normalEpigraph φ := by
    have := (mem_normalEpigraph φ x).1 hx
    simp only [mem_normalEpigraph, WithLp.toLp_fst, WithLp.toLp_snd, not_lt]
    linarith
  rw [h, indicator_of_mem hx, indicator_of_notMem hx', add_zero]

/-- The extension above a graph at most doubles the `Lᵖ` norm. -/
theorem norm_normalEpigraphExtensionLp_le (φ : C(E, ℝ))
    (u : Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E))))) :
    ‖normalEpigraphExtensionLp 𝕜 φ u‖ ≤ 2 * ‖u‖ := by
  rw [normalEpigraphExtensionLp_apply, LinearIsometry.norm_map]
  exact (norm_extendByReflectionLp_le 𝕜 0 _).trans_eq (by rw [LinearIsometry.norm_map])

variable {s : ℝ} {φ : C(E, ℝ)} {K : ℝ≥0}

/-- **Energy of the extension above a Lipschitz graph.** If `φ` is `K`-Lipschitz and `d + s p ≥ 0`,
where `d` is the dimension of `ℝ × E`, the Gagliardo–Slobodeckij energy of the extension of `u`
is at most `4 (1 + K) ^ (2 (d + s p))` times the energy of `u` on the region above the graph. -/
theorem slobodeckijEnergy_normalEpigraphExtensionLp_le (hφ : LipschitzWith K φ)
    (hr : 0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)
    (u : Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E))))) :
    slobodeckijEnergy volume s p (normalEpigraphExtensionLp 𝕜 φ u) ≤
      4 * ((1 + K : ℝ≥0) : ℝ≥0∞) ^ (2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)) *
        slobodeckijEnergy (volume.restrict (normalEpigraph φ : Set _)) s p u := by
  set r := (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal
  set Φ := graphFlattening φ φ.continuous
  set v := Lp.compMeasurePreserving Φ.symm (measurePreserving_graphFlattening_symm_restrict φ) u
  have hmax : max (1 + K) 1 = 1 + K := max_eq_left le_self_add
  have hΦ := measurePreserving_graphFlattening φ φ.continuous
  have hΦL : LipschitzWith (1 + K) Φ := lipschitzWith_graphFlattening hφ
  have hΦL' : LipschitzWith (1 + K) Φ.symm := lipschitzWith_graphFlattening_symm hφ
  -- Unflattening, reflection and flattening each distort the energy by a bounded factor.
  have hunflat : slobodeckijEnergy volume s p (normalEpigraphExtensionLp 𝕜 φ u) ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ r * slobodeckijEnergy volume s p (extendByReflectionLp 𝕜 0 v) := by
    rw [slobodeckijEnergy_congr_ae (normalEpigraphExtensionLp_ae_eq_comp 𝕜 φ u), ← hmax]
    exact hΦ.slobodeckijEnergy_comp_le hΦL hr (Lp.aestronglyMeasurable _)
  have hflat : slobodeckijEnergy (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) s p v ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ r *
        slobodeckijEnergy (volume.restrict (normalEpigraph φ : Set _)) s p u := by
    have h : (v : WithLp 2 (ℝ × E) → X) =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set _)]
        u ∘ Φ.symm :=
      Lp.coeFn_compMeasurePreserving _ _
    rw [slobodeckijEnergy_congr_ae h, ← hmax]
    exact (measurePreserving_graphFlattening_symm_restrict φ).slobodeckijEnergy_comp_le hΦL' hr
      (Lp.aestronglyMeasurable u)
  calc slobodeckijEnergy volume s p (normalEpigraphExtensionLp 𝕜 φ u)
      ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ r * (4 * (((1 + K : ℝ≥0) : ℝ≥0∞) ^ r *
          slobodeckijEnergy (volume.restrict (normalEpigraph φ : Set _)) s p u)) := by
        refine hunflat.trans ?_
        gcongr
        exact (slobodeckijEnergy_extendByReflectionLp_le 𝕜 0 hr v).trans (by gcongr)
    _ = _ := by
        rw [two_mul, ENNReal.rpow_add_of_nonneg _ _ hr hr]
        ring

/-- **The extension above a Lipschitz graph is bounded on fractional Sobolev spaces.** If `φ` is
`K`-Lipschitz and `d + s p ≥ 0`, the quantity `‖u‖ₚ + [u]_{s,p}` of the extension of `u` is at most
`4 ((1 + K) ^ (2 (d + s p))) ^ (1 / p)` times that of `u` on the region above the graph. For
`0 < s < 1` and `1 ≤ p < ∞` this quantity is the fractional Sobolev norm of `W^{s,p}`. (For
`p = ∞` the exponent `1 / p.toReal` is `0`, and both energy terms are the junk value `1`.) -/
theorem enorm_add_slobodeckijEnergy_rpow_normalEpigraphExtensionLp_le (hφ : LipschitzWith K φ)
    (hr : 0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)
    (u : Lp X p (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E))))) :
    ‖normalEpigraphExtensionLp 𝕜 φ u‖ₑ +
        slobodeckijEnergy volume s p (normalEpigraphExtensionLp 𝕜 φ u) ^ (1 / p.toReal) ≤
      4 * (((1 + K : ℝ≥0) : ℝ≥0∞) ^
          (2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal))) ^ (1 / p.toReal) *
        (‖u‖ₑ + slobodeckijEnergy (volume.restrict (normalEpigraph φ : Set _)) s p u ^
          (1 / p.toReal)) := by
  set C := ((1 + K : ℝ≥0) : ℝ≥0∞) ^ (2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal))
  have hq : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have hq1 : 1 / p.toReal ≤ 1 :=
    sub_nonneg.mp (ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p))
  have hC : 1 ≤ C ^ (1 / p.toReal) := by
    have h1 : (1 : ℝ≥0∞) ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_self_add
    have h2 : 0 ≤ 2 * ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal) := by positivity
    have h3 : 1 ≤ C := (ENNReal.one_rpow _).symm.le.trans (ENNReal.rpow_le_rpow h1 h2)
    exact (ENNReal.one_rpow _).symm.le.trans (ENNReal.rpow_le_rpow h3 hq)
  have hnorm : ‖normalEpigraphExtensionLp 𝕜 φ u‖ₑ ≤ 4 * C ^ (1 / p.toReal) * ‖u‖ₑ := by
    have h2 : ‖normalEpigraphExtensionLp 𝕜 φ u‖ₑ ≤ 2 * ‖u‖ₑ := by
      have h := ENNReal.ofReal_le_ofReal (norm_normalEpigraphExtensionLp_le 𝕜 φ u)
      rwa [ENNReal.ofReal_mul zero_le_two, ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat] at h
    refine h2.trans ?_
    gcongr
    calc (2 : ℝ≥0∞) ≤ 4 * 1 := by norm_num
      _ ≤ 4 * C ^ (1 / p.toReal) := by gcongr
  have henergy : slobodeckijEnergy volume s p (normalEpigraphExtensionLp 𝕜 φ u) ^ (1 / p.toReal) ≤
      4 * C ^ (1 / p.toReal) *
        slobodeckijEnergy (volume.restrict (normalEpigraph φ : Set _)) s p u ^ (1 / p.toReal) := by
    refine (ENNReal.rpow_le_rpow
      (slobodeckijEnergy_normalEpigraphExtensionLp_le 𝕜 hφ hr u) hq).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq]
    gcongr
    exact ENNReal.rpow_le_self_of_one_le (by norm_num) hq1
  rw [mul_add]
  exact add_le_add hnorm henergy

end TauCeti
