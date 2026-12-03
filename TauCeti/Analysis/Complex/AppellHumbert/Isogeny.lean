/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
public import TauCeti.Analysis.Complex.AppellHumbert.Pullback
public import TauCeti.Algebra.Module.ZLattice.Complex

/-!
# Theta sections under scalar isogenies

The Hermitian form of a complex lattice is normalized by its covolume. A scalar isogeny of
degree `N` therefore pulls the target form back to `N` times the source form. For canonical
multipliers defined by the same complex scalar, the multiplier has the same compatibility,
so theta sections pull back from degree `k` to degree `k * N`.

The isogeny and translation formulas are those of `New.CMLattice.hermitianForm_mul_of_isIsogeny`,
`New.CMLattice.comp_mul_mem_sections`, `New.CMLattice.twistedTranslate_comp_isogeny` and
`New.CMLattice.twistedTranslate_comp_mem` in `Lib/CM/Sigma/ThetaSections.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
-/

public section

open Complex TauCeti
open scoped Real ComplexConjugate Pointwise

namespace ZLattice.IsIsogeny

variable {L M : Submodule ℤ ℂ} {a : ℂ} {N : ℕ}

/-- The continuous linear map of a scalar isogeny sends source periods to target periods. -/
theorem mapsTo_lsmul (h : IsIsogeny L M a N) :
    Set.MapsTo (ContinuousLinearMap.lsmul ℂ ℂ a : ℂ →L[ℂ] ℂ) L M := by
  intro z hz
  rw [ContinuousLinearMap.lsmul_apply]
  exact h.smul_le (Submodule.smul_mem_pointwise_smul z a L hz)

variable [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]

/-- The covolume-normalized Hermitian form pulls back by the degree of the isogeny. -/
theorem hermitianForm_mul (h : IsIsogeny L M a N) (u v : ℂ) :
    hermitianForm M (a * u) (a * v) = (N : ℂ) * hermitianForm L u v := by
  have hL : (covolume L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (covolume_pos L).ne'
  have hM : (covolume M : ℂ) ≠ 0 := ofReal_ne_zero.mpr (covolume_pos M).ne'
  have hN : (‖a‖ ^ 2 : ℝ) * covolume L = N * covolume M := h.norm_sq_mul_covolume
  have hscale : ((‖a‖ ^ 2 : ℝ) : ℂ) / covolume M = (N : ℂ) / covolume L := by
    rw [div_eq_div_iff hM hL]
    exact_mod_cast hN
  calc
    hermitianForm M (a * u) (a * v) = (((‖a‖ ^ 2 : ℝ) : ℂ) / covolume M) * (u * conj v) := by
      simp only [hermitianForm_apply, map_mul, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
      ring
    _ = _ := by rw [hscale, hermitianForm_apply]; ring

variable {χ : L → Circle} {ψ : M → Circle}

/-- On Appell–Humbert data of complex lattices, the form scales by the degree, independently
of the semicharacters. -/
theorem pullback_form_eq_nsmul (h : IsIsogeny L M a N)
    (hχ : IsAppellHumbertMultiplier L χ) (hψ : IsAppellHumbertMultiplier M ψ) :
    ((appellHumbertData M ψ hψ).pullback _ h.mapsTo_lsmul).form =
      (N • appellHumbertData L χ hχ).form := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [AppellHumbertData.pullback_form_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    AppellHumbertData.form_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_apply]
  calc
    _ = π * hermitianForm M (a * v) (a * u) := by
      rw [form_appellHumbertData_apply, hermitianForm_apply]; ring
    _ = _ := by
      rw [h.hermitianForm_mul, form_appellHumbertData_apply, hermitianForm_apply]; ring

/-- Twisted translations commute with scalar isogenies when the degree on the source is
multiplied by the isogeny degree. The multipliers do not enter this identity. -/
theorem twistedTranslate_comp_mul (h : IsIsogeny L M a N)
    (hχ : IsAppellHumbertMultiplier L χ) (hψ : IsAppellHumbertMultiplier M ψ)
    (k : ℕ) (u : ℂ) (f : ℂ → ℂ) :
    ((k * N) • appellHumbertData L χ hχ).twistedTranslate u (fun z ↦ f (a * z)) =
      fun z ↦ (k • appellHumbertData M ψ hψ).twistedTranslate (a * u) f (a * z) := by
  have heq : ((k • appellHumbertData M ψ hψ).pullback _ h.mapsTo_lsmul).form =
      ((k * N) • appellHumbertData L χ hχ).form := by
    simp only [AppellHumbertData.pullback_nsmul, AppellHumbertData.form_nsmul,
      h.pullback_form_eq_nsmul hχ hψ, mul_nsmul']
  funext z
  have hh := congrFun
    ((k • appellHumbertData M ψ hψ).twistedTranslate_pullback_comp _ h.mapsTo_lsmul u f) z
  simpa only [AppellHumbertData.twistedTranslate_apply, heq, Function.comp_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hh

variable {b : ℂ}

/-- For canonical multipliers defined by the same scalar `b`, the whole datum pulls back by
the isogeny degree, not just its Hermitian form. -/
theorem pullback_eq_nsmul (h : IsIsogeny L M a N)
    (hχ : IsAppellHumbertMultiplier L χ) (hψ : IsAppellHumbertMultiplier M ψ)
    (hc : ∀ l : L, χ l = Circle.exp (π * (hermitianForm L l (b * l)).im))
    (hc' : ∀ l : M, ψ l = Circle.exp (π * (hermitianForm M l (b * l)).im)) :
    (appellHumbertData M ψ hψ).pullback _ h.mapsTo_lsmul = N • appellHumbertData L χ hχ := by
  refine (appellHumbertData L χ hχ).pullback_eq_nsmul_of_semichar_eq_circleExp
    (appellHumbertData M ψ hψ) _ h.mapsTo_lsmul N
    (ContinuousLinearMap.lsmul ℂ ℂ b) (ContinuousLinearMap.lsmul ℂ ℂ b) ?_ ?_ ?_ ?_
  · intro l
    simpa only [semichar_appellHumbertData, riemannForm_appellHumbertData_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← im_hermitianForm] using hc l
  · intro l
    simpa only [semichar_appellHumbertData, riemannForm_appellHumbertData_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← im_hermitianForm]
      using hc' ⟨_, h.mapsTo_lsmul l.property⟩
  · intro l
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    ring
  · exact (h.pullback_form_eq_nsmul hχ hψ).trans (AppellHumbertData.form_nsmul _ _)

/-- Theta sections for canonical multipliers pull back along an isogeny, with their degree
multiplied by the degree `N` of the isogeny. -/
theorem comp_mul_mem_thetaSpace (h : IsIsogeny L M a N)
    (hχ : IsAppellHumbertMultiplier L χ) (hψ : IsAppellHumbertMultiplier M ψ)
    (hc : ∀ l : L, χ l = Circle.exp (π * (hermitianForm L l (b * l)).im))
    (hc' : ∀ l : M, ψ l = Circle.exp (π * (hermitianForm M l (b * l)).im))
    {k : ℕ} {f : ℂ → ℂ} (hf : f ∈ (k • appellHumbertData M ψ hψ).thetaSpace) :
    (fun z ↦ f (a * z)) ∈ ((k * N) • appellHumbertData L χ hχ).thetaSpace := by
  have hh := AppellHumbertData.comp_mem_thetaSpace_pullback hf _ h.mapsTo_lsmul
  rw [AppellHumbertData.pullback_nsmul, h.pullback_eq_nsmul hχ hψ hc hc', ← mul_nsmul'] at hh
  exact hh

/-- For a canonical multiplier defined by `b`, a twisted translate by `u` of a degree-one theta
section, pulled back by a self-isogeny `a` of degree `N`, is a section of degree `N` if
`conj a * u` is a period. -/
theorem comp_mul_twistedTranslate_mem_thetaSpace (h : IsIsogeny L L a N)
    (hχ : IsAppellHumbertMultiplier L χ)
    (hc : ∀ l : L, χ l = Circle.exp (π * (hermitianForm L l (b * l)).im))
    {u : ℂ} (hu : conj a * u ∈ L) {f : ℂ → ℂ} (hf : f ∈ (appellHumbertData L χ hχ).thetaSpace) :
    (fun z ↦ (appellHumbertData L χ hχ).twistedTranslate u f (a * z)) ∈
      (N • appellHumbertData L χ hχ).thetaSpace := by
  have ht := AppellHumbertData.comp_twistedTranslate_mem_thetaSpace_pullback hf _ h.mapsTo_lsmul u
    (fun l ↦ ?_)
  · rwa [h.pullback_eq_nsmul hχ hχ hc hc] at ht
  · have heq : hermitianForm L u (a * l) = hermitianForm L (conj a * u) l := by
      simp only [hermitianForm_apply, map_mul]
      ring
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, riemannForm_appellHumbertData_apply,
      ← im_hermitianForm, heq] using exists_im_hermitianForm_eq_intCast L ⟨_, hu⟩ l

end ZLattice.IsIsogeny
