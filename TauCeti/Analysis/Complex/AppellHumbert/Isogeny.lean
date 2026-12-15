/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
public import TauCeti.Analysis.Complex.AppellHumbert.Pullback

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
The translation identity for arbitrary functions is
`ZLattice.twistedTranslate_nsmul_appellHumbertData_comp_mul_of_covolume_eq`.
-/

public section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace ZLattice.IsIsogeny

variable {L M : Submodule ℤ ℂ} {a : ℂ} {N : ℕ}

variable [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
  {χ : L → Circle} {ψ : M → Circle}

/-- On Appell–Humbert data of complex lattices, the form scales by the degree, independently
of the semicharacters. -/
theorem form_pullback_eq_nsmul (h : IsIsogeny L M a N)
    (hχ : IsAppellHumbertMultiplier L χ) (hψ : IsAppellHumbertMultiplier M ψ) :
    ((appellHumbertData M ψ hψ).pullback _ h.mapsTo_lsmul).form =
      (N • appellHumbertData L χ hχ).form := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simpa only [AppellHumbertData.form_pullback_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    one_mul, one_nsmul] using
    (form_nsmul_appellHumbertData_mul_of_covolume_eq hχ hψ h.norm_sq_mul_covolume 1 u v).symm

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
  · exact (h.form_pullback_eq_nsmul hχ hψ).trans (AppellHumbertData.form_nsmul _ _)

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

/-- Pulling back `2 • sigmaSignData M` along a degree-`N` isogeny `L → M` yields
`(2 * N) • sigmaSignData L`, since `sigmaSign` squares to `1`. -/
theorem pullback_two_nsmul_sigmaSignData (h : IsIsogeny L M a N) :
    (2 • sigmaSignData M).pullback _ h.mapsTo_lsmul = (2 * N) • sigmaSignData L := by
  apply AppellHumbertData.ext
  · simp only [AppellHumbertData.pullback_nsmul, AppellHumbertData.form_nsmul, sigmaSignData_def]
    rw [h.form_pullback_eq_nsmul (isAppellHumbertMultiplier_sigmaSign (Λ := L))
        (isAppellHumbertMultiplier_sigmaSign (Λ := M)),
      AppellHumbertData.form_nsmul, ← mul_nsmul']
  · funext l
    simp only [AppellHumbertData.semichar_pullback, AppellHumbertData.semichar_nsmul,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.pow_apply, sigmaSignData_def,
      semichar_appellHumbertData, pow_mul, sigmaSign_sq, one_pow]

end ZLattice.IsIsogeny
