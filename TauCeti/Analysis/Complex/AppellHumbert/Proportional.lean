/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Nonvanishing
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.NoZeroDivisors

/-!
# Quotients of theta functions

Let `D = (B, χ)` and `D' = (B', χ')` be Appell–Humbert data for a subgroup `L` of a complex normed
space `V` (`TauCeti.AppellHumbertData`). This file compares theta functions of `D` and of `D'`
that differ by an entire factor.

* **Quotients.** If `f` is a nonzero theta function of `D`, `h` is entire and `h * f` is a theta
  function of `D'`, then `h` is a theta function of `D' - D`
  (`TauCeti.AppellHumbertData.mem_thetaSpace_sub_of_mul_mem_thetaSpace`). The automorphy law of
  `h` holds where `f` does not vanish, and entire functions have no zero divisors
  (`Differentiable.eq_zero_or_eq_zero_of_mul_eq_zero`).
* **The Riemann form and the semicharacter are determined by the divisor.** Let `L` be a full
  lattice in a finite-dimensional space. If moreover `h` has no zero, so that `f` and `h * f` have
  the same zeros with the same multiplicities, then `D` and `D'` have the same Riemann form and
  the same semicharacter, and
  `h (z) = exp ((B' (z, z) - B (z, z)) / 2) h (0)`
  (`TauCeti.AppellHumbertData.eq_exp_mul_of_mul_mem_thetaSpace`).
* **Homogeneous coordinates.** Let `f i` be theta functions of `D` without common zero and `g i`
  theta functions of `D'`, with `f i (z) g j (z) = f j (z) g i (z)` for all `i`, `j`, `z`: at each
  point the vector `(g i (z))_i` is a multiple of `(f i (z))_i`. Then the multiplier is a theta
  function `h` of `D' - D`, with `g i = h * f i` for all `i`
  (`TauCeti.AppellHumbertData.exists_mem_thetaSpace_sub_forall_eq_mul`). If `L` is a full lattice
  in a finite-dimensional space and the `g i` have no common zero either, so that both families are
  homogeneous coordinates of one map from `V` to a projective space, then `D` and `D'` have the
  same Riemann form and the same semicharacter and
  `g i (z) = c exp ((B' (z, z) - B (z, z)) / 2) f i (z)` for a constant `c ≠ 0`
  (`TauCeti.AppellHumbertData.exists_ne_zero_forall_eq_mul_exp_mul`).
* **Division along simple zeros.** On `V = ℂ`, if `g` is a theta function of `D` all of whose zeros
  are simple and a theta function `f` of `D'` vanishes at every zero of `g`, then `f = c * g` for a
  theta function `c` of `D' - D` (`TauCeti.AppellHumbertData.exists_mul_eq_of_mem_thetaSpace`).
  When `D' = D` and `L` is a full lattice, the quotient `c` is constant
  (`TauCeti.AppellHumbertData.exists_eq_smul_of_mem_thetaSpace`). Scaling and twisted translation
  preserve simplicity of zeros
  (`TauCeti.AppellHumbertData.deriv_twistedTranslate_comp_mul_ne_zero`).

The full-lattice statements with nowhere-vanishing factors
(`TauCeti.AppellHumbertData.eq_exp_mul_of_mul_mem_thetaSpace` and
`TauCeti.AppellHumbertData.exists_ne_zero_forall_eq_mul_exp_mul`) follow from the quotient
statements and the classification of the theta functions without zeros,
`TauCeti.AppellHumbertData.eq_exp_of_ne_zero`, which is the uniqueness in the Appell–Humbert
theorem: a datum whose factor of automorphy is trivialised by a function without zeros has zero
Riemann form and trivial semicharacter. In the converse direction,
`TauCeti.AppellHumbertData.exp_mul_mem_thetaSpace` says that for two data with the same Riemann
form and semicharacter the factor `exp ((B' (z, z) - B (z, z)) / 2)` carries the theta functions of
`D` to those of `D'`. On `V = ℂ`, `TauCeti.AppellHumbertData.exists_eq_smul_of_mem_thetaSpace`
instead follows from `TauCeti.AppellHumbertData.exists_mul_eq_of_mem_thetaSpace` and
`TauCeti.AppellHumbertData.apply_smul_of_riemannForm_nonpos` (since the quotient `q` lies in the
theta space of `D - D = 0` and may vanish).

## References

* Compare `New.HasThetaCoords.exists_theta_of_isSection` and
  `New.HasThetaCoords.riemannForm_eq_of_isFrame` (`Lib/Shimura/Uniformisation/HolomorphicFamilies`,
  in the folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  sections of a quotient of two line bundles with theta coordinates along a family of points of a
  scheme; this file is about functions on `V` only.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 2 (the Appell–Humbert theorem).
* D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research, 1970, Chapter I, §2
  (the Appell–Humbert theorem).
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {D D' : AppellHumbertData L}

/-- **Quotients of theta functions.** If `f` is a nonzero theta function of `D`, `h` is entire and
`h * f` is a theta function of `D'`, then `h` is a theta function of `D' - D`. -/
theorem mem_thetaSpace_sub_of_mul_mem_thetaSpace {f h : V → ℂ} (hf : f ∈ D.thetaSpace)
    (hf_ne : f ≠ 0) (hh : Differentiable ℂ h) (hhf : h * f ∈ D'.thetaSpace) :
    h ∈ (D' - D).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨hh, fun l z ↦ ?_⟩
  -- The defect `F` of the automorphy law of `h` for the period `l`, cleared of denominators.
  set F : V → ℂ := fun x ↦ h (x + l) * D.factor l x - D'.factor l x * h x with hF
  have hF_diff : Differentiable ℂ F := by
    simp only [hF, factor_def]
    fun_prop
  have hFf : F * f = 0 := funext fun x ↦ by
    have h1 := apply_add_of_mem_thetaSpace hhf l x
    simp only [Pi.mul_apply, apply_add_of_mem_thetaSpace hf l x] at h1
    simp only [hF, Pi.mul_apply, Pi.zero_apply]
    linear_combination h1
  have hFz : F z = 0 := congrFun ((hF_diff.eq_zero_or_eq_zero_of_mul_eq_zero
    (differentiable_of_mem_thetaSpace hf) hFf).resolve_right hf_ne) z
  rw [factor_sub, div_mul_eq_mul_div, eq_div_iff (D.factor_ne_zero l z)]
  simpa [hF, sub_eq_zero] using hFz

/-- **The Riemann form and the semicharacter of a theta function are determined by its divisor.**
Let `L` be a full lattice. If `f` is a nonzero theta function of `D`, `h` is entire without zeros
and `h * f` is a theta function of `D'`, then `D` and `D'` have the same Riemann form and the same
semicharacter, and `h z = exp ((D'.form z z - D.form z z) / 2) * h 0`. -/
theorem eq_exp_mul_of_mul_mem_thetaSpace [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {f h : V → ℂ} (hf : f ∈ D.thetaSpace) (hf_ne : f ≠ 0)
    (hh : Differentiable ℂ h) (hh_ne : ∀ z, h z ≠ 0) (hhf : h * f ∈ D'.thetaSpace) :
    D.riemannForm = D'.riemannForm ∧ D.semichar = D'.semichar ∧
      ∀ z, h z = exp ((D'.form z z - D.form z z) / 2) * h 0 := by
  obtain ⟨hE, hχ, hexp⟩ :=
    eq_exp_of_ne_zero (mem_thetaSpace_sub_of_mul_mem_thetaSpace hf hf_ne hh hhf) hh_ne
  rw [semichar_sub, div_eq_one] at hχ
  exact ⟨(sub_eq_zero.mp ((map_sub riemannForm D' D).symm.trans hE)).symm, hχ.symm,
    by simpa using hexp⟩

/-- **Proportional families of theta functions.** Let `f i` be theta functions of `D` without
common zero and `g i` theta functions of `D'` such that at every point the vector of the `g i` is
a multiple of the vector of the `f i`, that is `f i z * g j z = f j z * g i z`. Then the multiplier
is a theta function `h` of `D' - D`: `g i = h * f i` for all `i`. -/
theorem exists_mem_thetaSpace_sub_forall_eq_mul {ι : Type*} {f g : ι → V → ℂ}
    (hf : ∀ i, f i ∈ D.thetaSpace) (hg : ∀ i, g i ∈ D'.thetaSpace)
    (hf_ne : ∀ z, ∃ i, f i z ≠ 0) (hfg : ∀ i j z, f i z * g j z = f j z * g i z) :
    ∃ h ∈ (D' - D).thetaSpace, ∀ i, g i = h * f i := by
  choose k hk using hf_ne
  have key (i : ι) (z : V) : g i z = g (k z) z / f (k z) z * f i z := by
    rw [div_mul_eq_mul_div, eq_div_iff (hk z)]
    linear_combination hfg (k z) i z
  refine ⟨fun z ↦ g (k z) z / f (k z) z, (mem_thetaSpace_iff _).mpr ⟨fun z₀ ↦ ?_, fun l z ↦ ?_⟩,
    fun i ↦ funext (key i)⟩
  · -- Near `z₀` the multiplier is the quotient `g (k z₀) / f (k z₀)` of two entire functions.
    have hev : ∀ᶠ z in 𝓝 z₀, f (k z₀) z ≠ 0 :=
      (differentiable_of_mem_thetaSpace (hf (k z₀))).continuous.continuousAt.eventually_ne (hk z₀)
    have hg₀ : DifferentiableAt ℂ (g (k z₀)) z₀ := differentiable_of_mem_thetaSpace (hg _) z₀
    have hf₀ : DifferentiableAt ℂ (f (k z₀)) z₀ := differentiable_of_mem_thetaSpace (hf _) z₀
    have hq : DifferentiableAt ℂ (fun z ↦ g (k z₀) z / f (k z₀) z) z₀ := by
      fun_prop (disch := exact hk z₀)
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    rw [key (k z₀) z]
    field_simp
  · have h1 := key (k z) (z + l)
    rw [apply_add_of_mem_thetaSpace (hg (k z)) l z, apply_add_of_mem_thetaSpace (hf (k z)) l z]
      at h1
    rw [factor_sub, div_mul_div_comm, eq_div_iff (mul_ne_zero (D.factor_ne_zero l z) (hk z))]
    exact h1.symm

/-- **Two systems of theta coordinates of one map have the same Riemann form and semicharacter.**
Let `L` be a full lattice, `f i` theta functions of `D` without common zero and `g i` theta
functions of `D'` without common zero, such that at every point the vectors of the `f i` and of
the `g i` are proportional, `f i z * g j z = f j z * g i z`. Then `D` and `D'` have the same
Riemann form and the same semicharacter, and
`g i z = c * exp ((D'.form z z - D.form z z) / 2) * f i z` for a constant `c ≠ 0`. -/
theorem exists_ne_zero_forall_eq_mul_exp_mul [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {ι : Type*} {f g : ι → V → ℂ} (hf : ∀ i, f i ∈ D.thetaSpace)
    (hg : ∀ i, g i ∈ D'.thetaSpace) (hf_ne : ∀ z, ∃ i, f i z ≠ 0) (hg_ne : ∀ z, ∃ i, g i z ≠ 0)
    (hfg : ∀ i j z, f i z * g j z = f j z * g i z) :
    D.riemannForm = D'.riemannForm ∧ D.semichar = D'.semichar ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ i z, g i z = c * exp ((D'.form z z - D.form z z) / 2) * f i z := by
  obtain ⟨h, hh, hgf⟩ := exists_mem_thetaSpace_sub_forall_eq_mul hf hg hf_ne hfg
  have hh_ne (z : V) : h z ≠ 0 := fun h0 ↦ by
    obtain ⟨i, hi⟩ := hg_ne z
    exact hi (by simp [hgf i, h0])
  obtain ⟨i, hi⟩ := hf_ne 0
  obtain ⟨hE, hχ, hexp⟩ := eq_exp_mul_of_mul_mem_thetaSpace (hf i)
    (Function.ne_iff.mpr ⟨0, hi⟩) (differentiable_of_mem_thetaSpace hh) hh_ne (hgf i ▸ hg i)
  refine ⟨hE, hχ, h 0, hh_ne 0, fun i z ↦ ?_⟩
  rw [hgf i, Pi.mul_apply, hexp z]
  ring

end TauCeti.AppellHumbertData

namespace TauCeti.AppellHumbertData

variable {L : Submodule ℤ ℂ} {D D' : AppellHumbertData L}

/-- **Dividing theta functions along simple zeros.** If `f` is a theta function of `D'`, `g` is a
theta function of `D` all of whose zeros are simple, and `f` vanishes at every zero of `g`, then
`f = c * g` for a theta function `c` of `D' - D`. -/
theorem exists_mul_eq_of_mem_thetaSpace {f g : ℂ → ℂ} (hf : f ∈ D'.thetaSpace)
    (hg : g ∈ D.thetaSpace) (h_simple : ∀ z, g z = 0 → deriv g z ≠ 0)
    (h_zero : ∀ z, g z = 0 → f z = 0) : ∃ c ∈ (D' - D).thetaSpace, c * g = f := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_simple 0 rfl (by simp)
  have hf_diff := differentiable_of_mem_thetaSpace hf
  have hg_diff := differentiable_of_mem_thetaSpace hg
  let c : ℂ → ℂ := fun z ↦ if g z = 0 then deriv f z / deriv g z else f z / g z
  have hc_diff : Differentiable ℂ c := fun z ↦
    differentiableAt_ite_deriv_div (hf_diff.analyticAt z) (hg_diff.analyticAt z) (h_simple z)
      (h_zero z)
  have hcg : c * g = f := funext fun z ↦ by
    by_cases hz : g z = 0
    · simp [c, hz, h_zero z hz]
    · simp [c, hz, div_mul_cancel₀ _ hz]
  exact ⟨c, mem_thetaSpace_sub_of_mul_mem_thetaSpace hg hg0 hc_diff (hcg.symm ▸ hf), hcg⟩

/-- Let `L` be a full lattice in `ℂ`. If `f` and `g` are theta functions of the same datum `D`, all
zeros of `g` are simple, and `f` vanishes at every zero of `g`, then `f` is a constant multiple of
`g`. -/
theorem exists_eq_smul_of_mem_thetaSpace [DiscreteTopology L] [IsZLattice ℝ L] {f g : ℂ → ℂ}
    (hf : f ∈ D.thetaSpace) (hg : g ∈ D.thetaSpace)
    (h_simple : ∀ z, g z = 0 → deriv g z ≠ 0) (h_zero : ∀ z, g z = 0 → f z = 0) :
    ∃ c : ℂ, f = c • g := by
  obtain ⟨q, hq, hqg⟩ := exists_mul_eq_of_mem_thetaSpace hf hg h_simple h_zero
  rw [sub_self] at hq
  have hconst (z : ℂ) : q z = q 0 := by
    simpa using apply_smul_of_riemannForm_nonpos hq 1 (by simp) z
  refine ⟨q 0, funext fun z ↦ ?_⟩
  rw [← hqg, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hconst z]

/-- Scaling by `a ≠ 0` and twisted translation by `u` preserve simplicity of zeros: if
`D.twistedTranslate u g (a * z) = 0` and `deriv g (a * z + u) ≠ 0`, then
`w ↦ D.twistedTranslate u g (a * w)` has a nonzero derivative at `z`. -/
theorem deriv_twistedTranslate_comp_mul_ne_zero (D : AppellHumbertData L) (u : ℂ) {g : ℂ → ℂ}
    {a z : ℂ} (ha : a ≠ 0) (hz : D.twistedTranslate u g (a * z) = 0)
    (hg' : deriv g (a * z + u) ≠ 0) :
    deriv (fun w : ℂ ↦ D.twistedTranslate u g (a * w)) z ≠ 0 := by
  let e : ℂ → ℂ := fun w : ℂ ↦ exp (-(D.form u w + D.form u u / 2))
  have hT : D.twistedTranslate u g = fun w : ℂ ↦ e w * g (w + u) :=
    funext fun w ↦ by simp [e, twistedTranslate_apply]
  have hg0 : g (a * z + u) = 0 := by
    simpa [hT, e, exp_ne_zero] using hz
  have he_diff : DifferentiableAt ℂ e (a * z) := by
    dsimp only [e]
    fun_prop
  have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ g (w + u)) (a * z) :=
    (differentiableAt_of_deriv_ne_zero hg').comp (a * z) (differentiableAt_id.add_const u)
  rw [deriv_comp_mul_left, hT, deriv_fun_mul he_diff hg_diff, hg0, mul_zero, zero_add,
    deriv_comp_add_const]
  exact smul_ne_zero ha (mul_ne_zero (exp_ne_zero _) hg')

end TauCeti.AppellHumbertData
