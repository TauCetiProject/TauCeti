/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import TauCeti.Analysis.Calculus.LogDeriv.Translate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.Algebra.Module.DiscreteSubgroup

/-!
# Nowhere-vanishing theta functions and factors of automorphy

Let `L` be a full lattice in a finite-dimensional complex normed space `V`. This file proves two
classification results for nowhere-vanishing holomorphic functions on `V`:

* `TauCeti.exists_factor_of_automorphy`: if `f : V → ℂ` has no zero and for each
  `l ∈ L` the quotient `w ↦ f (l + w) / f w` has constant complex-linear logarithmic derivative,
  then there exists a continuous `(ℝ, ℂ)`-bilinear form `B : V →L[ℝ] V →L[ℂ] ℂ` with symmetric real
  part such that `f (z + l) = f z * exp (B l z) * f l / f 0` for all `l ∈ L` and `z ∈ V`.
* `TauCeti.AppellHumbertData.eq_exp_of_ne_zero`: if a theta function `f ∈ D.thetaSpace` of an
  Appell–Humbert datum `D` for `L` has no zero on `V`, then `D.riemannForm = 0`, `D.semichar = 1`,
  and `f z = exp (D.form z z / 2) * f 0` for all `z ∈ V`.

Along the way, the theta functions of the zero datum are the constants
(`TauCeti.AppellHumbertData.eq_const_of_mem_thetaSpace_zero`).

The lemma along complex lines also gives a criterion for the positivity of the Riemann form
(`TauCeti.AppellHumbertData.isPositive_of_forall_sub_mem`): theta functions `θ i` of type `D` such
that the vector `θ z` is a nonzero multiple of `θ a` only for `z ∈ a + L` exist only when the
Riemann form of `D` is positive. The hypothesis holds for theta functions that give a projective
embedding of the complex torus `V ⧸ L`, so such an embedding has a positive Riemann form; this
file proves only the criterion. Its proof applies
`TauCeti.AppellHumbertData.apply_smul_of_riemannForm_nonpos` to the twisted translates by `a`: if
`E (I • u, u) ≤ 0`, then `θ (t • u + a)` is a nonzero multiple of `θ a`, so `t • u ∈ L` for every
`t : ℂ`, and `u = 0` as `L` is discrete.

Geometrically, a nowhere-vanishing holomorphic function `f` on `V` trivializes a holomorphic line
bundle on the complex torus `V ⧸ L`, whose factor of automorphy is `f (z + l) / f z`. The first
result puts such a factor in the normal form `exp (B l z)` up to a coboundary, the first step of the
Appell–Humbert classification of line bundles on `V ⧸ L`. The second identifies the theta
functions without zeros: they exist only for data of the trivial line bundle (zero Riemann form
and trivial semicharacter), and are then Gaussians `exp (D.form z z / 2)` up to a constant.

The proof of the second result uses Liouville's theorem along complex lines
(`TauCeti.AppellHumbertData.apply_smul_of_riemannForm_nonpos`), via the compactness of the
normalised values `‖D.twistedTranslate u f 0‖`
(`TauCeti.AppellHumbertData.isCompact_range_norm_twistedTranslate`) and the fact that `f⁻¹` is a
theta function of `-D` (`TauCeti.AppellHumbertData.inv_mem_thetaSpace_neg`). The first result
extends the additive map `l ↦ a_l` of logarithmic derivatives from `L` to `V` by
`AddMonoidHom.existsUnique_continuousLinearMap_eq_on_lattice`.

## Provenance

`TauCeti.exists_factor_of_automorphy`,
`TauCeti.AppellHumbertData.isCompact_range_norm_twistedTranslate`,
`TauCeti.AppellHumbertData.apply_smul_of_riemannForm_nonpos`, and
`TauCeti.AppellHumbertData.eq_exp_of_ne_zero` are adapted from `New.exists_factor_of_automorphy`,
`New.IsAppellHumbert.isCompact_range_norm_thetaShift`,
`New.IsAppellHumbert.apply_smul_of_nonpos`, and `New.IsAppellHumbert.eq_exp_of_ne_zero` (file
`src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The statements are adapted to `TauCeti.AppellHumbertData` with Riemann form `E = Im H`.

## References

* D. Mumford, *Abelian Varieties*, §§1–2 (line bundles on complex tori and the Appell–Humbert
  theorem).
-/

@[expose] public section

open Complex Module Submodule Set
open scoped Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

section FullLattice

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Let `f : V → ℂ` have no zero, and for each `l ∈ L` let the quotient `w ↦ f (l + w) / f w` have
constant complex-linear logarithmic derivative. Then there is a continuous `(ℝ, ℂ)`-bilinear form
`B : V →L[ℝ] V →L[ℂ] ℂ` with symmetric real part such that
`f (z + l) = f z * exp (B l z) * f l / f 0` for all `l ∈ L` and `z ∈ V`. -/
theorem exists_factor_of_automorphy {f : V → ℂ} (hf_ne : ∀ z : V, f z ≠ 0)
    (h_logDeriv : ∀ l : L, ∃ a : V →L[ℂ] ℂ, ∀ z : V,
      HasFDerivAt (fun w ↦ f (l + w) / f w) ((f (l + z) / f z) • a) z) :
    ∃ B : V →L[ℝ] V →L[ℂ] ℂ,
      (∀ l ∈ L, ∀ z : V, f (z + l) = f z * exp (B l z) * f l / f 0) ∧
      ∀ u v : V, (B u v).re = (B v u).re := by
  choose a ha using h_logDeriv
  have a_add (l m : L) : a (l + m) = a l + a m :=
    eq_add_of_hasFDerivAt_div_add hf_ne (ha l m) (by simpa only [add_zero] using ha m 0)
      (by simpa only [Submodule.coe_add, add_zero] using ha (l + m) 0)
  obtain ⟨B, hB, -⟩ := (AddMonoidHom.mk' a a_add).existsUnique_continuousLinearMap_eq_on_lattice
  have factor (l : V) (hl : l ∈ L) (z : V) : f (z + l) = f z * exp (B l z) * f l / f 0 := by
    have h_deriv (w : V) :
        HasFDerivAt (fun w : V ↦ f (l + w) / f w * exp (-B l w)) (0 : V →L[ℂ] ℂ) w := by
      have hBl : B l = a ⟨l, hl⟩ := hB ⟨l, hl⟩
      have ha' := ha ⟨l, hl⟩ w
      rw [← hBl] at ha'
      have hexp_d : HasFDerivAt (fun w : V ↦ exp (-B l w)) (exp (-B l w) • (-B l)) w :=
        (ContinuousLinearMap.hasFDerivAt (-B l)).cexp
      refine (ha'.mul hexp_d).congr_fderiv ?_
      module
    have hconst : f (l + z) / f z * exp (-B l z) = f (l + 0) / f 0 * exp (-B l 0) :=
      is_const_of_fderiv_eq_zero (fun w ↦ (h_deriv w).differentiableAt)
        (fun w ↦ (h_deriv w).fderiv) z 0
    rw [add_zero, map_zero, neg_zero, exp_zero, mul_one, exp_neg] at hconst
    have hfz := hf_ne z; have hf0 := hf_ne 0; have hexp := exp_ne_zero (B l z)
    rw [add_comm]
    field_simp at hconst ⊢
    exact hconst
  have re_symm (l : V) (hl : l ∈ L) (m : V) (hm : m ∈ L) : (B l m).re = (B m l).re := by
    have h_two : f m * exp (B l m) * f l / f 0 = f l * exp (B m l) * f m / f 0 := by
      rw [← factor l hl m, ← factor m hm l, add_comm]
    have hfm := hf_ne m; have hfl := hf_ne l; have hf0 := hf_ne 0
    have exp_eq : exp (B l m) = exp (B m l) := by field_simp at h_two; exact h_two
    simpa only [Complex.norm_exp, Real.exp_eq_exp] using congrArg (‖·‖) exp_eq
  refine ⟨B, factor, fun u v ↦ ?_⟩
  have hspan : ∀ x : V, x ∈ span ℝ (L : Set V) := eq_top_iff'.mp IsZLattice.span_top
  induction hspan u, hspan v using span_induction₂ with
  | mem_mem x y hx hy => exact re_symm x hx y hy
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | add_right _ _ _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul_left _ _ _ _ _ ih => simp [ih]
  | smul_right _ _ _ _ _ ih => simp [ih]

end FullLattice

namespace AppellHumbertData

section FullLattice

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- For a theta function `f ∈ D.thetaSpace` on a full lattice `L`, the normalised values
`‖D.twistedTranslate u f 0‖ = ‖exp (-(D.form u u / 2)) * f u‖` form a compact subset of `ℝ`. -/
theorem isCompact_range_norm_twistedTranslate {D : AppellHumbertData L} {f : V → ℂ}
    (hf : f ∈ D.thetaSpace) :
    IsCompact (Set.range fun u : V ↦ ‖D.twistedTranslate u f 0‖) := by
  have hf_cont : Continuous f := (differentiable_of_mem_thetaSpace hf).continuous
  have hcont : Continuous fun u : V ↦ ‖D.twistedTranslate u f 0‖ := by
    have hform : Continuous fun u : V ↦ D.form u u :=
      isBoundedBilinearMap_apply.continuous.comp (D.form.continuous.prodMk continuous_id)
    have hmul : Continuous fun u : V ↦ exp (-(D.form u u / 2)) * f u :=
      (Complex.continuous_exp.comp (hform.div_const 2).neg).mul hf_cont
    simpa only [twistedTranslate_apply, map_zero, zero_add] using hmul.norm
  refine IsZLattice.isCompact_range_of_periodic L _ hcont fun u l hl ↦ ?_
  rw [twistedTranslate_add_eq_smul_of_mem_thetaSpace hf u ⟨l, hl⟩]
  simp [Complex.norm_exp]

/-- For a theta function `f ∈ D.thetaSpace` on a full lattice `L`, if `D.riemannForm (I • u) u ≤ 0`
then `f (t • u) = exp (t * t * D.form u u / 2) * f 0` for every `t : ℂ`. -/
theorem apply_smul_of_riemannForm_nonpos {D : AppellHumbertData L} {f : V → ℂ}
    (hf : f ∈ D.thetaSpace) (u : V) (h_nonpos : D.riemannForm (I • u) u ≤ 0) (t : ℂ) :
    f (t • u) = exp (t * t * D.form u u / 2) * f 0 := by
  let g (s : ℂ) : ℂ := exp (-(s * s * D.form u u / 2)) * f (s • u)
  have hg_diff : Differentiable ℂ g := by
    have hf_diff := differentiable_of_mem_thetaSpace hf
    exact (Complex.differentiable_exp.comp
      (((differentiable_id.mul differentiable_id).mul_const (D.form u u)).div_const 2).neg).mul
      (hf_diff.comp (differentiable_id.smul_const u))
  obtain ⟨C, hC⟩ := (isCompact_range_norm_twistedTranslate hf).bddAbove
  have hg_le (s : ℂ) : ‖g s‖ ≤ C := by
    calc ‖g s‖ = Real.exp (-((s * s * D.form u u).re / 2)) * ‖f (s • u)‖ := by
          simp [g, Complex.norm_exp]
      _ ≤ Real.exp (-((D.form (s • u) (s • u)).re / 2)) * ‖f (s • u)‖ :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr
              (neg_le_neg (div_le_div_of_nonneg_right
                (re_form_smul_le_of_riemannForm_nonpos h_nonpos s) zero_le_two)))
            (norm_nonneg _)
      _ = ‖D.twistedTranslate (s • u) f 0‖ := by
          simp [twistedTranslate_apply, Complex.norm_exp]
      _ ≤ C := hC ⟨s • u, rfl⟩
  have hg_const : g t = g 0 := hg_diff.apply_eq_apply_of_bounded
    (_root_.isBounded_iff_forall_norm_le.mpr ⟨C, Set.forall_mem_range.mpr hg_le⟩) t 0
  simp only [g, zero_mul, zero_div, exp_zero, zero_smul, exp_neg] at hg_const
  field_simp at hg_const
  simpa only [sq] using hg_const

/-- A theta function of the zero datum, i.e. an `L`-periodic entire function, is constant. -/
theorem eq_const_of_mem_thetaSpace_zero {f : V → ℂ}
    (hf : f ∈ (0 : AppellHumbertData L).thetaSpace) (z : V) : f z = f 0 := by
  simpa using apply_smul_of_riemannForm_nonpos hf z (by simp) 1

/-- If a theta function `f ∈ D.thetaSpace` of an Appell–Humbert datum `D` for a full lattice `L`
has no zero on `V`, then `D.riemannForm = 0`, `D.semichar = 1`, and
`f z = exp (D.form z z / 2) * f 0` for all `z ∈ V`. -/
theorem eq_exp_of_ne_zero {D : AppellHumbertData L} {f : V → ℂ} (hf : f ∈ D.thetaSpace)
    (hf_ne : ∀ z : V, f z ≠ 0) :
    D.riemannForm = 0 ∧ D.semichar = 1 ∧ ∀ z : V, f z = exp (D.form z z / 2) * f 0 := by
  have on_line (z : V) (t : ℂ) : f (t • z) = exp (t * t * D.form z z / 2) * f 0 := by
    rcases le_total (D.riemannForm (I • z) z) 0 with hle | hge
    · exact apply_smul_of_riemannForm_nonpos hf z hle t
    · have hinv := apply_smul_of_riemannForm_nonpos (inv_mem_thetaSpace_neg hf hf_ne) z
        (by rw [map_neg]; simp [hge]) t
      simp only [Pi.inv_apply, form_neg, _root_.neg_apply, mul_neg, neg_div, exp_neg] at hinv
      have h1 := hf_ne (t • z); have h0 := hf_ne 0
      field_simp at hinv
      simpa only [sq] using hinv.symm
  have re_eq (z : V) : (D.form z z).re = (D.form (I • z) z).im := by
    have h1 : ‖f (I • z)‖ = Real.exp ((D.form (I • z) (I • z)).re / 2) * ‖f 0‖ := by
      have h := congrArg (‖·‖) (on_line (I • z) 1)
      simpa only [one_smul, one_mul, norm_mul, Complex.norm_exp, div_ofNat_re] using h
    have h2 : ‖f (I • z)‖ = Real.exp (-(D.form z z).re / 2) * ‖f 0‖ := by
      have h := congrArg (‖·‖) (on_line z I)
      simpa only [I_mul_I, neg_one_mul, norm_mul, Complex.norm_exp, neg_div, neg_re,
        div_ofNat_re] using h
    have hre_eq : (D.form (I • z) (I • z)).re = -(D.form z z).re := by
      have hexp : Real.exp ((D.form (I • z) (I • z)).re / 2) =
          Real.exp (-(D.form z z).re / 2) :=
        mul_right_cancel₀ (norm_ne_zero_iff.mpr (hf_ne 0)) (h1.symm.trans h2)
      linarith [Real.exp_injective hexp]
    have hIu : (D.form (I • z) (I • z)).re = -(D.form (I • z) z).im := by
      rw [map_smul, smul_eq_mul, I_mul_re]
    linarith
  refine ⟨riemannForm_eq_zero_of_re_eq_im_I_smul re_eq, funext fun l ↦ ?_,
    fun z ↦ by simpa using on_line z 1⟩
  have h_at_l : f l = exp (D.form l l / 2) * f 0 := by simpa using on_line l 1
  have h_auto := apply_add_of_mem_thetaSpace hf l 0
  rw [zero_add, factor_def, map_zero, zero_add, h_at_l] at h_auto
  have hcoe : (D.semichar l : ℂ) = 1 :=
    mul_right_cancel₀ (mul_ne_zero (exp_ne_zero _) (hf_ne 0)) (by linear_combination -h_auto)
  exact Subtype.ext hcoe

/-- **Theta functions that separate the points modulo the lattice have a positive Riemann form.**
Let `θ i` be theta functions of type `D` for a full lattice `L`, and let `a : V`. Suppose that the
vector `θ z` is a nonzero multiple of the vector `θ a` only for `z ∈ a + L`. Then the Riemann form
of `D` is positive. -/
theorem isPositive_of_forall_sub_mem {D : AppellHumbertData L} {ι : Type*} {θ : V → ι → ℂ}
    (hθ : ∀ i, (fun z ↦ θ z i) ∈ D.thetaSpace) (a : V)
    (h : ∀ (z : V) (c : ℂ), c ≠ 0 → (∀ i, θ z i = c * θ a i) → z - a ∈ L) : D.IsPositive := by
  refine D.isPositive_iff.2 fun u hu ↦ lt_of_not_ge fun hle ↦ hu ?_
  -- the lattice `L` is discrete, so it contains no complex line through the origin
  refine L.toAddSubgroup.eq_zero_of_forall_smul_mem (𝕜 := ℂ) fun t ↦ L.mem_toAddSubgroup.2 ?_
  have ht := h (t • u + a) (exp (t * t * D.form u u / 2 + D.form a (t • u))) (exp_ne_zero _)
  rw [add_sub_cancel_right] at ht
  refine ht fun i ↦ ?_
  -- the twisted translate by `a` of `θ i` is a theta function with the same Riemann form
  have hi := apply_smul_of_riemannForm_nonpos (twistedTranslate_mem_thetaSpace (hθ i) a) u
    (by rwa [riemannForm_eq_of_form_eq _ (form_add_ofAddChar D _)]) t
  simp only [twistedTranslate_apply, form_add_ofAddChar, map_zero, zero_add] at hi
  have hexp : exp (t * t * D.form u u / 2 + D.form a (t • u)) *
      exp (-(D.form a (t • u) + D.form a a / 2)) =
      exp (t * t * D.form u u / 2) * exp (-(D.form a a / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  refine mul_left_cancel₀ (exp_ne_zero (-(D.form a (t • u) + D.form a a / 2))) ?_
  linear_combination hi - θ a i * hexp

end FullLattice

end AppellHumbertData

end TauCeti
