/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# Nowhere-vanishing theta functions and factors of automorphy

Let `L` be a full lattice in a finite-dimensional complex normed space `V`. This file proves two
classification results for nowhere-vanishing holomorphic functions on `V`:

* `TauCeti.AppellHumbertData.exists_factor_of_automorphy`: if `f : V → ℂ` has no zero and for each
  `l ∈ L` the quotient `w ↦ f (l + w) / f w` has constant complex-linear logarithmic derivative,
  then there exists a continuous `(ℝ, ℂ)`-bilinear form `B : V →L[ℝ] V →L[ℂ] ℂ` with symmetric real
  part such that `f (z + l) = f z * exp (B l z) * f l / f 0` for all `l ∈ L` and `z ∈ V`.
* `TauCeti.AppellHumbertData.eq_exp_of_ne_zero`: if a theta function `f ∈ D.thetaSpace` of an
  Appell–Humbert datum `D` for `L` has no zero on `V`, then `D.riemannForm = 0`, `D.semichar = 1`,
  and `f z = exp (D.form z z / 2) * f 0` for all `z ∈ V`.

The proof of the second result uses Liouville's theorem along complex lines
(`TauCeti.AppellHumbertData.apply_smul_of_riemannForm_nonpos`), via the compactness of the
normalised values `‖D.twistedTranslate u f 0‖`
(`TauCeti.AppellHumbertData.isCompact_range_norm_twistedTranslate`) and the fact that `f⁻¹` is a
theta function of `-D` (`TauCeti.AppellHumbertData.inv_mem_thetaSpace_neg`).

## Provenance

`TauCeti.AppellHumbertData.exists_factor_of_automorphy`,
`TauCeti.AppellHumbertData.isCompact_range_norm_twistedTranslate`,
`TauCeti.AppellHumbertData.apply_smul_of_riemannForm_nonpos`, and
`TauCeti.AppellHumbertData.eq_exp_of_ne_zero` are adapted from `New.exists_factor_of_automorphy`,
`New.IsAppellHumbert.isCompact_range_norm_thetaShift`,
`New.IsAppellHumbert.apply_smul_of_nonpos`, and `New.IsAppellHumbert.eq_exp_of_ne_zero` (file
`src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The statements are adapted to `TauCeti.AppellHumbertData` with Riemann form `E = Im H`.
-/

@[expose] public section

open Complex Module Submodule Set
open scoped Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-- If `f` is a nowhere-vanishing theta function of an Appell–Humbert datum `D`, then `f⁻¹` is a
theta function of `-D`. -/
theorem inv_mem_thetaSpace_neg {D : AppellHumbertData L} {f : V → ℂ} (hf : f ∈ D.thetaSpace)
    (hf_ne : ∀ z : V, f z ≠ 0) : f⁻¹ ∈ (-D).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨(differentiable_of_mem_thetaSpace hf).inv hf_ne, fun l z ↦ ?_⟩
  rw [Pi.inv_apply, Pi.inv_apply, apply_add_of_mem_thetaSpace hf l z, factor_neg, mul_inv]

/-- If `(D.form z z).re = (D.form (I • z) z).im` for every `z ∈ V`, then the Riemann form of `D`
vanishes identically. -/
theorem riemannForm_eq_zero_of_re_eq_im_I_smul {D : AppellHumbertData L}
    (hre : ∀ z : V, (D.form z z).re = (D.form (I • z) z).im) : D.riemannForm = 0 := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  have hpolar := hre (u + I • v)
  have h1 : (D.form (u + I • v) (u + I • v)).re =
      (D.form u u).re - 2 * (D.form u v).im + (D.form (I • v) (I • v)).re := by
    simp only [map_add, _root_.add_apply, map_smul, smul_eq_mul, add_re, add_im, mul_re, I_re,
      I_im, zero_mul, one_mul, zero_sub]
    have hre_Iv : (D.form (I • v) u).re = -(D.form u v).im := by
      rw [D.re_form_comm, map_smul, smul_eq_mul, mul_re, I_re, I_im]; ring
    linarith [hre_Iv]
  have h2 : (D.form (I • (u + I • v)) (u + I • v)).im =
      (D.form (I • u) u).im - 2 * (D.form v u).im - (D.form v v).re := by
    have hI : I • (u + I • v) = I • u - v := by
      rw [smul_add, smul_smul, I_mul_I, neg_one_smul, sub_eq_add_neg]
    rw [hI]
    simp only [map_sub, map_add, _root_.sub_apply, map_smul, smul_eq_mul,
      sub_re, sub_im, add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    have hre_Iu : (D.form (I • u) v).re = -(D.form v u).im := by
      rw [D.re_form_comm, map_smul, smul_eq_mul, mul_re, I_re, I_im]; ring
    linarith [hre_Iu]
  have h3 : (D.form (I • v) (I • v)).re = -(D.form (I • v) v).im := by
    rw [map_smul, smul_eq_mul, mul_re, I_re, I_im]; ring
  have h_im : (D.form v u).im = (D.form u v).im := by linarith [hre u, hre v, h1, h2, h3]
  rw [riemannForm_apply, sub_im, h_im, sub_self, zero_div, LinearMap.zero_apply,
    LinearMap.zero_apply]

/-- If `D.riemannForm (I • u) u ≤ 0`, then `(D.form (s • u) (s • u)).re ≤ (s * s * D.form u u).re`
for every `s : ℂ`. -/
theorem re_form_smul_le_of_riemannForm_nonpos {D : AppellHumbertData L} {u : V}
    (h_nonpos : D.riemannForm (I • u) u ≤ 0) (s : ℂ) :
    (D.form (s • u) (s • u)).re ≤ (s * s * D.form u u).re := by
  have h_im : (D.form u u).re ≤ (D.form (I • u) u).im := by
    rw [riemannForm_apply, div_nonpos_iff] at h_nonpos
    have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
    have hsub : (D.form u (I • u) - D.form (I • u) u).im ≤ 0 := by
      rcases h_nonpos with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hIu : (D.form u (I • u)).im = (D.form u u).re := by
      rw [map_smul, smul_eq_mul, mul_im, I_re, I_im]; ring
    rw [sub_im, hIu] at hsub
    linarith
  have h_expand : (s * s * D.form u u).re - (D.form (s • u) (s • u)).re =
      s.im ^ 2 * ((D.form (I • u) u).im - (D.form u u).re) := by
    have hs : s • u = s.re • u + s.im • (I • u) := by
      conv_lhs => rw [← Complex.re_add_im s]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have h1 : D.form (s • u) (s • u) =
        s * (s.re * D.form u u + s.im * D.form (I • u) u) := by
      rw [map_smul, smul_eq_mul, hs, map_add, D.form.map_smul, D.form.map_smul, _root_.add_apply,
        _root_.smul_apply, _root_.smul_apply, Complex.real_smul, Complex.real_smul]
    rw [h1]
    have hre_Iu : (D.form (I • u) u).re = -(D.form u u).im := by
      rw [D.re_form_comm, map_smul, smul_eq_mul, mul_re, I_re, I_im]; ring
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, hre_Iu]
    ring
  linarith [mul_nonneg (sq_nonneg s.im) (sub_nonneg.mpr h_im)]

/-- If `f : V → ℂ` has no zero and the quotients `w ↦ f (u + w) / f w` have constant logarithmic
derivatives `a_u` at `u`, `a_v` at `v`, and `a_{u + v}` at `u + v`, then
`a_{u + v} = a_u + a_v`. -/
theorem logDeriv_quotient_add {f : V → ℂ} (hf_ne : ∀ z : V, f z ≠ 0) {u v : V}
    {a_u a_v a_uv : V →L[ℂ] ℂ}
    (hu : HasFDerivAt (fun w ↦ f (u + w) / f w) ((f (u + (v + 0)) / f (v + 0)) • a_u) (v + 0))
    (hv : HasFDerivAt (fun w ↦ f (v + w) / f w) ((f (v + 0) / f 0) • a_v) 0)
    (huv : HasFDerivAt (fun w ↦ f (u + v + w) / f w) ((f (u + v + 0) / f 0) • a_uv) 0) :
    a_uv = a_u + a_v := by
  have h_quot : (fun w : V ↦ f (u + v + w) / f w) =
      fun w : V ↦ f (v + w) / f w * (f (u + (v + w)) / f (v + w)) := by
    ext w
    rw [add_assoc]
    have hv_ne := hf_ne (v + w)
    field_simp
  have h_prod : HasFDerivAt (fun w : V ↦ f (u + v + w) / f w)
      ((f (v + 0) / f 0) • (f (u + (v + 0)) / f (v + 0)) • a_u +
        (f (u + (v + 0)) / f (v + 0)) • (f (v + 0) / f 0) • a_v) 0 := by
    rw [h_quot]
    exact hv.mul ((hasFDerivAt_comp_add_left v).mpr hu)
  have h_fd : (f (v + 0) / f 0) • (f (u + (v + 0)) / f (v + 0)) • a_u +
      (f (u + (v + 0)) / f (v + 0)) • (f (v + 0) / f 0) • a_v =
      (f (u + v + 0) / f 0) • (a_u + a_v) := by
    have hv_ne := hf_ne (v + 0); have h0 := hf_ne 0
    have hcoeff : f (v + 0) / f 0 * (f (u + (v + 0)) / f (v + 0)) = f (u + v + 0) / f 0 := by
      rw [add_assoc]; field_simp
    rw [smul_smul, smul_smul, mul_comm (f (u + (v + 0)) / f (v + 0)), hcoeff, smul_add]
  exact (smul_right_inj (div_ne_zero (hf_ne _) (hf_ne 0))).mp
    (huv.unique (h_prod.congr_fderiv h_fd))

section FullLattice

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every additive homomorphism `F : L →+ W` from a full lattice `L` into a real normed space `W`
extends to a continuous `ℝ`-linear map `V →L[ℝ] W`. -/
theorem exists_continuousLinearMap_eq_on_lattice {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (F : L →+ W) : ∃ B : V →L[ℝ] W, ∀ l : L, B l = F l := by
  let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ
  refine ⟨b.constrL (F ∘ Module.finBasis ℤ L), fun l ↦ ?_⟩
  have h_rep := (Module.finBasis ℤ L).sum_repr l
  have hl : (l : V) = ∑ i, ((Module.finBasis ℤ L).repr l i : ℝ) • b i := by
    have h1 := congrArg L.subtype h_rep.symm
    simpa only [Submodule.subtype_apply, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, b,
      Basis.ofZLatticeBasis_apply] using h1
  rw [hl, map_sum]
  simp only [map_smul, Basis.constrL_basis, Function.comp_apply]
  conv_rhs => rw [← h_rep]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  exact Int.cast_smul_eq_zsmul ℝ _ _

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
    logDeriv_quotient_add hf_ne (ha l ((m : V) + 0)) (ha m 0)
      (by simpa only [Submodule.coe_add] using ha (l + m) 0)
  obtain ⟨B, hB⟩ := exists_continuousLinearMap_eq_on_lattice (L := L) (AddMonoidHom.mk' a a_add)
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
  let q : V ⧸ L.toAddSubgroup → ℝ := Quotient.lift (fun u : V ↦ ‖D.twistedTranslate u f 0‖)
    (fun u v huv ↦ by
      have hl : -u + v ∈ L := QuotientAddGroup.leftRel_apply.mp huv
      have hvu : v = u + (-u + v) := by abel
      rw [hvu, twistedTranslate_add_eq_smul_of_mem_thetaSpace hf u ⟨-u + v, hl⟩,
        Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_exp,
        show (π * I * (D.riemannForm u (-u + v) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
        Circle.norm_coe, one_mul])
  have hq_cont : Continuous q := hcont.quotient_lift _
  have hrange : Set.range (fun u : V ↦ ‖D.twistedTranslate u f 0‖) = Set.range q := by
    ext r
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨QuotientAddGroup.mk u, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨u, rfl⟩
  rw [hrange]
  exact isCompact_range hq_cont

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
        (by rw [riemannForm_neg]; simp [hge]) t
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
      rw [map_smul, smul_eq_mul, mul_re, I_re, I_im]; ring
    linarith
  refine ⟨riemannForm_eq_zero_of_re_eq_im_I_smul re_eq, funext fun l ↦ ?_,
    fun z ↦ by simpa using on_line z 1⟩
  have h_at_l : f l = exp (D.form l l / 2) * f 0 := by simpa using on_line l 1
  have h_auto := apply_add_of_mem_thetaSpace hf l 0
  rw [zero_add, factor_def, map_zero, zero_add, h_at_l] at h_auto
  have hcoe : (D.semichar l : ℂ) = 1 :=
    mul_right_cancel₀ (mul_ne_zero (exp_ne_zero _) (hf_ne 0)) (by linear_combination -h_auto)
  exact Subtype.ext hcoe

end FullLattice

end TauCeti.AppellHumbertData
