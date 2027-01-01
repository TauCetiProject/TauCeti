/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Positive Appell–Humbert data, data of ample type, and the parts of the form

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `L` of a complex normed space `V`, with
Riemann form `E` (`TauCeti.AppellHumbertData`).

**Positivity.** The Riemann form is *positive* (`TauCeti.AppellHumbertData.IsPositive`) if
`E (i u, u) > 0` for `u ≠ 0`; equivalently, the Hermitian form `H (u, v) = E (i u, v) + i E (u, v)`
of `E` is positive definite. A positive Riemann form is nondegenerate
(`ContinuousLinearMap.HasPositiveRiemannForm.nondegenerate`,
`TauCeti.AppellHumbertData.IsPositive.nondegenerate`), and on a finite-dimensional space
`E (i u, u)` is bounded below by a positive multiple of `‖u‖²`
(`TauCeti.AppellHumbertData.IsPositive.exists_pos_mul_sq_le`, from the coercivity of positive
continuous bilinear forms, `IsCompact.exists_pos_forall_mul_norm_sq_le`). Positivity is preserved
by pull-back along injective maps (`ContinuousLinearMap.HasPositiveRiemannForm.pullbackForm`),
and it survives subtracting the pull-back of any form along maps close to `0`
(`ContinuousLinearMap.HasPositiveRiemannForm.eventually_sub_pullbackForm`).

**The parts of `B`.** The form `B` is real linear in its first and complex linear in its second
variable. Its part that is complex linear in both variables,
`B₁ (u, v) = (B (u, v) - i B (i u, v)) / 2` (`TauCeti.AppellHumbertData.complexBilinearPart`), is
symmetric because the real part of `B` is; so `B - B₁`
(`TauCeti.AppellHumbertData.hermitianPart`) has the same Riemann form as `B`, and its real part on
the diagonal is `Re (B - B₁) (u, u) = π E (i u, u)`. For a positive datum this grows like `‖u‖²`.

## Main declarations

* `TauCeti.AppellHumbertData.IsPositive`: positivity of the Riemann form.
* `ContinuousLinearMap.HasPositiveRiemannForm`: positivity of the Riemann form of a continuous
  `(ℝ, ℂ)`-bilinear form, with `TauCeti.AppellHumbertData.isPositive_iff_hasPositiveRiemannForm`;
  a positive Riemann form is nondegenerate
  (`ContinuousLinearMap.HasPositiveRiemannForm.nondegenerate`).
* `ContinuousLinearMap.hasPositiveRiemannForm_of_re_self_pos`: a form whose real part is positive
  on the diagonal has positive Riemann form.
* `TauCeti.AppellHumbertData.IsPositive.torusChar_eq_one_iff`: for a positive datum the character
  `TauCeti.AppellHumbertData.torusChar l` of `V ⧸ L` is trivial only for `l = 0`.
* `TauCeti.AppellHumbertData.IsAmpleType`: positive data whose semicharacter has finite order.
* `TauCeti.AppellHumbertData.complexBilinearPart`, `TauCeti.AppellHumbertData.hermitianPart`: the
  complex bilinear part of `B` and the rest.
* `TauCeti.AppellHumbertData.conj_hermitianPart_apply`,
  `TauCeti.AppellHumbertData.riemannForm_hermitianPart`: the Hermitian part is Hermitian and has
  the Riemann form of `B`.
* `TauCeti.AppellHumbertData.re_hermitianPart_apply`,
  `TauCeti.AppellHumbertData.im_hermitianPart_apply`: the Hermitian part is determined by the
  Riemann form, so adjoints for the Riemann form are adjoints for it
  (`TauCeti.AppellHumbertData.hermitianPart_map_apply_eq`).

## Provenance

`TauCeti.AppellHumbertData.complexBilinearPart_comm` is adapted from
`New.IsAppellHumbert.linearPart_symm` (file `src/Lib/Shimura/ComplexTheta/DimensionFormula.lean`),
`TauCeti.AppellHumbertData.IsAmpleType` with its closure lemmas from `New.ThetaTori.IsAmpleType`,
and `ContinuousLinearMap.HasPositiveRiemannForm.eventually_nsmul_sub` /
`TauCeti.AppellHumbertData.IsPositive.eventually_nsmul_sub` from
`New.ThetaTori.IsAmpleType.eventually_isPosRiemann_smul_sub` (file
`src/Lib/Shimura/GoodReduction/TorsionSizes.lean`), in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).

`TauCeti.AppellHumbertData.riemannForm_hermitianPart` and
`TauCeti.AppellHumbertData.conj_hermitianPart_apply` are adapted from the private
`New.ThetaTori.ThetaTorus.riemannForm_smul_add_pullForm` and the Hermitian symmetry step of
`New.ThetaTori.ThetaTorus.isHermitianAction_smul_add_pullForm` (file
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage:
grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), there stated for the
averaged form of a theta torus and here for the Hermitian part of any Appell–Humbert datum.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 3 (classical factors) and Section 4.1.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### Positive Riemann forms of continuous `(ℝ, ℂ)`-bilinear forms -/

/-- A continuous `(ℝ, ℂ)`-bilinear form `B : V →L[ℝ] V →L[ℂ] ℂ` has **positive Riemann form** if
`E (i u, u) > 0` for all `u ≠ 0`, where `E = B.riemannForm`. For an Appell–Humbert datum `D`, this
agrees with `D.IsPositive` (`TauCeti.AppellHumbertData.isPositive_iff_hasPositiveRiemannForm`). -/
def HasPositiveRiemannForm (B : V →L[ℝ] V →L[ℂ] ℂ) : Prop :=
  ∀ u : V, u ≠ 0 → 0 < B.riemannForm (I • u) u

/-- Unfolding lemma for `ContinuousLinearMap.HasPositiveRiemannForm`. -/
theorem hasPositiveRiemannForm_iff {B : V →L[ℝ] V →L[ℂ] ℂ} :
    B.HasPositiveRiemannForm ↔ ∀ u : V, u ≠ 0 → 0 < B.riemannForm (I • u) u := Iff.rfl

/-- A form whose real part is positive on the diagonal has positive Riemann form: `E (i u, u)` is
`(Re B (u, u) + Re B (i u, i u)) / 2π`, as `B` is complex linear in its second variable. -/
theorem hasPositiveRiemannForm_of_re_self_pos {B : V →L[ℝ] V →L[ℂ] ℂ}
    (h : ∀ u : V, u ≠ 0 → 0 < (B u u).re) : B.HasPositiveRiemannForm := fun u hu ↦ by
  have hE : B.riemannForm (I • u) u = ((B u u).re + (B (I • u) (I • u)).re) / (2 * π) := by
    simp only [riemannForm_apply, map_smul, smul_eq_mul, sub_im, mul_im, mul_re, I_re, I_im]
    ring
  rw [hE]
  exact div_pos (add_pos (h u hu) (h _ (smul_ne_zero I_ne_zero hu))) Real.two_pi_pos

/-- A positive Riemann form is nondegenerate: `E (i u, u) > 0` rules out a nonzero `u` pairing to
zero with every vector, on either side. -/
theorem HasPositiveRiemannForm.nondegenerate {B : V →L[ℝ] V →L[ℂ] ℂ}
    (hB : B.HasPositiveRiemannForm) : B.riemannForm.Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;> by_contra h <;> have := hB u h
  · rw [riemannForm_swap, hu] at this
    simp at this
  · rw [hu] at this
    exact this.false

/-- The sum of two forms with positive Riemann form has positive Riemann form. -/
theorem HasPositiveRiemannForm.add {B B' : V →L[ℝ] V →L[ℂ] ℂ} (hB : B.HasPositiveRiemannForm)
    (hB' : B'.HasPositiveRiemannForm) : (B + B').HasPositiveRiemannForm := fun u hu ↦ by
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
  exact add_pos (hB u hu) (hB' u hu)

/-- A positive natural multiple of a form with positive Riemann form has positive Riemann form. -/
theorem HasPositiveRiemannForm.nsmul {B : V →L[ℝ] V →L[ℂ] ℂ} (hB : B.HasPositiveRiemannForm)
    {n : ℕ} (hn : n ≠ 0) : (n • B).HasPositiveRiemannForm := fun u hu ↦ by
  rw [riemannForm_nsmul, LinearMap.smul_apply, LinearMap.smul_apply]
  exact nsmul_pos (hB u hu) hn

/-- The pull-back of a form with positive Riemann form along an injective continuous complex linear
map has positive Riemann form. -/
theorem HasPositiveRiemannForm.pullbackForm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {B : W →L[ℝ] W →L[ℂ] ℂ} (hB : B.HasPositiveRiemannForm) {g : V →L[ℂ] W}
    (hg : Function.Injective g) :
    (B.pullbackForm g).HasPositiveRiemannForm := fun u hu ↦ by
  rw [riemannForm_pullbackForm, map_smul]
  exact hB (g u) fun h0 ↦ hu (hg (h0.trans (map_zero g).symm))

/-- The real bilinear form `(u, v) ↦ E (i u, v)` attached to the Riemann form `E` of `B`, as a
continuous bilinear form on the finite-dimensional space `V`. -/
private noncomputable def riemannFormI [FiniteDimensional ℂ V] (B : V →L[ℝ] V →L[ℂ] ℂ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B.riemannForm ∘ₗ
      ((I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ))

private theorem riemannFormI_apply [FiniteDimensional ℂ V] (B : V →L[ℝ] V →L[ℂ] ℂ) (u v : V) :
    riemannFormI B u v = B.riemannForm (I • u) v := by
  simp [riemannFormI]

/-- On a finite-dimensional space, a form with positive Riemann form is coercive on the diagonal
`(i u, u)`. -/
theorem HasPositiveRiemannForm.exists_pos_mul_sq_le [FiniteDimensional ℂ V]
    {B : V →L[ℝ] V →L[ℂ] ℂ} (hB : B.HasPositiveRiemannForm) :
    ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ B.riemannForm (I • u) u := by
  obtain ⟨c, hc, hle⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ riemannFormI B) continuousOn_const fun _ _ u hu ↦ by
      simpa only [riemannFormI_apply] using hB u hu
  exact ⟨c, hc, fun u ↦ by simpa only [riemannFormI_apply] using hle () rfl u⟩

/-- Positivity of the Riemann form is stable under subtracting the pull-back
(`ContinuousLinearMap.pullbackForm`) of any form `A` along continuous complex linear maps close to
`0`, on a finite-dimensional space. -/
theorem HasPositiveRiemannForm.eventually_sub_pullbackForm [FiniteDimensional ℂ V]
    {B : V →L[ℝ] V →L[ℂ] ℂ} (hB : B.HasPositiveRiemannForm) (A : V →L[ℝ] V →L[ℂ] ℂ) :
    ∀ᶠ e : V →L[ℂ] V in nhds 0, (B - A.pullbackForm e).HasPositiveRiemannForm := by
  obtain ⟨c, hc, hle⟩ := hB.exists_pos_mul_sq_le
  have h_lim : Filter.Tendsto (fun e : V →L[ℂ] V ↦ ‖A‖ * ‖e‖ ^ 2) (nhds 0) (nhds 0) := by
    simpa using (tendsto_norm_zero.pow 2).const_mul ‖A‖
  filter_upwards [h_lim.eventually (gt_mem_nhds (mul_pos hc Real.pi_pos))] with e he u hu
  have hu2 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
  have h_eu : ‖e u‖ ≤ ‖e‖ * ‖u‖ := e.le_opNorm u
  -- `|E_A (e (i u), e u)| ≤ ‖A‖ ‖e‖² ‖u‖² / π < c ‖u‖² ≤ E_B (i u, u)`
  have h_bound := (abs_le.mp (A.abs_riemannForm_le (e (I • u)) (e u))).2
  rw [show ‖e (I • u)‖ = ‖e u‖ by rw [map_smul, norm_smul, norm_I, one_mul]] at h_bound
  have h_eu2 : ‖A‖ * ‖e u‖ * ‖e u‖ ≤ ‖A‖ * ‖e‖ ^ 2 * ‖u‖ ^ 2 := by
    have := mul_le_mul h_eu h_eu (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg A]
  have h_lt : ‖A‖ * ‖e‖ ^ 2 * ‖u‖ ^ 2 / π < c * ‖u‖ ^ 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith
  rw [riemannForm_sub, LinearMap.sub_apply, LinearMap.sub_apply, riemannForm_pullbackForm]
  have := hle u
  have : ‖A‖ * ‖e u‖ * ‖e u‖ / π ≤ ‖A‖ * ‖e‖ ^ 2 * ‖u‖ ^ 2 / π :=
    div_le_div_of_nonneg_right h_eu2 Real.pi_pos.le
  linarith

/-- On a finite-dimensional space, if `B` has positive Riemann form and `A` is any continuous
`(ℝ, ℂ)`-bilinear form, then `m • B - A` has positive Riemann form for all sufficiently large
`m : ℕ`. -/
theorem HasPositiveRiemannForm.eventually_nsmul_sub [FiniteDimensional ℂ V]
    {B : V →L[ℝ] V →L[ℂ] ℂ} (hB : B.HasPositiveRiemannForm) (A : V →L[ℝ] V →L[ℂ] ℂ) :
    ∀ᶠ m : ℕ in Filter.atTop, m ≠ 0 ∧ (m • B - A).HasPositiveRiemannForm := by
  -- Finsler's lemma for the positive diagonal of `E_B (i ·, ·)` and the diagonal of
  -- `-E_A (i ·, ·)`, over the singleton family.
  have h := (isCompact_singleton (x := ())).eventually_exists_pos_forall_mul_norm_sq_le_mul_add
    (a := fun _ ↦ riemannFormI B) (b := fun _ ↦ riemannFormI (-A)) continuousOn_const
    continuousOn_const (fun _ _ u ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (riemannFormI_apply B u u ▸ hB u hu).le)
    fun _ _ u hu h0 ↦ absurd h0 (riemannFormI_apply B u u ▸ (hB u hu).ne')
  filter_upwards [h.natCast_atTop, Filter.eventually_ne_atTop 0] with m ⟨c, hc, hle⟩ hm
  refine ⟨hm, fun u hu ↦ ?_⟩
  have hu2 : 0 < c * ‖u‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hu) 2)
  have h_eq : (m • B - A).riemannForm (I • u) u =
      (m : ℝ) * riemannFormI B u u + riemannFormI (-A) u u := by
    simp only [riemannForm_sub, riemannForm_nsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      sub_eq_add_neg, LinearMap.add_apply, nsmul_eq_mul, LinearMap.neg_apply, riemannFormI_apply,
      riemannForm_neg]
  rw [h_eq]
  exact hu2.trans_le (hle () rfl u)

end ContinuousLinearMap

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-! ### Positivity -/

/-- The Riemann form `E` of an Appell–Humbert datum is **positive** if `E (i u, u) > 0` for every
`u ≠ 0`, that is if the Hermitian form `E (i u, v) + i E (u, v)` is positive definite. -/
def IsPositive : Prop :=
  ∀ u : V, u ≠ 0 → 0 < D.riemannForm (I • u) u

/-- The defining property of a positive Riemann form. -/
theorem isPositive_iff : D.IsPositive ↔ ∀ u : V, u ≠ 0 → 0 < D.riemannForm (I • u) u := Iff.rfl

variable {D}

/-- For a positive Riemann form, `E (i u, u) > 0` for `u ≠ 0`. -/
theorem IsPositive.pos (hD : D.IsPositive) {u : V} (hu : u ≠ 0) : 0 < D.riemannForm (I • u) u :=
  D.isPositive_iff.mp hD u hu

/-- An Appell–Humbert datum has positive Riemann form if and only if its underlying form does. -/
theorem isPositive_iff_hasPositiveRiemannForm {D : AppellHumbertData L} :
    D.IsPositive ↔ D.form.HasPositiveRiemannForm := by
  simp only [isPositive_iff, ContinuousLinearMap.hasPositiveRiemannForm_iff,
    riemannForm_eq_form_riemannForm]

/-- A positive Riemann form is bounded below by a positive multiple of `‖u‖²` on the diagonal
`(i u, u)`. -/
theorem IsPositive.exists_pos_mul_sq_le [FiniteDimensional ℂ V] (hD : D.IsPositive) :
    ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ D.riemannForm (I • u) u := by
  simpa only [riemannForm_eq_form_riemannForm] using
    (isPositive_iff_hasPositiveRiemannForm.mp hD).exists_pos_mul_sq_le

/-- The zero datum, which is that of the trivial line bundle, is not positive on a nonzero space. -/
@[simp]
theorem not_isPositive_zero [Nontrivial V] : ¬ (0 : AppellHumbertData L).IsPositive := fun h ↦ by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  simpa using h.pos hu

/-- The sum of two positive Appell–Humbert data is positive. -/
theorem IsPositive.add {D D' : AppellHumbertData L} (hD : D.IsPositive) (hD' : D'.IsPositive) :
    (D + D').IsPositive :=
  isPositive_iff_hasPositiveRiemannForm.mpr <| by
    rw [form_add]
    exact (isPositive_iff_hasPositiveRiemannForm.mp hD).add
      (isPositive_iff_hasPositiveRiemannForm.mp hD')

/-- A positive natural multiple of a positive Appell–Humbert datum is positive. -/
theorem IsPositive.nsmul {D : AppellHumbertData L} (hD : D.IsPositive) {n : ℕ} (hn : n ≠ 0) :
    (n • D).IsPositive :=
  isPositive_iff_hasPositiveRiemannForm.mpr <| by
    rw [form_nsmul]
    exact (isPositive_iff_hasPositiveRiemannForm.mp hD).nsmul hn

/-- For a positive Appell–Humbert datum `D` and any datum `A`, `m • D - A` is positive for all
sufficiently large `m : ℕ`. -/
theorem IsPositive.eventually_nsmul_sub [FiniteDimensional ℂ V] {D : AppellHumbertData L}
    (hD : D.IsPositive) (A : AppellHumbertData L) :
    ∀ᶠ m : ℕ in Filter.atTop, m ≠ 0 ∧ (m • D - A).IsPositive := by
  simpa only [isPositive_iff_hasPositiveRiemannForm, form_sub, form_nsmul] using
    (isPositive_iff_hasPositiveRiemannForm.mp hD).eventually_nsmul_sub A.form

/-- An Appell–Humbert datum `D` is **of ample type** if its Riemann form is positive and its
semicharacter has finite order as a map `L → U(1)`. -/
structure IsAmpleType (D : AppellHumbertData L) : Prop where
  /-- The Riemann form of `D` is positive. -/
  isPositive : D.IsPositive
  /-- The semicharacter of `D` has finite order in the group of maps `L → U(1)`. -/
  isOfFinOrder_semichar : IsOfFinOrder D.semichar

/-- The semicharacter of a datum of ample type is killed by some positive power. -/
theorem IsAmpleType.exists_semichar_pow_eq_one {D : AppellHumbertData L} (hD : D.IsAmpleType) :
    ∃ n ≠ (0 : ℕ), ∀ l : L, D.semichar l ^ n = 1 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hD.isOfFinOrder_semichar
  exact ⟨n, hn.ne', fun l ↦ by simpa only [Pi.pow_apply, Pi.one_apply] using congrFun h l⟩

/-- The sum of two data of ample type is of ample type. -/
theorem IsAmpleType.add {D D' : AppellHumbertData L} (hD : D.IsAmpleType)
    (hD' : D'.IsAmpleType) : (D + D').IsAmpleType :=
  ⟨hD.isPositive.add hD'.isPositive, by
    rw [semichar_add]
    exact hD.isOfFinOrder_semichar.mul hD'.isOfFinOrder_semichar⟩

/-- A positive natural multiple of a datum of ample type is of ample type. -/
theorem IsAmpleType.nsmul {D : AppellHumbertData L} (hD : D.IsAmpleType) {n : ℕ} (hn : n ≠ 0) :
    (n • D).IsAmpleType :=
  ⟨hD.isPositive.nsmul hn, by
    rw [semichar_nsmul]
    exact hD.isOfFinOrder_semichar.pow⟩

/-- If `D` and `D'` are of ample type and `D - D'` is positive, then `D - D'` is of ample type. -/
theorem IsAmpleType.sub {D D' : AppellHumbertData L} (hD : D.IsAmpleType) (hD' : D'.IsAmpleType)
    (hpos : (D - D').IsPositive) : (D - D').IsAmpleType :=
  ⟨hpos, by
    rw [semichar_sub, div_eq_mul_inv]
    exact hD.isOfFinOrder_semichar.mul hD'.isOfFinOrder_semichar.inv⟩

/-- A positive Riemann form is nondegenerate. -/
theorem IsPositive.nondegenerate (hD : D.IsPositive) : D.riemannForm.Nondegenerate := by
  rw [riemannForm_eq_form_riemannForm]
  exact (isPositive_iff_hasPositiveRiemannForm.mp hD).nondegenerate

/-- For a positive datum, the character `D.torusChar l` is trivial only for `l = 0`: otherwise it
takes the value `-1` at a point `g` with `E (l, g) = 1 / 2`. -/
theorem IsPositive.torusChar_eq_one_iff (hD : D.IsPositive) {l : L} :
    D.torusChar l = 1 ↔ l = 0 := by
  refine ⟨fun hl ↦ ?_, by rintro rfl; ext q; induction q using QuotientAddGroup.induction_on; simp⟩
  by_contra hl0
  obtain ⟨v, hv⟩ : ∃ v, D.riemannForm l v ≠ 0 := by
    by_contra! hzero
    exact hl0 (Subtype.ext (hD.nondegenerate.1 _ hzero))
  have hg : 2 * π * D.riemannForm l ((2 * D.riemannForm l v)⁻¹ • v) = π := by
    rw [map_smul, smul_eq_mul]
    field_simp
  have h1 := congrArg (fun χ : AddChar (V ⧸ L.toAddSubgroup) Circle ↦
    (χ ((2 * D.riemannForm l v)⁻¹ • v : V) : ℂ)) hl
  simp only [torusChar_mk, one_apply, Circle.coe_one, Circle.coe_exp, hg, exp_pi_mul_I] at h1
  norm_num at h1

/-! ### The parts of the form -/

variable (D)

/-- `Re B (i u, v) = -Im B (v, u)`: the real part of `B` is symmetric and `B` is complex linear in
its second variable. -/
theorem re_form_I_smul (u v : V) : (D.form (I • u) v).re = -(D.form v u).im := by
  rw [D.re_form_comm, (D.form v).map_smul, smul_eq_mul, mul_re, I_re, I_im]
  ring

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
    linarith [D.re_form_I_smul v u]
  have h2 : (D.form (I • (u + I • v)) (u + I • v)).im =
      (D.form (I • u) u).im - 2 * (D.form v u).im - (D.form v v).re := by
    have hI : I • (u + I • v) = I • u - v := by
      rw [smul_add, smul_smul, I_mul_I, neg_one_smul, sub_eq_add_neg]
    rw [hI]
    simp only [map_sub, map_add, _root_.sub_apply, map_smul, smul_eq_mul,
      sub_re, sub_im, add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    linarith [D.re_form_I_smul u v]
  have h3 : (D.form (I • v) (I • v)).re = -(D.form (I • v) v).im := by
    rw [map_smul, smul_eq_mul, I_mul_re]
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
      rw [map_smul, smul_eq_mul, I_mul_im]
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
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, D.re_form_I_smul u u]
    ring
  linarith [mul_nonneg (sq_nonneg s.im) (sub_nonneg.mpr h_im)]

/-- The **complex bilinear part** `B₁ (u, v) = (B (u, v) - i B (i u, v)) / 2` of the form `B` of an
Appell–Humbert datum. It is symmetric (`TauCeti.AppellHumbertData.complexBilinearPart_comm`). -/
noncomputable def complexBilinearPart : V →L[ℂ] V →L[ℂ] ℂ where
  toFun u := (2 : ℂ)⁻¹ • (D.form u - I • D.form (I • u))
  map_add' u v := by
    simp only [smul_add, map_add]
    module
  map_smul' c u := by
    -- Write `c = a + b i`: the form is real linear in its first variable.
    have hc : c • u = c.re • u + c.im • (I • u) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hIc : I • c • u = c.re • (I • u) - c.im • u := by
      rw [hc, smul_add, smul_comm I c.re u, smul_comm I c.im (I • u), smul_smul I I u, I_mul_I,
        neg_one_smul, smul_neg, sub_eq_add_neg]
    have h1 (v : V) : D.form (c • u) v = c.re * D.form u v + c.im * D.form (I • u) v := by
      rw [hc, map_add, D.form.map_smul c.re u, D.form.map_smul c.im (I • u)]
      simp [Complex.real_smul]
    have h2 (v : V) : D.form (I • c • u) v = c.re * D.form (I • u) v - c.im * D.form u v := by
      rw [hIc, map_sub, D.form.map_smul c.re (I • u), D.form.map_smul c.im u]
      simp [Complex.real_smul]
    ext v
    simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul,
      RingHom.id_apply, h1, h2]
    conv_rhs => rw [← Complex.re_add_im c]
    linear_combination (2⁻¹ * c.im * D.form (I • u) v) * I_sq
  cont := by fun_prop

/-- The defining formula of the complex bilinear part of `B`. -/
theorem complexBilinearPart_apply (u v : V) :
    D.complexBilinearPart u v = (D.form u v - I * D.form (I • u) v) / 2 := by
  simp [complexBilinearPart, div_eq_inv_mul]

/-- The complex bilinear part of `B` is symmetric, as the real part of `B` is. -/
theorem complexBilinearPart_comm (u v : V) :
    D.complexBilinearPart u v = D.complexBilinearPart v u := by
  have hre (u v : V) : (D.form (I • u) v).im = (D.form (I • v) u).im := by
    have h := D.re_form_comm (I • u) (I • v)
    simp only [(D.form _).map_smul, smul_eq_mul, mul_re, I_re, I_im, zero_mul, one_mul,
      zero_sub] at h
    linarith
  rw [complexBilinearPart_apply, complexBilinearPart_apply]
  congr 1
  apply Complex.ext
  · simp only [sub_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add,
      D.re_form_comm u v, hre u v]
  · simp only [sub_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, re_form_I_smul]
    ring

/-- The **Hermitian part** `B - B₁` of the form `B` of an Appell–Humbert datum: it is conjugate
linear in its first variable, and `B - B₁ = π H (·₂, ·₁)` for a Hermitian form `H`. It has the
same Riemann form as `B` (`TauCeti.AppellHumbertData.hermitianPart_sub_hermitianPart`). -/
noncomputable def hermitianPart : V →L[ℝ] V →L[ℂ] ℂ :=
  D.form - D.complexBilinearPart.restrictScalars ℝ

/-- The defining formula of the Hermitian part of `B`. -/
theorem hermitianPart_apply (u v : V) :
    D.hermitianPart u v = D.form u v - D.complexBilinearPart u v := (rfl)

/-- The Hermitian part of `B` has the same Riemann form as `B`:
`(B - B₁) (v, u) - (B - B₁) (u, v) = 2πi E (u, v)`. -/
theorem hermitianPart_sub_hermitianPart (u v : V) :
    D.hermitianPart v u - D.hermitianPart u v = 2 * π * I * D.riemannForm u v := by
  rw [hermitianPart_apply, hermitianPart_apply, D.complexBilinearPart_comm v u, ← D.form_sub_form]
  ring

/-- On the diagonal, the real part of the Hermitian part of `B` is `π E (i u, u)`. -/
theorem re_hermitianPart_self (u : V) : (D.hermitianPart u u).re = π * D.riemannForm (I • u) u := by
  rw [hermitianPart_apply, complexBilinearPart_apply, riemannForm_apply, (D.form u).map_smul,
    smul_eq_mul]
  simp only [sub_re, div_ofNat_re, mul_re, I_re, I_im, sub_im, mul_im]
  field_simp
  ring

/-- The Hermitian part of `B` is Hermitian: `conj ((B - B₁) (u, v)) = (B - B₁) (v, u)`. -/
@[simp]
theorem conj_hermitianPart_apply (u v : V) :
    conj (D.hermitianPart u v) = D.hermitianPart v u := by
  rw [hermitianPart_apply, hermitianPart_apply, complexBilinearPart_apply,
    complexBilinearPart_apply]
  have h1 := D.re_form_I_smul u v
  have h2 := D.re_form_I_smul v u
  have h3 := D.re_form_comm u v
  have h4 := D.re_form_comm (I • u) (I • v)
  simp only [(D.form _).map_smul, smul_eq_mul, mul_re, I_re, I_im, zero_mul, one_mul,
    zero_sub] at h4
  apply Complex.ext <;>
    simp only [conj_re, conj_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im, mul_re, mul_im,
      I_re, I_im] <;> linarith

/-- The Hermitian part of `B` has the Riemann form of `B`. -/
@[simp]
theorem riemannForm_hermitianPart : D.hermitianPart.riemannForm = D.riemannForm := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  rw [ContinuousLinearMap.riemannForm_apply, hermitianPart_sub_hermitianPart]
  rw [show (2 * π * I * (D.riemannForm u v : ℂ)) = ((2 * π * D.riemannForm u v : ℝ) : ℂ) * I by
    push_cast; ring, mul_I_im, ofReal_re]
  field_simp

/-- The imaginary parts of `B` and of its complex bilinear part agree on the diagonal. -/
theorem im_complexBilinearPart_self (u : V) : (D.complexBilinearPart u u).im = (D.form u u).im := by
  rw [complexBilinearPart_apply, div_ofNat_im, sub_im, mul_im, I_re, I_im, re_form_I_smul]
  ring

/-- The imaginary part of the Hermitian part of `B` is `-π E`: `Im (B - B₁) (u, v) = -π E (u, v)`.
-/
theorem im_hermitianPart_apply (u v : V) :
    (D.hermitianPart u v).im = -(π * D.riemannForm u v) := by
  have h := congrArg Complex.im (D.hermitianPart_sub_hermitianPart u v)
  rw [← D.conj_hermitianPart_apply u v] at h
  simp only [sub_im, conj_im, mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re,
    I_im] at h
  linarith

/-- The Hermitian part of `B` is conjugate linear in its first variable:
`(B - B₁) (c u, v) = conj c (B - B₁) (u, v)`. -/
@[simp]
theorem hermitianPart_smul_apply (c : ℂ) (u v : V) :
    D.hermitianPart (c • u) v = conj c * D.hermitianPart u v := by
  rw [← D.conj_hermitianPart_apply, map_smul, smul_eq_mul, map_mul, conj_hermitianPart_apply]

/-- The real part of the Hermitian part of `B` is `π E (i ·, ·)`:
`Re (B - B₁) (u, v) = π E (i u, v)`. -/
theorem re_hermitianPart_apply (u v : V) :
    (D.hermitianPart u v).re = π * D.riemannForm (I • u) v := by
  have h := D.im_hermitianPart_apply (I • u) v
  rw [hermitianPart_smul_apply, conj_I] at h
  simp only [mul_im, neg_re, neg_im, I_re, I_im] at h
  linarith

/-- **Adjoints for the Riemann form are adjoints for the Hermitian part**: if `A` is complex
linear and `E (A u, v) = E (u, A' v)` for all `u, v`, then `(B - B₁) (A u, v) = (B - B₁) (u, A' v)`.
-/
theorem hermitianPart_map_apply_eq {F : Type*} [FunLike F V V] [LinearMapClass F ℂ V V] {A : F}
    {A' : V → V} (h : ∀ u v, D.riemannForm (A u) v = D.riemannForm u (A' v)) (u v : V) :
    D.hermitianPart (A u) v = D.hermitianPart u (A' v) := by
  apply Complex.ext
  · rw [re_hermitianPart_apply, re_hermitianPart_apply, ← map_smul, h]
  · rw [im_hermitianPart_apply, im_hermitianPart_apply, h]

end TauCeti.AppellHumbertData
