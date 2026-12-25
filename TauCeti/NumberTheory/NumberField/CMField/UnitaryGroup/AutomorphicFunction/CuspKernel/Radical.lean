/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Vanishing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.GeneralLinearGroup.LogNorm
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Dilation
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Cusp kernels kill the functions invariant under a real unipotent radical

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector, `G_∞(s)` the archimedean adelic unitary group
(`TauCeti.infiniteAdelicUnitaryGroup`), with components `x_w ∈ U(diag s)(ℂ)` at the infinite
places `w` (`TauCeti.infiniteAdelicUnitaryGroup.proj`), and `J = diag(s)`. Let `A` be a family of
complex matrices `A w` with totally isotropic columns, `(A w)ᴴ J (A w) = 0`, not all zero. Let `N`
be the real points of the unipotent radical along `A`: the `r ∈ G_∞(s)` whose components lie in
`Matrix.unipotentRadical J (A w)` at every infinite place.

An idempotent kernel `e` on `G_∞(s)` (`TauCeti.IsIdempotentKernel`), in particular a cusp kernel
(`TauCeti.IsCuspKernel.toIsIdempotentKernel`), annihilates every bounded continuous `Ψ` that is
left invariant under `N`: `∫ e(x) Ψ(y x) dx = 0` for all `y`. This is the vanishing theorem
`TauCeti.IsIdempotentKernel.integral_mul_comp_mul_left_eq_zero` for the subgroup `D` of the
`(r, c) ∈ G_∞(s) × ℂˣ` such that `(r_w, c)` is a dilation along `A w` (`Matrix.dilationGroup`)
at every place `w`, so that `(r, 1) ∈ D` means `r ∈ N`; for the height `H(x) = log ‖x_{w₀}⁻¹ A w₀‖`
at a place with `A w₀ ≠ 0`, which drops by `log ‖c‖` under left translation by `(r, c) ∈ D`; and
for the conjugate dilations close to `1` with a common factor at all places
(`TauCeti.infiniteAdelicUnitaryGroup.exists_conj_mem_dilationGroup`), obtained place by place from
`Matrix.unitaryGroupOf.exists_norm_sub_one_le_and_conj_dilates`.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.exists_conj_mem_dilationGroup`: conjugate dilations close
  to `1` with a common factor.
* `TauCeti.IsIdempotentKernel.integral_mul_comp_mul_left_eq_zero_of_unipotentRadical`: an
  idempotent kernel on `G_∞(s)` kills the bounded continuous functions invariant under the real
  unipotent radical.
* `TauCeti.IsIdempotentKernel.integral_mul_eq_zero_of_adelicUnipotentRadical`: the same for the
  real points of the adelic unipotent radical `TauCeti.adelicUnipotentRadical s a` of an adelic
  matrix `a` whose infinite components are totally isotropic and not all zero.

## Provenance

`New.IsCuspKernel.integral_mul_eq_zero`, with the height lemmas `New.abs_log_norm_inv_mul_sub_le`
and `New.log_norm_inv_mul_of_mem_dilationGroup`, for cusp kernels, in
[`Lib/Adelic/AutomorphicForms/UnipotentRadical.lean`][ur] of grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC); here only the idempotence of the kernel is used.

[ur]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix Filter Topology
open scoped Matrix.Norms.L2Operator BoundedContinuousFunction NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι m : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

namespace infiniteAdelicUnitaryGroup

section Height

variable [Fintype m] [DecidableEq m]

variable (s) in
/-- The height `x ↦ log ‖x_w⁻¹ A₀‖` on `G_∞(s)`. -/
private def height (w : InfinitePlace E) (A₀ : Matrix ι m ℂ)
    (x : infiniteAdelicUnitaryGroup E s) : ℝ :=
  Real.log ‖((proj s w x⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) * A₀‖

private theorem continuous_height {w : InfinitePlace E} {A₀ : Matrix ι m ℂ} (hA : A₀ ≠ 0) :
    Continuous (height s w A₀) :=
  .log (continuous_norm.comp <| ((Units.continuous_val.comp <| continuous_subtypeVal.comp <|
    (continuous_proj w).comp continuous_inv).matrix_mul continuous_const))
    fun _ ↦ norm_ne_zero_iff.2 (GeneralLinearGroup.val_mul_ne_zero _ hA)

/-- Under right translation by `z`, the height changes by at most `max (log ‖u⁻¹‖) (log ‖u‖)`
for `u = z_w⁻¹`. -/
private theorem abs_height_mul_sub_le {w : InfinitePlace E} {A₀ : Matrix ι m ℂ} (hA : A₀ ≠ 0)
    (x z : infiniteAdelicUnitaryGroup E s) :
    |height s w A₀ (x * z) - height s w A₀ x| ≤
      max (Real.log ‖(((proj s w z⁻¹ : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)‖)
        (Real.log ‖((proj s w z⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)‖) := by
  have h : height s w A₀ (x * z) = Real.log ‖((proj s w z⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) *
      (((proj s w x⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) * A₀)‖ := by
    simp only [height, _root_.mul_inv_rev, map_mul, Subgroup.coe_mul, Units.val_mul,
      Matrix.mul_assoc]
  rw [h]
  exact GeneralLinearGroup.abs_log_l2_opNorm_mul_sub_le _
    (GeneralLinearGroup.val_mul_ne_zero _ hA)

/-- If `r_w⁻¹ A₀ = c⁻¹ • A₀`, left translation by `r` lowers the height by `log ‖c‖`. -/
private theorem height_mul {w : InfinitePlace E} {A₀ : Matrix ι m ℂ} (hA : A₀ ≠ 0)
    {r : infiniteAdelicUnitaryGroup E s} {c : ℂˣ}
    (hr : ((proj s w r⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) * A₀ = ((c⁻¹ : ℂˣ) : ℂ) • A₀)
    (g : infiniteAdelicUnitaryGroup E s) :
    height s w A₀ (r * g) = height s w A₀ g - Real.log ‖(c : ℂ)‖ := by
  simp only [height, _root_.mul_inv_rev, map_mul, Subgroup.coe_mul, Units.val_mul,
    Matrix.mul_assoc, hr, Matrix.mul_smul, norm_smul]
  rw [Real.log_mul (by simp) (norm_ne_zero_iff.2 (GeneralLinearGroup.val_mul_ne_zero _ hA)),
    Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, neg_add_eq_sub]

end Height

/-- **Conjugate dilations close to `1`.** Let `A w` have totally isotropic columns for `diag(s)`
at every infinite place `w`. Every neighbourhood `W` of `1` in `G_∞(s)` has a factor `c ∈ ℂˣ` with
`log ‖c‖ ≠ 0` such that every `x ∈ G_∞(s)` admits `b ∈ W` for which `x b x⁻¹` is, at every place
`w`, a dilation along `A w` by `c` (`Matrix.dilationGroup`). -/
theorem exists_conj_mem_dilationGroup [Finite m] {A : InfinitePlace E → Matrix ι m ℂ}
    (hA : ∀ w, (A w)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : ℂ)) * A w = 0)
    {W : Set (infiniteAdelicUnitaryGroup E s)} (hW : W ∈ 𝓝 1) :
    ∃ c : ℂˣ, Real.log ‖(c : ℂ)‖ ≠ 0 ∧ ∀ x : infiniteAdelicUnitaryGroup E s, ∃ b ∈ W,
      ∀ w, ((proj s w (x * b * x⁻¹) : GL ι ℂ), c) ∈
        dilationGroup (diagonal fun i ↦ ((s i : ℤ) : ℂ)) (A w) := by
  have hJ : (diagonal fun i ↦ ((s i : ℤ) : ℂ)).IsHermitian := by
    simp [IsHermitian, diagonal_conjTranspose]
  -- A ball of radius `δ` around `1` in the matrices of the components lies in `W`.
  let f (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) (w) :
      Matrix ι ι ℂ := ((p w : GL ι ℂ) : Matrix ι ι ℂ)
  have hf : Topology.IsInducing f := .piMap fun _ ↦
    (unitaryGroupOf.isClosedEmbedding_val (isUnit_diagonal_intCast_units s)).isInducing
  have hW' : ofPlaces s ⁻¹' W ∈ 𝓝 1 :=
    ((placeEquiv E s).symm.continuous.congr placeEquiv_symm_apply).continuousAt.preimage_mem_nhds
      (by rwa [← placeEquiv_symm_apply, map_one])
  rw [hf.nhds_eq_comap] at hW'
  obtain ⟨V, hV, hVW⟩ := hW'
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have hval : 1 + ((δ / 2 : ℝ) : ℂ) = ((1 + δ / 2 : ℝ) : ℂ) := by push_cast; ring
  refine ⟨Units.mk0 _ (hval ▸ Complex.ofReal_ne_zero.2 (by positivity)), ?_, fun x ↦ ?_⟩
  · rw [Units.val_mk0, hval, Complex.norm_of_nonneg (by positivity)]
    exact (Real.log_pos (by linarith)).ne'
  choose y hy_norm hy_dil hy_form using fun w ↦
    unitaryGroupOf.exists_norm_sub_one_le_and_conj_dilates hJ (diagonal_intCast_units_mul_self s)
      (hA w) (half_pos hδ).le (proj s w x)
  refine ⟨ofPlaces s y, hVW (hδV ?_), fun w ↦ ?_⟩
  · refine (dist_pi_lt_iff hδ).2 fun w ↦ ?_
    simp only [f, Pi.one_apply, OneMemClass.coe_one, Units.val_one, dist_eq_norm]
    linarith [hy_norm w]
  · simp only [map_mul, map_inv, proj_ofPlaces]
    exact mem_dilationGroup_iff.2
      ⟨(proj s w x * y w * (proj s w x)⁻¹).property,
        (hy_dil w).trans (op_smul_eq_smul _ _).symm, hy_form w⟩

end infiniteAdelicUnitaryGroup

open infiniteAdelicUnitaryGroup

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsHaarMeasure]

/-- **Idempotent kernels kill the functions invariant under a real unipotent radical.** Let
`A w` be complex matrices with totally isotropic columns for `diag(s)`, `(A w)ᴴ diag(s) A w = 0`,
at every infinite place `w`, not all zero. An idempotent kernel `e` on `G_∞(s)` for a Haar
measure `μ` annihilates every bounded continuous `Ψ` that is left invariant under the `r` whose
components `r_w` lie in `Matrix.unipotentRadical diag(s) (A w)` at every place:
`∫ e(x) Ψ(y x) dμ(x) = 0` for all `y`. -/
theorem IsIdempotentKernel.integral_mul_comp_mul_left_eq_zero_of_unipotentRadical
    [Finite m]
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsIdempotentKernel e μ)
    {A : InfinitePlace E → Matrix ι m ℂ}
    (hA_iso : ∀ w, (A w)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : ℂ)) * A w = 0)
    (hA_ne : ∃ w, A w ≠ 0) (Ψ : infiniteAdelicUnitaryGroup E s →ᵇ ℂ)
    (hΨ : ∀ r, (∀ w, (proj s w r : GL ι ℂ) ∈
      unipotentRadical (diagonal fun i ↦ ((s i : ℤ) : ℂ)) (A w)) → ∀ x, Ψ (r * x) = Ψ x)
    (y : infiniteAdelicUnitaryGroup E s) : ∫ x, e x * Ψ (y * x) ∂μ = 0 := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨w₀, hw₀⟩ := hA_ne
  -- The pairs `(r, c)` such that `(r_w, c)` is a dilation along `A w` at every place.
  let D : Subgroup (infiniteAdelicUnitaryGroup E s × ℂˣ) := ⨅ w,
    (dilationGroup (diagonal fun i ↦ ((s i : ℤ) : ℂ)) (A w)).comap
      ((((unitaryGroupOf _).subtype).comp (proj s w)).prodMap (MonoidHom.id ℂˣ))
  have mem_D {p} : p ∈ D ↔ ∀ w, ((proj s w p.1 : GL ι ℂ), p.2) ∈
      dilationGroup (diagonal fun i ↦ ((s i : ℤ) : ℂ)) (A w) :=
    Subgroup.mem_iInf
  refine he.integral_mul_comp_mul_left_eq_zero (continuous_height hw₀)
    (abs_height_mul_sub_le hw₀) (D := D)
    (fun p hp g ↦ height_mul hw₀
      ((mem_dilationGroup_iff.1 (mem_D.1 (inv_mem hp) w₀)).2.1.trans (op_smul_eq_smul _ _)) g)
    (fun W hW ↦ ?_) Ψ
    (fun r hr ↦ hΨ r fun w ↦ mk_one_mem_dilationGroup_iff.1 (mem_D.1 hr w)) y
  obtain ⟨c, hc, h⟩ := exists_conj_mem_dilationGroup hA_iso hW
  exact ⟨c, hc, fun x ↦ (h x).imp fun b hb ↦ ⟨hb.1, mem_D.2 hb.2⟩⟩

open adelicUnitaryGroup in
/-- **An idempotent kernel kills the functions invariant under a real unipotent radical.** Let the
infinite components of an adelic matrix `a` have totally isotropic columns for `diag(s)`, not all
zero. If a bounded continuous `Ψ` on `G_∞(s)` is left invariant under the real points `r` with
`(r, 1) ∈ adelicUnipotentRadical s a`, then `∫ e(x) Ψ(y x) dx = 0`. -/
theorem IsIdempotentKernel.integral_mul_eq_zero_of_adelicUnipotentRadical [Finite m]
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsIdempotentKernel e μ) {a : Matrix ι m 𝔸[E]}
    (ha_iso : (a.map Prod.fst)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
      a.map Prod.fst = 0)
    (ha_ne : a.map Prod.fst ≠ 0) (Ψ : infiniteAdelicUnitaryGroup E s →ᵇ ℂ)
    (hΨ : ∀ r, ofInfinite E s r ∈ adelicUnipotentRadical s a → ∀ x, Ψ (r * x) = Ψ x)
    (y : infiniteAdelicUnitaryGroup E s) :
    ∫ x, e x * Ψ (y * x) ∂μ = 0 := by
  -- Read the isotropy of `a` and `a ≠ 0` at the infinite places.
  have hiso (w : InfinitePlace E) : ((a.map Prod.fst).map (infiniteAdeleToComplex E w))ᴴ *
      diagonal (fun i ↦ ((s i : ℤ) : ℂ)) * (a.map Prod.fst).map (infiniteAdeleToComplex E w) =
        0 := by
    have h := congrArg (Matrix.map · (infiniteAdeleToComplex E w)) ha_iso
    simpa only [Matrix.map_mul, conjTranspose_map _ (infiniteAdeleToComplex_star w),
      diagonal_map (map_zero _), map_intCast, Matrix.map_zero _ (map_zero _)] using h
  have hne : ∃ w, (a.map Prod.fst).map (infiniteAdeleToComplex E w) ≠ 0 := by
    by_contra! h
    exact ha_ne (Matrix.ext_map_infiniteAdeleToComplex fun w ↦ by
      rw [h w, Matrix.map_zero _ (map_zero _)])
  exact he.integral_mul_comp_mul_left_eq_zero_of_unipotentRadical
    (fun w ↦ by simpa only [Matrix.mul_assoc] using hiso w) hne Ψ
    (fun r hr x ↦ hΨ r (ofInfinite_mem_adelicUnipotentRadical hr) x) y

end TauCeti
