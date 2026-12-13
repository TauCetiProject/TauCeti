/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.StrongOperatorConvergence
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Convergence of Galerkin approximations of linear parabolic equations

Let `ι : V →L[ℝ] H` define a Gelfand triple `V ↪ H ↪ V*` (`ContinuousLinearMap.gelfandDual`), let
`A(t) : V →L[ℝ] V*` satisfy Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` and `‖A(t)‖ ≤ Λ`,
with `t ↦ A(t) v w` measurable for all `v, w`, and let `u ∈ L²(a, b; V)` be a weak solution of

`u' + A(t) u = f`,

with continuous representative `w` of `ι ∘ u` on `[a, b]`. Let `S : W →ₗᵢ[ℝ] V` be a linear
isometry from a Banach space, such as the inclusion of a closed subspace of `V`. The **Galerkin
approximation** of `u` in `W` is a weak solution `u_W ∈ L²(a, b; W)` of the equation tested only
against `S(W)`:

`u_W'(k) + A(t) (S u_W) (S k) = f(t) (S k)` for every `k ∈ W`,

where `u_W'` is the weak derivative of `u_W` in the Gelfand triple `W ↪ H ↪ W*` of `ι ∘ S`. For
finite-dimensional `W` and injective `ι ∘ S` it exists by
`TauCeti.exists_hasWeakLineDerivOn_gelfandDual_of_finiteDimensional`.

Let `Q : H →L[ℝ] H` and `P : V →L[ℝ] W` be any maps with `ι (S (P v)) = Q (ι v)` and
`⟪Q h, ι (S k)⟫ = ⟪h, ι (S k)⟫` for `k ∈ W`. For finite-dimensional `W` the orthogonal projection
`Q` of `H` onto `ι(S(W))` with a lift `P` of it to `W` is an example
(`ContinuousLinearMap.exists_apply_eq_and_inner_eq`); the two identities do not force `Q` to be
this projection. This file proves the **error estimate**

`‖Q w(t) - w_W(t)‖² + α ∫ₐᵗ ‖P u - u_W‖²`
`  ≤ exp (2 β (t - a)) (‖Q w(a) - w_W(a)‖² + α⁻¹ Λ² ∫ₐᵗ ‖u - S P u‖²)`

for `t ∈ [a, b]`, where `w_W` is the continuous representative of `ι ∘ S ∘ u_W`
(`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_galerkin`). The Galerkin error is
controlled by the error of the initial value and by the error `u - S P u` of approximating `u`
by the projections. This is the parabolic counterpart of Céa's lemma
`LinearMap.norm_sub_le_div_mul_norm_sub`.

Consequently, for a sequence of Galerkin spaces `W m` whose projections `S m ∘ P m` converge
pointwise to the identity of `V`, the Galerkin approximations `u_m` converge to `u`: in
`L²(a, b; V)`, and the errors `Q m w(t) - w_m(t)` tend to `0` in `H` uniformly on `[a, b]`,
whenever they do at `t = a`
(`TauCeti.HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin`).
This is the convergence of the **Galerkin method**. The hypothesis `S m (P m v) → v` holds, for
example, when `W m` is spanned by the first `m` elements of an orthonormal basis of `H` made of
eigenvectors of a symmetric coercive form on `V`, such as the Dirichlet eigenfunctions of the
Laplacian in `H¹₀(Ω)`: the orthogonal projection in `H` onto their span is then also the
orthogonal projection for the energy inner product.

## The argument

The error `e = P u - u_W` takes values in `W`. For `k ∈ W`,
`⟪ι (S (P u)), ι (S k)⟫ = ⟪ι u, ι (S k)⟫`, so `S P u` and `u` have the same time derivative
tested against `S(W)`, and `e` solves the Galerkin equation with right-hand side
`F(t) = A(t) (S P u - u) ∘ S`, where `‖F(t)‖ ≤ Λ ‖u - S P u‖`. Only weak measurability of
`A` is assumed, which is what operators with bounded measurable coefficients satisfy; `F` is
square integrable by Pettis' theorem when `W*` is separable, as for every finite-dimensional
Galerkin space (`MeasureTheory.MemLp.clm_apply_of_forall_aestronglyMeasurable`). The energy
estimate in the Gelfand triple `W ↪ H ↪ W*`
(`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual`) bounds `e`, whose
continuous representative is `Q w - w_W`; Gårding's inequality holds on `W` with the same
constants since `S` is an isometry. For the convergence, the Banach–Steinhaus theorem bounds the
norms of the projections uniformly, and dominated convergence gives `∫ ‖u - S m (P m u)‖² → 0`
(`MeasureTheory.MemLp.tendsto_integral_norm_sub_sq_of_tendsto_pointwise`).

## Main declarations

* `TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_galerkin`: the error estimate.
* `TauCeti.HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin`:
  convergence of the Galerkin approximations.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.2.
* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer Series in
  Computational Mathematics **25**, Springer, 2006, Chapter 1 (the error estimate through the
  projection `P u`).
* E. Zeidler, *Nonlinear Functional Analysis and its Applications II/A*, Chapter 23.
-/

public section

open MeasureTheory Filter Set Real Topology TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

variable {V W H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
  {A : ℝ → V →L[ℝ] StrongDual ℝ V} {a b α β Λ : ℝ} {u : ℝ → V} {u' f : ℝ → StrongDual ℝ V}
  {w : ℝ → H}

/-- **The error estimate for Galerkin approximations of linear parabolic equations.** Let
`A(t)` satisfy Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v`, with `α > 0` and `β ≥ 0`, and
`‖A(t)‖ ≤ Λ` for almost every `t ∈ (a, b)`, with `t ↦ A(t) v w` measurable for all `v, w`, and let
`u ∈ L²(a, b; V)` be a weak solution of `u' + A(t) u = f`, with `w` continuous on `[a, b]` and equal
to `ι ∘ u` almost everywhere. Let `S : W →ₗᵢ[ℝ] V` be a linear isometry from a Banach space whose
dual is separable, as it is for finite-dimensional `W`, and let `P : V →L[ℝ] W` and
`Q : H →L[ℝ] H` satisfy `ι (S (P v)) = Q (ι v)` and `⟪Q h, ι (S k)⟫ = ⟪h, ι (S k)⟫`. Let
`u_W ∈ L²(a, b; W)` be a Galerkin approximation: `t ↦ (ι ∘ S).gelfandDual (ι (S (u_W t)))` has weak
derivative `u_W' ∈ L²(a, b; W*)` with `u_W'(k) + A(t) (S u_W) (S k) = f(t) (S k)` for every
`k ∈ W`, and let `w_W` be continuous on `[a, b]` and equal to `ι ∘ S ∘ u_W` almost everywhere. Then
for every `t ∈ [a, b]`,

`‖Q w(t) - w_W(t)‖² + α ∫ₐᵗ ‖P u - u_W‖²`
`  ≤ exp (2 β (t - a)) (‖Q w(a) - w_W(a)‖² + α⁻¹ Λ² ∫ₐᵗ ‖u - S P u‖²)`. -/
theorem HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_galerkin [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [SeparableSpace (StrongDual ℝ W)] {S : W →ₗᵢ[ℝ] V}
    {P : V →L[ℝ] W} {Q : H →L[ℝ] H}
    (hPQ : ∀ v, ι (S (P v)) = Q (ι v)) (hQ : ∀ h k, ⟪Q h, ι (S k)⟫_ℝ = ⟪h, ι (S k)⟫_ℝ)
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hAm : ∀ v w, AEStronglyMeasurable (fun t ↦ A t v w) (volume.restrict (Ioo a b)))
    (hΛ : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = f t)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {uW : ℝ → W} {uW' : ℝ → StrongDual ℝ W} {wW : ℝ → H}
    (hW : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (ι ∘L S.toContinuousLinearMap).gelfandDual (ι (S (uW t)))) uW' 1)
    (huW : MemLp uW 2 (volume.restrict (Ioo a b)))
    (huW' : MemLp uW' 2 (volume.restrict (Ioo a b)))
    (heqW : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ k, uW' t k + A t (S (uW t)) (S k) = f t (S k))
    (hwW : ContinuousOn wW (Icc a b))
    (haeW : (fun t ↦ ι (S (uW t))) =ᵐ[volume.restrict (Ioo a b)] wW) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖Q (w t) - wW t‖ ^ 2 + α * ∫ s in a..t, ‖P (u s) - uW s‖ ^ 2 ≤
      exp (2 * β * (t - a)) *
        (‖Q (w a) - wW a‖ ^ 2 + α⁻¹ * (Λ ^ 2 * ∫ s in a..t, ‖u s - S (P (u s))‖ ^ 2)) := by
  set μ := volume.restrict (Ioo a b)
  set S' : W →L[ℝ] V := S.toContinuousLinearMap
  -- Restriction of functionals on `V` to `W`.
  let R : StrongDual ℝ V →L[ℝ] StrongDual ℝ W := (ContinuousLinearMap.compL ℝ W V ℝ).flip S'
  have hR (φ : StrongDual ℝ V) (k : W) : R φ k = φ (S k) := by simp [R, S']
  have hRle (φ : StrongDual ℝ V) : ‖R φ‖ ≤ ‖φ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun k ↦ by
      simpa [hR] using φ.le_opNorm (S k)
  -- The right-hand side `F t = A(t) (S P u - u) ∘ S` of the error equation.
  have hSP : MemLp (fun s ↦ S (P (u s))) 2 μ := S'.comp_memLp' (P.comp_memLp' hu)
  set F : ℝ → StrongDual ℝ W := fun s ↦ R (A s (S (P (u s)) - u s))
  have hR1 : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun φ ↦ by simpa using hRle φ
  have hF : MemLp F 2 μ := by
    refine (hSP.sub hu).clm_apply_of_forall_aestronglyMeasurable (A := fun s ↦ R ∘L A s) (Λ := Λ)
      (fun v k ↦ by simpa only [ContinuousLinearMap.comp_apply, hR] using hAm v (S k)) ?_
    filter_upwards [hΛ] with s hs
    exact (R.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hR1 |>.trans hs)
  have hFle : ∀ᵐ s ∂μ, ‖F s‖ ≤ Λ * ‖u s - S (P (u s))‖ := by
    filter_upwards [hΛ] with s hs
    rw [norm_sub_rev]
    exact (hRle _).trans (((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  -- The error `e = P u - u_W` solves `e' + A(t) (S e) (S ·) = F` in the Gelfand triple of `W`.
  have he : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun s ↦ (ι ∘L S').gelfandDual ((ι ∘L S') (P (u s) - uW s))) (fun s ↦ R (u' s) - uW' s)
      1 := by
    convert (h.clm_comp R).sub hW using 1
    ext s k
    simp [S', hR, hPQ, hQ]
  have heqe : ∀ᵐ s ∂μ, (R (u' s) - uW' s) + (A s).bilinearComp S' S' (P (u s) - uW s) = F s := by
    filter_upwards [heq, heqW] with s hs hsW
    ext k
    have h₁ : u' s (S k) + A s (u s) (S k) = f s (S k) := by simpa using congr($hs (S k))
    simp only [F, S', add_apply, sub_apply, hR, ContinuousLinearMap.bilinearComp_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_sub]
    linarith [hsW k]
  have hAW : ∀ᵐ s ∂μ, ∀ k,
      α * ‖k‖ ^ 2 - β * ‖(ι ∘L S') k‖ ^ 2 ≤ (A s).bilinearComp S' S' k k := by
    filter_upwards [hA] with s hs k
    simpa [S'] using hs (S k)
  have haee : (fun s ↦ (ι ∘L S') (P (u s) - uW s)) =ᵐ[μ] fun s ↦ Q (w s) - wW s := by
    filter_upwards [hae, haeW] with s hs hsW
    simp [S', hPQ, hs, hsW]
  have hest := he.norm_sq_add_mul_integral_le_of_gelfandDual ((P.comp_memLp' hu).sub huW)
    ((R.comp_memLp' hu').sub huW') hF hα hβ hAW (heqe.mono fun s hs ↦ by rw [← add_apply, hs])
    ((Q.continuous.comp_continuousOn hw).sub hwW) haee ht
  -- On `(a, t)`, `∫ ‖F‖² ≤ Λ² ∫ ‖u - S P u‖²`.
  have hsub : volume.restrict (Ioo a t) ≤ μ :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hFt := integral_norm_sq_le_sq_mul_of_norm_le (hF.mono_measure hsub)
    ((hu.sub hSP).mono_measure hsub) (ae_mono hsub hFle)
  simp only [Pi.sub_apply, Function.comp_apply, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo] at hest hFt ⊢
  refine hest.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  linarith [mul_le_mul_of_nonneg_left hFt (inv_nonneg.2 hα.le)]

/-- **Convergence of the Galerkin method for linear parabolic equations.** Let `A(t)` satisfy
Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v`, with `α > 0` and `β ≥ 0`, and `‖A(t)‖ ≤ Λ`
for almost every `t ∈ (a, b)`, with `t ↦ A(t) v w` measurable for all `v, w`, and let
`u ∈ L²(a, b; V)` be a weak solution of `u' + A(t) u = f`, with `w` continuous on `[a, b]` and
equal to `ι ∘ u` almost everywhere. For each `m`, let `S m : W m →ₗᵢ[ℝ] V` be a linear isometry
from a Banach space with separable dual, let `P m : V →L[ℝ] W m` and `Q m : H →L[ℝ] H` satisfy
`ι (S m (P m v)) = Q m (ι v)` and `⟪Q m h, ι (S m k)⟫ = ⟪h, ι (S m k)⟫`, and let `u_m` be a
Galerkin approximation of `u` in `W m`, as in
`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_galerkin`, with continuous
representative `w_m` of `ι ∘ S m ∘ u_m`. If `S m (P m v) → v` for every `v ∈ V` and the initial
errors `Q m w(a) - w_m(a)` tend to `0`, then `S m ∘ u_m → u` in `L²(a, b; V)`, and
`Q m w(t) - w_m(t) → 0` in `H` uniformly for `t ∈ [a, b]`. -/
theorem HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin
    [CompleteSpace V] {W : ℕ → Type*} [∀ m, NormedAddCommGroup (W m)]
    [∀ m, NormedSpace ℝ (W m)] [∀ m, CompleteSpace (W m)]
    [∀ m, SeparableSpace (StrongDual ℝ (W m))] {S : ∀ m, W m →ₗᵢ[ℝ] V}
    {P : ∀ m, V →L[ℝ] W m} {Q : ℕ → H →L[ℝ] H} (hPQ : ∀ m v, ι (S m (P m v)) = Q m (ι v))
    (hQ : ∀ m h k, ⟪Q m h, ι (S m k)⟫_ℝ = ⟪h, ι (S m k)⟫_ℝ)
    (hP : ∀ v, Tendsto (fun m ↦ S m (P m v)) atTop (𝓝 v))
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hAm : ∀ v w, AEStronglyMeasurable (fun t ↦ A t v w) (volume.restrict (Ioo a b)))
    (hΛ : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = f t)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {uW : ∀ m, ℝ → W m} {uW' : ∀ m, ℝ → StrongDual ℝ (W m)} {wW : ℕ → ℝ → H}
    (hW : ∀ m, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (ι ∘L (S m).toContinuousLinearMap).gelfandDual (ι (S m (uW m t)))) (uW' m) 1)
    (huW : ∀ m, MemLp (uW m) 2 (volume.restrict (Ioo a b)))
    (huW' : ∀ m, MemLp (uW' m) 2 (volume.restrict (Ioo a b)))
    (heqW : ∀ m, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ k,
      uW' m t k + A t (S m (uW m t)) (S m k) = f t (S m k))
    (hwW : ∀ m, ContinuousOn (wW m) (Icc a b))
    (haeW : ∀ m, (fun t ↦ ι (S m (uW m t))) =ᵐ[volume.restrict (Ioo a b)] wW m)
    (h₀ : Tendsto (fun m ↦ Q m (w a) - wW m a) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ t in Ioo a b, ‖u t - S m (uW m t)‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun m t ↦ Q m (w t) - wW m t) 0 atTop (Icc a b) := by
  set r : ℕ → ℝ := fun m ↦ ∫ t in Ioo a b, ‖u t - S m (P m (u t))‖ ^ 2
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa using hu.tendsto_integral_norm_sub_sq_of_tendsto_pointwise
      (T := fun m ↦ (S m).toContinuousLinearMap ∘L P m) (T₀ := ContinuousLinearMap.id ℝ V) hP
  set E : ℕ → ℝ := fun m ↦
    exp (2 * β * (b - a)) * (‖Q m (w a) - wW m a‖ ^ 2 + α⁻¹ * (Λ ^ 2 * r m))
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa using ((h₀.norm.pow 2).add ((hr.const_mul (Λ ^ 2)).const_mul α⁻¹)).const_mul
      (exp (2 * β * (b - a)))
  have i₁ (m : ℕ) : Integrable (fun t ↦ ‖u t - S m (P m (u t))‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (hu.sub ((S m).toContinuousLinearMap.comp_memLp' ((P m).comp_memLp' hu))).integrable_norm_pow
      two_ne_zero
  -- The error estimate on `[a, t] ⊆ [a, b]`, with its right side enlarged to `E m`.
  have key (m : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
      ‖Q m (w t) - wW m t‖ ^ 2 + α * ∫ s in a..t, ‖P m (u s) - uW m s‖ ^ 2 ≤ E m := by
    refine (h.norm_sq_add_mul_integral_le_of_galerkin (hPQ m) (hQ m) hu hu' hα hβ hA hAm hΛ heq
      hw hae (hW m) (huW m) (huW' m) (heqW m) (hwW m) (haeW m) ht).trans ?_
    have hrt : ∫ s in a..t, ‖u s - S m (P m (u s))‖ ^ 2 ≤ r m := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set (i₁ m) (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
    have : 0 ≤ ∫ s in a..t, ‖u s - S m (P m (u s))‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    dsimp only [E]
    gcongr
    exact ht.2
  refine ⟨?_, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  · rcases le_or_gt b a with hba | hab
    · simp [Ioo_eq_empty_of_le hba]
    -- `∫ ‖u - S m u_m‖² ≤ 2 (∫ ‖u - S m (P m u)‖² + ∫ ‖P m u - u_m‖²) ≤ 2 (r m + E m / α)`.
    refine squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ by positivity) (fun m ↦ ?_)
      (g := fun m ↦ 2 * (r m + E m / α)) (by simpa using ((hr.add (hE.div_const α)).const_mul 2))
    have hb := key m (right_mem_Icc.2 hab.le)
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hb
    have i₂ : Integrable (fun t ↦ ‖P m (u t) - uW m t‖ ^ 2) (volume.restrict (Ioo a b)) :=
      (((P m).comp_memLp' hu).sub (huW m)).integrable_norm_pow two_ne_zero
    have h2 : ∫ t in Ioo a b, ‖u t - S m (uW m t)‖ ^ 2 ≤ 2 * ((∫ t in Ioo a b,
        ‖u t - S m (P m (u t))‖ ^ 2) + ∫ t in Ioo a b, ‖P m (u t) - uW m t‖ ^ 2) := by
      rw [← integral_add (i₁ m) i₂, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
        (((i₁ m).add i₂).const_mul 2) (Eventually.of_forall fun t ↦ ?_)
      simpa only [← map_sub, LinearIsometry.norm_map, norm_sub_rev (uW m t)] using
        norm_sub_sq_le_two_mul (u t) (S m (uW m t)) (S m (P m (u t)))
    have hq : ∫ t in Ioo a b, ‖P m (u t) - uW m t‖ ^ 2 ≤ E m / α :=
      (le_div_iff₀ hα).2 (by nlinarith [sq_nonneg ‖Q m (w b) - wW m b‖])
    linarith
  filter_upwards [hE.eventually (gt_mem_nhds (pow_pos hε 2))] with m hm t ht
  rw [Pi.zero_apply, dist_zero_left]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((le_of_add_le_of_nonneg_left (key m ht) (mul_nonneg hα.le
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _))).trans_lt hm)

end TauCeti
