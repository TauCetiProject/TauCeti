/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
public import TauCeti.Analysis.Convex.Bregman
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The smooth Legendre transform

Let `η` be a real function on a real normed space `E` whose second derivative is positive definite
on a convex set `U`: `0 < D²η(u)(v, v)` for every `u ∈ U` and every `v ≠ 0`. Its derivative
`Dη : E → StrongDual ℝ E` is then strictly monotone on `U`, `(Dη(a) − Dη(b))(a − b) > 0` for
`a ≠ b`, because the slope `t ↦ Dη(b + t (a − b))(a − b)` has derivative
`D²η(a − b, a − b) > 0`; in particular `Dη` is injective on `U`. When `η` is differentiable on
`U`, its Bregman divergence `η a − η b − Dη(b)(a − b)` is positive for `a ≠ b`. If moreover `E` is
finite-dimensional, `U` is open and `η` is `C^{n+1}` with `n ≠ 0`, then each `D²η(u)` is
invertible, and by the inverse function theorem `Dη` is a `C^n` change of variables from `U` onto
the open set `Dη(U)` of the dual.

The **Legendre transform** of `η` on `U` is `η*(w) = w(u) − η(u)` for `w = Dη(u)`, `u ∈ U`
(`TauCeti.legendreTransformOn`). Under the hypotheses above it is the largest value of
`a ↦ w(a) − η(a)` on `U`, attained at `u`: the Legendre–Fenchel conjugate of the restriction of
`η` to `U`, evaluated at the slopes of `η`. Its calculus needs less: for `η` of class `C^{n+1}`,
`n ≠ 0`, on an open subset `U` of a Banach space, with `Dη` injective on `U` and every `D²η(u)`
invertible, `η*` is `C^{n+1}` on `Dη(U)`, its derivative at `Dη(u)` is `u` seen in the double dual,
`Dη*(Dη(u))(w) = w(u)`, and its second derivative there is `D²η(u)⁻¹`, positive definite when
`D²η(u)` is.

For a system of conservation laws with a strictly convex entropy `η`, the slopes `w = Dη(u)` are
the *entropy variables*. In them the system takes Godunov's symmetric form
`∂ₜ ∇η*(w) + Σⱼ ∂ⱼ ∇ψⱼ(w) = 0`, whose time potential is the Legendre transform `η*`.

## Main results

* `TauCeti.fderiv_sub_fderiv_apply_sub_pos`, `TauCeti.injOn_fderiv_of_fderiv_fderiv_pos`: the
  derivative is strictly monotone, hence injective, on `U`.
* `TauCeti.bregmanDiv_pos_of_fderiv_fderiv_pos`: the tangent hyperplanes lie strictly below the
  graph.
* `TauCeti.exists_openPartialHomeomorph_fderiv`: `Dη` is an open partial homeomorphism from `U`
  onto `Dη(U)` with `C^n` inverse.
* `TauCeti.legendreTransformOn_fderiv`, `TauCeti.isGreatest_legendreTransformOn`: the value of the
  Legendre transform at a slope, and its characterization as a maximum.
* `TauCeti.hasFDerivAt_legendreTransformOn`, `TauCeti.hasFDerivAt_fderiv_legendreTransformOn`,
  `TauCeti.fderiv_fderiv_legendreTransformOn_apply_self_pos`,
  `TauCeti.contDiffOn_legendreTransformOn`: the derivatives and regularity of `η*`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §26 (Theorem 26.5: the
  gradient of a convex function of Legendre type is a homeomorphism onto the interior of the domain
  of the conjugate, whose gradient is its inverse).
* S. K. Godunov, *An interesting class of quasilinear systems*, Dokl. Akad. Nauk SSSR 139 (1961).
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016,
  Chapter 3 (entropy variables and the symmetric form of Godunov and Mock).
-/

public section

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : E → ℝ} {U : Set E}

section Monotone

/-- Along the segment from `b` to `a` in a convex set on which the second derivative of `η` is
positive definite, the slope `t ↦ Dη(b + t (a − b))(a − b)` is strictly increasing on `[0, 1]`. -/
private theorem strictMonoOn_fderiv_add_smul_apply (hUc : Convex ℝ U)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {a b : E} (ha : a ∈ U)
    (hb : b ∈ U) (hab : a ≠ b) :
    StrictMonoOn (fun t : ℝ ↦ fderiv ℝ η (b + t • (a - b)) (a - b)) (Icc 0 1) := by
  have hv : a - b ≠ 0 := sub_ne_zero.2 hab
  set v := a - b
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ η (b + t • v) v)
        (fderiv ℝ (fderiv ℝ η) (b + t • v) v v) t := by
    intro t ht
    have hmem : b + t • v ∈ U := hUc.add_smul_sub_mem hb ha ht
    -- `Dη` is differentiable along the segment: otherwise its derivative there would be `0`.
    have hdiff : DifferentiableAt ℝ (fderiv ℝ η) (b + t • v) := by
      by_contra h
      have h' := hpos _ hmem v hv
      rw [fderiv_zero_of_not_differentiableAt h] at h'
      simp at h'
    have hline : HasDerivAt (fun t : ℝ ↦ b + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add b
    have h := (hdiff.hasFDerivAt.comp_hasDerivAt t hline).clm_apply (hasDerivAt_const t v)
    simp only [Function.comp_apply, map_zero, add_zero] at h
    exact h
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
  exact hpos _ (hUc.add_smul_sub_mem hb ha (interior_subset ht)) _ hv

/-- **The derivative is strictly monotone** on a convex set on which the second derivative is
positive definite: `(Dη(a) − Dη(b))(a − b) > 0` for distinct `a, b ∈ U`. No differentiability of
`η` itself is assumed. -/
theorem fderiv_sub_fderiv_apply_sub_pos (hUc : Convex ℝ U)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {a b : E} (ha : a ∈ U)
    (hb : b ∈ U) (hab : a ≠ b) : 0 < (fderiv ℝ η a - fderiv ℝ η b) (a - b) := by
  have h := strictMonoOn_fderiv_add_smul_apply hUc hpos ha hb hab
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simpa using h

/-- On a convex set on which the second derivative of `η` is positive definite, the derivative
`Dη` is injective. -/
theorem injOn_fderiv_of_fderiv_fderiv_pos (hUc : Convex ℝ U)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) :
    InjOn (fderiv ℝ η) U := by
  intro a ha b hb h
  by_contra hab
  simpa [h] using fderiv_sub_fderiv_apply_sub_pos hUc hpos ha hb hab

/-- **The tangent hyperplanes lie strictly below the graph.** If `η` is differentiable on a convex
set `U` on which its second derivative is positive definite, its Bregman divergence
`η a − η b − Dη(b)(a − b)` is positive for distinct `a, b ∈ U`. -/
theorem bregmanDiv_pos_of_fderiv_fderiv_pos (hUc : Convex ℝ U)
    (hd : ∀ u ∈ U, DifferentiableAt ℝ η u)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {a b : E} (ha : a ∈ U)
    (hb : b ∈ U) (hab : a ≠ b) : 0 < bregmanDiv η a b := by
  -- `φ t = η (b + t (a − b)) − t Dη(b)(a − b)` has derivative
  -- `Dη(b + t (a − b))(a − b) − Dη(b)(a − b)`, positive for `t ∈ (0, 1]`.
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ η (b + t • (a - b)) - t * fderiv ℝ η b (a - b))
        (fderiv ℝ η (b + t • (a - b)) (a - b) - fderiv ℝ η b (a - b)) t := by
    intro t ht
    have hline : HasDerivAt (fun t : ℝ ↦ b + t • (a - b)) (a - b) t := by
      simpa using ((hasDerivAt_id t).smul_const (a - b)).const_add b
    have h := ((hd _ (hUc.add_smul_sub_mem hb ha ht)).hasFDerivAt.comp_hasDerivAt t
      hline).sub ((hasDerivAt_id t).mul_const (fderiv ℝ η b (a - b)))
    simp only [id_eq, one_mul] at h
    exact h
  have hmono := strictMonoOn_fderiv_add_smul_apply hUc hpos ha hb hab
  have hstrict : StrictMonoOn (fun t : ℝ ↦ η (b + t • (a - b)) - t * fderiv ℝ η b (a - b))
      (Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    simpa [sub_pos] using hmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
  have h := hstrict (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, add_sub_cancel, one_mul] at h
  rw [bregmanDiv_def]
  linarith

end Monotone

section Inverse

/-- **The derivative of a strictly convex function is a change of variables.** If `η` is
`C^{n+1}`, `n ≠ 0`, on a convex open subset `U` of a finite-dimensional space, with positive
definite second derivative, then `Dη` is an open partial homeomorphism from `U` onto the open set
`Dη(U)`, with `C^n` inverse. -/
theorem exists_openPartialHomeomorph_fderiv [FiniteDimensional ℝ E] {n : WithTop ℕ∞}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hη : ContDiffOn ℝ (n + 1) η U) (hn : n ≠ 0)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) :
    ∃ e : OpenPartialHomeomorph E (StrongDual ℝ E), ⇑e = fderiv ℝ η ∧ e.source = U ∧
      ContDiffOn ℝ n e.symm e.target :=
  (hη.fderiv_of_isOpen hU le_rfl).exists_openPartialHomeomorph_source_eq hn hU
    (injOn_fderiv_of_fderiv_fderiv_pos hUc hpos)
    fun u hu ↦ ContinuousLinearMap.isInvertible_of_pos (hpos u hu)

end Inverse

section Legendre

/-- The **Legendre transform** of `η` on `U`: at a slope `w = Dη(u)` with `u ∈ U`, it is
`w(u) − η(u)`, where `u` is recovered as `invFunOn (fderiv ℝ η) U w`. Off the set of slopes
`Dη(U)` its value carries no meaning. When `η` is differentiable and has positive definite second
derivative on a convex set `U`, this is the largest value of `a ↦ w(a) − η(a)` on `U`
(`TauCeti.isGreatest_legendreTransformOn`). -/
def legendreTransformOn (η : E → ℝ) (U : Set E) (w : StrongDual ℝ E) : ℝ :=
  w (invFunOn (fderiv ℝ η) U w) - η (invFunOn (fderiv ℝ η) U w)

theorem legendreTransformOn_def (η : E → ℝ) (U : Set E) (w : StrongDual ℝ E) :
    legendreTransformOn η U w =
      w (invFunOn (fderiv ℝ η) U w) - η (invFunOn (fderiv ℝ η) U w) :=
  (rfl)

/-- The Legendre transform at the slope `Dη(u)` is `Dη(u)(u) − η(u)`, when `Dη` is injective on
`U`. -/
theorem legendreTransformOn_fderiv (hinj : InjOn (fderiv ℝ η) U) {u : E} (hu : u ∈ U) :
    legendreTransformOn η U (fderiv ℝ η u) = fderiv ℝ η u u - η u := by
  rw [legendreTransformOn_def, hinj.leftInvOn_invFunOn hu]

/-- **The Legendre transform is a maximum.** If `η` is differentiable on a convex set `U` on which
its second derivative is positive definite, then at the slope `Dη(b)`, `b ∈ U`, the Legendre
transform is the largest value of `a ↦ Dη(b)(a) − η(a)` on `U`. -/
theorem isGreatest_legendreTransformOn (hUc : Convex ℝ U) (hd : ∀ u ∈ U, DifferentiableAt ℝ η u)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {b : E} (hb : b ∈ U) :
    IsGreatest ((fun a ↦ fderiv ℝ η b a - η a) '' U) (legendreTransformOn η U (fderiv ℝ η b)) := by
  rw [legendreTransformOn_fderiv (injOn_fderiv_of_fderiv_fderiv_pos hUc hpos) hb]
  refine ⟨mem_image_of_mem _ hb, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rcases eq_or_ne a b with rfl | hab
  · exact le_rfl
  have h := bregmanDiv_pos_of_fderiv_fderiv_pos hUc hd hpos ha hb hab
  rw [bregmanDiv_def, map_sub] at h
  dsimp only
  linarith

variable [CompleteSpace E]

/-- **The derivative of the Legendre transform inverts `Dη`.** Let `η` be `C²` on an open set `U`
of a Banach space, with `Dη` injective on `U` and `D²η` invertible at every point of `U`. At the
slope `Dη(u)`, the derivative of the Legendre transform is `u`, seen in the double dual:
`Dη*(Dη(u))(w) = w(u)`. -/
theorem hasFDerivAt_legendreTransformOn (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible)
    {u : E} (hu : u ∈ U) :
    HasFDerivAt (legendreTransformOn η U) (ContinuousLinearMap.apply ℝ ℝ u) (fderiv ℝ η u) := by
  have hgu : invFunOn (fderiv ℝ η) U (fderiv ℝ η u) = u := hinj.leftInvOn_invFunOn hu
  have hg := ((hη.fderiv_of_isOpen hU (by norm_num)).hasStrictFDerivAt_invFunOn one_ne_zero hU
    hinj hinv hu).hasFDerivAt
  have hηu : HasFDerivAt η (fderiv ℝ η u) (invFunOn (fderiv ℝ η) U (fderiv ℝ η u)) := by
    rw [hgu]
    exact ((hη.contDiffAt (hU.mem_nhds hu)).differentiableAt two_ne_zero).hasFDerivAt
  have h := ((hasFDerivAt_id (fderiv ℝ η u)).clm_apply hg).sub (hηu.comp _ hg)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  · ext w'
    simp [hgu]
  · exact legendreTransformOn_def η U w

/-- At the slope `Dη(u)`, the derivative of the Legendre transform is `u`, seen in the double
dual. -/
theorem fderiv_legendreTransformOn (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible)
    {u : E} (hu : u ∈ U) :
    fderiv ℝ (legendreTransformOn η U) (fderiv ℝ η u) = ContinuousLinearMap.apply ℝ ℝ u :=
  (hasFDerivAt_legendreTransformOn hU hη hinj hinv hu).fderiv

/-- On the set of slopes, the derivative of the Legendre transform is the inverse of `Dη`, seen in
the double dual. -/
theorem eqOn_fderiv_legendreTransformOn (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    EqOn (fderiv ℝ (legendreTransformOn η U))
      (fun w ↦ ContinuousLinearMap.apply ℝ ℝ (invFunOn (fderiv ℝ η) U w)) (fderiv ℝ η '' U) := by
  rintro _ ⟨u, hu, rfl⟩
  simp only [fderiv_legendreTransformOn hU hη hinj hinv hu, hinj.leftInvOn_invFunOn hu]

/-- **The second derivative of the Legendre transform is the inverse of the second derivative of
`η`.** At the slope `Dη(u)`, the derivative of `Dη*` is `D²η(u)⁻¹`, followed by the inclusion of
`E` in its double dual. -/
theorem hasFDerivAt_fderiv_legendreTransformOn (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible)
    {u : E} (hu : u ∈ U) :
    HasFDerivAt (fderiv ℝ (legendreTransformOn η U))
      ((ContinuousLinearMap.apply ℝ ℝ).comp (fderiv ℝ (fderiv ℝ η) u).inverse)
      (fderiv ℝ η u) := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ η) U := hη.fderiv_of_isOpen hU (by norm_num)
  have hW := hD.isOpen_image_of_isInvertible one_ne_zero hU hinv
  refine ((ContinuousLinearMap.apply ℝ ℝ).hasFDerivAt.comp _
    (hD.hasStrictFDerivAt_invFunOn one_ne_zero hU hinj hinv hu).hasFDerivAt).congr_of_eventuallyEq
    ?_
  exact eventually_of_mem (hW.mem_nhds (mem_image_of_mem _ hu))
    (eqOn_fderiv_legendreTransformOn hU hη hinj hinv)

/-- **The Legendre transform is strictly convex on the slopes**: if the second derivative of `η` is
positive definite at `u`, so is that of the Legendre transform at `Dη(u)`. -/
theorem fderiv_fderiv_legendreTransformOn_apply_self_pos (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) (hinj : InjOn (fderiv ℝ η) U)
    (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible) {u : E} (hu : u ∈ U)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {w : StrongDual ℝ E} (hw : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (legendreTransformOn η U)) (fderiv ℝ η u) w w := by
  rw [(hasFDerivAt_fderiv_legendreTransformOn hU hη hinj hinv hu).fderiv]
  obtain ⟨H, hH⟩ := hinv u hu
  have h := hpos (H.symm w) (by simpa using hw)
  rw [← hH] at h
  rw [← hH, ContinuousLinearMap.inverse_equiv]
  simpa using h

/-- **The Legendre transform is as smooth as `η`.** Let `η` be `C^{n+1}`, `n ≠ 0`, on an open set
`U` of a Banach space, with `Dη` injective on `U` and `D²η` invertible at every point of `U`. Then
its Legendre transform is `C^{n+1}` on the open set of slopes `Dη(U)`. -/
theorem contDiffOn_legendreTransformOn {n : WithTop ℕ∞} (hU : IsOpen U)
    (hη : ContDiffOn ℝ (n + 1) η U) (hn : n ≠ 0) (hinj : InjOn (fderiv ℝ η) U)
    (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    ContDiffOn ℝ (n + 1) (legendreTransformOn η U) (fderiv ℝ η '' U) := by
  have h2 : (2 : WithTop ℕ∞) ≤ n + 1 := by
    rw [← one_add_one_eq_two]
    gcongr
    exact ENat.one_le_iff_ne_zero_withTop.2 hn
  have hη2 : ContDiffOn ℝ 2 η U := hη.of_le h2
  have hD : ContDiffOn ℝ n (fderiv ℝ η) U := hη.fderiv_of_isOpen hU le_rfl
  have hW := hD.isOpen_image_of_isInvertible hn hU hinv
  have hg := hD.contDiffOn_invFunOn hn hU hinj hinv
  have hincl : ContDiffOn ℝ n
      (fun w ↦ ContinuousLinearMap.apply ℝ ℝ (invFunOn (fderiv ℝ η) U w)) (fderiv ℝ η '' U) := by
    have hA : ContDiff ℝ n fun x : E ↦ (ContinuousLinearMap.apply ℝ ℝ x : StrongDual ℝ E →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact hA.comp_contDiffOn hg
  have hfD : ContDiffOn ℝ n (fderiv ℝ (legendreTransformOn η U)) (fderiv ℝ η '' U) :=
    hincl.congr (eqOn_fderiv_legendreTransformOn hU hη2 hinj hinv)
  rcases eq_or_ne n ω with rfl | hω
  · -- In the analytic case `ω + 1 = ω`, and the formula `η*(w) = w(g w) − η(g w)` suffices.
    have hmaps : MapsTo (invFunOn (fderiv ℝ η) U) (fderiv ℝ η '' U) U := by
      rintro _ ⟨u, hu, rfl⟩
      exact invFunOn_apply_mem hu
    have h : ContDiffOn ℝ ω (legendreTransformOn η U) (fderiv ℝ η '' U) :=
      ((contDiffOn_id.clm_apply hg).sub ((hη.of_le le_self_add).comp hg hmaps)).congr
        fun w _ ↦ legendreTransformOn_def η U w
    simpa using h
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hW).2 ⟨?_, fun h ↦ absurd h hω, hfD⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hasFDerivAt_legendreTransformOn hU hη2 hinj hinv hu).differentiableAt
    |>.differentiableWithinAt

end Legendre

end TauCeti
