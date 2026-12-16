/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Convex.Bregman
import TauCeti.Analysis.Convex.SecondDeriv
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The smooth Legendre transform

Let `η` be a real function on a real normed space `E` whose second derivative is positive definite
on a convex set `U`: `0 < D²η(u)(v, v)` for every `u ∈ U` and every `v ≠ 0`. Its derivative
`Dη : E → StrongDual ℝ E` is then strictly monotone, hence injective, on `U`
(`TauCeti.injOn_fderiv_of_fderiv_fderiv_pos`), and when `η` is differentiable on `U`, its Bregman
divergence `η a − η b − Dη(b)(a − b)` is positive for `a ≠ b`
(`TauCeti.bregmanDiv_pos_of_fderiv_fderiv_pos`). If moreover `E` is finite-dimensional, `U` is open
and `η` is `C^{n+1}` with `n ≠ 0`, then each `D²η(u)` is invertible, and by the inverse function
theorem `Dη` is a `C^n` change of variables from `U` onto the open set `Dη(U)` of the dual.

The **Legendre transform** of `η` on `U` is `η*(w) = w(u) − η(u)` for `w = Dη(u)`, `u ∈ U`
(`TauCeti.legendreTransformOn`). Under the hypotheses above it is the largest value of
`a ↦ w(a) − η(a)` on `U`, attained at `u`: the Legendre–Fenchel conjugate
(`TauCeti.fenchelConjugate`) of the restriction of `η` to `U`, evaluated at the slopes of `η`. Its
calculus needs less: for `η` of class `C^{n+1}`, `n ≠ 0`, on an open subset `U` of a Banach space,
with `Dη` injective on `U` and every `D²η(u)` invertible, `η*` is `C^{n+1}` on `Dη(U)`, its
derivative at `Dη(u)` is `u` seen in the double dual, `Dη*(Dη(u))(w) = w(u)`, and its second
derivative there is `D²η(u)⁻¹`, positive definite when `D²η(u)` is. The first derivative at `Dη(u)`
only needs `η` to be `C²` near `u`, `Dη` injective near `u` and `D²η(u)` invertible.

For a system of conservation laws with a strictly convex entropy `η`, the slopes `w = Dη(u)` are
the *entropy variables*. In them the system takes Godunov's symmetric form
`∂ₜ ∇η*(w) + Σⱼ ∂ⱼ ∇ψⱼ(w) = 0`, whose time potential is the Legendre transform `η*`.

## Main results

* `TauCeti.exists_openPartialHomeomorph_fderiv`: `Dη` is an open partial homeomorphism from `U`
  onto `Dη(U)` with `C^n` inverse.
* `TauCeti.legendreTransformOn_fderiv`, `TauCeti.isGreatest_legendreTransformOn`: the value of the
  Legendre transform at a slope, and its characterization as a maximum.
* `TauCeti.legendreTransformOn_fderiv_eq_fenchelConjugate`: at a slope, the Legendre transform is
  the Legendre–Fenchel conjugate of `η` restricted to `U`.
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

/-- **The Legendre transform is the Legendre–Fenchel conjugate** of the restriction of `η` to `U`,
extended by `⊤` off `U`, at the slope `Dη(b)`, `b ∈ U`, when `η` is differentiable on a convex set
`U` on which its second derivative is positive definite. -/
theorem legendreTransformOn_fderiv_eq_fenchelConjugate [DecidablePred (· ∈ U)] (hUc : Convex ℝ U)
    (hd : ∀ u ∈ U, DifferentiableAt ℝ η u)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {b : E} (hb : b ∈ U) :
    (legendreTransformOn η U (fderiv ℝ η b) : EReal) =
      fenchelConjugate (topDualPairing ℝ E).flip (fun a ↦ if a ∈ U then (η a : EReal) else ⊤)
        (fderiv ℝ η b) := by
  have h := isGreatest_legendreTransformOn hUc hd hpos hb
  rw [legendreTransformOn_fderiv (injOn_fderiv_of_fderiv_fderiv_pos hUc hpos) hb] at h ⊢
  refine le_antisymm ?_ (fenchelConjugate_le (topDualPairing ℝ E).flip
    (f := fun a ↦ if a ∈ U then (η a : EReal) else ⊤) fun a ↦ ?_)
  · simpa [hb] using sub_le_fenchelConjugate (topDualPairing ℝ E).flip
      (fun a ↦ if a ∈ U then (η a : EReal) else ⊤) b (fderiv ℝ η b)
  · by_cases ha : a ∈ U
    · simp only [ha, ite_true]
      exact_mod_cast h.2 (mem_image_of_mem _ ha)
    · simp [ha]

variable [CompleteSpace E]

/-- **The derivative of the Legendre transform inverts `Dη`.** Let `η` be `C²` near a point `u` of
a Banach space, with `Dη` injective on a neighbourhood `U` of `u` and `D²η(u)` invertible. At the
slope `Dη(u)`, the derivative of the Legendre transform is `u`, seen in the double dual:
`Dη*(Dη(u))(w) = w(u)`. -/
theorem hasFDerivAt_legendreTransformOn {u : E} (hU : U ∈ 𝓝 u) (hη : ContDiffAt ℝ 2 η u)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    HasFDerivAt (legendreTransformOn η U) (ContinuousLinearMap.apply ℝ ℝ u) (fderiv ℝ η u) := by
  have hgu : invFunOn (fderiv ℝ η) U (fderiv ℝ η u) = u :=
    hinj.leftInvOn_invFunOn (mem_of_mem_nhds hU)
  obtain ⟨L, hL⟩ := hinv
  have hD : HasStrictFDerivAt (fderiv ℝ η) (L : E →L[ℝ] StrongDual ℝ E) u := by
    rw [hL]
    exact (hη.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt_fderiv one_ne_zero
  have hg := (hD.hasStrictFDerivAt_invFunOn hU hinj).hasFDerivAt
  have hηu : HasFDerivAt η (fderiv ℝ η u) (invFunOn (fderiv ℝ η) U (fderiv ℝ η u)) := by
    rw [hgu]
    exact (hη.differentiableAt two_ne_zero).hasFDerivAt
  have h := ((hasFDerivAt_id (fderiv ℝ η u)).clm_apply hg).sub (hηu.comp _ hg)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  · ext w'
    simp [hgu]
  · exact legendreTransformOn_def η U w

/-- At the slope `Dη(u)`, the derivative of the Legendre transform is `u`, seen in the double
dual. -/
theorem fderiv_legendreTransformOn {u : E} (hU : U ∈ 𝓝 u) (hη : ContDiffAt ℝ 2 η u)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    fderiv ℝ (legendreTransformOn η U) (fderiv ℝ η u) = ContinuousLinearMap.apply ℝ ℝ u :=
  (hasFDerivAt_legendreTransformOn hU hη hinj hinv).fderiv

/-- On the set of slopes, the derivative of the Legendre transform is the inverse of `Dη`, seen in
the double dual. -/
theorem eqOn_fderiv_legendreTransformOn (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    EqOn (fderiv ℝ (legendreTransformOn η U))
      (fun w ↦ ContinuousLinearMap.apply ℝ ℝ (invFunOn (fderiv ℝ η) U w)) (fderiv ℝ η '' U) := by
  rintro _ ⟨u, hu, rfl⟩
  simp only [fderiv_legendreTransformOn (hU.mem_nhds hu) (hη.contDiffAt (hU.mem_nhds hu)) hinj
    (hinv u hu), hinj.leftInvOn_invFunOn hu]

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
  obtain ⟨L, hL⟩ := hinv u hu
  have hDu : HasStrictFDerivAt (fderiv ℝ η) (L : E →L[ℝ] StrongDual ℝ E) u := by
    rw [hL]
    exact (hD.contDiffAt (hU.mem_nhds hu)).hasStrictFDerivAt_fderiv one_ne_zero
  rw [← hL, ContinuousLinearMap.inverse_equiv]
  refine ((ContinuousLinearMap.apply ℝ ℝ).hasFDerivAt.comp _
    (hDu.hasStrictFDerivAt_invFunOn (hU.mem_nhds hu) hinj).hasFDerivAt).congr_of_eventuallyEq ?_
  exact eventually_of_mem (hW.mem_nhds (mem_image_of_mem _ hu))
    (eqOn_fderiv_legendreTransformOn hU hη hinj hinv)

/-- **The second derivative of the Legendre transform is positive definite at `Dη(u)`** when that
of `η` is at `u`. -/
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
  exact (hasFDerivAt_legendreTransformOn (hU.mem_nhds hu) (hη2.contDiffAt (hU.mem_nhds hu)) hinj
    (hinv u hu)).differentiableAt.differentiableWithinAt

end Legendre

end TauCeti
