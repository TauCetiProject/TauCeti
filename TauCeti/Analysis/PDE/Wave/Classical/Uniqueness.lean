/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Classical.Forced
import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.SymmetricHyperbolic.FinitePropagation
import TauCeti.Analysis.PDE.SymmetricHyperbolic.WaveSystem
import TauCeti.Analysis.PDE.Wave.Operator

/-!
# Uniqueness of classical solutions of the wave equation

On a finite-dimensional real inner product space `E`, consider the Cauchy problem

`∂ₜ²u = Δu + G`, `u(0) = f`, `∂ₜu(0) = g`.

This file proves that a classical solution, that is a `C²` function satisfying the equation at every
point, is determined by its data and its forcing, and that for Schwartz data `f, g` and forcing `G`
continuous in time with values in the Schwartz space it is the solution
`TauCeti.waveSolution f g + TauCeti.waveForcedSolution G` given by the Fourier transform and
Duhamel's formula. Nothing is assumed about the size of the solution at infinity: it need not be
bounded, nor belong to `L²` at any time, as it must for the uniqueness theorems for strong and weak
solutions in `TauCeti.Analysis.PDE.Wave.Energy` and `TauCeti.Analysis.PDE.Wave.Uniqueness`. In one
space dimension, d'Alembert's formula gives such a uniqueness theorem directly
(`TauCeti.PDE.eq_of_deriv_deriv_eq_add_of_eq_initial`).

* **Uniqueness.** Two `C²` solutions with the same forcing and the same Cauchy data agree, on a
  closed slab `[0, T] × E` (`TauCeti.eq_of_deriv_deriv_eq_laplacian_add_of_mem_Icc`) and on
  `ℝ × E` (`TauCeti.eq_of_deriv_deriv_eq_laplacian_add`). The forcing is an arbitrary function.
* **Agreement with Duhamel's formula.** A `C²` solution with Schwartz data and forcing is
  `waveSolution f g + waveForcedSolution G`, on `[0, T] × E`
  (`TauCeti.eq_waveSolution_add_waveForcedSolution_of_mem_Icc`) and on `ℝ × E`
  (`TauCeti.eq_waveSolution_add_waveForcedSolution`). For the free equation it is `waveSolution f g`
  (`TauCeti.eq_waveSolution`).
* **Well-posedness.** The Cauchy problem with Schwartz data and forcing has exactly one `C²`
  solution on `ℝ × E` (`TauCeti.existsUnique_contDiff_deriv_deriv_eq_laplacian_add`).
* **Agreement with the `L²` solution.** At every time a `C²` solution with Schwartz data and forcing
  represents Duhamel's `L²` solution `TauCeti.waveDuhamelSolution`
  (`TauCeti.ae_eq_waveDuhamelSolution_of_mem_Icc`), so the `L²` estimates and the Strichartz
  estimates for that solution hold for it.

## The argument

The space-time gradient of a scalar solution solves a symmetric hyperbolic system with propagation
speed `1` (`TauCeti.SymmetricHyperbolic.isClassicalSolution_waveSystem`), and the local energy
inequality on backward cones shows that it vanishes when the forcing and the initial gradient do
(`TauCeti.SymmetricHyperbolic.LinearSystem.IsClassicalSolution.eq_zero_of_dist_lt`). Since every
point lies in a backward cone with bounded base, no condition at infinity is needed. Solutions with
values in a normed space are tested against continuous linear functionals, and negative times are
reached by reflecting time.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.4.3 (energy methods for the
  wave equation: uniqueness and domain of dependence).
* F. John, *Partial Differential Equations* (1982), Ch. 5, §3(a).
-/

public section

open Function MeasureTheory Set
open scoped Laplacian SchwartzMap ContDiff

namespace TauCeti

/-! ### Uniqueness -/

section Uniqueness

open SymmetricHyperbolic

/-- Scalar solutions of the free equation on `ℝⁿ` with zero data vanish. -/
private theorem eq_zero_of_deriv_deriv_eq_laplacian {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ} (hT : 0 < T)
    (hw : ContDiffOn ℝ 2 (uncurry w) (Icc 0 T ×ˢ univ))
    (hwave : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t = Δ (w t) x)
    (h0 : ∀ x, w 0 x = 0) (h1 : ∀ x, derivWithin (fun s ↦ w s x) (Icc 0 T) 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) : w t x = 0 := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ univ
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) (y : EuclideanSpace ℝ (Fin n)) :
      HasFDerivWithinAt (uncurry w) (fderivWithin ℝ (uncurry w) S (s, y)) S (s, y) :=
    (hw.differentiableOn two_ne_zero (s, y) ⟨hs, mem_univ y⟩).hasFDerivWithinAt
  -- The time derivative is the first component of the space-time gradient.
  have hdt (s : ℝ) (hs : s ∈ Icc 0 T) (y : EuclideanSpace ℝ (Fin n)) :
      HasDerivWithinAt (fun r ↦ w r y) (fderivWithin ℝ (uncurry w) S (s, y) (1, 0))
        (Icc 0 T) s := by
    have hmaps : MapsTo (fun r ↦ (r, y)) (Icc 0 T) S := fun _ hr ↦ ⟨hr, mem_univ y⟩
    exact (hd s hs y).comp_hasDerivWithinAt s (hasDerivAt_prodMk_left s y).hasDerivWithinAt hmaps
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  -- The initial gradient vanishes, so the gradient vanishes on the slab.
  have hinit (y v : EuclideanSpace ℝ (Fin n)) : fderivWithin ℝ (uncurry w) S (0, y) (0, v) = 0 := by
    have h := hasFDerivAt_timeSlice_of_differentiableWithinAt h0T (mem_univ y) isOpen_univ
      (hw.differentiableOn two_ne_zero (0, y) ⟨h0T, mem_univ y⟩)
    have hz : (fun z ↦ uncurry w ((0 : ℝ), z)) = fun _ ↦ 0 := funext h0
    rw [hz] at h
    exact (congrArg (· v) (h.unique (hasFDerivAt_const (0 : ℝ) y)) :)
  have hU := isClassicalSolution_waveSystem (G := 0) hT hw (by simpa using hwave)
  have hzero (s : ℝ) (hs : s ∈ Icc 0 T) : fderivWithin ℝ (uncurry w) S (s, x) (1, 0) = 0 := by
    have h := hU.eq_zero_of_dist_lt (x₀ := x) (R := T + 1) isSymmetricHyperbolic_waveSystem
      (by simpa using contDiff_const) (fun j ↦ by simpa only [waveSystem_A] using contDiff_const)
      (by simpa using continuous_const) isPropagationSpeed_waveSystem (fun y _ ↦ ?_)
      (fun _ _ _ _ ↦ ?_) hs (x := x) (by rw [dist_self]; linarith [hs.2])
    · simpa using congrFun h 0
    · ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using ((hdt 0 h0T y).derivWithin (uniqueDiffOn_Icc hT 0 h0T)).symm.trans (h1 y)
      · simpa using hinit y _
    · ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  -- So `w` is constant in time.
  rw [← h0 x]
  refine constant_of_derivWithin_zero (fun s hs ↦ (hdt s hs x).differentiableWithinAt)
    (fun s hs ↦ ?_) t ht
  have hs' := Ico_subset_Icc_self hs
  rw [(hdt s hs' x).derivWithin (uniqueDiffOn_Icc hT s hs'), hzero s hs']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Uniqueness for the Cauchy problem on a slab.** Let `u` and `v` be `C²` on `[0, T] × E` and
satisfy `∂ₜ²u = Δu + G` and `∂ₜ²v = Δv + G` at the times `0 < t < T`, with the same initial
displacement and the same initial velocity. Then `u = v` on `[0, T] × E`. No growth condition at
infinity and no regularity of the forcing `G` is assumed. -/
theorem eq_of_deriv_deriv_eq_laplacian_add_of_mem_Icc {u v G : ℝ → E → F} {T : ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Icc 0 T ×ˢ univ))
    (hv : ContDiffOn ℝ 2 (uncurry v) (Icc 0 T ×ˢ univ))
    (hwu : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x + G t x)
    (hwv : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t = Δ (v t) x + G t x)
    (h0 : ∀ x, u 0 x = v 0 x)
    (h1 : ∀ x, derivWithin (fun s ↦ u s x) (Icc 0 T) 0 = derivWithin (fun s ↦ v s x) (Icc 0 T) 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : E) : u t x = v t x := by
  obtain rfl | hT := (ht.1.trans ht.2).eq_or_lt
  · rw [le_antisymm ht.2 ht.1, h0]
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  -- Test the difference against `ℓ` and use Euclidean coordinates on `E`.
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hslab (s : ℝ) (hs : s ∈ Ioo 0 T) (y : E) : (Icc 0 T ×ˢ univ : Set (ℝ × E)) ∈ nhds (s, y) :=
    prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem
  have hspace {z : ℝ → E → F} (hz : ContDiffOn ℝ 2 (uncurry z) (Icc 0 T ×ˢ univ)) (s : ℝ)
      (hs : s ∈ Ioo 0 T) (y : E) : ContDiffAt ℝ 2 (z s) y :=
    (hz.contDiffAt (hslab s hs y)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have htime {z : ℝ → E → F} (hz : ContDiffOn ℝ 2 (uncurry z) (Icc 0 T ×ˢ univ)) (s : ℝ)
      (hs : s ∈ Ioo 0 T) (y : E) : ContDiffAt ℝ 2 (fun r ↦ z r y) s :=
    (hz.contDiffAt (hslab s hs y)).comp s (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff {z : ℝ → E → F} (hz : ContDiffOn ℝ 2 (uncurry z) (Icc 0 T ×ˢ univ)) (y : E) :
      DifferentiableWithinAt ℝ (fun r ↦ z r y) (Icc 0 T) 0 :=
    (hz.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ hr ↦ ⟨hr, mem_univ y⟩).differentiableOn two_ne_zero 0 h0T
  have key := eq_zero_of_deriv_deriv_eq_laplacian (w := fun s y ↦ ℓ (u s (e y) - v s (e y))) hT
    ?_ (fun s hs y ↦ ?_) (fun y ↦ by simp [h0]) (fun y ↦ ?_) ht (e.symm x)
  · simpa [sub_eq_zero] using key
  · exact ℓ.contDiff.comp_contDiffOn ((hu.sub hv).comp
      (contDiff_fst.prodMk (e.toContinuousLinearEquiv.contDiff.comp contDiff_snd)).contDiffOn
      fun p hp ↦ ⟨hp.1, mem_univ _⟩)
  · have hlap : Δ (fun y ↦ ℓ (u s (e y) - v s (e y))) y = ℓ (Δ (u s) (e y) - Δ (v s) (e y)) := by
      have h := ContDiffAt.laplacian_CLM_comp_left (f := u s - v s) (l := ℓ)
        ((hspace hu s hs (e y)).sub (hspace hv s hs (e y)))
      rw [comp_apply, (hspace hu s hs (e y)).laplacian_sub (hspace hv s hs (e y))] at h
      rw [← h]
      exact congrFun (laplacian_comp_linearIsometryEquiv_right e (ℓ ∘ (u s - v s))) y
    have hdd : deriv (fun s ↦ deriv (fun r ↦ ℓ (u r (e y) - v r (e y))) s) s =
        ℓ (deriv (fun s ↦ deriv (fun r ↦ u r (e y)) s) s -
          deriv (fun s ↦ deriv (fun r ↦ v r (e y)) s) s) := by
      have h := ContDiffAt.laplacian_CLM_comp_left
        (f := (fun r ↦ u r (e y)) - fun r ↦ v r (e y)) (l := ℓ)
        ((htime hu s hs (e y)).sub (htime hv s hs (e y)))
      rw [comp_apply, (htime hu s hs (e y)).laplacian_sub (htime hv s hs (e y))] at h
      simp only [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
        iteratedDeriv_zero] at h
      exact h
    rw [hlap, hdd, hwu s hs, hwv s hs, add_sub_add_right_eq_sub]
  · have h := ℓ.hasFDerivAt.comp_hasDerivWithinAt 0
      ((hdiff hu (e y)).hasDerivWithinAt.sub (hdiff hv (e y)).hasDerivWithinAt)
    rw [h1, sub_self, map_zero] at h
    exact h.derivWithin (uniqueDiffOn_Icc hT 0 h0T)

/-- **Uniqueness for the Cauchy problem.** Two `C²` solutions of `∂ₜ²u = Δu + G` on `ℝ × E` with the
same initial displacement and the same initial velocity are equal. No growth condition at infinity
and no regularity of the forcing `G` is assumed. -/
theorem eq_of_deriv_deriv_eq_laplacian_add {u v G : ℝ → E → F} (hu : ContDiff ℝ 2 (uncurry u))
    (hv : ContDiff ℝ 2 (uncurry v))
    (hwu : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x + G t x)
    (hwv : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t = Δ (v t) x + G t x)
    (h0 : u 0 = v 0) (h1 : ∀ x, deriv (fun s ↦ u s x) 0 = deriv (fun s ↦ v s x) 0) : u = v := by
  have hdiff {z : ℝ → E → F} (hz : ContDiff ℝ 2 (uncurry z)) (x : E) :
      Differentiable ℝ fun s ↦ z s x :=
    (hz.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero
  -- Nonnegative times.
  have hpos {u v G : ℝ → E → F} (hu : ContDiff ℝ 2 (uncurry u)) (hv : ContDiff ℝ 2 (uncurry v))
      (hwu : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x + G t x)
      (hwv : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t = Δ (v t) x + G t x)
      (h0 : u 0 = v 0) (h1 : ∀ x, deriv (fun s ↦ u s x) 0 = deriv (fun s ↦ v s x) 0) {t : ℝ}
      (ht : 0 ≤ t) (x : E) : u t x = v t x := by
    obtain rfl | ht := ht.eq_or_lt
    · rw [h0]
    have hmem : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht.le
    refine eq_of_deriv_deriv_eq_laplacian_add_of_mem_Icc hu.contDiffOn hv.contDiffOn
      (fun s _ ↦ hwu s) (fun s _ ↦ hwv s) (congrFun h0) (fun y ↦ ?_) (right_mem_Icc.2 ht.le) x
    rw [(hdiff hu y 0).derivWithin (uniqueDiffOn_Icc ht 0 hmem),
      (hdiff hv y 0).derivWithin (uniqueDiffOn_Icc ht 0 hmem), h1]
  funext t x
  obtain ht | ht := le_total 0 t
  · exact hpos hu hv hwu hwv h0 h1 ht x
  -- Negative times, by the reflection `t ↦ -t`.
  have hrefl {z : ℝ → E → F} (hz : ContDiff ℝ 2 (uncurry z)) :
      ContDiff ℝ 2 (uncurry fun s ↦ z (-s)) :=
    hz.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hwave {z : ℝ → E → F}
      (hwz : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ z r x) s) t = Δ (z t) x + G t x) (s : ℝ) (y : E) :
      deriv (fun s ↦ deriv (fun r ↦ z (-r) y) s) s = Δ (z (-s)) y + G (-s) y := by
    have h := waveOp_comp_neg z s y
    rw [waveOp_def, waveOp_def] at h
    exact (sub_left_inj.1 h).trans (hwz (-s) y)
  simpa using hpos (u := fun s ↦ u (-s)) (v := fun s ↦ v (-s)) (G := fun s ↦ G (-s)) (hrefl hu)
    (hrefl hv) (hwave hwu) (hwave hwv) (by simpa using h0)
    (fun y ↦ by simp [deriv_comp_neg fun r ↦ u r y, deriv_comp_neg fun r ↦ v r y, h1])
    (neg_nonneg.2 ht) x

end Uniqueness

/-! ### Agreement with Duhamel's formula -/

section Schwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f g : 𝓢(E, F)} {G : ℝ → 𝓢(E, F)}

/-- **The constructed solution is classical**: for Schwartz data `f, g` and forcing `G` continuous
into the Schwartz space, `waveSolution f g + waveForcedSolution G` is jointly `C²`. -/
theorem contDiff_uncurry_waveSolution_add_waveForcedSolution (f g : 𝓢(E, F)) (hG : Continuous G) :
    ContDiff ℝ 2 (uncurry (waveSolution f g + waveForcedSolution G)) :=
  ((contDiff_waveSolution f g).of_le (by simp)).add
    (contDiff_uncurry_waveForcedSolution hG)

/-- `waveSolution f g + waveForcedSolution G` satisfies the forced wave equation at every point. -/
theorem deriv_deriv_waveSolution_add_waveForcedSolution (f g : 𝓢(E, F)) (hG : Continuous G)
    (t : ℝ) (x : E) :
    deriv (fun s ↦ deriv (fun r ↦ (waveSolution f g + waveForcedSolution G) r x) s) t =
      Δ ((waveSolution f g + waveForcedSolution G) t) x + G t x := by
  have h (s : ℝ) := (hasDerivAt_waveSolution f g s x).fun_add (hasDerivAt_waveForcedSolution hG s x)
  have hu : ContDiff ℝ 2 (waveSolution f g t) :=
    ((contDiff_waveSolution f g).comp (contDiff_prodMk_right t)).of_le (by simp)
  have hv : ContDiff ℝ 2 (waveForcedSolution G t) :=
    (contDiff_waveForcedSolution hG t).of_le (by simp)
  simp only [Pi.add_apply, (h _).deriv]
  rw [hu.contDiffAt.laplacian_add hv.contDiffAt, add_assoc, laplacian_waveSolution]
  exact ((hasDerivAt_waveSolution g (Δ f) t x).fun_add
    (hasDerivAt_integral_waveSolution_sub hG t x)).deriv

/-- `waveSolution f g + waveForcedSolution G` has the initial velocity `g`. -/
theorem hasDerivAt_waveSolution_add_waveForcedSolution_zero (f g : 𝓢(E, F)) (hG : Continuous G)
    (x : E) :
    HasDerivAt (fun t ↦ (waveSolution f g + waveForcedSolution G) t x) (g x) 0 := by
  simpa [waveSolution_time_zero] using
    (hasDerivAt_waveSolution f g 0 x).fun_add (hasDerivAt_waveForcedSolution hG 0 x)

/-- **Classical solutions are given by Duhamel's formula, on a slab.** Let `f, g` be Schwartz
functions and `G` a forcing continuous into the Schwartz space. If `u` is `C²` on `[0, T] × E`,
satisfies `∂ₜ²u = Δu + G` at the times `0 < t < T` and has the data `u(0) = f`, `∂ₜu(0) = g`, then
`u = waveSolution f g + waveForcedSolution G` on `[0, T] × E`. -/
theorem eq_waveSolution_add_waveForcedSolution_of_mem_Icc (hG : Continuous G) {u : ℝ → E → F}
    {T : ℝ} (hu : ContDiffOn ℝ 2 (uncurry u) (Icc 0 T ×ˢ univ))
    (hwave : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x + G t x)
    (h0 : u 0 = f) (h1 : ∀ x, HasDerivWithinAt (fun s ↦ u s x) (g x) (Icc 0 T) 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : u t = waveSolution f g t + waveForcedSolution G t := by
  funext x
  obtain rfl | hT := (ht.1.trans ht.2).eq_or_lt
  · simp [le_antisymm ht.2 ht.1, h0, waveSolution_time_zero]
  have hmem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  refine eq_of_deriv_deriv_eq_laplacian_add_of_mem_Icc (G := fun t ↦ G t) hu
    (contDiff_uncurry_waveSolution_add_waveForcedSolution f g hG).contDiffOn hwave
    (fun s _ ↦ deriv_deriv_waveSolution_add_waveForcedSolution f g hG s)
    (fun y ↦ by simp [h0, waveSolution_time_zero]) (fun y ↦ ?_) ht x
  rw [(h1 y).derivWithin (uniqueDiffOn_Icc hT 0 hmem),
    (hasDerivAt_waveSolution_add_waveForcedSolution_zero f g hG y).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hT 0 hmem)]

/-- **Classical solutions are given by Duhamel's formula.** Let `f, g` be Schwartz functions and `G`
a forcing continuous into the Schwartz space. Every `C²` solution of `∂ₜ²u = Δu + G` on `ℝ × E` with
`u(0) = f` and `∂ₜu(0) = g` is `waveSolution f g + waveForcedSolution G`. -/
theorem eq_waveSolution_add_waveForcedSolution (hG : Continuous G) {u : ℝ → E → F}
    (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x + G t x)
    (h0 : u 0 = f) (h1 : ∀ x, deriv (fun s ↦ u s x) 0 = g x) :
    u = waveSolution f g + waveForcedSolution G :=
  eq_of_deriv_deriv_eq_laplacian_add (G := fun t ↦ G t) hu
    (contDiff_uncurry_waveSolution_add_waveForcedSolution f g hG) hwave
    (deriv_deriv_waveSolution_add_waveForcedSolution f g hG)
    (by simp [h0, waveSolution_time_zero])
    fun x ↦ (h1 x).trans (hasDerivAt_waveSolution_add_waveForcedSolution_zero f g hG x).deriv.symm

/-- **Classical solutions of the free wave equation with Schwartz data.** Every `C²` solution of
`∂ₜ²u = Δu` on `ℝ × E` whose data `u(0) = f` and `∂ₜu(0) = g` are Schwartz functions is
`waveSolution f g`. -/
theorem eq_waveSolution {u : ℝ → E → F} (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x)
    (h0 : u 0 = f) (h1 : ∀ x, deriv (fun s ↦ u s x) 0 = g x) : u = waveSolution f g :=
  eq_of_deriv_deriv_eq_laplacian_add (G := 0) hu
    ((contDiff_waveSolution f g).of_le (by simp)) (by simpa using hwave)
    (by simp) (by rw [h0, waveSolution_time_zero])
    fun x ↦ (h1 x).trans (deriv_waveSolution_time_zero f g x).symm

/-- **Classical well-posedness.** For Schwartz data `f, g` and forcing `G` continuous into the
Schwartz space, the Cauchy problem `∂ₜ²u = Δu + G`, `u(0) = f`, `∂ₜu(0) = g` has exactly one `C²`
solution on `ℝ × E`. Uniqueness holds among all `C²` functions, without a condition at infinity. -/
theorem existsUnique_contDiff_deriv_deriv_eq_laplacian_add (f g : 𝓢(E, F)) (hG : Continuous G) :
    ∃! u : ℝ → E → F, ContDiff ℝ 2 (uncurry u) ∧
      (∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x + G t x) ∧
      u 0 = f ∧ ∀ x, deriv (fun s ↦ u s x) 0 = g x :=
  ⟨waveSolution f g + waveForcedSolution G,
    ⟨contDiff_uncurry_waveSolution_add_waveForcedSolution f g hG,
      deriv_deriv_waveSolution_add_waveForcedSolution f g hG, by simp [waveSolution_time_zero],
      fun x ↦ (hasDerivAt_waveSolution_add_waveForcedSolution_zero f g hG x).deriv⟩,
    fun _ ⟨hu, hwave, h0, h1⟩ ↦ eq_waveSolution_add_waveForcedSolution hG hu hwave h0 h1⟩

end Schwartz

/-! ### Agreement with the `L²` solution -/

section L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {f g : 𝓢(E, F)} {G : ℝ → 𝓢(E, F)}

/-- **Classical solutions represent the `L²` solution.** Let `f, g` be Schwartz functions and `G` a
forcing continuous into the Schwartz space. If `u` is `C²` on `[0, T] × E`, satisfies
`∂ₜ²u = Δu + G` at the times `0 < t < T` and has the data `u(0) = f`, `∂ₜu(0) = g`, then for every
`t ∈ [0, T]` the function `u(t)` is a representative of Duhamel's solution
`cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds` in `L²(E, F)`. That `u(t)` is square
integrable is a conclusion, not a hypothesis. -/
theorem ae_eq_waveDuhamelSolution_of_mem_Icc (hG : Continuous G) {u : ℝ → E → F} {T : ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (Icc 0 T ×ˢ univ))
    (hwave : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = Δ (u t) x + G t x)
    (h0 : u 0 = f) (h1 : ∀ x, HasDerivWithinAt (fun s ↦ u s x) (g x) (Icc 0 T) 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t =ᵐ[volume] ⇑(waveDuhamelSolution F (f.toLp 2) (g.toLp 2) (fun s ↦ (G s).toLp 2) t) := by
  rw [eq_waveSolution_add_waveForcedSolution_of_mem_Icc hG hu hwave h0 h1 ht]
  exact waveSolution_add_waveForcedSolution_ae_eq_waveDuhamelSolution hG f g t

end L2

end TauCeti
