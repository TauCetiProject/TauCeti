/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Partial
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Smooth dependence of iterated derivatives on parameters

If `f : X → E → F` is jointly `C^n` near `(x₀, g x₀)` and `g` is `C^m` at `x₀`, then the iterated
derivative `x ↦ D^i (f x) (g x)` of order `i` in the second variable, evaluated along `g`, is
`C^m` at `x₀` as soon as `m + i ≤ n`. This is the iterated form of Mathlib's `ContDiffAt.fderiv`,
the case `i = 1`. It applies, for instance, when both the function being differentiated and the
point of evaluation move with a parameter, as for the derivatives at `x` of a function built from
data attached to `x`.

## Main results

* `ContDiffAt.iteratedFDeriv_snd`: the iterated derivative `(x, w) ↦ D^i (f x) w` in the second
  variable is jointly `C^m`.
* `ContDiffAt.iteratedFDeriv`: the parametric iterated derivative is `C^m`.
* `ContDiffOn.iteratedFDeriv_snd`: the corresponding result on products with an open
  spatial factor, allowing arbitrary parameter sets.
* `TauCeti.contDiffOn_iteratedFDeriv_succ_of_hasDerivAt`: regularity of the time and spatial
  derivatives gives one additional order of joint regularity.
* `TauCeti.hasDerivAt_iteratedFDeriv_slice`: time differentiation commutes with the
  iterated spatial derivative at an interior time of a sufficiently smooth family.
-/

public section

open Function Set Filter
open scoped ContDiff

section Parametric

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n m : ℕ∞ω}

/-- The iterated derivative in the second variable of a jointly `C^n` map is jointly `C^m`, when
`m + i ≤ n`. -/
protected theorem ContDiffAt.iteratedFDeriv_snd {f : X → E → F} {p : X × E}
    (hf : ContDiffAt 𝕜 n (uncurry f) p) {i : ℕ} (hmn : m + i ≤ n) :
    ContDiffAt 𝕜 m (fun q : X × E ↦ iteratedFDeriv 𝕜 i (f q.1) q.2) p := by
  induction i generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, comp_apply]
    exact ((continuousMultilinearCurryFin0 𝕜 E F).symm.contDiff.contDiffAt).comp p
      (hf.of_le (by simpa using hmn))
  | succ i ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, comp_apply]
    -- Differentiate `w ↦ D^i (f q.1) w` at `q.2`, with the parameter `q`.
    have hih : ContDiffAt 𝕜 (m + 1) (fun q : X × E ↦ iteratedFDeriv 𝕜 i (f q.1) q.2) p :=
      ih (by rw [add_assoc, add_comm (1 : ℕ∞ω)]; exact_mod_cast hmn)
    have hd : ContDiffAt 𝕜 m (fun q : X × E ↦ fderiv 𝕜 (iteratedFDeriv 𝕜 i (f q.1)) q.2) p :=
      ContDiffAt.fderiv (f := fun (q : X × E) (w : E) ↦ iteratedFDeriv 𝕜 i (f q.1) w)
        (hih.comp (p, p.2) (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt) contDiffAt_snd le_rfl
    exact (LinearIsometryEquiv.contDiff _).contDiffAt.comp p hd

/-- **Iterated derivatives depending on a parameter.** If `f : X → E → F` is jointly `C^n` at
`(x₀, g x₀)` and `g` is `C^m` at `x₀`, then `x ↦ D^i (f x) (g x)` is `C^m` at `x₀`, provided
`m + i ≤ n`. -/
protected theorem ContDiffAt.iteratedFDeriv {f : X → E → F} {g : X → E} {x₀ : X} {i : ℕ}
    (hf : ContDiffAt 𝕜 n (uncurry f) (x₀, g x₀)) (hg : ContDiffAt 𝕜 m g x₀) (hmn : m + i ≤ n) :
    ContDiffAt 𝕜 m (fun x ↦ iteratedFDeriv 𝕜 i (f x) (g x)) x₀ :=
  (hf.iteratedFDeriv_snd hmn).comp (f := fun x ↦ (x, g x)) x₀
    (contDiffAt_id.prodMk hg)

/-- For a jointly `C^n` family on a product with an open spatial factor, the iterated
derivative of order `i` in the second variable is jointly `C^m` if `m + i ≤ n`. -/
protected theorem ContDiffOn.iteratedFDeriv_snd {f : X → E → F} {S : Set X} {U : Set E}
    (hf : ContDiffOn 𝕜 n (uncurry f) (S ×ˢ U)) (hU : IsOpen U) {i : ℕ} (hmn : m + i ≤ n) :
    ContDiffOn 𝕜 m (fun p : X × E ↦ iteratedFDeriv 𝕜 i (f p.1) p.2) (S ×ˢ U) := by
  induction i generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, comp_apply]
    exact (continuousMultilinearCurryFin0 𝕜 E F).symm.contDiff.comp_contDiffOn
      (hf.of_le (by simpa using hmn))
  | succ i ih =>
    have hih := ih (m := m + 1) (by rw [add_assoc, add_comm (1 : ℕ∞ω)]; exact_mod_cast hmn)
    have hd := hih.fderiv_timeSlice_of_isOpen hU (m := m) le_rfl
    simp only [iteratedFDeriv_succ_eq_comp_left, comp_apply]
    exact (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i + 1) ↦ E) F).symm.contDiff
      |>.comp_contDiffOn hd

end Parametric

namespace TauCeti

open scoped Topology

/-- At an interior time, time differentiation commutes with the spatial derivative of order
`q` for a jointly `C^(q+1)` family. -/
theorem hasDerivAt_iteratedFDeriv_slice {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : Set ℝ} {U : Set E}
    (hJ : IsOpen J) (hU : IsOpen U) (f : ℝ → E → F) (q : ℕ)
    (hf : ContDiffOn ℝ ((q : ℕ∞ω) + 1) (uncurry f) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (f s) x)
      (iteratedFDeriv ℝ q (fun y ↦ deriv (fun s ↦ f s y) t) x) t := by
  induction q generalizing x with
  | zero =>
    have htime : DifferentiableAt ℝ (fun s ↦ f s x) t :=
      ((hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨ht, hx⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    simp only [iteratedFDeriv_zero_eq_comp, comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t htime.hasDerivAt
  | succ q ih =>
    have hg := hf.iteratedFDeriv_snd (m := 2) (i := q) hU (by
      rw [Nat.cast_succ, add_assoc, one_add_one_eq_two, add_comm])
    have hvel : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (f s) y)
        (iteratedFDeriv ℝ q (fun z ↦ deriv (fun s ↦ f s z) t) y) t := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (hf.of_le (by rw [Nat.cast_succ]; exact le_add_of_nonneg_right (by simp))) hy
    have hd := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      ((hg.contDiffAt ((hJ.prod hU).mem_nhds ⟨ht, hx⟩)).of_le (by simp)) hvel
    simp only [iteratedFDeriv_succ_eq_comp_left, comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) ↦ E) F).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

/-- One order of joint regularity follows from the same order of regularity of both
partial derivatives, expressed as the time derivative and the next spatial derivative. -/
theorem contDiffOn_iteratedFDeriv_succ_of_hasDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    {f r : ℝ → E → F} {q k : ℕ}
    (hspatial : ∀ t ∈ J, ContDiffOn ℝ (q + 1) (f t) U)
    (htime : ∀ t ∈ J, ∀ x ∈ U, HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (f s) x)
      (iteratedFDeriv ℝ q (r t) x) t)
    (hQ : ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (r p.1) p.2) (J ×ˢ U))
    (hnext : ContDiffOn ℝ k (fun p : ℝ × E ↦ iteratedFDeriv ℝ (q + 1) (f p.1) p.2)
      (J ×ˢ U)) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f p.1) p.2)
      (J ×ˢ U) := by
  let timeMap : (E [×q]→L[ℝ] F) →L[ℝ] (ℝ →L[ℝ] (E [×q]→L[ℝ] F)) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ (E [×q]→L[ℝ] F))
    |>.toContinuousLinearEquiv.toContinuousLinearMap
  let spaceMap : (E [×(q + 1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] (E [×q]→L[ℝ] F)) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) ↦ E) F)
    |>.toContinuousLinearEquiv.toContinuousLinearMap
  let dt := fun p : ℝ × E ↦ timeMap (iteratedFDeriv ℝ q (r p.1) p.2)
  let dx := fun p : ℝ × E ↦ spaceMap (iteratedFDeriv ℝ (q + 1) (f p.1) p.2)
  -- Specify the source and target types to resolve the nested operator norm instances.
  have ht : ContDiff ℝ k timeMap :=
    @ContinuousLinearMap.contDiff ℝ (E [×q]→L[ℝ] F) (ℝ →L[ℝ] (E [×q]→L[ℝ] F))
      _ _ _ _ _ _ timeMap
  have hs : ContDiff ℝ k spaceMap :=
    @ContinuousLinearMap.contDiff ℝ (E [×(q + 1)]→L[ℝ] F) (E →L[ℝ] (E [×q]→L[ℝ] F))
      _ _ _ _ _ _ spaceMap
  have hdt : ContDiffOn ℝ k dt (J ×ˢ U) := ht.comp_contDiffOn hQ
  have hdx : ContDiffOn ℝ k dx (J ×ˢ U) := hs.comp_contDiffOn hnext
  have hq : (q : ℕ∞ω) < q + 1 := by exact_mod_cast Nat.lt_succ_self q
  have hW := hJ.prod hU
  -- The continuous partial derivatives assemble into the Fréchet derivative.
  have hfull (p : ℝ × E) (hp : p ∈ J ×ˢ U) :
      HasFDerivAt (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f p.1) p.2)
        ((dt p).coprod (dx p)) p := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (f := fun t x ↦ iteratedFDeriv ℝ q (f t) x)
      (f₁ := fun t x ↦ dt (t, x))
      (f₂ := fun t x ↦ dx (t, x))
    · filter_upwards [hW.mem_nhds hp] with z hz
      exact (htime z.1 hz.1 z.2 hz.2).hasFDerivAt
    · filter_upwards [hW.mem_nhds hp] with z hz
      exact ((hspatial z.1 hz.1).contDiffAt (hU.mem_nhds hz.2)).hasFDerivAt_iteratedFDeriv hq
    · exact hdt.continuousOn.continuousAt (hW.mem_nhds hp)
    · exact hdx.continuousOn.continuousAt (hW.mem_nhds hp)
  have hd := (hdt.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))).add
    (hdx.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hW]
  refine ⟨fun p hp ↦ (hfull p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hd.congr (fun p hp ↦ by rw [ContinuousLinearMap.comp_fst_add_comp_snd, (hfull p hp).fderiv])


end TauCeti
