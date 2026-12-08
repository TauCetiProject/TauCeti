/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.Persistence
-- Private: used only inside proofs.
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Birth–death degeneracies under a change of coordinates

A one-parameter family `f t : E → ℝ` has only birth–death degeneracies on a set `s ⊆ ℝ × E`
(`TauCeti.HasBirthDeathCriticalPointsOn`) when, at each of its critical points in `s`, the
derivative of the parametrized differential `(t, x) ↦ d(f t)_x` is onto and the third derivative
of `f t` does not vanish on the nonzero vectors of the kernel of the Hessian. This file proves
that the condition does not depend on the coordinates: if `h : E → F` is `C³` at `x` with
invertible derivative there, then the family `(t, y) ↦ g t (h y)` has only birth–death
degeneracies at `(t, x)` exactly when `g` has only birth–death degeneracies at `(t, h x)`
(`TauCeti.hasBirthDeathCriticalPointsOn_singleton_comp_iff`). The change of coordinates does not
depend on the parameter, as is the case for the transition maps between charts of a manifold.
This is what makes the birth–death condition meaningful for families of functions on a manifold.

Each ingredient is transported by the derivative `A = Dh(x)`:

* the differentials: `d(g t ∘ h)_x = d(g t)_{h x} ∘ A`, so `x` is a critical point of `g t ∘ h`
  exactly when `h x` is one of `g t`;
* the parameter derivatives of the differentials: `∂ₜ d(g t ∘ h)_x = ∂ₜ d(g t)_{h x} ∘ A`;
* at a critical point, the Hessians: `D²(g t ∘ h)_x (v, w) = D²(g t)_{h x} (A v, A w)`, by the
  second-order chain rule `TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero`;
* at a critical point and along a vector `v` with `A v` in the kernel of the Hessian of `g t`,
  the cubic terms: `D³(g t ∘ h)_x (v, v, v) = D³(g t)_{h x} (A v, A v, A v)`, by the third-order
  chain rule `TauCeti.fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero`.

In general the third derivative of a composition has two more terms, `3 D²g(D²h (v, v), A v)` and
`Dg(D³h (v, v, v))`; the second vanishes at a critical point and the first along the kernel of the
Hessian, which is exactly where the birth–death condition tests the third derivative.

## Main declarations

* `TauCeti.hasBirthDeathCriticalPointsOn_singleton_comp_iff`: the birth–death condition at a point
  is invariant under a `C³` change of coordinates with invertible derivative.
* `TauCeti.hasBirthDeathCriticalPointsOn_singleton_iff_of_eventuallyEq`: the same, for a family
  that agrees with `(t, y) ↦ g t (h y)` only near the point.
* `TauCeti.hasBirthDeathCriticalPointsOn_comp_iff`: the set version, with the image of the set
  under `(t, x) ↦ (t, h x)`.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
-/

public section

open Function Set Filter
open scoped Topology

namespace TauCeti

/-! ### Transport of the birth–death condition -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : ℝ → F → ℝ} {h : E → F} {t : ℝ} {x : E}

/-- The differentials of the members of the family `(s, y) ↦ g s (h y)` at `x` are those of `g s`
at `h x`, composed with `Dh(x)`, for all parameters near `t`. -/
private theorem eventually_fderiv_comp_eq {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n (uncurry g) (t, h x)) (hh : DifferentiableAt ℝ h x) (hn : 1 ≤ n) :
    ∀ᶠ s in 𝓝 t, fderiv ℝ (fun y ↦ g s (h y)) x = (fderiv ℝ (g s) (h x)).comp (fderiv ℝ h x) := by
  have hev := (hg.of_le hn).eventually (by simp)
  have hcont : ContinuousAt (fun s : ℝ ↦ (s, h x)) t := by fun_prop
  filter_upwards [hcont.eventually hev] with s hs
  exact fderiv_comp x
    ((hs.comp (h x) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero) hh

/-- **The parameter derivative of the differential under a change of coordinates.** The parameter
derivative of `s ↦ d(g s ∘ h)_x` at `t` is that of `s ↦ d(g s)_{h x}`, composed with `Dh(x)`. -/
private theorem deriv_fderiv_comp_eq (hg : ContDiffAt ℝ 2 (uncurry g) (t, h x))
    (hh : DifferentiableAt ℝ h x) :
    deriv (fun s ↦ fderiv ℝ (fun y ↦ g s (h y)) x) t =
      (deriv (fun s ↦ fderiv ℝ (g s) (h x)) t).comp (fderiv ℝ h x) := by
  have hD : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (g s) (h x)) t := by
    have h1 := hg.fderiv_slice (m := 1) (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fun s : ℝ ↦ fderiv ℝ (g s) (h x)) t :=
      h1.comp (f := fun s : ℝ ↦ (s, h x)) t (by fun_prop)
    exact h2.differentiableAt one_ne_zero
  have hev : (fun s ↦ fderiv ℝ (fun y ↦ g s (h y)) x) =ᶠ[𝓝 t]
      fun s ↦ (fderiv ℝ (g s) (h x)).comp (fderiv ℝ h x) :=
    eventually_fderiv_comp_eq hg hh (by norm_num)
  rw [hev.deriv_eq]
  simpa using (hD.hasDerivAt.clm_comp (hasDerivAt_const t (fderiv ℝ h x))).deriv

/-- **The birth–death condition at a point is invariant under a change of coordinates.** Let `g` be
a family on `F` which is jointly `C³` at `(t, h x)`, and `h : E → F` a map which is `C³` at `x` with
invertible derivative there. Then the family `(s, y) ↦ g s (h y)` has only birth–death
degeneracies at `(t, x)` exactly when `g` has only birth–death degeneracies at `(t, h x)`. -/
theorem hasBirthDeathCriticalPointsOn_singleton_comp_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hg : ContDiffAt ℝ 3 (uncurry g) (t, h x)) (hh : ContDiffAt ℝ 3 h x)
    (hinv : (fderiv ℝ h x).IsInvertible) :
    HasBirthDeathCriticalPointsOn (fun s y ↦ g s (h y)) {(t, x)} ↔
      HasBirthDeathCriticalPointsOn g {(t, h x)} := by
  obtain ⟨e, he⟩ := hinv
  have hdh : DifferentiableAt ℝ h x := hh.differentiableAt (by norm_num)
  have hg2 : ContDiffAt ℝ 2 (uncurry g) (t, h x) := hg.of_le (by norm_num)
  have hgt : ContDiffAt ℝ 3 (g t) (h x) :=
    hg.comp (h x) (contDiffAt_const.prodMk contDiffAt_id)
  have hfg : ContDiffAt ℝ 2 (uncurry fun s y ↦ g s (h y)) (t, x) :=
    (hg.comp (f := fun q : ℝ × E ↦ (q.1, h q.2)) (t, x)
      (contDiffAt_fst.prodMk (hh.comp _ contDiffAt_snd))).of_le (by norm_num)
  -- Composing with `e` on the right does not change whether a functional vanishes.
  have hzero (A : StrongDual ℝ F) : A.comp (e : E →L[ℝ] F) = 0 ↔ A = 0 := by
    simp only [ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply,
      zero_apply, ContinuousLinearEquiv.coe_coe, e.surjective.forall]
  have hD : fderiv ℝ (fun y ↦ g t (h y)) x = (fderiv ℝ (g t) (h x)).comp (e : E →L[ℝ] F) := by
    rw [he]
    exact (eventually_fderiv_comp_eq hg hdh (by norm_num)).self_of_nhds
  have hP : deriv (fun s ↦ fderiv ℝ (fun y ↦ g s (h y)) x) t =
      (deriv (fun s ↦ fderiv ℝ (g s) (h x)) t).comp (e : E →L[ℝ] F) := by
    rw [he]
    exact deriv_fderiv_comp_eq hg2 hdh
  simp only [hasBirthDeathCriticalPointsOn_iff, mem_singleton_iff, forall_eq]
  rw [hD, hzero]
  refine imp_congr_right fun hc ↦ ?_
  -- At the critical point the Hessian of `g t ∘ h` is that of `g t`, read through `e`.
  have hH (v w : E) : fderiv ℝ (fderiv ℝ (fun y ↦ g t (h y))) x v w =
      fderiv ℝ (fderiv ℝ (g t)) (h x) (e v) (e w) := by
    have key := fderiv_fderiv_comp_apply_of_fderiv_eq_zero (f := g t) (hgt.of_le (by norm_num))
      (hh.of_le (by norm_num)) hc v w
    rw [← he] at key
    exact key
  have hHker (v : E) : fderiv ℝ (fderiv ℝ (fun y ↦ g t (h y))) x v = 0 ↔
      fderiv ℝ (fderiv ℝ (g t)) (h x) (e v) = 0 := by
    have : fderiv ℝ (fderiv ℝ (fun y ↦ g t (h y))) x v =
        (fderiv ℝ (fderiv ℝ (g t)) (h x) (e v)).comp (e : E →L[ℝ] F) := by
      ext w
      exact hH v w
    rw [this, hzero]
  rw [surjective_fderiv_fderiv_iff hfg, surjective_fderiv_fderiv_iff hg2, e.surjective.forall,
    e.surjective.forall]
  refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun v ↦ ?_)
  · rw [hHker, hP, e.map_eq_zero_iff]
    rfl
  · rw [hHker, e.map_eq_zero_iff]
    refine imp_congr_right fun hv ↦ ?_
    have h₃ := fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero hgt hh hc (v := v)
      (by rw [← he]; exact hv)
    rw [← he, ContinuousLinearEquiv.coe_coe] at h₃
    simp only [Function.comp_def] at h₃
    rw [h₃]

/-- **The birth–death condition is invariant under a local change of coordinates.** If the family
`f` agrees with `(s, y) ↦ g s (h y)` near `(t, x)`, where `g` is jointly `C³` at `(t, h x)` and
`h` is `C³` at `x` with invertible derivative there, then `f` has only birth–death degeneracies at
`(t, x)` exactly when `g` has only birth–death degeneracies at `(t, h x)`. -/
theorem hasBirthDeathCriticalPointsOn_singleton_iff_of_eventuallyEq [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : ℝ → E → ℝ}
    (hfg : uncurry f =ᶠ[𝓝 (t, x)] uncurry fun s y ↦ g s (h y))
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, h x)) (hh : ContDiffAt ℝ 3 h x)
    (hinv : (fderiv ℝ h x).IsInvertible) :
    HasBirthDeathCriticalPointsOn f {(t, x)} ↔ HasBirthDeathCriticalPointsOn g {(t, h x)} := by
  rw [← hasBirthDeathCriticalPointsOn_singleton_comp_iff hg hh hinv]
  refine ⟨fun hf ↦ hf.congr_of_eventuallyEq ?_, fun hf ↦ hf.congr_of_eventuallyEq ?_⟩ <;>
    simp only [mem_singleton_iff, forall_eq]
  · exact hfg
  · exact hfg.symm

/-- **The birth–death condition on a set is invariant under a change of coordinates.** If `g` is
jointly `C³` and `h` is `C³` with invertible derivative at the points of `s`, the family
`(t, y) ↦ g t (h y)` has only birth–death degeneracies on `s` exactly when `g` has only birth–death
degeneracies on the image of `s` under `(t, x) ↦ (t, h x)`. -/
theorem hasBirthDeathCriticalPointsOn_comp_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {s : Set (ℝ × E)} (hg : ∀ z ∈ s, ContDiffAt ℝ 3 (uncurry g) (z.1, h z.2))
    (hh : ∀ z ∈ s, ContDiffAt ℝ 3 h z.2) (hinv : ∀ z ∈ s, (fderiv ℝ h z.2).IsInvertible) :
    HasBirthDeathCriticalPointsOn (fun t y ↦ g t (h y)) s ↔
      HasBirthDeathCriticalPointsOn g (Prod.map id h '' s) := by
  rw [hasBirthDeathCriticalPointsOn_iff_forall_singleton,
    hasBirthDeathCriticalPointsOn_iff_forall_singleton, forall_mem_image]
  exact forall₂_congr fun z hz ↦
    hasBirthDeathCriticalPointsOn_singleton_comp_iff (hg z hz) (hh z hz) (hinv z hz)

end TauCeti
