/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous partial derivatives give `C¹`

Let `f` be a function on `ℝ^ι`, `ι` finite, with values in a real normed space. If its partial
derivatives `gᵢ(x) = d/dr f(x + r eᵢ)|_{r=0}` exist near a point `u` and are continuous at `u`,
then `f` is strictly differentiable at `u`, with derivative `v ↦ ∑ᵢ vᵢ gᵢ(u)`. If they exist and
are continuous on an open set `s`, then `f` is `C¹` on `s`; conversely a `C¹` function on `s` has
continuous partial derivatives there. This is stated for the sup-normed `ι → ℝ` and for
`EuclideanSpace ℝ ι`.

The proof walks from `z` to `y` one coordinate at a time. Along the `i`-th step the mean value
inequality bounds the defect by `sup ‖gᵢ - gᵢ(u)‖` times `|yᵢ - zᵢ|`, and all intermediate points
stay close to `u`.

## Main results

* `TauCeti.toMatrix'_fderiv_apply`: a matrix entry of a Fréchet derivative is the
  corresponding one-coordinate derivative.
* `TauCeti.hasStrictFDerivAt_of_hasDerivAt_piSingle` and
  `TauCeti.contDiffOn_one_of_hasDerivAt_piSingle`: strict differentiability at a point from
  partial derivatives existing nearby and continuous at the point, and `C¹` on an open set from
  continuous partial derivatives, on `ι → ℝ`.
* `TauCeti.hasStrictFDerivAt_of_hasDerivAt_coord` and `TauCeti.contDiffOn_one_of_hasDerivAt_coord`:
  the same along the coordinate vectors of any `E ≃L[ℝ] (κ → ℝ)`.
* `TauCeti.hasStrictFDerivAt_of_hasDerivAt_single` and
  `TauCeti.contDiffOn_one_of_hasDerivAt_single`: the same on `EuclideanSpace ℝ ι`, with
  `fderiv ℝ f x eᵢ = gᵢ(x)`.
* `TauCeti.contDiffOn_one_of_hasDerivAt_prod_single`: the same on `ℝ × EuclideanSpace ℝ ι`, with
  the time partial derivative added.
* `TauCeti.hasDerivAt_single_of_differentiableAt` and
  `TauCeti.continuousOn_fderiv_single_of_contDiffOn`: conversely, a function differentiable at a
  point has partial derivatives there, and a `C¹` function on an open set has continuous partial
  derivatives there.

## References

* W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., Theorem 9.21, p. 219.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

/-- The matrix entry of a Fréchet derivative on a finite real coordinate space is the
corresponding one-coordinate directional derivative. -/
theorem toMatrix'_fderiv_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {f : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f x) (r : κ) (j : ι) :
    LinearMap.toMatrix' (fderiv ℝ f x : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) r j =
      deriv (fun t => f (Function.update x j t) r) (x j) := by
  let : Fintype κ := Fintype.ofFinite κ
  have hfx : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt (l := f)
    (f := fun t => Function.update x j t) (x j) hfx (hasDerivAt_update x j (x j))
  have hcoord := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) r).hasFDerivAt
    |>.comp_hasDerivAt (x j) hcomp
  simpa [LinearMap.toMatrix'_apply, Function.comp_def] using hcoord.deriv.symm

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The step from `z` towards `y` along the coordinates in `S`. -/
private noncomputable def stepPoint (z y : ι → ℝ) (S : Finset ι) : ι → ℝ :=
  z + ∑ i ∈ S, (y i - z i) • Pi.single i 1

private theorem norm_stepPoint_add_sub_le {z y : ι → ℝ} {S : Finset ι} {a : ι} (ha : a ∉ S)
    {r : ℝ} (hr : r ∈ uIcc 0 (y a - z a)) :
    ‖stepPoint z y S + r • Pi.single a 1 - z‖ ≤ ‖y - z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have hr' : |r| ≤ |y a - z a| := by simpa using abs_sub_left_of_mem_uIcc hr
  have hcoord : (stepPoint z y S + r • Pi.single a 1 - z : ι → ℝ) i =
      (if i ∈ S then y i - z i else 0) + (if i = a then r else 0) := by
    simp only [stepPoint, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    ring
  have hyz (j : ι) : |y j - z j| ≤ ‖y - z‖ := by
    simpa using norm_le_pi_norm (y - z) j
  rw [hcoord, Real.norm_eq_abs]
  by_cases hia : i = a
  · subst hia
    simpa [ha] using hr'.trans (hyz i)
  · by_cases hiS : i ∈ S
    · simpa [hiS, hia] using hyz i
    · simp [hiS, hia]

/-- **The telescoping estimate.** If the partial derivatives exist on `ball u δ` and stay within
`ε` of their values at `u`, then for `y, z ∈ ball u (δ / 3)` the walk from `z` along the
coordinates in `S` changes `f` by `∑_{i ∈ S} (yᵢ - zᵢ) gᵢ(u)` up to `#S ε ‖y - z‖`. -/
private theorem norm_sub_sub_sum_le {f : (ι → ℝ) → G} {g : ι → (ι → ℝ) → G} {u y z : ι → ℝ}
    {δ ε : ℝ}
    (hf : ∀ x ∈ ball u δ, ∀ i, HasDerivAt (fun r : ℝ ↦ f (x + r • Pi.single i 1)) (g i x) 0)
    (hg : ∀ x ∈ ball u δ, ∀ i, ‖g i x - g i u‖ ≤ ε) (hy : y ∈ ball u (δ / 3))
    (hz : z ∈ ball u (δ / 3)) (S : Finset ι) :
    ‖f (stepPoint z y S) - f z - ∑ i ∈ S, (y i - z i) • g i u‖ ≤ S.card * ε * ‖y - z‖ := by
  rw [mem_ball, dist_eq_norm] at hy hz
  have hyz : ‖y - z‖ ≤ ‖y - u‖ + ‖z - u‖ := by
    calc ‖y - z‖ = ‖(y - u) - (z - u)‖ := by congr 1; abel
      _ ≤ ‖y - u‖ + ‖z - u‖ := norm_sub_le _ _
  induction S using Finset.induction_on with
  | empty => simp [stepPoint]
  | insert a S ha ih =>
    set P := stepPoint z y S
    set d := y a - z a
    have hstep : stepPoint z y (insert a S) = P + d • Pi.single a 1 := by
      simp only [stepPoint, Finset.sum_insert ha, P, d]
      abel
    have hmem : ∀ r ∈ uIcc 0 d, P + r • Pi.single a 1 ∈ ball u δ := by
      intro r hr
      have h1 := norm_stepPoint_add_sub_le ha hr
      rw [mem_ball, dist_eq_norm]
      calc ‖P + r • Pi.single a 1 - u‖ = ‖(P + r • Pi.single a 1 - z) + (z - u)‖ := by
            congr 1; abel
        _ ≤ ‖P + r • Pi.single a 1 - z‖ + ‖z - u‖ := norm_add_le _ _
        _ < δ := by linarith
    have hε : 0 ≤ ε :=
      (norm_nonneg _).trans
        (hg z (by rw [mem_ball, dist_eq_norm]; linarith [norm_nonneg (z - u)]) a)
    have hderiv : ∀ r ∈ uIcc 0 d, HasDerivWithinAt
        (fun r ↦ f (P + r • Pi.single a 1) - r • g a u)
        (g a (P + r • Pi.single a 1) - g a u) (uIcc 0 d) r := by
      intro r hr
      have h2 := HasLineDerivAt.hasDerivAt_add_smul (hf _ (hmem r hr) a)
      exact (h2.sub (by simpa using (hasDerivAt_id r).smul_const (g a u))).hasDerivWithinAt
    have hmvt := (convex_uIcc 0 d).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun r hr ↦ hg _ (hmem r hr) a) left_mem_uIcc right_mem_uIcc
    have hd : ‖d‖ ≤ ‖y - z‖ := by simpa [d] using norm_le_pi_norm (y - z) a
    rw [hstep, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc ‖f (P + d • Pi.single a 1) - f z - (d • g a u + ∑ i ∈ S, (y i - z i) • g i u)‖
        = ‖(f (P + d • Pi.single a 1) - d • g a u - (f (P + (0 : ℝ) • Pi.single a 1) -
            (0 : ℝ) • g a u)) + (f P - f z - ∑ i ∈ S, (y i - z i) • g i u)‖ := by
          congr 1
          simp only [zero_smul, add_zero]
          abel
      _ ≤ ε * ‖d - 0‖ + S.card * ε * ‖y - z‖ := (norm_add_le _ _).trans (add_le_add hmvt ih)
      _ ≤ ε * ‖y - z‖ + S.card * ε * ‖y - z‖ := by
          rw [sub_zero]
          gcongr
      _ = ((S.card + 1 : ℕ) : ℝ) * ε * ‖y - z‖ := by push_cast; ring

private theorem stepPoint_univ (z y : ι → ℝ) : stepPoint z y Finset.univ = y := by
  ext j
  simp [stepPoint, Finset.sum_apply, Pi.single_apply]

/-- **Continuous partial derivatives give strict differentiability.** If the partial derivatives
`gᵢ(x) = d/dr f(x + r eᵢ)|_{r=0}` of `f` on `ι → ℝ` exist near `u` and are continuous at `u`,
then `f` is strictly differentiable at `u` with derivative `v ↦ ∑ᵢ vᵢ gᵢ(u)`. -/
theorem hasStrictFDerivAt_of_hasDerivAt_piSingle {f : (ι → ℝ) → G} {g : ι → (ι → ℝ) → G}
    {u : ι → ℝ}
    (hf : ∀ᶠ x in 𝓝 u, ∀ i, HasDerivAt (fun r : ℝ ↦ f (x + r • Pi.single i 1)) (g i x) 0)
    (hg : ∀ i, ContinuousAt (g i) u) :
    HasStrictFDerivAt f ((ContinuousLinearEquiv.piRing (𝕜 := ℝ) ι).symm fun i ↦ g i u) u := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  obtain ⟨δ₁, hδ₁, hf'⟩ := Metric.eventually_nhds_iff_ball.mp hf
  set ε := c / (Fintype.card ι + 1)
  have hε : 0 < ε := by positivity
  have hg' : ∀ᶠ x in 𝓝 u, ∀ i, ‖g i x - g i u‖ ≤ ε := by
    rw [eventually_all]
    intro i
    exact ((hg i).eventually (closedBall_mem_nhds _ hε)).mono fun x hx ↦ by
      simpa [dist_eq_norm] using hx
  obtain ⟨δ₂, hδ₂, hg''⟩ := Metric.eventually_nhds_iff_ball.mp hg'
  have hδ : 0 < min δ₁ δ₂ / 3 := by positivity
  filter_upwards [prod_mem_nhds (ball_mem_nhds u hδ) (ball_mem_nhds u hδ)] with p hp
  have h := norm_sub_sub_sum_le (δ := min δ₁ δ₂)
    (fun x hx ↦ hf' x (ball_subset_ball (min_le_left _ _) hx))
    (fun x hx ↦ hg'' x (ball_subset_ball (min_le_right _ _) hx)) hp.1 hp.2 Finset.univ
  rw [stepPoint_univ, Finset.card_univ] at h
  simp only [ContinuousLinearEquiv.piRing_symm_apply, Pi.sub_apply]
  refine h.trans ?_
  have hcard : (Fintype.card ι : ℝ) * ε ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)

/-- **Continuous partial derivatives give `C¹`** on `ι → ℝ`: on an open set `s`, a function whose
partial derivatives exist and are continuous on `s` is `C¹` there, with derivative
`v ↦ ∑ᵢ vᵢ gᵢ(x)`. -/
theorem contDiffOn_one_of_hasDerivAt_piSingle {f : (ι → ℝ) → G} {g : ι → (ι → ℝ) → G}
    {s : Set (ι → ℝ)} (hs : IsOpen s)
    (hf : ∀ x ∈ s, ∀ i, HasDerivAt (fun r : ℝ ↦ f (x + r • Pi.single i 1)) (g i x) 0)
    (hg : ∀ i, ContinuousOn (g i) s) :
    ContDiffOn ℝ 1 f s ∧
      ∀ x ∈ s, fderiv ℝ f x = (ContinuousLinearEquiv.piRing (𝕜 := ℝ) ι).symm fun i ↦ g i x := by
  have hd (x : ι → ℝ) (hx : x ∈ s) :
      HasStrictFDerivAt f ((ContinuousLinearEquiv.piRing (𝕜 := ℝ) ι).symm fun i ↦ g i x) x :=
    hasStrictFDerivAt_of_hasDerivAt_piSingle (eventually_of_mem (hs.mem_nhds hx) hf)
      fun i ↦ (hg i).continuousAt (hs.mem_nhds hx)
  have hfd (x : ι → ℝ) (hx : x ∈ s) :
      fderiv ℝ f x = (ContinuousLinearEquiv.piRing (𝕜 := ℝ) ι).symm fun i ↦ g i x :=
    (hd x hx).hasFDerivAt.fderiv
  refine ⟨?_, hfd⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_ hfd
  refine continuousOn_clm_apply.mpr fun v ↦ ?_
  simp only [ContinuousLinearEquiv.piRing_symm_apply]
  exact continuousOn_finsetSum _ fun i _ ↦ (hg i).const_smul (v i)

/-! ### Coordinates on a finite-dimensional space -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Fintype κ]
  [DecidableEq κ] (e : E ≃L[ℝ] (κ → ℝ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [NormedAddCommGroup G] [NormedSpace ℝ G] in
private theorem comp_symm_add_smul_single (f : E → G) (x : κ → ℝ) (k : κ) (r : ℝ) :
    (f ∘ e.symm) (x + r • Pi.single k 1) = f (e.symm x + r • e.symm (Pi.single k 1)) := by
  simp only [Function.comp_apply, map_add, map_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- **Continuous partial derivatives in coordinates give strict differentiability.** For
coordinates `e : E ≃L[ℝ] (κ → ℝ)` with basis vectors `bₖ = e.symm (Pi.single k 1)`, if the partial
derivatives `gₖ(x) = d/dr f(x + r bₖ)|_{r=0}` exist near `u` and are continuous at `u`, then `f` is
strictly differentiable at `u` with derivative `v ↦ ∑ₖ (e v)ₖ gₖ(u)`. -/
theorem hasStrictFDerivAt_of_hasDerivAt_coord {f : E → G} {g : κ → E → G} {u : E}
    (hf : ∀ᶠ x in 𝓝 u, ∀ k,
      HasDerivAt (fun r : ℝ ↦ f (x + r • e.symm (Pi.single k 1))) (g k x) 0)
    (hg : ∀ k, ContinuousAt (g k) u) :
    HasStrictFDerivAt f
      (((ContinuousLinearEquiv.piRing (𝕜 := ℝ) κ).symm fun k ↦ g k u).comp
        (e : E →L[ℝ] κ → ℝ)) u := by
  have hF : HasStrictFDerivAt (f ∘ e.symm)
      ((ContinuousLinearEquiv.piRing (𝕜 := ℝ) κ).symm fun k ↦ (g k ∘ e.symm) (e u)) (e u) := by
    refine hasStrictFDerivAt_of_hasDerivAt_piSingle ?_ fun k ↦ ?_
    · have : Tendsto e.symm (𝓝 (e u)) (𝓝 u) := by
        simpa using e.symm.continuous.tendsto (e u)
      refine (this.eventually hf).mono fun x hx k ↦ ?_
      convert hx k using 1
      · funext r
        exact comp_symm_add_smul_single e f x k r
      · rfl
    · exact (hg k).comp_of_eq e.symm.continuous.continuousAt (by simp)
  simpa [Function.comp_def] using hF.comp u e.hasStrictFDerivAt

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- **Continuous partial derivatives in coordinates give `C¹`.** On an open set `s`, a function
whose partial derivatives along the coordinate vectors `bₖ = e.symm (Pi.single k 1)` exist and are
continuous on `s` is `C¹` there, and its derivative takes the value `gₖ(x)` on `bₖ`. -/
theorem contDiffOn_one_of_hasDerivAt_coord [Finite κ] {f : E → G} {g : κ → E → G} {s : Set E}
    (hs : IsOpen s)
    (hf : ∀ x ∈ s, ∀ k,
      HasDerivAt (fun r : ℝ ↦ f (x + r • e.symm (Pi.single k 1))) (g k x) 0)
    (hg : ∀ k, ContinuousOn (g k) s) :
    ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, ∀ k, fderiv ℝ f x (e.symm (Pi.single k 1)) = g k x := by
  have := Fintype.ofFinite κ
  have hF := (contDiffOn_one_of_hasDerivAt_piSingle (f := f ∘ e.symm)
    (g := fun k ↦ g k ∘ e.symm) (hs.preimage e.symm.continuous)
    (fun x hx k ↦ by simpa only [Function.comp_apply, map_add, map_smul] using hf _ hx k)
    fun k ↦ (hg k).comp e.symm.continuous.continuousOn (mapsTo_preimage _ _)).1
  refine ⟨?_, fun x hx k ↦ ?_⟩
  · have := hF.comp e.contDiff.contDiffOn fun x hx ↦ by simpa using hx
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using this
  · rw [(hasStrictFDerivAt_of_hasDerivAt_coord e (eventually_of_mem (hs.mem_nhds hx) hf)
      fun k ↦ (hg k).continuousAt (hs.mem_nhds hx)).hasFDerivAt.fderiv]
    simp [Pi.single_apply]

end Coordinates

/-! ### Euclidean space -/

/-- **Continuous partial derivatives give strict differentiability** on `EuclideanSpace ℝ ι`: if
the partial derivatives `gᵢ(x) = d/dr f(x + r eᵢ)|_{r=0}` exist near `u` and are continuous at
`u`, then `f` is strictly differentiable at `u`, with derivative `v ↦ ∑ᵢ vᵢ gᵢ(u)`. -/
theorem hasStrictFDerivAt_of_hasDerivAt_single {f : EuclideanSpace ℝ ι → G}
    {g : ι → EuclideanSpace ℝ ι → G} {u : EuclideanSpace ℝ ι}
    (hf : ∀ᶠ x in 𝓝 u, ∀ i,
      HasDerivAt (fun r : ℝ ↦ f (x + r • EuclideanSpace.single i 1)) (g i x) 0)
    (hg : ∀ i, ContinuousAt (g i) u) :
    HasStrictFDerivAt f (((ContinuousLinearEquiv.piRing (𝕜 := ℝ) ι).symm fun i ↦ g i u).comp
      (EuclideanSpace.equiv ι ℝ : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ)) u :=
  hasStrictFDerivAt_of_hasDerivAt_coord (EuclideanSpace.equiv ι ℝ) hf hg

/-- **Continuous partial derivatives give `C¹`** on `EuclideanSpace ℝ ι` (Rudin, Theorem 9.21):
on an open set `s`, a function whose partial derivatives along the standard basis exist and are
continuous on `s` is `C¹` there, and its derivative takes the value `gᵢ(x)` on `eᵢ`. -/
theorem contDiffOn_one_of_hasDerivAt_single {f : EuclideanSpace ℝ ι → G}
    {g : ι → EuclideanSpace ℝ ι → G} {s : Set (EuclideanSpace ℝ ι)} (hs : IsOpen s)
    (hf : ∀ x ∈ s, ∀ i,
      HasDerivAt (fun r : ℝ ↦ f (x + r • EuclideanSpace.single i 1)) (g i x) 0)
    (hg : ∀ i, ContinuousOn (g i) s) :
    ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, ∀ i, fderiv ℝ f x (EuclideanSpace.single i 1) = g i x :=
  contDiffOn_one_of_hasDerivAt_coord (EuclideanSpace.equiv ι ℝ) hs hf hg

/-- The coordinates `(t, x) ↦ (t, x₀, …)` of `ℝ × EuclideanSpace ℝ ι`, indexed by `Option ι` with
`none` the time coordinate. -/
private noncomputable def timeSpaceCoord (ι : Type*) [Fintype ι] :
    (ℝ × EuclideanSpace ℝ ι) ≃L[ℝ] (Option ι → ℝ) :=
  ((LinearEquiv.piOptionEquivProd (R := ℝ) (M := fun _ : Option ι ↦ ℝ)).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr
      (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv)).symm.toContinuousLinearEquiv

private theorem timeSpaceCoord_symm_single_none :
    (timeSpaceCoord ι).symm (Pi.single none 1) = (1, 0) := by
  ext <;> simp [timeSpaceCoord, LinearEquiv.piOptionEquivProd]

private theorem timeSpaceCoord_symm_single_some (i : ι) :
    (timeSpaceCoord ι).symm (Pi.single (some i) 1) = (0, EuclideanSpace.single i (1 : ℝ)) := by
  ext <;> simp [timeSpaceCoord, LinearEquiv.piOptionEquivProd, Pi.single_apply]

/-- **Continuous partial derivatives give `C¹`** on `ℝ × EuclideanSpace ℝ ι`, with the time partial
derivative `g₀` added to the spatial ones `gᵢ`: on an open set where they exist and are
continuous, `f` is `C¹`, and its derivative takes the values `g₀` on `(1, 0)` and `gᵢ` on
`(0, eᵢ)`. -/
theorem contDiffOn_one_of_hasDerivAt_prod_single {f : ℝ × EuclideanSpace ℝ ι → G}
    {g₀ : ℝ × EuclideanSpace ℝ ι → G} {g : ι → ℝ × EuclideanSpace ℝ ι → G}
    {s : Set (ℝ × EuclideanSpace ℝ ι)} (hs : IsOpen s)
    (hf₀ : ∀ p ∈ s, HasDerivAt (fun r : ℝ ↦ f (p + (r, 0))) (g₀ p) 0)
    (hf : ∀ p ∈ s, ∀ i,
      HasDerivAt (fun r : ℝ ↦ f (p + (0, r • EuclideanSpace.single i 1))) (g i p) 0)
    (hg₀ : ContinuousOn g₀ s) (hg : ∀ i, ContinuousOn (g i) s) :
    ContDiffOn ℝ 1 f s ∧ ∀ p ∈ s, fderiv ℝ f p (1, 0) = g₀ p ∧
      ∀ i, fderiv ℝ f p (0, EuclideanSpace.single i 1) = g i p := by
  have hd (p : ℝ × EuclideanSpace ℝ ι) (hp : p ∈ s) (o : Option ι) :
      HasDerivAt (fun r : ℝ ↦ f (p + r • (timeSpaceCoord ι).symm (Pi.single o 1)))
        (o.elim g₀ g p) 0 := by
    cases o with
    | none => simpa [timeSpaceCoord_symm_single_none] using hf₀ p hp
    | some i => simpa [timeSpaceCoord_symm_single_some] using hf p hp i
  have hc (o : Option ι) : ContinuousOn (fun p ↦ o.elim g₀ g p) s := by
    cases o with
    | none => exact hg₀
    | some i => exact hg i
  obtain ⟨h1, h2⟩ := contDiffOn_one_of_hasDerivAt_coord (timeSpaceCoord ι) hs hd hc
  refine ⟨h1, fun p hp ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · simpa [timeSpaceCoord_symm_single_none] using h2 p hp none
  · simpa [timeSpaceCoord_symm_single_some] using h2 p hp (some i)

omit [Fintype ι] in
/-- **Conversely, a differentiable function has partial derivatives**: if `f` is differentiable
at `x`, then `r ↦ f (x + r eᵢ)` has derivative `fderiv ℝ f x eᵢ` at `0`. This applies in
particular at every point of an open set where `f` is `C¹`. -/
theorem hasDerivAt_single_of_differentiableAt [Finite ι] {f : EuclideanSpace ℝ ι → G}
    {x : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f x) (i : ι) :
    HasDerivAt (fun r : ℝ ↦ f (x + r • EuclideanSpace.single i 1))
      (fderiv ℝ f x (EuclideanSpace.single i 1)) 0 := by
  have := Fintype.ofFinite ι
  exact hf.hasFDerivAt.hasLineDerivAt _

/-- **Conversely, the partial derivatives of a `C¹` function are continuous** on an open set
where it is `C¹`. -/
theorem continuousOn_fderiv_single_of_contDiffOn {f : EuclideanSpace ℝ ι → G}
    {s : Set (EuclideanSpace ℝ ι)} (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) (i : ι) :
    ContinuousOn (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) s :=
  (hf.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const

end TauCeti
