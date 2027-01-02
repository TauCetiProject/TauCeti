/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.Pullback
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback

/-!
# The perturbation datum of a sphere with moving input ends in its end charts

On a sphere with moving input ends all ends are read in positive end charts
(`TauCeti.Floer.movingEndChart`). This file shows that a perturbation datum which far out is
`H_i(t) dt` on the input end `i` and `H_∞(t) dt` on the output end is there `H_i(t) dt` on the input
end `i`, and `H'_∞(t) dt` with `H'_∞(t, x) = -H_∞(-t, x)` on the output end, whose positive end
chart reverses both coordinates. These are the end Hamiltonians `e.elim (fun t y ↦ -Hout (-t) y) H`
of the associativity family in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity`.

## Main results

* `TauCeti.Floer.perturbationPullback_movingEndChart`: in the chart of every end the datum is the
  end Hamiltonian times `dt`.
* `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_image_movingEndChart`: where the datum is
  `H_e(t) dt`, the energy of a map over a part of an end, computed in its chart.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product.
-/

public section

open MeasureTheory Set TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.Floer

variable {ι X : Type*}

/-- **The datum of a sphere with moving input ends in its end charts.** Let the datum `K` be
`H_i(t) dt` beyond the height `T₀` on every input end `i`, in the coordinates of the end lift
`z ↦ c i + a i φ₀(z)`, and `H_∞(t) dt` beyond `T₀` on the output end, in those of `φ_∞`. Then in the
positive end chart of every end it is there the end Hamiltonian times `dt`: `H i` on the input end
`i`, and `(t, x) ↦ -Hout (-t) x` on the output end `none`. The datum
`TauCeti.Floer.puncturedSpherePerturbation` satisfies the hypotheses with `T₀ = 2`
(`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift`,
`TauCeti.Floer.puncturedSpherePerturbation_cylindricalEndLift_inf`). -/
theorem perturbationPullback_movingEndChart {K : ℂ → X → ℂ →L[ℝ] ℝ} {c a : ι → ℂ}
    {H : ι → ℝ → X → ℝ} {Hout : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * zero.cylindricalEndLift z) x (a i * (deriv zero.cylindricalEndLift z * v)) =
        v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (e : Option ι) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (v : ℝ × ℝ) :
    perturbationPullback (movingEndChart c a e)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ =
      fun x ↦ v.2 * e.elim (fun t y ↦ -Hout (-t) y) H ζ.2 x := by
  funext x
  cases e with
  | none =>
    rw [movingEndChart_none, perturbationPullback_positiveEndChart,
      perturbationPullback_endChart_eq_cylindricalEndLift]
    dsimp only
    rw [hKH' _ _ _ (by simpa using hζ)]
    simp
  | some i =>
    rw [movingEndChart_some,
      perturbationPullback_realChart K (hasDerivAt_add_mul_cylindricalEndLift _ _ _), mul_assoc,
      hKH i _ _ _ (by simpa using hζ)]
    simp

section Manifold

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {c a : ι → ℂ}
  {Ks Kt : ℝ × ℝ → M → ℝ}

/-- Where the pullback of a datum along an end chart is `h dt`, with `h` differentiable, both
components of the datum are differentiable. -/
theorem mdifferentiable_of_perturbationPullback_movingEndChart {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} {h : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ) h)
    (hK : ∀ v, perturbationPullback (movingEndChart c a e) Ks Kt v ζ = fun x ↦ v.2 * h x) :
    MDifferentiable I 𝓘(ℝ) (Ks (movingEndChart c a e ζ)) ∧
      MDifferentiable I 𝓘(ℝ) (Kt (movingEndChart c a e ζ)) := by
  have hd : fderiv ℝ (movingEndChart c a e) ζ ≠ 0 := fun h₀ ↦ by
    simpa [h₀, ContinuousLinearMap.det] using det_fderiv_movingEndChart_pos (c := c) ha ζ
  obtain ⟨c₁, c₂, h₁, h₂⟩ := exists_eq_mul_of_perturbationPullback
    (isComplexLinearMap_fderiv_movingEndChart c a e ζ) hd (h := h)
    (by rw [hK]; ext; simp [stdComplexLineReal]) (by rw [hK]; ext; simp [stdComplexLineImag])
  exact ⟨h₁ ▸ hh.const_smul c₁, h₂ ▸ hh.const_smul c₂⟩

end Manifold

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {c a : ι → ℂ} {Ks Kt : ℝ × ℝ → M → ℝ}
  {H : Option ι → ℝ → M → ℝ} {T₀ : ℝ}

/-- **The energy of a map over a part of an end.** Let the perturbation `(K_s, K_t)` be `H_e(t) dt`
in the chart `φ_e` of the end `e`, beyond the height `T₀`. For a set `P` of heights above `T₀` whose
points lie on the sphere, the energy of `u` over the image `φ_e(P × [0, 1))` is the energy of
`u ∘ φ_e` over `P × [0, 1)`, for the datum `H_e(t) dt`. -/
theorem setIntegral_floerEnergyDensity_image_movingEndChart {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H e t))
    (hKH : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v,
      perturbationPullback (movingEndChart c a e) Ks Kt v ζ = fun x ↦ v.2 * H e ζ.2 x)
    [Finite ι] {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u (movingEndsDomain c))
    {P : Set ℝ} (hP : MeasurableSet P) (hPT : ∀ s ∈ P, T₀ ≤ s)
    (hPc : ∀ ζ ∈ P ×ˢ Ico (0 : ℝ) 1, movingEndChart c a e ζ ∈ movingEndsDomain c) :
    ∫ z in movingEndChart c a e '' (P ×ˢ Ico 0 1), ω.floerEnergyDensity Ks Kt u z =
      ∫ z in P ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H e w.2)
        (u ∘ movingEndChart c a e) z := by
  have hs : MeasurableSet (P ×ˢ Ico (0 : ℝ) 1) := hP.prod measurableSet_Ico
  have hK (w) (hw : w ∈ P ×ˢ Ico (0 : ℝ) 1) :=
    mdifferentiable_of_perturbationPullback_movingEndChart ha (hHd w.2) (hKH w (hPT _ hw.1))
  rw [ω.integral_floerEnergyDensity_image hs (injOn_movingEndChart ha P)
    (fun w _ ↦ (contDiff_movingEndChart c a e (n := 1)).differentiable one_ne_zero w)
    (fun w _ ↦ det_fderiv_movingEndChart_nonneg c a e w)
    (fun w hw ↦ hu.mdifferentiableAt ((isOpen_movingEndsDomain c).mem_nhds (hPc w hw)))
    (fun w hw ↦ (hK w hw).1 _) (fun w hw ↦ (hK w hw).2 _)]
  refine setIntegral_congr_fun hs fun w hw ↦ ω.floerEnergyDensity_congr_perturbation _ ?_ ?_
  · rw [hKH w (hPT _ hw.1)]
    simp [stdComplexLineReal]
  · rw [hKH w (hPT _ hw.1)]
    simp [stdComplexLineImag]

end TauCeti.SmoothTwoForm
