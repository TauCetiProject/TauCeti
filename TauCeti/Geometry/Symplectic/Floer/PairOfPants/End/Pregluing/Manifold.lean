/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.Manifold
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# Pre-gluing a Floer cylinder in a manifold to an end of a pair of pants

Let `u` be a Floer pair of pants in a manifold `M`, a map on `S = ℂ ∖ {0, 1}` in the real
coordinates `ℝ × ℝ ≃ ℂ`, and let `q` be one of its ends. Read in the positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart q`), the end is a Floer half-cylinder `s > 0` for the end
Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`), converging to an orbit as `s → ∞`. Let
`v` be a Floer cylinder for the same data, read in the same coordinates, which converges to this
orbit as `s → -∞`. Such pairs are the pairs of pants broken at the end `q`. On the output end the
positive end chart reverses `s` and `t`, so there `v(-s, -t)` is the cylinder in its own
coordinates.

The first step of gluing a broken pair of pants is the pre-glued pair of pants in `M`, the pre-glued
map `TauCeti.Floer.chartPreglueEndChart` of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.Manifold` for the positive end chart and the
positive end coordinates, made in a chart `φ` of `M` around the orbit. This file shows that it is an
approximate solution of the Floer equation. It is the version with values in a manifold of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing`: for the identity chart of a vector
space it is the pre-glued pair of pants `TauCeti.Floer.preglueEnd`
(`TauCeti.Floer.chartPreglueEndChart_positiveEndChart_refl`).

* **It is smooth** on `S` for every large gluing parameter `R` when `u`, `v` and the orbit are
  (`TauCeti.Floer.eventually_contMDiffOn_chartPreglueEndChart_positiveEndChart`).
* **Off the neck it solves the Floer equation** of the pair of pants: below the height `R - 1` of
  the end `q` and on the rest of `S` it is `u`, and beyond the height `R + 1` it is a translate of
  `v` (`TauCeti.SmoothTwoForm.`
  `isComplexLinearMap_perturbedMFDeriv_chartPreglueEndChart_positiveEndChart`).
* **The error is exponentially small.** If `φ` is a symplectic chart and both pieces converge to the
  orbit exponentially in `C¹`, at the rate `κ`, then for every large `R` the Floer operator of the
  pre-glued pair of pants, in the cylindrical coordinates of the end and measured in the chart, is
  at most `C' e^{-κ R}` (`TauCeti.SmoothTwoForm.IsNondegenerate.`
  `exists_eventually_norm_floerOperator_chartPreglueEndChart_comp_le_of_floer`).

For finite-energy pairs of pants with cylindrical structures and nondegenerate orbits, the
exponential convergence of the ends in a symplectic chart is proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold`. Correcting the
pre-glued pair of pants to a solution is not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)} {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → M}

namespace Floer

/-- For the identity chart of a vector space, the pre-glued pair of pants in a manifold is the
pre-glued pair of pants `TauCeti.Floer.preglueEnd`. -/
theorem chartPreglueEndChart_positiveEndChart_refl (q : Puncture) (x : ℝ → V) (u v : ℝ × ℝ → V)
    (R : ℝ) :
    chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q) (PartialEquiv.refl V) x u v R =
      preglueEnd q x u v R := by
  rw [chartPreglueEndChart_refl, preglueEnd_eq_preglueEndChart]

/-- **For large gluing parameters the pre-glued pair of pants in a manifold is smooth.** Let `u` be
`Cⁿ` on `S`, and let `v` be `Cⁿ` and of period one in `t`. Suppose that in the positive end chart of
`q` the map `u`, as `s → ∞`, and `v`, as `s → -∞`, eventually lie in the source of the chart `φ` of
`M` and converge there to the same `Cⁿ` loop `x` of period one in its target, uniformly in `t`. Then
for every large `R` the pre-glued pair of pants is `Cⁿ` on `S`. -/
theorem eventually_contMDiffOn_chartPreglueEndChart_positiveEndChart {n : ℕ∞}
    (hx : ContDiff ℝ n x) (hxper : Periodic x 1) (hxφ : ∀ t, x t ∈ φ.target)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (huφ : ∀ᶠ s in atTop, ∀ t, u (positiveEndChart q (s, t)) ∈ φ.source)
    (hux : TendstoUniformly (fun s t ↦ φ (u (positiveEndChart q (s, t)))) x atTop)
    (hvφ : ∀ᶠ s in atBot, ∀ t, v (s, t) ∈ φ.source)
    (hvx : TendstoUniformly (fun s t ↦ φ (v (s, t))) x atBot) :
    ∀ᶠ R in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n
      (chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q) φ.toPartialEquiv x u v R)
      thricePuncturedSphereReal := by
  filter_upwards [eventually_contMDiffAt_chartPreglueEndChart
    (isEndChart_positiveEndChart q) hx hxper hxφ
    hvper huφ hux hvφ hvx] with R hR z hz
  obtain ⟨y, rfl⟩ : ∃ y, positiveEndChart q y = z :=
    ⟨_, positiveEndChart_positiveEndCoord q (ne_endCenter hz q)⟩
  exact (hR _ (isLocalDiffeomorphAt_positiveEndChart q _)
    (fun _ ↦ hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    fun _ ↦ hv.contMDiffAt).contMDiffWithinAt

end Floer

namespace SmoothTwoForm

open Floer

variable [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
  {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)} {T₀ : ℝ}

/-- **Off the neck the pre-glued pair of pants in a manifold solves the Floer equation.** Let `K` be
a perturbation equal to `H_q(t) dt` beyond `T₀` on the end `q`, for a Hamiltonian `H_q` of period
one and differentiable in the target point, and let `J(z, y)` be an almost complex structure which
is `J_q(t, y)` beyond `T₀` in the positive end chart of `q`. Let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on `S`, and let `v` be a differentiable Floer cylinder for `J_q` and the end
Hamiltonian `H'_q` of the positive end, of period one in `t`, like the loop `x`. Then for
`R ≥ max 1 T₀` the pre-glued pair of pants solves the Floer equation of `K` and `J` at every point
of `S` off the neck, that is, whose height on the end `q` is not in `[R - 1, R + 1]`. -/
theorem isComplexLinearMap_perturbedMFDeriv_chartPreglueEndChart_positiveEndChart
    (φ : PartialEquiv M V)
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hxper : Periodic x 1) (hv : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I v)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (v z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z).toLinearMap)
    {R : ℝ} (hR : 1 ≤ R) (hRT : T₀ ≤ R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzN : (positiveEndCoord q z).1 ∉ Icc (R - 1) (R + 1)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q) φ x u v R z))
      (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
        (chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q) φ x u v R) z).toLinearMap :=
    by
  have hψ := isEndChart_positiveEndChart q
  have hzc := ne_endCenter hz q
  rcases lt_or_ge (positiveEndCoord q z).1 (R - 1) with h₁ | h₁
  · -- Below the neck the pre-glued map is `u` near `z`.
    exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
      (chartPreglueEndChart_eventuallyEq_of_lt hψ (continuousAt_fst_positiveEndCoord q hzc) h₁)
      (hfloer z hz)
  have h₂ : R + 1 < (positiveEndCoord q z).1 := not_le.1 fun h ↦ hzN ⟨h₁, h⟩
  obtain ⟨ζ, hζ, rfl⟩ : ∃ ζ : ℝ × ℝ, R + 1 < ζ.1 ∧ positiveEndChart q ζ = z :=
    ⟨_, h₂, positiveEndChart_positiveEndCoord q hzc⟩
  have hζT : T₀ ≤ ζ.1 := by linarith
  -- Beyond the neck it is, in the positive end chart, a translate of `v` near `ζ`.
  have hev : chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q) φ x u v R ∘
      positiveEndChart q =ᶠ[𝓝 ζ] fun y ↦ v (y - (2 * R, 0)) :=
    chartPreglueEndChart_comp_chart_eventuallyEq hψ hxper hvper (by linarith) hζ
  have hshift : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun y ↦ v (y - (2 * R, 0))) ζ :=
    (hv _).comp ζ (differentiableAt_id.sub_const _).mdifferentiableAt
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
      (chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q) φ x u v R ∘
        positiveEndChart q) ζ := hshift.congr_of_eventuallyEq hev
  have hwz := ((isLocalDiffeomorphAt_positiveEndChart q ζ).mdifferentiableAt_comp_iff
    (by simp)).1 hw
  rw [hJq ζ hζT, ← isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff hKH hH hHd hζT hwz]
  refine (ω.floerOperator_eq_zero_iff (fun p ↦ Jq p.2) (fun _ _ ↦ 0)
    (fun p ↦ positiveEndHamiltonian H q p.2) hw).1
    (ω.floerOperator_chartPreglueEndChart_comp_eq_zero
      (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) hψ φ hR hxper hvper
      (fun h ↦ absurd h (by linarith)) (fun _ ↦ ?_) fun h ↦ absurd h.2 (by linarith))
  exact (ω.floerOperator_eq_zero_iff (fun p ↦ Jq p.2) (fun _ _ ↦ 0)
    (fun p ↦ positiveEndHamiltonian H q p.2) (hv _)).2 (hvF _)

/-- **The pre-gluing error of a Floer pair of pants in a manifold is exponentially small.** Let `K`
be a perturbation equal to `H_q(t) dt` beyond `T₀ > 0` on the end `q`, for a Hamiltonian `H_q` of
period one and differentiable in the target point, and let `u` be differentiable on `S` and solve
the Floer equation `(du - X_K)^{0,1} = 0` there for an almost complex structure `J(z, y)` which is
`J_q(t, y)` beyond `T₀` in the positive end chart `φ'_q` of `q`. Let `v` be a differentiable Floer
cylinder in `M` for `J_q` and the end Hamiltonian `H'_q` of the positive end, of period one in `t`.

Let `φ` be a smooth partial diffeomorphism from `M` to `V` which over `B ⊆ φ.source` pulls the
symplectic form `ω₀` back to the nondegenerate form `ω`, reads `H'_q` as a `C²` Hamiltonian `F` on
`V`, and `J_q` as almost complex structures `J'_t`, continuous over the interior of `φ(B)`, and let
`x` be an orbit of `F` of period one in the interior of `φ(B)`. Suppose that `u ∘ φ'_q`, as `s → ∞`,
and `v`, as `s → -∞`, lie eventually in `B` and converge in the chart to `x` in `C¹` at the
exponential rate `κ > 0`. Then for every large `R` the Floer operator of the pre-glued pair of
pants, read in the positive end chart and measured in the chart `φ`, is at most `C' e^{-κ R}` on
`(T₀, ∞) × [0, 1]`. -/
theorem IsNondegenerate.exists_eventually_norm_floerOperator_chartPreglueEndChart_comp_le_of_floer
    [FiniteDimensional ℝ V] (hω : ω.IsNondegenerate) {ω₀ : SymplecticForm V} {B : Set M}
    {J' : ℝ → V → AlmostComplexStructure V} {F : ℝ → V → ℝ} {C κ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) (hT₀ : 0 < T₀)
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    (hud : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hvd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (v z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z).toLinearMap)
    (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ a b : TangentSpace I y,
      ω.eval₂ y a b = ω₀ (mvfderiv I φ y a) (mvfderiv I φ y b))
    (hHF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, positiveEndHamiltonian H q t =ᶠ[𝓝 y] F t ∘ φ)
    (hF : ContDiff ℝ 2 (uncurry F))
    (hJJ' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B,
      IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hJ' : ContinuousOn (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
      (Icc (0 : ℝ) 1 ×ˢ interior (φ '' B)))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F t) (x t)) t) (hxper : Periodic x 1)
    (hxB : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ interior (φ '' B)) (hκ : 0 < κ)
    (huB : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, u (positiveEndChart q (s, t)) ∈ B)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖φ (u (positiveEndChart q (s, t))) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ u ∘ positiveEndChart q) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω₀.hamiltonianVectorField (F t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvB : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ B)
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (v (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω₀.hamiltonianVectorField (F t) (x t))‖ ≤ C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi T₀ ×ˢ Icc (0 : ℝ) 1,
      ‖mvfderiv I φ ((chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q)
          φ.toPartialEquiv x u v R ∘ positiveEndChart q) z)
        (ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2)
          (chartPreglueEndChart (positiveEndChart q) (positiveEndCoord q) φ.toPartialEquiv x u v R ∘
            positiveEndChart q) z)‖ ≤ C' * Real.exp (-(κ * R)) := by
  -- On the part `s > 0` of the positive end chart, `u` is differentiable.
  have hud' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ) :=
    have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
    (hud _ hS).mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)
  have hud'' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ positiveEndChart q) ζ :=
    (hud' ζ hζ).comp ζ
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ).mdifferentiableAt
  -- The Floer equation on `S` reads, in the positive end chart, as the cylinder equation.
  have huF : ∀ ζ ∈ Ioi T₀ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) ζ = 0 := by
    intro ζ hζ
    have hζ₁ : T₀ < ζ.1 := hζ.1
    have hζ₀ := hT₀.trans hζ₁
    refine (ω.floerOperator_eq_zero_iff (fun p ↦ Jq p.2) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (hud'' ζ hζ₀)).2 ?_
    have h := hfloer _ (positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ₀)
    rw [hJq ζ hζ₁.le] at h
    exact isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd hζ₁.le
      (hud' ζ hζ₀) h
  obtain ⟨C', hC'⟩ := hω.exists_eventually_norm_floerOperator_chartPreglueEndChart_comp_le
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) (S := univ) (T := T₀)
    (J' := fun t y ↦ (J' t y).toLinearMap.toContinuousLinearMap)
    (isEndChart_positiveEndChart q) hBφ hφ hHF hF
    (fun t ht y hy ↦ (isComplexLinearMap_iff_apply _ _ _).1 (hJJ' t ht y hy)) hJ' hx hxper hxB hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦ hud'' (s, t) hs) huB hu hdu huF
    (Eventually.of_forall fun s t _ ↦ hvd (s, t)) hvB hv hdv hvper fun z _ ↦
      (ω.floerOperator_eq_zero_iff (fun p ↦ Jq p.2) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (hvd z)).2 (hvF z)
  exact ⟨C', hC'.mono fun R hR z hz ↦ hR z hz (mem_univ _)⟩

end SmoothTwoForm

end TauCeti
