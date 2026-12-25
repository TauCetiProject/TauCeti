/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Orbit

/-!
# The ends of a map on a sphere with moving input ends whose ends are orbits

A sphere with moving input ends has input ends with centers `c i` and nonzero scales `a i`,
indexed by a finite type `ι`, and an output end at `∞`; it is the plane minus the centers, with
the Hamiltonian perturbation `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. The input end
`i` is read in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` and the output end in the
positive end chart `φ'_∞`. Let `u` be a map whose ends, read in these charts, are one-periodic
orbits `x i` of `H i` and `x_out` of `t ↦ -Hout(-t)` beyond a height `R`. This file shows, in the
namespace `TauCeti.SymplecticForm`:

* **An end that is an orbit solves the Floer equation.** If one end of `u` is an orbit beyond `R`,
  then `u` solves the Floer equation of every family of structures beyond `max R 2` on that end,
  whatever its other ends are
  (`isComplexLinearMap_perturbedFDeriv_realChart_of_orbit`,
  `isComplexLinearMap_perturbedFDeriv_positiveEndChart_inf_of_orbit`).
* **The end hypotheses.** For every family of almost complex structures `J`, the map `u` solves
  the Floer equation beyond `max R 2` on every end, and its loops converge to the orbits with
  slice defects tending to zero
  (`isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_movingEnds_of_orbit`): these are
  the end hypotheses of the Fredholm theory of spheres with moving input ends, as in
  `finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds`.
* **Two structures on the ends.** Beyond `max R 2`, the coefficient fields on conformal jets of
  the linearized operators along `u` of two families of structures `J`, `J'` differ by at most
  `(1 + κ ‖D_t‖) ‖J(z, x t) - J'(z, x t)‖`, for `D_t = dX_{H_e(t)}(x(t))`, with `κ = 1 / 2π` on
  the input ends (`norm_floerConformalJetCoeff_sub_le_of_movingEnds_realChart_of_orbit`) and
  `κ = 1 / π` on the output end
  (`norm_floerConformalJetCoeff_sub_le_of_movingEnds_positiveEndChart_inf_of_orbit`).

Both read the chart facts of
`TauCeti.Floer.exists_det_fderiv_eq_sq_and_perturbationPullback_realChart_of_two_le` and
`TauCeti.Floer.exists_det_fderiv_eq_sq_and_perturbationPullback_positiveEndChart_inf` along the
orbits, and apply the chart-free results
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit` and
`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit`.
-/

public section

noncomputable section

open Set Function Filter Real TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The ends of a map whose ends are orbits -/

omit [FiniteDimensional ℝ V] in
/-- **An input end that is an orbit.** On the part `s > max R 2` of the input end `i`, read in the
chart `ψ_i`, where `(K_s, K_t)` is the datum of a sphere with moving input ends and `u ∘ ψ_i` is
the orbit `x` of `H i` beyond `R`, the point `ψ_i ζ` is no center, the chart `ψ_i` is holomorphic
at `ζ` with Jacobian `r²` for some `r > 0`, the datum is `C²` in the target point at `ψ_i ζ`, the
weight satisfies `ρ^(-1/2) ≤ r / 2π`, the datum pulls back to `H_i(t) dt` and `u ∘ ψ_i` is the
stationary cylinder over `x` near `ζ`: the hypotheses of the chart lemmas along an orbit. The
chart facts are those of
`TauCeti.Floer.exists_det_fderiv_eq_sq_and_perturbationPullback_realChart_of_two_le`. -/
private theorem realChart_end_of_orbit {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} {x : ℝ → V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1) :
    (∀ j, Complex.equivRealProdCLM.symm
      (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) ≠ c j) ∧
    ∃ r, 0 < r ∧ DifferentiableAt ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ ∧
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ :
        ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∧
    (fderiv ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ).det = r ^ 2 ∧
    ContDiff ℝ 2 (Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) ∧
    ContDiff ℝ 2 (Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) ∧
    (√(movingEndsWeight c (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))⁻¹ ≤
      (2 * π)⁻¹ * r ∧
    Floer.perturbationPullback (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) Ks Kt
      stdComplexLineReal ζ = 0 ∧
    Floer.perturbationPullback (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) Ks Kt
      stdComplexLineImag ζ = H i ζ.2 ∧
    u ∘ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2 := by
  have hζR : R < ζ.1 := (le_max_left R 2).trans_lt hζ
  have hζ2 : 2 ≤ ζ.1 := (le_max_right R 2).trans hζ.le
  obtain ⟨r, hr, hψ, hψJ, hdet, hKK, hKs₀, hKtH, hρ⟩ :=
    exists_det_fderiv_eq_sq_and_perturbationPullback_realChart_of_two_le hH hHs hHout hHouts ha
      hsep hout i hζ2
  -- The perturbation near `ψ_i ζ` is that of the end.
  have hpb (v : ℝ × ℝ) : Floer.perturbationPullback
      (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) Ks Kt v ζ =
      Floer.perturbationPullback (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) v ζ := by
    funext y
    simp only [Floer.perturbationPullback_apply, (hK ζ hζR).1, (hK ζ hζR).2]
  refine ⟨equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
    (by linarith), r, hr, hψ, hψJ, hdet, by rw [(hK ζ hζR).1]; exact hKK 1,
    by rw [(hK ζ hζR).2]; exact hKK Complex.I, hρ, by rw [hpb, hKs₀], by rw [hpb, hKtH], ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζR] with ζ' hζ'
  exact hux ζ' hζ'

omit [FiniteDimensional ℝ V] in
/-- **The output end that is an orbit.** On the part `s > max R 2` of the output end, read in the
positive end chart `φ'_∞`, where `(K_s, K_t)` is the datum of a sphere with moving input ends and
`u ∘ φ'_∞` is the orbit `x` of `t ↦ -Hout(-t)` beyond `R`, the point `φ'_∞ ζ` is no center, the
chart is holomorphic at `ζ` with Jacobian `r²` for some `r > 0`, the datum is `C²` in the target
point at `φ'_∞ ζ`, the weight satisfies `ρ^(-1/2) ≤ r / π`, the datum pulls back to
`-Hout(-t) dt` and `u ∘ φ'_∞` is the stationary cylinder over `x` near `ζ`. The chart facts are
those of `TauCeti.Floer.exists_det_fderiv_eq_sq_and_perturbationPullback_positiveEndChart_inf`. -/
private theorem positiveEndChart_inf_end_of_orbit {H : ι → ℝ → V → ℝ}
    {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {x : ℝ → V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1) :
    (∀ j, Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) ≠ c j) ∧
    ∃ r, 0 < r ∧ DifferentiableAt ℝ (positiveEndChart inf) ζ ∧
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (positiveEndChart inf) ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∧
    (fderiv ℝ (positiveEndChart inf) ζ).det = r ^ 2 ∧
    ContDiff ℝ 2 (Ks (positiveEndChart inf ζ)) ∧ ContDiff ℝ 2 (Kt (positiveEndChart inf ζ)) ∧
    (√(movingEndsWeight c (positiveEndChart inf ζ)))⁻¹ ≤ π⁻¹ * r ∧
    Floer.perturbationPullback (positiveEndChart inf) Ks Kt stdComplexLineReal ζ = 0 ∧
    Floer.perturbationPullback (positiveEndChart inf) Ks Kt stdComplexLineImag ζ =
      (fun y ↦ -Hout (-ζ.2) y) ∧
    u ∘ positiveEndChart inf =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2 := by
  have hζR : R < ζ.1 := (le_max_left R 2).trans_lt hζ
  have hζ2 : 2 ≤ ζ.1 := (le_max_right R 2).trans hζ.le
  obtain ⟨r, hr, hψ, hψJ, hdet, hKK, hKs₀, hKtH, hρ⟩ :=
    exists_det_fderiv_eq_sq_and_perturbationPullback_positiveEndChart_inf hH hHs hHout hHouts ha
      hout hζ2
  -- The perturbation near `φ'_∞ ζ` is that of the end.
  have hpb (v : ℝ × ℝ) : Floer.perturbationPullback (positiveEndChart inf) Ks Kt v ζ =
      Floer.perturbationPullback (positiveEndChart inf)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) v ζ := by
    funext y
    simp only [Floer.perturbationPullback_apply, (hK ζ hζR).1, (hK ζ hζR).2]
  refine ⟨equivRealProdCLM_symm_positiveEndChart_inf_ne
    (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) (by linarith), r, hr, hψ, hψJ, hdet,
    by rw [(hK ζ hζR).1]; exact hKK 1, by rw [(hK ζ hζR).2]; exact hKK Complex.I, hρ,
    by rw [hpb, hKs₀], by rw [hpb, hKtH], ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζR] with ζ' hζ'
  exact hux ζ' hζ'

/-- **An input end that is an orbit solves the Floer equation.** Let `(K_s, K_t)` be the datum of a
sphere with moving input ends on the part `s > R` of the input end `i`, read in the chart `ψ_i`, and
let `u ∘ ψ_i` be an orbit `x` of `H i` beyond `R`. Then `u` solves the Floer equation of
`(J, K_s, K_t)`, for every family of almost complex structures `J`, at every point `ψ_i ζ` with
`s > max R 2` at which it is differentiable. The other ends of `u` are arbitrary. -/
theorem isComplexLinearMap_perturbedFDeriv_realChart_of_orbit (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1)
    (hu : DifferentiableAt ℝ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨-, r, hr, hψ, hψJ, hdet, hKs, hKt, -, hKs₀, hKtH, hux'⟩ :=
    realChart_end_of_orbit hH hHs hHout hHouts ha hsep hout hK hux hζ
  exact ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit hψ hψJ
    (by rw [hdet]; positivity) (hKs.differentiable two_ne_zero _)
    (hKt.differentiable two_ne_zero _) hKs₀ hKtH (hx ζ.2) hux' hu _

/-- **The output end that is an orbit solves the Floer equation.** Let `(K_s, K_t)` be the datum of
a sphere with moving input ends on the part `s > R` of the output end, read in the positive end
chart `φ'_∞`, and let `u ∘ φ'_∞` be an orbit `x` of `t ↦ -Hout(-t)` beyond `R`. Then `u` solves the
Floer equation of `(J, K_s, K_t)`, for every family of almost complex structures `J`, at every point
`φ'_∞ ζ` with `s > max R 2` at which it is differentiable. The input ends of `u` are arbitrary. -/
theorem isComplexLinearMap_perturbedFDeriv_positiveEndChart_inf_of_orbit (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart inf ζ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨-, r, hr, hψ, hψJ, hdet, hKs, hKt, -, hKs₀, hKtH, hux'⟩ :=
    positiveEndChart_inf_end_of_orbit hH hHs hHout hHouts ha hout hK hux hζ
  exact ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit
    (He := fun t y ↦ -Hout (-t) y) hψ hψJ (by rw [hdet]; positivity)
    (hKs.differentiable two_ne_zero _) (hKt.differentiable two_ne_zero _) hKs₀ hKtH (hx ζ.2)
    hux' hu _

/-- **The ends of a map whose ends are orbits.** Let `(J, K_s, K_t)` be Floer data on a sphere
with moving input ends whose perturbation is `puncturedSpherePerturbation c a H Hout` beyond the
height `R` of every end, and let `u` be differentiable off the centers, with `u ∘ ψ_i` an orbit
`x i` of `H i` and `u ∘ φ'_∞` an orbit `x_out` of `t ↦ -Hout(-t)` beyond `R`. Then `u` solves the
Floer equation of `(J, K_s, K_t)` beyond `max R 2` on every end, for every `J`, and its loops
converge to the orbits with slice defects tending to zero: the end hypotheses of the Fredholm
theory of spheres with moving input ends, as in
`finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds`. -/
theorem isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_movingEnds_of_orbit
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ι → ℝ → V}
    (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t) {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) {Ks Kt : ℝ × ℝ → V → ℝ} {R : ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → DifferentiableAt ℝ u z)
    (hux : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = x i ζ.2)
    (huxout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = xout ζ.2) :
    (∀ i (ζ : ℝ × ℝ), max R 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ ζ : ℝ × ℝ, max R 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1)) ∧
    (∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1)) ∧
    TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1) := by
  have hlim (i : ι) := tendstoUniformly_and_sliceDefect_of_forall_le_eq (hx i)
    (u := u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (T := R + 1)
    fun ζ hζ ↦ hux i ζ (by linarith)
  have hlimout := tendstoUniformly_and_sliceDefect_of_forall_le_eq hxout
    (u := u ∘ positiveEndChart inf) (T := R + 1) fun ζ hζ ↦ huxout ζ (by linarith)
  refine ⟨fun i ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun i ↦ (hlim i).1.tendstoUniformlyOn,
    fun i ↦ (hlim i).2.tendstoUniformlyOn, hlimout.1.tendstoUniformlyOn,
    hlimout.2.tendstoUniformlyOn⟩
  · exact ω.isComplexLinearMap_perturbedFDeriv_realChart_of_orbit hH hHs hHout hHouts ha hsep hout
      (hx i) J (hK i) (hux i) hζ
      (hu _ (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
        (by linarith [le_max_right R 2])))
  · exact ω.isComplexLinearMap_perturbedFDeriv_positiveEndChart_inf_of_orbit hH hHs hHout hHouts ha
      hout hxout J hKout huxout hζ (hu _ (equivRealProdCLM_symm_positiveEndChart_inf_ne
        (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) (by linarith [le_max_right R 2])))

/-! ### Two structures on the ends -/

/-- **Two structures on an input end that is an orbit.** Let `(K_s, K_t)` be the datum of a sphere
with moving input ends on the part `s > R` of the input end `i`, read in the chart `ψ_i`, and let
`u` be differentiable off the centers, with `u ∘ ψ_i` the orbit `x` of `H i` beyond `R`. Then at
every point `ψ_i ζ` with `s > max R 2`, the coefficient fields on conformal jets of the linearized
operators along `u` of two families of structures `J`, `J'` differ by at most
`(1 + ‖D_t‖ / 2π) ‖J(ψ_i ζ, x t) - J'(ψ_i ζ, x t)‖`, for `D_t = dX_{H_i(t)}(x(t))`. -/
theorem norm_floerConformalJetCoeff_sub_le_of_movingEnds_realChart_of_orbit (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (J J' : ℝ × ℝ → V → AlmostComplexStructure V) {Ks Kt : ℝ × ℝ → V → ℝ} {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → DifferentiableAt ℝ u z)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1) :
    ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) -
        ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)‖ ≤
      (1 + (2 * π)⁻¹ * ‖fderiv ℝ (ω.hamiltonianVectorField (H i ζ.2)) (x ζ.2)‖) *
        ‖(J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
              (x ζ.2)).toLinearMap.toContinuousLinearMap -
          (J' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
              (x ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  obtain ⟨hne, r, hr, hψ, hψJ, hdet, hKs, hKt, hρ, hKs₀, hKtH, hux'⟩ :=
    realChart_end_of_orbit hH hHs hHout hHouts ha hsep hout hK hux hζ
  exact ω.norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit hψ hψJ hdet hr hKs
    hKt hKs₀ hKtH (hx ζ.2) hux' (hu _ hne) hρ (by positivity)

/-- **Two structures on the output end that is an orbit.** Let `(K_s, K_t)` be the datum of a
sphere with moving input ends on the part `s > R` of the output end, read in the positive end
chart `φ'_∞`, and let `u` be differentiable off the centers, with `u ∘ φ'_∞` the orbit `x` of
`t ↦ -Hout(-t)` beyond `R`. Then at every point `φ'_∞ ζ` with `s > max R 2`, the coefficient
fields on conformal jets of the linearized operators along `u` of two families of structures `J`,
`J'` differ by at most `(1 + ‖D_t‖ / π) ‖J(φ'_∞ ζ, x t) - J'(φ'_∞ ζ, x t)‖`, for
`D_t = dX_{-Hout(-t)}(x(t))`. -/
theorem norm_floerConformalJetCoeff_sub_le_of_movingEnds_positiveEndChart_inf_of_orbit
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (J J' : ℝ × ℝ → V → AlmostComplexStructure V) {Ks Kt : ℝ × ℝ → V → ℝ} {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → DifferentiableAt ℝ u z)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1) :
    ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (positiveEndChart inf ζ) -
        ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart inf ζ)‖ ≤
      (1 + π⁻¹ * ‖fderiv ℝ (ω.hamiltonianVectorField fun y ↦ -Hout (-ζ.2) y) (x ζ.2)‖) *
        ‖(J (positiveEndChart inf ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap -
          (J' (positiveEndChart inf ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  obtain ⟨hne, r, hr, hψ, hψJ, hdet, hKs, hKt, hρ, hKs₀, hKtH, hux'⟩ :=
    positiveEndChart_inf_end_of_orbit hH hHs hHout hHouts ha hout hK hux hζ
  exact ω.norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit
    (He := fun t y ↦ -Hout (-t) y) hψ hψJ hdet hr hKs hKt hKs₀ hKtH (hx ζ.2) hux' (hu _ hne) hρ
    (by positivity)

end TauCeti.SymplecticForm
