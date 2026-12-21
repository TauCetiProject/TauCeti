/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Orbit
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# The index on spheres with moving input ends for any compatible structures

A sphere with moving input ends has input ends with centers `c i` and nonzero scales `a i`,
indexed by a finite type `ι`, and an output end at `∞`; it is the plane minus the centers,
`U = ℂ ∖ {c i}`, with the Hamiltonian perturbation
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. The input end `i` is read in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` and the output end in the positive end chart `φ'_∞`. The
members of the associativity family of the pair-of-pants product are Floer data on such spheres.

The index formula on these spheres,
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds`,
is stated for the complex structure `i`. This file removes that restriction, in the namespace
`TauCeti.SymplecticForm`.

* **Continuity along a family of end structures.** Let `u` be a map whose ends are one-periodic
  orbits `x_i` and `x_out` beyond a height `R`, and let `(J_p, K_s, K_t)` be a family of Floer
  data whose perturbation is `puncturedSpherePerturbation c a H Hout` beyond `R` and whose
  structures are there structures `J_{p,i}(t)` and `J_{p,out}(t)` of the end coordinate, which may
  move with `p`. If these end structures along the orbits depend continuously on `(p, t)`, the
  realizations `D_u : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer operators of the members
  depend continuously on `p` in the operator norm
  (`continuousOn_floerConformalSobolevOperator_movingEnds_of_endStructure_family`). Far out on an
  end the coefficient fields of two members differ by the difference of their end structures
  along the orbit (`norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit`).
* **The Fredholm property and the index along such a family.** Along a preconnected set of real
  parameters, with nondegenerate orbits and structures compatible with `ω` along `u`, all members
  are Fredholm as soon as one is, with the same index
  (`isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_endStructure_family`).
* **The index formula.** For `F` a finite-dimensional complex inner product space of complex
  dimension `n`, with `ω = Im ⟪·, ·⟫`, and Floer data `(J, K_s, K_t)` which beyond the height `R`
  are `C¹` families of structures `J_e i (t)` and `J_out (t)` and the perturbation
  `puncturedSpherePerturbation c a H Hout`, along a map `u` whose ends are nondegenerate orbits
  `y i` and `y_∞` there, with `J` taming `ω` and compatible with `ω` along `u`, the operator is
  Fredholm of index `∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`
  (`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure`). The
  structures `J` are joined to `i` through the path of structures whose Cayley coordinates run
  along a segment (`TauCeti.Floer.pathAlmostComplex`), which stays compatible with `ω` along `u`
  and moves the end structures continuously.

These are the counterparts for spheres with moving input ends of the pair-of-pants results
`isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family` and
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the homotopy invariance of the index of `∂s + J ∂t + S`,
  which depends on the almost complex structures only through a contractible choice.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the operators of punctured spheres in terms of the
  Conley–Zehnder indices of their ends, and the associativity of the pair-of-pants product through
  families of four-punctured spheres.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The ends of a map whose ends are orbits -/

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **An input end that is an orbit.** On the part `s > max R 2` of the input end `i`, read in the
chart `ψ_i`, where `(K_s, K_t)` is the datum of a sphere with moving input ends and `u ∘ ψ_i` is
the orbit `x` of `H i` beyond `R`, the chart `ψ_i` has the conformal scale `r = 2π ‖ψ_i ζ - c i‖`,
the weight satisfies `ρ^(-1/2) ≤ r / 2π`, the datum pulls back to `H_i(t) dt` and `u ∘ ψ_i` is the
stationary cylinder over `x` near `ζ`: the hypotheses of the chart lemmas along an orbit. -/
private theorem realChart_end_of_orbit {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (ha : ∀ i, a i ≠ 0)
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
    DifferentiableAt ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ ∧
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ :
        ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∧
    (fderiv ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ).det =
      (2 * π * ‖Complex.equivRealProdCLM.symm
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) - c i‖) ^ 2 ∧
    0 < 2 * π * ‖Complex.equivRealProdCLM.symm
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) - c i‖ ∧
    (√(movingEndsWeight c (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))⁻¹ ≤
      (2 * π)⁻¹ * (2 * π * ‖Complex.equivRealProdCLM.symm
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) - c i‖) ∧
    Floer.perturbationPullback (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) Ks Kt
      stdComplexLineReal ζ = 0 ∧
    Floer.perturbationPullback (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) Ks Kt
      stdComplexLineImag ζ = H i ζ.2 ∧
    u ∘ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2 := by
  set ψ := realChart fun z ↦ c i + a i * zero.cylindricalEndLift z
  have hζR : R < ζ.1 := (le_max_left R 2).trans_lt hζ
  have hζ2 : 2 ≤ ζ.1 := (le_max_right R 2).trans hζ.le
  have hf := hasDerivAt_add_mul_cylindricalEndLift (c i) (a i) (Complex.equivRealProdCLM.symm ζ)
  have hd := norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub (c i) (a i) ζ
  have hd0 : 0 < ‖Complex.equivRealProdCLM.symm (ψ ζ) - c i‖ := by
    have := norm_pos_iff.2 (ha i)
    rw [hd]
    positivity
  have hne : ∀ j, Complex.equivRealProdCLM.symm (ψ ζ) ≠ c j := by
    rw [equivRealProdCLM_symm_realChart]
    exact add_mul_cylindricalEndLift_ne hsep (ha i) (by simp; linarith)
  have hpb := perturbationPullback_realChart_puncturedSpherePerturbation_of_two_le (Hout := Hout)
    hH ha hsep hout i hζ2
  -- The perturbation and the map near `ψ ζ` are those of the end.
  have hpb' (v : ℝ × ℝ) : Floer.perturbationPullback ψ Ks Kt v ζ =
      Floer.perturbationPullback ψ
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) v ζ := by
    funext y
    simp only [Floer.perturbationPullback_apply, (hK ζ hζR).1, (hK ζ hζR).2]
  refine ⟨hne, (TauCeti.Complex.hasFDerivAt_realChart hf).differentiableAt,
    isComplexLinearMap_fderiv_realChart hf,
    by rw [det_fderiv_realChart_add_mul_cylindricalEndLift]; ring, by positivity, ?_,
    by rw [hpb', hpb]; funext y; simp [stdComplexLineReal_eq],
    by rw [hpb', hpb]; funext y; simp [stdComplexLineImag_eq], ?_⟩
  · rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact inv_sqrt_movingEndsWeight_le_norm_sub i (hne i)
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζR] with ζ' hζ'
    exact hux ζ' hζ'

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **The output end that is an orbit.** On the part `s > max R 2` of the output end, read in the
positive end chart `φ'_∞`, where `(K_s, K_t)` is the datum of a sphere with moving input ends and
`u ∘ φ'_∞` is the orbit `x` of `t ↦ -Hout(-t)` beyond `R`, the chart has the conformal scale
`r = 2π ‖φ'_∞ ζ‖`, the weight satisfies `ρ^(-1/2) ≤ r / π`, the datum pulls back to
`-Hout(-t) dt` and `u ∘ φ'_∞` is the stationary cylinder over `x` near `ζ`. -/
private theorem positiveEndChart_inf_end_of_orbit {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}
    (hHout : Periodic Hout 1) (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {x : ℝ → V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1) :
    (∀ j, Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) ≠ c j) ∧
    DifferentiableAt ℝ (positiveEndChart inf) ζ ∧
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (positiveEndChart inf) ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∧
    (fderiv ℝ (positiveEndChart inf) ζ).det =
      (2 * π * ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖) ^ 2 ∧
    0 < 2 * π * ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ ∧
    (√(movingEndsWeight c (positiveEndChart inf ζ)))⁻¹ ≤
      π⁻¹ * (2 * π * ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖) ∧
    Floer.perturbationPullback (positiveEndChart inf) Ks Kt stdComplexLineReal ζ = 0 ∧
    Floer.perturbationPullback (positiveEndChart inf) Ks Kt stdComplexLineImag ζ =
      (fun y ↦ -Hout (-ζ.2) y) ∧
    u ∘ positiveEndChart inf =ᶠ[𝓝 ζ] fun ζ' ↦ x ζ'.2 := by
  set w := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  have hζR : R < ζ.1 := (le_max_left R 2).trans_lt hζ
  have hζ2 : 2 ≤ ζ.1 := (le_max_right R 2).trans hζ.le
  have hnorm : ‖w‖ = 2 * Real.exp (2 * π * ζ.1) := by
    simpa using norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2
  have hw1 : 1 ≤ ‖w‖ := by
    rw [hnorm]
    nlinarith [Real.one_le_exp (by nlinarith [pi_pos] : 0 ≤ 2 * π * ζ.1)]
  have hne : ∀ j, w ≠ c j := equivRealProdCLM_symm_positiveEndChart_inf_ne
    (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) (by linarith)
  have hpb (v : ℝ × ℝ) (y : V) :=
    perturbationPullback_positiveEndChart_inf_puncturedSpherePerturbation (H := H) hHout hout hζ2
      v y
  have hpb' (v : ℝ × ℝ) : Floer.perturbationPullback (positiveEndChart inf) Ks Kt v ζ =
      Floer.perturbationPullback (positiveEndChart inf)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x
          Complex.I) v ζ := by
    funext y
    simp only [Floer.perturbationPullback_apply, (hK ζ hζR).1, (hK ζ hζR).2]
  refine ⟨hne, (contDiff_positiveEndChart inf 1).differentiable one_ne_zero ζ,
    isComplexLinearMap_fderiv_positiveEndChart inf ζ,
    by rw [det_fderiv_positiveEndChart, endCenter_inf, sub_zero]; ring, by positivity, ?_,
    funext fun y ↦ by rw [hpb', hpb]; simp [stdComplexLineReal_eq],
    funext fun y ↦ by rw [hpb', hpb]; simp [stdComplexLineImag_eq], ?_⟩
  · have h2 : π⁻¹ * (2 * π * ‖w‖) = 2 * ‖w‖ := by field_simp
    rw [h2]
    exact (inv_sqrt_movingEndsWeight_le c _).trans (by linarith)
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζR] with ζ' hζ'
    exact hux ζ' hζ'

/-- **The ends of a map whose ends are orbits.** Let `(J, K_s, K_t)` be Floer data on a sphere
with moving input ends whose perturbation is `puncturedSpherePerturbation c a H Hout` beyond the
height `R` of every end, and let `u` be differentiable off the centers, with `u ∘ ψ_i` an orbit
`x i` of `H i` and `u ∘ φ'_∞` an orbit `x_out` of `t ↦ -Hout(-t)` beyond `R`. Then `u` solves the
Floer equation of `(J, K_s, K_t)` beyond `max R 2` on every end, for every `J`, and its loops
converge to the orbits with slice defects tending to zero: the end hypotheses of the Fredholm
theory of spheres with moving input ends. -/
private theorem movingEnds_end_hypotheses_of_orbit (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ}
    {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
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
  · obtain ⟨hne, hψ, hψJ, hdet, hr, -, hKs₀, hKtH, hux'⟩ :=
      realChart_end_of_orbit hH ha hsep hout (hK i) (hux i) hζ
    have hKζ := hK i ζ ((le_max_left R 2).trans_lt hζ)
    have hc := fun v : ℂ ↦ contDiff_puncturedSpherePerturbation_apply hH hHs hHout hHouts ha hne v
    refine ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit hψ hψJ
      (by rw [hdet]; positivity) ?_ ?_ hKs₀ hKtH (hx i ζ.2) hux' (hu _ hne) _
    · rw [hKζ.1]
      exact (hc 1).differentiable two_ne_zero _
    · rw [hKζ.2]
      exact (hc Complex.I).differentiable two_ne_zero _
  · obtain ⟨hne, hψ, hψJ, hdet, hr, -, hKs₀, hKtH, hux'⟩ :=
      positiveEndChart_inf_end_of_orbit (H := H) hHout hout hKout huxout hζ
    have hKζ := hKout ζ ((le_max_left R 2).trans_lt hζ)
    have hc := fun v : ℂ ↦ contDiff_puncturedSpherePerturbation_apply hH hHs hHout hHouts ha hne v
    refine ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit
      (He := fun t y ↦ -Hout (-t) y) hψ hψJ (by rw [hdet]; positivity) ?_ ?_ hKs₀ hKtH
      (hxout ζ.2) hux' (hu _ hne) _
    · rw [hKζ.1]
      exact (hc 1).differentiable two_ne_zero _
    · rw [hKζ.2]
      exact (hc Complex.I).differentiable two_ne_zero _

/-! ### Two structures on the ends -/

/-- **Two structures on an input end that is an orbit.** On the part `s > max R 2` of the input
end `i`, where `(K_s, K_t)` is the datum of a sphere with moving input ends and `u ∘ ψ_i` is the
orbit `x` of `H i` beyond `R`, the coefficient fields on conformal jets of the linearized operators
of two structures `J`, `J'` along `u` differ at `ψ_i ζ` by at most
`(1 + ‖D_t‖ / 2π) ‖J(ψ_i ζ, x t) - J'(ψ_i ζ, x t)‖`, for `D_t = dX_{H_i(t)}(x(t))`. -/
private theorem norm_floerConformalJetCoeff_sub_le_realChart_of_orbit (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (J J' : ℝ × ℝ → V → AlmostComplexStructure V) {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {R : ℝ}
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
    ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) -
        ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)‖ ≤
      (1 + (2 * π)⁻¹ * ‖fderiv ℝ (ω.hamiltonianVectorField (H i ζ.2)) (x ζ.2)‖) *
        ‖LinearMap.toContinuousLinearMap
            (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) (x ζ.2)).toLinearMap -
          LinearMap.toContinuousLinearMap
      (J' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) (x ζ.2)).toLinearMap‖ := by
  obtain ⟨hne, hψ, hψJ, hdet, hr, hρ, hKs₀, hKtH, hux'⟩ :=
    realChart_end_of_orbit hH ha hsep hout hK hux hζ
  have hKζ := hK ζ ((le_max_left R 2).trans_lt hζ)
  have hc := fun v : ℂ ↦ contDiff_puncturedSpherePerturbation_apply hH hHs hHout hHouts ha hne v
  have hKs : ContDiff ℝ 2 (Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) := by
    rw [hKζ.1]
    exact hc 1
  have hKt : ContDiff ℝ 2 (Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) := by
    rw [hKζ.2]
    exact hc Complex.I
  have hF := fun J₀ : AlmostComplexStructure V ↦
    ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit hψ hψJ
      (by rw [hdet]; positivity) (hKs.differentiable two_ne_zero _)
      (hKt.differentiable two_ne_zero _) hKs₀ hKtH (hx ζ.2) hux' hu J₀
  exact ω.norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit hψ hψJ hdet hr hKs
    hKt hKs₀ hKtH (hx ζ.2) hux' hu (hF _) (hF _) hρ (by positivity)

/-- **Two structures on the output end that is an orbit.** On the part `s > max R 2` of the output
end, where `(K_s, K_t)` is the datum of a sphere with moving input ends and `u ∘ φ'_∞` is the
orbit `x` of `t ↦ -Hout(-t)` beyond `R`, the coefficient fields on conformal jets of the linearized
operators of two structures `J`, `J'` along `u` differ at `φ'_∞ ζ` by at most
`(1 + ‖D_t‖ / π) ‖J(φ'_∞ ζ, x t) - J'(φ'_∞ ζ, x t)‖`, for `D_t = dX_{-Hout(-t)}(x(t))`. -/
private theorem norm_floerConformalJetCoeff_sub_le_positiveEndChart_inf_of_orbit
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (J J' : ℝ × ℝ → V → AlmostComplexStructure V) {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {R : ℝ}
    (hK : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hux : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = x ζ.2)
    {ζ : ℝ × ℝ} (hζ : max R 2 < ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart inf ζ)) :
    ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (positiveEndChart inf ζ) -
        ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart inf ζ)‖ ≤
      (1 + π⁻¹ * ‖fderiv ℝ (ω.hamiltonianVectorField fun y ↦ -Hout (-ζ.2) y) (x ζ.2)‖) *
        ‖(J (positiveEndChart inf ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap -
          (J' (positiveEndChart inf ζ) (x ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  obtain ⟨hne, hψ, hψJ, hdet, hr, hρ, hKs₀, hKtH, hux'⟩ :=
    positiveEndChart_inf_end_of_orbit (H := H) hHout hout hK hux hζ
  have hKζ := hK ζ ((le_max_left R 2).trans_lt hζ)
  have hc := fun v : ℂ ↦ contDiff_puncturedSpherePerturbation_apply hH hHs hHout hHouts ha hne v
  have hKs : ContDiff ℝ 2 (Ks (positiveEndChart inf ζ)) := by
    rw [hKζ.1]
    exact hc 1
  have hKt : ContDiff ℝ 2 (Kt (positiveEndChart inf ζ)) := by
    rw [hKζ.2]
    exact hc Complex.I
  have hF := fun J₀ : AlmostComplexStructure V ↦
    ω.isComplexLinearMap_perturbedFDeriv_of_perturbationPullback_of_orbit
      (He := fun t y ↦ -Hout (-t) y) hψ hψJ (by rw [hdet]; positivity)
      (hKs.differentiable two_ne_zero _) (hKt.differentiable two_ne_zero _) hKs₀ hKtH (hx ζ.2)
      hux' hu J₀
  exact ω.norm_floerConformalJetCoeff_sub_le_of_perturbationPullback_of_orbit
    (He := fun t y ↦ -Hout (-t) y) hψ hψJ hdet hr hKs hKt hKs₀ hKtH (hx ζ.2) hux' hu (hF _)
    (hF _) hρ (by positivity)

/-- **A bound for the linearized vector field along an orbit.** For a jointly `C²` Hamiltonian
`H` and a continuous loop `x`, the derivatives `dX_{H(t)}(x(t))` are bounded over `t ∈ [0, 1]`. -/
private theorem exists_forall_norm_fderiv_hamiltonianVectorField_comp_le (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V} (hxc : Continuous x) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ω.continuous_fderiv_hamiltonianVectorField_comp hHs hxc).continuousOn
  exact ⟨|B|, abs_nonneg B, fun t ht ↦ (hB t ht).trans (le_abs_self B)⟩

omit [FiniteDimensional ℝ V] in
/-- **End structures close along the orbits.** If the end structures along an orbit depend
continuously on `(p, t)` on `s × ℝ`, then for every `δ > 0` the structures of the members `p` near
`lam ∈ s` are within `δ` of those of `lam` along the orbit, uniformly over `t ∈ [0, 1]`. -/
private theorem eventually_forall_dist_lt_of_continuousOn {P : Type*} [TopologicalSpace P]
    {s : Set P} {f : P → ℝ → V →L[ℝ] V} (hf : ContinuousOn (fun r : P × ℝ ↦ f r.1 r.2) (s ×ˢ univ))
    {lam : P} (hlam : lam ∈ s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝[s] lam, ∀ t ∈ Icc (0 : ℝ) 1, dist (f p t) (f lam t) < δ := by
  obtain ⟨v, hv, hvp⟩ := isCompact_Icc.mem_uniformity_of_prod (f := f)
    (hf.mono (prod_mono subset_rfl (subset_univ _))) hlam (Metric.dist_mem_uniformity hδ)
  filter_upwards [hv] with p hp t ht using hvp p hp t ht

/-- **Uniform closeness on the ends.** For a family of data as in
`continuousOn_floerConformalSobolevOperator_movingEnds_of_endStructure_family`, for every `ε > 0`
and every member `p ∈ s` near `lam ∈ s`, the coefficient fields on conformal jets of the members
`p` and `lam` are within `ε` of each other at every point of the sphere off the truncation `Σ_T`,
`T = max R 2`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_sub_le_of_movingEnds_endStructure
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ι → ℝ → V}
    (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t) {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    {P : Type*} [TopologicalSpace P] {s : Set P} {Je : P → ι → ℝ → V → AlmostComplexStructure V}
    (hJex : ∀ i, ContinuousOn
      (fun r : P × ℝ ↦ (Je r.1 i r.2 (x i r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {Jout : P → ℝ → V → AlmostComplexStructure V}
    (hJoutx : ContinuousOn
      (fun r : P × ℝ ↦ (Jout r.1 r.2 (xout r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je p i ζ.2)
    (hJoutq : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, R < ζ.1 → J (p, positiveEndChart inf ζ) = Jout p ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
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
    (huxout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = xout ζ.2)
    {lam : P} (hlam : lam ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[s] lam, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      z ∉ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (max R 2) →
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J (lam, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ ε := by
  -- The linearized vector fields along the orbits are bounded over `t ∈ [0, 1]`.
  have hxc (i : ι) : Continuous (x i) := continuous_iff_continuousAt.2 fun t ↦ (hx i t).continuousAt
  choose B hB0 hB using fun i ↦
    exists_forall_norm_fderiv_hamiltonianVectorField_comp_le ω (hHs i) (hxc i)
  obtain ⟨Bout, hBout0, hBout⟩ := exists_forall_norm_fderiv_hamiltonianVectorField_comp_le ω
    hHouts.uncurry_neg_comp_neg (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt)
  have hpos (i : ι) : 0 < 1 + (2 * π)⁻¹ * B i := by have := hB0 i; positivity
  have hposout : 0 < 1 + π⁻¹ * Bout := by positivity
  -- Near `lam` the end structures along the orbits are uniformly close.
  have hclose (i : ι) := eventually_forall_dist_lt_of_continuousOn
    (f := fun p t ↦ (Je p i t (x i t)).toLinearMap.toContinuousLinearMap) (hJex i) hlam
    (div_pos hε (hpos i))
  have hcloseout := eventually_forall_dist_lt_of_continuousOn
    (f := fun p t ↦ (Jout p t (xout t)).toLinearMap.toContinuousLinearMap) hJoutx hlam
    (div_pos hε hposout)
  filter_upwards [eventually_all.2 hclose, hcloseout, self_mem_nhdsWithin] with p hp hpout hps z hz
    hzK
  rcases subset_preimage_puncturedSphereTruncation_union ha (max R 2) hz with hzT | hin | hzout
  · exact absurd hzT hzK
  · obtain ⟨i, ζ, ⟨hζ1, hζ2⟩, rfl⟩ := mem_iUnion.1 hin
    have hζR : R < ζ.1 := (le_max_left R 2).trans_lt hζ1
    have hcmp := norm_floerConformalJetCoeff_sub_le_realChart_of_orbit ω hH hHs hHout hHouts ha
      hsep hout (hx i) (fun z ↦ J (p, z)) (fun z ↦ J (lam, z)) (hK i) (hux i) hζ1 (hu _ hz)
    simp only [hJeq p hps i ζ hζR, hJeq lam hlam i ζ hζR] at hcmp
    have hdist := hp i ζ.2 (Ico_subset_Icc_self hζ2)
    rw [dist_eq_norm] at hdist
    refine hcmp.trans ((mul_le_mul (by gcongr; exact hB i ζ.2 (Ico_subset_Icc_self hζ2))
      hdist.le (norm_nonneg _) (hpos i).le).trans_eq (mul_div_cancel₀ ε (hpos i).ne'))
  · obtain ⟨ζ, ⟨hζ1, hζ2⟩, rfl⟩ := hzout
    have hζR : R < ζ.1 := (le_max_left R 2).trans_lt hζ1
    have hcmp := norm_floerConformalJetCoeff_sub_le_positiveEndChart_inf_of_orbit ω hH hHs hHout
      hHouts ha hout hxout (fun z ↦ J (p, z)) (fun z ↦ J (lam, z)) hKout huxout hζ1 (hu _ hz)
    simp only [hJoutq p hps ζ hζR, hJoutq lam hlam ζ hζR] at hcmp
    have hdist := hpout ζ.2 (Ico_subset_Icc_self hζ2)
    rw [dist_eq_norm] at hdist
    refine hcmp.trans ((mul_le_mul (by gcongr; exact hBout ζ.2 (Ico_subset_Icc_self hζ2))
      hdist.le (norm_nonneg _) hposout.le).trans_eq (mul_div_cancel₀ ε hposout.ne'))

/-! ### Families of end structures -/

/-- **Continuity of the operators on a sphere with moving input ends along a family of end
structures.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie
in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let the Hamiltonians be jointly `C²` of
period one. Let `u` be `C¹` off the centers, with `u ∘ ψ_i` an orbit `x i` of `H i` and `u ∘ φ'_∞`
an orbit `x_out` of `t ↦ -Hout(-t)` beyond the height `R`. Let `(J_p, K_s, K_t)`, for `p` in a
subset `s` of a normed space `P`, be a family of Floer data whose perturbation is fixed and equal
to `puncturedSpherePerturbation c a H Hout` beyond `R`, and whose structures there are `C¹` families
`J_e p i (t)` and `J_out p (t)` of the end coordinate. Let the structures be `C¹` jointly in the
parameter, the domain point and the target point along the graph of `u`, and the perturbation `C²`
along it. If the end structures along the orbits, `(p, t) ↦ J_e p i (t)(x i t)` and
`(p, t) ↦ J_out p (t)(x_out t)`, are continuous on `s × ℝ`, then the realizations
`D_u : W^{1,2}_0 → L²` of the linearized Floer operators of the members, for the weight
`TauCeti.Floer.movingEndsWeight c`, depend continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_movingEnds_of_endStructure_family
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ι → ℝ → V}
    (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t) {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {Je : P → ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ p ∈ s, ∀ i,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Je p i r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i, ContinuousOn
      (fun r : P × ℝ ↦ (Je r.1 i r.2 (x i r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {Jout : P → ℝ → V → AlmostComplexStructure V}
    (hJout : ∀ p ∈ s,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Jout p r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ContinuousOn
      (fun r : P × ℝ ↦ (Jout r.1 r.2 (xout r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je p i ζ.2)
    (hJoutq : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, R < ζ.1 → J (p, positiveEndChart inf ζ) = Jout p ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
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
    (hJ : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun r : (P × (ℝ × ℝ)) × V ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hux : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = x i ζ.2)
    (huxout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = xout ζ.2) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u) s := by
  have hρ := isWeight_movingEndsWeight c
  have hud (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :
      DifferentiableAt ℝ u z := (hu z hz).differentiableAt one_ne_zero
  have hRT : R ≤ max R 2 := le_max_left _ _
  -- Every member has an essentially bounded coefficient field.
  have hM (p : P) (hp : p ∈ s) : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) := by
    obtain ⟨hF, hFout, hux', hδ, huxout', hδout⟩ := movingEnds_end_hypotheses_of_orbit ω hH hHs
      hHout hHouts ha hsep hout hx hxout (fun z ↦ J (p, z)) hK hKout hud hux huxout
    exact ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout
      (fun i ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx i t).continuousAt).continuousOn)
      (hJe p hp) (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt).continuousOn
      (hJout p hp) (J := fun z ↦ J (p, z)) (R₁ := max R 2)
      (fun i ζ hζ ↦ hJeq p hp i ζ (hRT.trans_lt hζ)) (fun ζ hζ ↦ hJoutq p hp ζ (hRT.trans_lt hζ))
      (fun i ζ hζ ↦ hK i ζ (hRT.trans_lt hζ)) (fun ζ hζ ↦ hKout ζ (hRT.trans_lt hζ))
      (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right) hKs hKt hu hF hFout hux' hδ huxout'
      hδout
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator hM fun lam hlam ↦ ?_).clm_comp continuousOn_const
  -- On the compact truncation `Σ_T` the coefficient fields are jointly continuous in `(p, z)`;
  -- far out on each end they are uniformly close.
  refine tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le (μ := volume)
    (M := fun p ↦ ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u)
    hρ.isOpen.measurableSet (isCompact_preimage_puncturedSphereTruncation c a (max R 2)) hlam
    (eventually_nhdsWithin_of_forall fun p hp ↦ (hM p hp).aestronglyMeasurable)
    (fun z hzK ↦ ?_) fun ε hε ↦
      eventually_forall_norm_floerConformalJetCoeff_sub_le_of_movingEnds_endStructure ω hH hHs
        hHout hHouts ha hsep hout hx hxout hJex hJoutx hJeq hJoutq hK hKout hud hux huxout hlam hε
  have hz := preimage_puncturedSphereTruncation_subset ha (max R 2) hzK
  exact continuousAt_floerConformalJetCoeff_family ω (u := fun _ ↦ u) (p := (lam, z))
    (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap) (Ks := fun r ↦ Ks r.2)
    (Kt := fun r ↦ Kt r.2) (hJ lam hlam z hz)
    ((hKs z hz).comp ((lam, z), u z) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    ((hKt z hz).comp ((lam, z), u z) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    ((hu z hz).comp _ contDiffAt_snd)
    (hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds hz)) (movingEndsWeight_pos c z)

omit [FiniteDimensional ℝ V] in
/-- **The ends of a member are compatible.** For a family of data as in
`isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_endStructure_family`, whose
structures are compatible with `ω` along `u`, the end structures of every member are compatible
with `ω` along the orbits, since `u` is the orbit on the ends. -/
private theorem compatible_endStructure_of_movingEnds (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ}
    {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHout : Periodic Hout 1) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ι → ℝ → V} {xout : ℝ → V}
    {Je : ι → ℝ → V → AlmostComplexStructure V} {Jout : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, R < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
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
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ω.Compatible (J z (u z)))
    (hux : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = x i ζ.2)
    (huxout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = xout ζ.2) :
    (∀ i t, ω.Compatible (Je i t (x i t))) ∧ ∀ t, ω.Compatible (Jout t (xout t)) := by
  have hζ : max R 2 < max R 2 + 1 := lt_add_one _
  have hζR : R < max R 2 + 1 := (le_max_left R 2).trans_lt hζ
  refine ⟨fun i t ↦ ?_, fun t ↦ ?_⟩
  · have h := hc _ (realChart_end_of_orbit (ζ := (max R 2 + 1, t)) hH ha hsep hout (hK i) (hux i)
      hζ).1
    rwa [hJeq i _ hζR, hux i _ hζR] at h
  · have h := hc _ (positiveEndChart_inf_end_of_orbit (ζ := (max R 2 + 1, t)) (H := H) hHout hout
      hKout huxout hζ).1
    rwa [hJoutq _ hζR, huxout _ hζR] at h

/-- **The Fredholm property and the index of the operator on a sphere with moving input ends along
a family of end structures.** Let `(J_μ, K_s, K_t)`, for `μ` in a preconnected set `P` of real
parameters, be a family of Floer data as in
`continuousOn_floerConformalSobolevOperator_movingEnds_of_endStructure_family`,
along a map `u` whose ends are the one-periodic orbits `x i` and `x_out` beyond the height `R`.
Suppose that the orbits are nondegenerate, that the end Hamiltonians have globally Lipschitz
suspended vector fields, and that the structures of every member are compatible with `ω` along
`u` (and hence, as the ends of `u` are the orbits, its end structures are compatible with `ω` along
the orbits). If the operator of the member `μ₀` is Fredholm, then so is that of every member
`μ₁ ∈ P`, with the same index. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_endStructure_family
    (ω : SymplecticForm V) {P : Set ℝ} (hP : IsPreconnected P) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P)
    (hμ₁ : μ₁ ∈ P) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0)) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Je : ℝ → ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ μ ∈ P, ∀ i,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Je μ i r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i, ContinuousOn
      (fun r : ℝ × ℝ ↦ (Je r.1 i r.2 (x i r.2)).toLinearMap.toContinuousLinearMap) (P ×ˢ univ))
    {Jout : ℝ → ℝ → V → AlmostComplexStructure V}
    (hJout : ∀ μ ∈ P,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Jout μ r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ContinuousOn
      (fun r : ℝ × ℝ ↦ (Jout r.1 r.2 (xout r.2)).toLinearMap.toContinuousLinearMap) (P ×ˢ univ))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ μ ∈ P, ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je μ i ζ.2)
    (hJoutq : ∀ μ ∈ P, ∀ ζ : ℝ × ℝ, R < ζ.1 → J (μ, positiveEndChart inf ζ) = Jout μ ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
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
    (hJ : ∀ μ ∈ P, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun r : (ℝ × (ℝ × ℝ)) × V ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hc : ∀ μ ∈ P, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J (μ, z) (u z)))
    (hux : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = x i ζ.2)
    (huxout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = xout ζ.2)
    (h : (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm) :
    (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm ∧
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index =
      (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index := by
  have hRT : R ≤ max R 2 := le_max_left _ _
  have hud (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :
      DifferentiableAt ℝ u z := (hu z hz).differentiableAt one_ne_zero
  set D : ℝ → H1 V {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) →L[ℝ]
      Lp V 2 (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) := fun μ ↦
    ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u
  -- Every member has finite-dimensional kernel and closed range: its ends are those of the
  -- Fredholm theory of spheres with moving input ends beyond the height `max R 2`.
  have hsemi (μ : ℝ) (hμ : μ ∈ P) :
      FiniteDimensional ℝ (D μ).ker ∧
        IsClosed ((D μ).range : Set (Lp V 2
          (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))) := by
    obtain ⟨hF, hFout, hux', hδ, huxout', hδout⟩ := movingEnds_end_hypotheses_of_orbit ω hH hHs
      hHout hHouts ha hsep hout hx hxout (fun z ↦ J (μ, z)) hK hKout hud hux huxout
    obtain ⟨hJexc, hJoutxc⟩ := compatible_endStructure_of_movingEnds ω hH hHout ha hsep hout
      (J := fun z ↦ J (μ, z)) (hJeq μ hμ) (hJoutq μ hμ) hK hKout (hc μ hμ) hux huxout
    have hJeq' (i : ι) (ζ : ℝ × ℝ) (hζ : max R 2 < ζ.1) := hJeq μ hμ i ζ (hRT.trans_lt hζ)
    have hJoutq' (ζ : ℝ × ℝ) (hζ : max R 2 < ζ.1) := hJoutq μ hμ ζ (hRT.trans_lt hζ)
    have hK' (i : ι) (ζ : ℝ × ℝ) (hζ : max R 2 < ζ.1) := hK i ζ (hRT.trans_lt hζ)
    have hKout' (ζ : ℝ × ℝ) (hζ : max R 2 < ζ.1) := hKout ζ (hRT.trans_lt hζ)
    have hJμ (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :=
      (hJ μ hμ z hz).comp_prodMap_prodMk_right
    exact ⟨ω.finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds hH hHs hHout hHouts
      ha hsep hout hX hx hnd (hJe μ hμ) hJexc hXout hxout hndout (hJout μ hμ) hJoutxc hJeq'
      hJoutq' hK' hKout' hJμ hKs hKt hu (hc μ hμ) hF hFout hux' hδ huxout' hδout,
      ω.isClosed_range_floerConformalSobolevOperator_of_movingEnds hH hHs hHout hHouts ha hsep hout
      hX hx hnd (hJe μ hμ) hJexc hXout hxout hndout (hJout μ hμ) hJoutxc hJeq' hJoutq' hK' hKout'
      hJμ hKs hKt hu (hc μ hμ) hF hFout hux' hδ huxout' hδout⟩
  -- The operators depend continuously on `μ`, so the Fredholm property and the index are
  -- constant on `P`.
  have hD : ContinuousOn D P :=
    ω.continuousOn_floerConformalSobolevOperator_movingEnds_of_endStructure_family hH hHs hHout
      hHouts ha hsep hout hx hxout hJe hJex hJout hJoutx hJeq hJoutq hK hKout hJ hKs hKt hu hux
      huxout
  have hFred (μ : ℝ) (hμ : μ ∈ P) : (D μ).IsFredholm :=
    hD.isFredholm_of_isPreconnected (fun μ hμ ↦ (hsemi μ hμ).1) (fun μ hμ ↦ (hsemi μ hμ).2) hP
      hμ₀ h hμ
  exact ⟨hFred μ₁ hμ₁, hD.index_eq_of_isPreconnected hFred hP hμ₁ hμ₀⟩

/-! ### The index formula -/

section Index

open _root_.Complex (equivRealProdCLM I)

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Changing the structures to `i` keeps the index.** Under the hypotheses of
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure`, with `C²`
Hamiltonians, if the operator along `u` with the complex structure `i` is Fredholm, then so is the
operator of `(J, K_s, K_t)`, with the same index: the structures are joined to `i` through the path
of structures whose Cayley coordinates run along a segment. -/
private theorem isFredholm_and_index_eq_of_movingEnds_endStructure_of_ofComplexModule
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ι → ℝ → F → AlmostComplexStructure F}
    {Jout : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJout : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, R < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hur : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = y i ζ.2)
    (hurout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = yout ζ.2)
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hFi : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).IsFredholm) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).index := by
  set i := AlmostComplexStructure.ofComplexModule F
  have hi : (imInnerSymplecticForm F).Compatible i := imInnerSymplecticForm_compatible
  -- The end structures are values of `J`, so they tame `ω`.
  have hJet (k : ι) (t : ℝ) (v : F) : (imInnerSymplecticForm F).Tames (Je k t v) :=
    hJeq k (R + 1, t) (lt_add_one R) ▸ hJt _ v
  have hJoutt (t : ℝ) (v : F) : (imInnerSymplecticForm F).Tames (Jout t v) :=
    hJoutq (R + 1, t) (lt_add_one R) ▸ hJt _ v
  -- The path of structures from `i` to `J`, which along the ends runs from `i` to the end
  -- structures.
  set Jp : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F :=
    Floer.pathAlmostComplex hi (J := fun _ _ ↦ i) (J' := J) (fun _ _ ↦ hi.tames) hJt with hJp
  have hJep (k : ι) := Floer.contDiff_pathAlmostComplex (n := 1) hi (J := fun (_ : ℝ) _ ↦ i)
    (J' := Je k) (fun _ _ ↦ hi.tames) (hJet k) contDiff_const (hJe k)
  have hJoutp := Floer.contDiff_pathAlmostComplex (n := 1) hi (J := fun (_ : ℝ) _ ↦ i)
    (J' := Jout) (fun _ _ ↦ hi.tames) hJoutt contDiff_const hJout
  have hpath (J₁ : ℝ → F → AlmostComplexStructure F)
      (hJ₁ : ∀ t y, (imInnerSymplecticForm F).Tames (J₁ t y)) {z : ℝ × ℝ} {z' : ℝ}
      (hzz : J z = J₁ z') (μ : ℝ) :
      Jp (μ, z) = Floer.pathAlmostComplex hi (J := fun _ _ ↦ i) (J' := J₁) (fun _ _ ↦ hi.tames)
        hJ₁ (μ, z') := by
    funext v
    exact hi.eq_of_cayley_eq (Floer.tames_pathAlmostComplex hi _ v)
      (Floer.tames_pathAlmostComplex hi _ v)
      (by rw [Floer.cayley_pathAlmostComplex, Floer.cayley_pathAlmostComplex, hzz])
  have hycont {z : ℝ → F} {X : ℝ → F → F} (hz : ∀ t, HasDerivAt z (X t (z t)) t) :
      Continuous z := continuous_iff_continuousAt.2 fun t ↦ (hz t).continuousAt
  -- Along the path the Fredholm property and the index do not change.
  obtain ⟨hF, hind⟩ :=
    isFredholm_floerConformalSobolevOperator_and_index_eq_of_movingEnds_endStructure_family
      (imInnerSymplecticForm F) isPreconnected_univ (mem_univ 0) (mem_univ 1) hH hHs hHout hHouts
      ha hsep hout hX hy hnd hXout hyout hndout
      (Je := fun μ k t ↦ Floer.pathAlmostComplex hi (J := fun (_ : ℝ) _ ↦ i) (J' := Je k)
        (fun _ _ ↦ hi.tames) (hJet k) (μ, t))
      (fun μ _ k ↦ (hJep k).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
      (fun k ↦ ((hJep k).continuous.comp ((continuous_fst.prodMk continuous_snd).prodMk
        ((hycont (hy k)).comp continuous_snd))).continuousOn)
      (Jout := fun μ t ↦ Floer.pathAlmostComplex hi (J := fun (_ : ℝ) _ ↦ i) (J' := Jout)
        (fun _ _ ↦ hi.tames) hJoutt (μ, t))
      (fun μ _ ↦ hJoutp.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
      ((hJoutp.continuous.comp ((continuous_fst.prodMk continuous_snd).prodMk
        ((hycont hyout).comp continuous_snd))).continuousOn)
      (J := Jp) (fun μ _ k ζ hζ ↦ hpath (Je k) (hJet k) (hJeq k ζ hζ) μ)
      (fun μ _ ζ hζ ↦ hpath Jout hJoutt (hJoutq ζ hζ) μ) hK hKout
      (fun μ _ z hz ↦ Floer.contDiffAt_pathAlmostComplex hi (fun _ _ ↦ hi.tames) hJt
        (p := (μ, z)) contDiffAt_const (hJ z hz))
      hKs hKt (fun z hz ↦ hu.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds hz))
      (fun _ _ z hz ↦ Floer.compatible_pathAlmostComplex hi hi (hJc z hz)) hur hurout
      (by simpa only [hJp, Floer.pathAlmostComplex_zero] using hFi)
  -- At `μ = 0` the structures are `i`, at `μ = 1` they are `J`.
  simp only [hJp, Floer.pathAlmostComplex_zero, Floer.pathAlmostComplex_one] at hF hind
  exact ⟨hF, hind⟩

/-- **The index of a sphere with moving input ends is given by the Conley–Zehnder indices of its
ends, for any compatible structures.** Let `F` be a finite-dimensional complex inner product space
of complex dimension `n`, with the symplectic form `ω = Im ⟪·, ·⟫`. Let the input ends, indexed by
a finite type `ι`, have nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2`
inside the disc `‖w‖ ≤ 2 exp (2π)`. Let `y i` be a nondegenerate one-periodic orbit of the
period-one input Hamiltonian `H i`, and `y_∞` one of the end Hamiltonian `t ↦ -Hout(-t)` of the
period-one output Hamiltonian `Hout`, all `C³` with globally Lipschitz vector fields. Let
`(J, K_s, K_t, u)` be data on `U = ℂ ∖ {c i}` that agree beyond the height `R` of every end with the
data of the moving input ends along the orbits: there `J` is a `C¹` family `J_e i (t)` in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i` and `J_out (t)` in the positive end
chart `φ'_∞` of the output end, `(K_s, K_t)` is the perturbation
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`, and `u` is the orbit. Let `J` tame `ω`, be
`C¹` along `u` and compatible with `ω` along `u`, let `u` be `C¹` on `U` and `(K_s, K_t)` be `C²`
along `u`. Then the realization `D_u : W^{1,2}_0(U, F) → L²(U, F)` of the linearized Floer operator
of `(J, K_s, K_t)` along `u` is Fredholm, of index
`∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`.

The structures need not be the complex structure `i`: the index does not depend on them. -/
theorem isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds_of_endStructure
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ι → ℝ → F → AlmostComplexStructure F}
    {Jout : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJout : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, R < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hur : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = y i ζ.2)
    (hurout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = yout ζ.2)
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        (Fintype.card ι - 1 : ℝ) * Module.finrank ℂ F := by
  -- The formula holds for the complex structure `i`, and changing the structures keeps the index.
  obtain ⟨hFi, hindi⟩ :=
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds
      ha hsep hout hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout hu hur hurout hKs hKt
      hK hKout
  obtain ⟨hF, hind⟩ := isFredholm_and_index_eq_of_movingEnds_endStructure_of_ofComplexModule ha
    hsep hout hH (fun k ↦ (hHs k).of_le (by norm_num)) hX hy hnd hHout (hHouts.of_le (by norm_num))
    hXout hyout hndout hJ hJt hJe hJout hJeq hJoutq hJc hu hur hurout hKs hKt hK hKout hFi
  exact ⟨hF, by rw [hind, hindi]⟩

end Index

end TauCeti.SymplecticForm
