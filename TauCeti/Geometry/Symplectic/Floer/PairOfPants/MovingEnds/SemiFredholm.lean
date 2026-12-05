/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.EndEstimate
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Patching
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching

/-!
# The semi-Fredholm estimate of the linearized Floer operator on spheres with moving input ends

The associativity of the pair-of-pants product is proved through a family of spheres with finitely
many moving input ends, with centers `c i` and nonzero scales `a i`, and an output end at `∞`,
carrying the Hamiltonian perturbations `K = TauCeti.Floer.puncturedSpherePerturbation c a H Hout`.
The input end `i` is read in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))`, where `φ₀` is the
end lift of the input end at `0` of the pair of pants, and the output end in the positive end chart
`φ'_∞` of the pair of pants (`TauCeti.Floer.positiveEndChart`). Let `D_u` be the linearized Floer
operator (`TauCeti.SymplecticForm.floerLinearization`) along a map `u` into a finite-dimensional
symplectic vector space, and let `Σ_T` be the truncation of the sphere at height `T`
(`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`). This file proves the semi-Fredholm
estimate

`∑_i ∫_{(T, ∞) × [0, 1]} (‖∂s (ξ ∘ ψ_i)‖² + ‖∂t (ξ ∘ ψ_i)‖² + ‖ξ ∘ ψ_i‖²)`
`  + ∫_{(T, ∞) × [0, 1]} (‖∂s (ξ ∘ φ'_∞)‖² + ‖∂t (ξ ∘ φ'_∞)‖² + ‖ξ ∘ φ'_∞‖²)`
`  + ∫_{Σ_T} (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C (∫ ‖D_u ξ‖² + ∫_{Σ_{T + 1}} ‖ξ‖²)`

for `C²` sections `ξ` with compact support in the sphere minus its input punctures, the plane minus
the centers `c i`. The left side is the `W^{1,2}` energy of `ξ` for a metric that is cylindrical on
the ends; the error term lives on the compact truncation `Σ_{T + 1}`. This is the estimate that
Peetre's argument turns into finite-dimensional kernel and closed range once `D_u` is realized on
Sobolev spaces, as for the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm`).

The discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends are assumed pairwise disjoint and to lie in the
disc `‖w‖ ≤ 2 exp (2π)`, as along the associativity path (`TauCeti.Floer.associativityCenter`,
`TauCeti.Floer.associativityScale`).

* The semi-Fredholm estimate for any Floer data that far out on the ends are the datum
  `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`, with structures cylindrical there,
  along a map that solves the Floer equation far out on the ends and converges there to
  nondegenerate orbits, is
`exists_forall_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearization_add_of_movingEnds`
  . The end estimates come from
  `exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization_of_movingEnds` and
  `exists_forall_setIntegral_comp_positiveEndChart_le_mul_integral_floerLinearization_of_movingEnds`
  for that datum; they transfer to the data because the linearized operator in the direction of
  a section depends on the data only on the support of the section
  (`floerLinearization_congr_data_of_tsupport`), and are patched with the compact-core estimate by
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Patching`.
* `exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds`
  proves the counterpart for the formal adjoint `D_u^*`, whose kernel is the cokernel of `D_u`, on
  covector fields `η`, read on the ends as `(0, 1)`-forms `η'_e` (`TauCeti.Floer.covectorPullback`),
  with the `L²` norm of `D_u^* η` weighted by a weight `w` continuous and positive on the sphere
  that dominates the Jacobian weights `|p - c i|²` and `|p|²` of the end charts far out on the
  ends:

  `∑_i ∫_{(T, ∞) × [0, 1]} (‖∂s η'_i‖² + ‖∂t η'_i‖² + ‖η'_i‖²)`
  `  + ∫_{(T, ∞) × [0, 1]} (‖∂s η'_∞‖² + ‖∂t η'_∞‖² + ‖η'_∞‖²)`
  `  + ∫_{Σ_T} (‖∂s η‖² + ‖∂t η‖² + ‖η‖²) ≤ C (∫ w ‖D_u^* η‖² + ∫_{Σ_{T + 1}} ‖η‖²)`.

  Its end estimates come from those of `TauCeti.Floer.puncturedSpherePerturbation c a H Hout` in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.EndEstimate`, since the formal adjoint
  on a covector field depends on the data only over its support
  (`floerLinearizationAdjoint_congr_data_of_tsupport`), and are patched by
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Patching`.

The end geometry and integrability of energy densities on the ends are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Domain`. The target is a symplectic
vector space. The Sobolev realization of `D_u`, the finiteness of its cokernel and the Fredholm
index are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on the semi-Fredholm estimate on punctured Riemann surfaces with cylindrical
  ends.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology NNReal Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The semi-Fredholm estimate -/

/-- **The semi-Fredholm estimate on a sphere with moving input ends.** Let the discs
`‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let the Hamiltonians `H i` and `Hout` be jointly `C²`
of period one. For each input end `i`, let `x i` be an orbit of `H i` starting at a nondegenerate
fixed point of its time-one map and let `J_e i` be a `C¹` family of almost complex structures
compatible along `x i`; for the output end, let `x_out` and `J_out` be the same data for the
Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end read in its positive end chart. Let
`(J, K_s, K_t)` be Floer data on the sphere minus the centers `c i`, with `K_s`, `K_t` `C²` along
`u`, which beyond `s = 2` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of each input end
and in the positive end chart `φ'_∞` of the output end are cylindrical, `J = J_e i (t)` and
`J = J_out (t)`, with perturbation the datum `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`.
Let `u` and `J` along `u` be `C¹` on the sphere minus the centers, with `J` compatible along `u`
there, let `u` solve the Floer equation of `(J, K_s, K_t)` beyond `s = 2` on each end, and let its
loops in the end charts converge uniformly to the orbits while the slice defects tend uniformly to
zero. Then there are `C ≥ 0` and `T ≥ 2` such that every `C²` section `ξ` with compact support in
the sphere minus the centers satisfies

`∑_i ∫_{(T, ∞) × [0, 1]} (‖∂s (ξ ∘ ψ_i)‖² + ‖∂t (ξ ∘ ψ_i)‖² + ‖ξ ∘ ψ_i‖²)`
`  + ∫_{(T, ∞) × [0, 1]} (‖∂s (ξ ∘ φ'_∞)‖² + ‖∂t (ξ ∘ φ'_∞)‖² + ‖ξ ∘ φ'_∞‖²)`
`  + ∫_{Σ_T} (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C (∫ ‖D_u ξ‖² + ∫_{Σ_{T + 1}} ‖ξ‖²)`

for the linearized Floer operator `D_u` of the data `(J, K_s, K_t)`, where `Σ_T` is the truncation
`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation c a T`. The datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout` itself is the case `K_s`, `K_t` equal to
its components everywhere; the associativity family of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.SemiFredholm` only changes it away
from the ends. -/
theorem
exists_forall_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearization_add_of_movingEnds
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (u z)))
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ T, 2 ≤ T ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (ξ ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) +
        (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ positiveEndChart inf) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
          sobolevDensity ξ z ≤
        C * ((∫ z, ‖ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          Ks Kt u ξ z‖ ^ 2) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (T + 1),
            ‖ξ z‖ ^ 2) := by
  -- The components of the datum of the moving input ends, which `Ks`, `Kt` are on the ends.
  let Ks₀ : ℝ × ℝ → V → ℝ := fun z y ↦
    puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1
  let Kt₀ : ℝ × ℝ → V → ℝ := fun z y ↦
    puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y Complex.I
  -- Beyond `s = 0` an input end avoids every center.
  have hin (i : ι) (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) (j : ι) : Complex.equivRealProdCLM.symm
      (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) ≠ c j :=
    equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i) hζ j
  -- The end estimates of the datum of the moving input ends are end estimates of `(Ks, Kt)`.
  choose C R hR hend using fun i ↦
    exists_forall_setIntegral_comp_realChart_le_mul_integral_floerLinearization_of_movingEnds
      ω hH hHs hHout hHouts ha hsep hout i (hX i) (hx i) (hnd i) (hJe i) (hJex i) (hJeq i)
      (fun ζ hζ ↦ hJ _ (hin i ζ (by linarith))) (fun ζ hζ ↦ hu _ (hin i ζ (by linarith)))
      (fun ζ hζ ↦ by
        rw [← ω.perturbedFDeriv_congr (Ks' := Ks₀) (Kt' := Kt₀) u (hK i ζ hζ).1 (hK i ζ hζ).2]
        exact hF i ζ hζ) (hux i) (hδ i)
  have hcout (i : ι) : ‖c i‖ ≤ 2 * Real.exp (2 * π) := by linarith [hout i, norm_nonneg (a i)]
  obtain ⟨Cout, Rout, hRout, hendOut⟩ :=
    exists_forall_setIntegral_comp_positiveEndChart_le_mul_integral_floerLinearization_of_movingEnds
      ω hH hHs hHout hHouts ha hout hXout hxout hndout hJout hJoutx hJoutq
      (fun ζ hζ ↦ hJ _ (equivRealProdCLM_symm_positiveEndChart_inf_ne hcout (by linarith)))
      (fun ζ hζ ↦ hu _ (equivRealProdCLM_symm_positiveEndChart_inf_ne hcout (by linarith)))
      (fun ζ hζ ↦ by
        rw [← ω.perturbedFDeriv_congr (Ks' := Ks₀) (Kt' := Kt₀) u (hKout ζ hζ).1 (hKout ζ hζ).2]
        exact hFout ζ hζ) huxout hδout
  simp only [← movingEndsDomain_def, ← movingEndsTruncation_def]
  refine
    exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearization_add_of_movingEnds_of_ends
      ω ha hsep hout (fun z hz ↦ hJ z (mem_movingEndsDomain.1 hz))
      (fun z hz ↦ hKs z (mem_movingEndsDomain.1 hz))
      (fun z hz ↦ hKt z (mem_movingEndsDomain.1 hz))
      (fun z hz ↦ hu z (mem_movingEndsDomain.1 hz))
      (fun z hz ↦ hc z (mem_movingEndsDomain.1 hz)) (C := C) (R := R) (fun i ξ hξ hξc hξR ↦ ?_)
      (Cout := Cout) (Rout := Rout) fun ξ hξ hξc hξR ↦ ?_
  · rw [ω.floerLinearization_congr_data_of_tsupport (Ks' := Ks₀) (Kt' := Kt₀) u ξ fun z hz ↦ ?_]
    · exact hend i hξ hξc hξR
    obtain ⟨ζ, hζ, rfl⟩ := hξR hz
    exact ⟨rfl, hK i ζ (by linarith [hR i, hζ.1.out])⟩
  · rw [ω.floerLinearization_congr_data_of_tsupport (Ks' := Ks₀) (Kt' := Kt₀) u ξ fun z hz ↦ ?_]
    · exact hendOut hξ hξc hξR
    obtain ⟨ζ, hζ, rfl⟩ := hξR hz
    exact ⟨rfl, hKout ζ (by linarith [hRout, hζ.1.out])⟩

/-! ### The semi-Fredholm estimate of the formal adjoint -/

/-- **Transferring an end estimate of the formal adjoint.** Let `η` be a covector field supported
in a set `S` on which the Floer perturbations `(K_s, K_t)` agree with `(K_s⁰, K_t⁰)` and the weight
`g ≥ 0` is at most the weight `w`. Then a bound by `C ∫ g ‖D^* η‖²` for the formal adjoint `D^*`
of `(J, K_s⁰, K_t⁰)` is a bound by `max C 0 ∫ w ‖D^* η‖²` for that of `(J, K_s, K_t)`, provided the
latter integrand is integrable: the formal adjoint on `η` depends on the data only over the support
of `η`. -/
private theorem le_max_mul_integral_floerLinearizationAdjoint_of_subset (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks₀ Kt₀ : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {g w : ℝ × ℝ → ℝ} {X C : ℝ}
    (h : X ≤ C * ∫ z, g z * ‖ω.floerLinearizationAdjoint J Ks₀ Kt₀ u η z‖ ^ 2)
    {S : Set (ℝ × ℝ)} (hηS : tsupport η ⊆ S) (hK : ∀ z ∈ S, Ks z = Ks₀ z ∧ Kt z = Kt₀ z)
    (hg : ∀ z, 0 ≤ g z) (hgw : ∀ z ∈ S, g z ≤ w z)
    (hwi : Integrable fun z ↦ w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) :
    X ≤ max C 0 * ∫ z, w z * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 := by
  rw [← ω.floerLinearizationAdjoint_congr_data_of_tsupport u η
    fun z hz ↦ ⟨EventuallyEq.rfl, hK z (hηS hz)⟩] at h
  exact h.trans (ω.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le_of_le hg
    (fun z hz ↦ hgw z (hηS hz)) hwi C)

/-- **The semi-Fredholm estimate of the formal adjoint on a sphere with moving input ends.** Let
the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let the Hamiltonians `H i` and `Hout` be jointly `C²`
of period one. For each input end `i`, let `x i` be an orbit of `H i` starting at a nondegenerate
fixed point of its time-one map and let `J_e i` be a `C²` family of almost complex structures
compatible along `x i`; for the output end, let `x_out` and `J_out` be the same data for the
Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end read in its positive end chart. Let
`(J, K_s, K_t)` be Floer data on the sphere minus the centers `c i`, with `K_s`, `K_t` `C²` along
`u`, which beyond `s = 2` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of each input end
and in the positive end chart `φ'_∞` of the output end are cylindrical, `J = J_e i (t)` and
`J = J_out (t)`, with perturbation the datum `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`.
Let `u` and `J` along `u` be `C¹` on the sphere minus the centers, with `J` compatible along `u`
there, let `u` be `C²` and solve the Floer equation of `(J, K_s, K_t)` beyond `s = 2` on each end,
and let its loops in the end charts converge uniformly to the orbits while the slice defects tend
uniformly to zero. Let `w ≥ 0` be a weight that is continuous and positive on the sphere minus the
centers and is at least the Jacobian weights of the end charts far out on the ends, up to the
factor `4π²`: `|p - c i|² ≤ w(p)` at the points `p = ψ_i(ζ)` with `ζ.1 > 2`, and `|p|² ≤ w(p)` at
the points `p = φ'_∞(ζ)` with `ζ.1 > 2`. Then there are `C ≥ 0` and `T ≥ 2` such that every `C²`
covector field `η` with compact support in the sphere minus the centers satisfies

`∑_i ∫_{(T, ∞) × [0, 1]} (‖∂s η'_i‖² + ‖∂t η'_i‖² + ‖η'_i‖²)`
`  + ∫_{(T, ∞) × [0, 1]} (‖∂s η'_∞‖² + ‖∂t η'_∞‖² + ‖η'_∞‖²)`
`  + ∫_{Σ_T} (‖∂s η‖² + ‖∂t η‖² + ‖η‖²) ≤ C (∫ w ‖D_u^* η‖² + ∫_{Σ_{T + 1}} ‖η‖²)`

for the formal adjoint `D_u^*` of the linearized Floer operator of the data `(J, K_s, K_t)`, whose
kernel is the cokernel of `D_u`. Here `η'_i` and `η'_∞` are `η` read in the charts `ψ_i` and `φ'_∞`
as `(0, 1)`-forms (`TauCeti.Floer.covectorPullback`), and `Σ_T` is the truncation
`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation c a T`. The datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout` itself is the case `K_s`, `K_t` equal to
its components everywhere. This is the counterpart for the formal adjoint of the semi-Fredholm
estimate of `D_u`,
`exists_forall_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearization_add_of_movingEnds`
-/
theorem
  exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hu₂ : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      ContDiffAt ℝ 2 u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
    (hu₂out : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ))
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (u z)))
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    {w : ℝ × ℝ → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hwc : ContinuousOn w {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hwU : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → 0 < w z)
    (hwin : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      ‖Complex.equivRealProdCLM.symm (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          - c i‖ ^ 2 ≤ w (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
    (hwout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ ^ 2 ≤ w (positiveEndChart inf ζ)) :
    ∃ C, 0 ≤ C ∧ ∃ T, 2 ≤ T ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η →
      HasCompactSupport η → tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
          sobolevDensity η z ≤
        C * ((∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (T + 1),
            ‖η z‖ ^ 2) := by
  -- The components of the datum of the moving input ends, which `Ks`, `Kt` are on the ends.
  let Ks₀ : ℝ × ℝ → V → ℝ := fun z y ↦
    puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1
  let Kt₀ : ℝ × ℝ → V → ℝ := fun z y ↦
    puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y Complex.I
  -- Beyond `s = 0` an input end avoids every center.
  have hin (i : ι) (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) (j : ι) : Complex.equivRealProdCLM.symm
      (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) ≠ c j :=
    equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i) hζ j
  have hinf (ζ : ℝ × ℝ) (hζ : 1 < ζ.1) (j : ι) :
      Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) ≠ c j :=
    equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i)) hζ j
  -- The `w`-weighted norm of `D_u^* η` is finite for `η` supported in the sphere.
  have hwi {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
      (hηU : tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) :=
    ω.integrable_mul_norm_floerLinearizationAdjoint_sq
      (movingEndsDomain_def c ▸ isOpen_movingEndsDomain c)
      (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) hJ hKs hKt hu hwc
      (hη.of_le one_le_two) subset_rfl hηc hηU
  -- The end estimates of the datum of the moving input ends are end estimates of `(Ks, Kt)`.
  choose C R hR hend using fun i ↦
    exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_inputEnd
      ω hH hHs hHout hHouts ha hsep hout i (hX i) (hx i) (hnd i) (hJe i) (hJex i) (hJeq i)
      (fun ζ hζ ↦ hJ _ (hin i ζ (by linarith))) (hu₂ i) (fun ζ hζ ↦ hc _ (hin i ζ (by linarith)))
      (fun ζ hζ ↦ by
        rw [← ω.perturbedFDeriv_congr (Ks' := Ks₀) (Kt' := Kt₀) u (hK i ζ hζ).1 (hK i ζ hζ).2]
        exact hF i ζ hζ) (hux i) (hδ i)
  obtain ⟨Cout, Rout, hRout, hendOut⟩ :=
    exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_outputEnd
      ω hH hHs hHout hHouts ha hout hXout hxout hndout hJout hJoutx hJoutq
      (fun ζ hζ ↦ hJ _ (hinf ζ (by linarith))) hu₂out (fun ζ hζ ↦ hc _ (hinf ζ (by linarith)))
      (fun ζ hζ ↦ by
        rw [← ω.perturbedFDeriv_congr (Ks' := Ks₀) (Kt' := Kt₀) u (hKout ζ hζ).1 (hKout ζ hζ).2]
        exact hFout ζ hζ) huxout hδout
  simp only [← movingEndsDomain_def, ← movingEndsTruncation_def]
  refine
   exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_of_movingEnds_of_ends
    ω ha hsep hout (fun z hz ↦ hJ z (mem_movingEndsDomain.1 hz))
    (fun z hz ↦ hKs z (mem_movingEndsDomain.1 hz))
    (fun z hz ↦ hKt z (mem_movingEndsDomain.1 hz))
    (fun z hz ↦ hu z (mem_movingEndsDomain.1 hz))
    (fun z hz ↦ hc z (mem_movingEndsDomain.1 hz)) hw (movingEndsDomain_def c ▸ hwc)
    (fun z hz ↦ hwU z (mem_movingEndsDomain.1 hz)) (C := fun i ↦ max (C i) 0) (R := R)
    (fun i η hη hηc hηR ↦ ?_) (Cout := max Cout 0) (Rout := Rout) fun η hη hηc hηR ↦ ?_
  · -- Far out on the input end `i`, `(Ks, Kt)` is the datum, and the Jacobian weight
    -- `|w - c i|²` is at most `w`.
    refine le_max_mul_integral_floerLinearizationAdjoint_of_subset ω (hend i hη hηc hηR) hηR
      (fun _ ⟨ζ, hζ, h⟩ ↦ h ▸ hK i ζ (by linarith [hR i, hζ.1.out])) (fun _ ↦ sq_nonneg _)
      (fun _ ⟨ζ, hζ, h⟩ ↦ h ▸ hwin i ζ ((hR i).trans hζ.1)) (hwi hη hηc fun z hz ↦ ?_)
    obtain ⟨ζ, hζ, rfl⟩ := hηR hz
    exact hin i ζ (by linarith [hR i, hζ.1.out])
  · -- Far out on the output end, `(Ks, Kt)` is the datum, and the Jacobian weight `|w|²` is at
    -- most `w`.
    refine le_max_mul_integral_floerLinearizationAdjoint_of_subset ω (hendOut hη hηc hηR) hηR
      (fun _ ⟨ζ, hζ, h⟩ ↦ h ▸ hKout ζ (by linarith [hRout, hζ.1.out])) (fun _ ↦ sq_nonneg _)
      (fun _ ⟨ζ, hζ, h⟩ ↦ h ▸ hwout ζ (hRout.trans hζ.1)) (hwi hη hηc fun z hz ↦ ?_)
    obtain ⟨ζ, hζ, rfl⟩ := hηR hz
    exact hinf ζ (by linarith [hζ.1.out])

end TauCeti.SymplecticForm
