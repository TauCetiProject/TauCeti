/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds.Truncation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The energy identity on truncated spheres with moving input ends, for cylindrical ends

Let `K` be a `C¹` perturbation on a sphere with moving input ends, the plane minus the centers `c i`
of its input ends, with values in the functions on a manifold `M` with a nondegenerate two-form `ω`.
Suppose that beyond the height `T₀` the perturbation is `H_i(t) dt` on the input end `i`, read
through its end lift `z ↦ c i + a i φ₀(z)`, and `Hout(t) dt` on the output end. Nothing more is
assumed of `K` on the core of the sphere, where it may carry the data of a plumbing neck or a
perturbation chosen for transversality. Off the truncation `Σ_R`, `R ≥ max T₀ 2`, `K` is the datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout` of the moving input ends alone, and changing
a perturbation over a compact part of the sphere does not change the energy plus the integrated
curvature. So the energy identity over `Σ_R` of that datum
(`IsNondegenerate.integral_floerEnergyDensity_puncturedSpherePerturbation_truncation`) holds for
`K`: the energy over `Σ_R` is the symplectic area `∫_{Σ_R} u^*ω`, plus the integrals of the `H_i`
along the loops at height `R` of the input ends, minus that of `Hout` along the loop of the output
end, minus the curvature `∫_{Σ_R} R_K(u)`.

The densities are integrable over `Σ_R` automatically. Passing to the limit `R → ∞` in this
identity, unlike in the identity over the whole sphere, does not need the symplectic area density
`u^*ω` to be integrable over the sphere, only that the areas over `Σ_R` converge. This is the
counterpart for spheres with moving input ends of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Truncation`.

## Main results

* `TauCeti.Floer.eq_puncturedSpherePerturbation_of_notMem_puncturedSphereTruncation`: off `Σ_R`, `K`
  is the datum of the moving input ends.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `integrableOn_hamiltonianCurvature_of_cylindricalEndLift`: on a closed manifold, the curvature of
  `K` is integrable over the sphere along a continuous map.
* `integral_floerEnergyDensity_puncturedSphereTruncation_of_cylindricalEndLift`: the energy identity
  over `Σ_R`.
* `integral_floerEnergyDensity_of_cylindricalEndLift_of_tendsto`: the energy identity over the
  sphere, with the limit of the areas over `Σ_R` in the place of the integral of `u^*ω`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations on punctured surfaces.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy estimate for operations on punctured spheres.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (equivRealProdCLM_symm_realChart)
open scoped Manifold Topology

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {ι : Type*} {c a : ι → ℂ} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ι → ℝ → M → ℝ}
  {Hout : ℝ → M → ℝ} {T₀ R : ℝ} {u : ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- A perturbation which is `H_i(t) dt` beyond the height `T₀` on every input end and `Hout(t) dt`
beyond `T₀` on the output end agrees, at the points of the sphere off the truncation `Σ_R`,
`R ≥ max T₀ 2`, with the datum of the moving input ends built from the `H_i` and `Hout`. -/
theorem Floer.eq_puncturedSpherePerturbation_of_notMem_puncturedSphereTruncation [Fintype ι]
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (c i + a i * zero.cylindricalEndLift z) x
      (a i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHout : Periodic Hout 1) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hR : max T₀ 2 ≤ R) {z : ℝ × ℝ}
    (hz : z ∈ movingEndsDomain c)
    (hzR : z ∉ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :
    K (Complex.equivRealProdCLM.symm z) =
      puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) := by
  obtain ⟨hR₀, hR₂⟩ := max_le_iff.1 hR
  refine eq_of_notMem_preimage_puncturedSphereTruncation ha (T := R)
    (f := fun z ↦ K (Complex.equivRealProdCLM.symm z))
    (f' := fun z ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z))
    (fun i ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) hz hzR
  · -- Every tangent vector of the sphere is the image of a tangent vector of the input end.
    set w := Complex.equivRealProdCLM.symm ζ
    have hw : w.re = ζ.1 := by simp [w]
    have hd : a i * deriv zero.cylindricalEndLift w ≠ 0 :=
      mul_ne_zero (ha i) (zero.deriv_cylindricalEndLift_ne_zero w)
    funext x
    ext v
    obtain ⟨v, rfl⟩ : ∃ v', v = a i * (deriv zero.cylindricalEndLift w * v') :=
      ⟨v / (a i * deriv zero.cylindricalEndLift w), by rw [← mul_assoc, mul_div_cancel₀ v hd]⟩
    rw [equivRealProdCLM_symm_realChart, hKin i w x v (by linarith),
      puncturedSpherePerturbation_cylindricalEndLift hsep hout (hH i) (ha i) (by linarith)]
  · -- The same on the output end.
    set w := Complex.equivRealProdCLM.symm (inf.endSign • ζ)
    have hw : w.re = -ζ.1 := by simp [w]
    funext x
    ext v
    obtain ⟨v, rfl⟩ : ∃ v', v = deriv inf.cylindricalEndLift w * v' :=
      ⟨v / deriv inf.cylindricalEndLift w,
        (mul_div_cancel₀ v (inf.deriv_cylindricalEndLift_ne_zero w)).symm⟩
    rw [positiveEndChart_apply, equivRealProdCLM_symm_endChart, hKout w x v (by linarith),
      puncturedSpherePerturbation_cylindricalEndLift_inf hout hHout (by linarith)]

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}

variable (hω : ω.IsNondegenerate)
  (hK : ∀ z ∈ movingEndsDomain c, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
  (hKin : ∀ i z x v, T₀ ≤ z.re → K (c i + a i * zero.cylindricalEndLift z) x
    (a i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
  (hKout : ∀ z x v, z.re ≤ -T₀ →
    K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
  (hH : ∀ i, Periodic (H i) 1)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
  (hsep : Pairwise fun i j => ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
  (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))

include hω hK ha in
/-- The curvature of a `C¹` perturbation is integrable over a truncation of the sphere, along a map
which is continuous on the sphere. -/
private theorem integrableOn_hamiltonianCurvature_puncturedSphereTruncation [Finite ι]
    (hu : ContinuousOn u (movingEndsDomain c)) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :=
  ((hω.continuousOn_hamiltonianCurvature_comp (isOpen_movingEndsDomain c)
    (fun z hz x ↦ hK z hz x 1) (fun z hz x ↦ hK z hz x Complex.I) hu).mono
      (preimage_puncturedSphereTruncation_subset ha R)).integrableOn_compact
        (isCompact_preimage_puncturedSphereTruncation c a R)

include hω hK hKin hKout hH hHs hHout hHouts ha hsep hout

/-- **The curvature is integrable over the sphere**, along a map into a closed manifold which is
continuous on the sphere, for a `C¹` perturbation which is `H_i(t) dt` beyond some height on every
input end and `Hout(t) dt` on the output end. -/
theorem integrableOn_hamiltonianCurvature_of_cylindricalEndLift [Finite ι] [CompactSpace M]
    (hu : ContinuousOn u (movingEndsDomain c)) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      (movingEndsDomain c) := by
  have := Fintype.ofFinite ι
  set S := movingEndsDomain c
  set D := Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (max T₀ 2)
  have hSo : IsOpen S := isOpen_movingEndsDomain c
  have hD : IsCompact D := isCompact_preimage_puncturedSphereTruncation c a _
  choose B hB using fun i ↦ (hH i).exists_bound_of_continuous_uncurry one_ne_zero (hHs i).continuous
  obtain ⟨Bout, hBout⟩ := hHout.exists_bound_of_continuous_uncurry one_ne_zero hHouts.continuous
  -- Off the compact set `D` the curvature is that of the datum of the moving input ends.
  have hoff : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) (S \ D) := by
    refine ((ω.integrableOn_hamiltonianCurvature_puncturedSpherePerturbation hH hHs hHout hHouts ha
      hsep hout hB hBout hu).mono_set sdiff_subset).congr_fun (fun z hz ↦ ?_)
      (hSo.measurableSet.diff hD.isClosed.measurableSet)
    have hev : ∀ᶠ w in nhds z, puncturedSpherePerturbation c a H Hout
        (Complex.equivRealProdCLM.symm w) = K (Complex.equivRealProdCLM.symm w) := by
      filter_upwards [(hSo.sdiff hD.isClosed).mem_nhds hz] with w hw
      exact (eq_puncturedSpherePerturbation_of_notMem_puncturedSphereTruncation hKin hKout hH hHout
        ha hsep hout le_rfl hw.1 hw.2).symm
    exact congrFun (ω.hamiltonianCurvature_congr_of_eventuallyEq
      (hev.mono fun w hw ↦ funext fun x ↦ by rw [hw])
      (hev.mono fun w hw ↦ funext fun x ↦ by rw [hw])) (u z)
  exact (hoff.union (integrableOn_hamiltonianCurvature_puncturedSphereTruncation hω hK ha
    hu)).mono_set fun z hz ↦ (em (z ∈ D)).elim .inr fun h ↦ .inl ⟨hz, h⟩

/-- **The energy identity on a truncated sphere with moving input ends, for perturbations with
cylindrical ends.** Let `K` be a `C¹` perturbation which is `H_i(t) dt` beyond the height `T₀` on
every input end `i` and `Hout(t) dt` beyond `T₀` on the output end, for period-one `C¹`
Hamiltonians, and `u` a map which is `C¹` on the sphere. Suppose the scales `a i` are nonzero and
the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`. For
`R ≥ max T₀ 2` the Floer energy of `u` over the truncation `Σ_R` is its symplectic area, plus the
integrals of the `H_i` along the circles at height `R` of the input ends, minus that of `Hout` along
the circle of the output end, minus the integrated curvature. -/
theorem integral_floerEnergyDensity_puncturedSphereTruncation_of_cylindricalEndLift [Fintype ι]
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (movingEndsDomain c)) (hR : max T₀ 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, ω.val (u z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u (Complex.equivRealProdCLM
            (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u (Complex.equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
          ω.hamiltonianCurvature
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hR₂ : 2 ≤ R := (le_max_right _ _).trans hR
  have hSo := isOpen_movingEndsDomain c
  have hD := isCompact_preimage_puncturedSphereTruncation c a R
  have hDS := preimage_puncturedSphereTruncation_subset (c := c) ha R
  have hP (z : ℝ × ℝ) (hz : z ∈ movingEndsDomain c) (x : M) (v : ℂ) :=
    contMDiffAt_uncurry_puncturedSpherePerturbation (n := 1) hH hHs hHout hHouts ha hz x v
  have hKv (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (movingEndsDomain c ×ˢ univ) := fun p hp ↦ (hK p.1 hp.1 p.2 v).contMDiffWithinAt
  have hPv (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ puncturedSpherePerturbation c a H Hout
        (Complex.equivRealProdCLM.symm z) x v)
      (movingEndsDomain c ×ˢ univ) := fun p hp ↦ (hP p.1 hp.1 p.2 v).contMDiffWithinAt
  have hRK := integrableOn_hamiltonianCurvature_puncturedSphereTruncation (R := R) hω hK ha
    hu.continuousOn
  have hRP := integrableOn_hamiltonianCurvature_puncturedSphereTruncation (R := R) hω hP ha
    hu.continuousOn
  -- Off `Σ_R`, `K` is the datum of the moving input ends.
  have heq (v : ℂ) : EqOn (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (fun z x ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) x v)
      (movingEndsDomain c \
        Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :=
    fun z hz ↦ funext fun x ↦ by
      simp only [eq_puncturedSpherePerturbation_of_notMem_puncturedSphereTruncation hKin hKout hH
        hHout ha hsep hout hR hz.1 hz.2]
  -- So the energy plus the integrated curvature over `Σ_R` is that of this datum.
  have hcmp := hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn hSo hu
    (hKv 1) (hKv Complex.I) (hPv 1) (hPv Complex.I) hD hDS (heq 1) (heq Complex.I)
    (hω.integrableOn_floerEnergyDensity hSo hu (hKv 1) (hKv Complex.I) hD hDS hRK) hRK
    (hω.integrableOn_floerEnergyDensity hSo hu (hPv 1) (hPv Complex.I) hD hDS hRP) hRP
  rw [hω.integral_floerEnergyDensity_puncturedSpherePerturbation_truncation hH hHs hHout hHouts ha
      hsep hout hSo hDS hu (by linarith), smoothTransition.one_of_one_le (by linarith),
    one_mul] at hcmp
  simp only [eval₂_mfderiv_stdComplexLine ω] at hcmp
  linarith

/-- **The energy identity on a sphere with moving input ends, from the limit of truncated areas.**
Let `K` be a `C¹` perturbation on the sphere which is `H_i(t) dt` beyond the height `T₀` on every
input end `i` and `Hout(t) dt` beyond `T₀` on the output end, for period-one `C¹` Hamiltonians on a
closed manifold, with the ends as in
`integral_floerEnergyDensity_puncturedSphereTruncation_of_cylindricalEndLift`. Let `u` be a map
which is `C¹` on the sphere, with integrable energy density, whose loops along the input ends
converge pointwise to `x i` and along the output end to `xout`. If the symplectic areas of `u` over
the truncations `Σ_R` tend to `A` as `R → ∞`, then

`∫ E = A + ∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, xout(t)) dt - ∫ R_K(u)`,

the integrals over the sphere. The area density `u^*ω` is not assumed to be integrable. -/
theorem integral_floerEnergyDensity_of_cylindricalEndLift_of_tendsto [Fintype ι] [CompactSpace M]
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (movingEndsDomain c))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) (movingEndsDomain c))
    {x : ι → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (c i + a i * zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) {A : ℝ}
    (hA : Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹'
        puncturedSphereTruncation c a R, ω.val (u z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) atTop (𝓝 A)) :
    ∫ z in movingEndsDomain c, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      A + ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) -
        ∫ z in movingEndsDomain c, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  choose B hB using fun i ↦ (hH i).exists_bound_of_continuous_uncurry one_ne_zero (hHs i).continuous
  obtain ⟨Bout, hBout⟩ := hHout.exists_bound_of_continuous_uncurry one_ne_zero hHouts.continuous
  -- Both sides of the identity on the truncations converge as `R → ∞`.
  refine tendsto_nhds_unique ((tendsto_setIntegral_puncturedSphereTruncation ha hE).congr' ?_)
    ((hA.add (tendsto_smoothTransition_mul_sum_sub_intervalIntegral hHs hHouts ha hsep hout hB hBout
      hu.continuousOn hx hxout)).sub (tendsto_setIntegral_puncturedSphereTruncation ha
        (hω.integrableOn_hamiltonianCurvature_of_cylindricalEndLift hK hKin hKout hH hHs hHout
          hHouts ha hsep hout hu.continuousOn)))
  filter_upwards [eventually_ge_atTop (max T₀ 2)] with R hR
  rw [hω.integral_floerEnergyDensity_puncturedSphereTruncation_of_cylindricalEndLift hK hKin hKout
    hH hHs hHout hHouts ha hsep hout hu hR,
    smoothTransition.one_of_one_le (by linarith [le_max_right T₀ 2]), one_mul]

end SmoothTwoForm.IsNondegenerate

end TauCeti
