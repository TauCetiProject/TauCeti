/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.SemiFredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral

/-!
# The linearized Floer operator on spheres with moving input ends is Fredholm

The associativity of the pair-of-pants product is proved through a family of spheres with finitely
many moving input ends, with centers `c i` and nonzero scales `a i`, and an output end at `∞`,
carrying the Hamiltonian perturbations `K = TauCeti.Floer.puncturedSpherePerturbation c a H Hout`.
The sphere minus its input punctures is the plane minus the centers, `U = ℂ ∖ {c i}`. Let
`(J, K_s, K_t)` be Floer data equal to this datum far out on the ends, such as the members of the
associativity family, which differ from it only on a compact core. Along a map `u` that solves
the Floer equation far out on the ends and converges there to nondegenerate orbits, the
realization `D_u : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer operator of these data, for
the weight `TauCeti.Floer.movingEndsWeight c`, has finite-dimensional kernel and closed range
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_of_movingEnds`). This file
proves that its cokernel is finite-dimensional too, so that `D_u` is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_movingEnds`).

* **The `L²` norm on the ends.** The chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input
  end `i` and the positive end chart `φ'_∞` of the output end are holomorphic, so a covector field
  `η` and its pullback `η' = η (ψ ·) ∘ (a + b J)` to an end satisfy
  `det (dψ) ‖η ∘ ψ‖² ≤ (1 + ‖J‖)² ‖η'‖²`
  (`TauCeti.Floer.det_mul_norm_sq_le_and_norm_covectorPullback_realChart_sq_le`,
  `TauCeti.Floer.abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart`). Since `J` is
  bounded along `u` on `U`, changing variables on the bands of the ends bounds the `L²` norm of `η`
  on `U` by the energies on the left of the semi-Fredholm estimate of the formal adjoint `D_u^*`,
  `exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds`
  in the namespace `TauCeti.SymplecticForm`.
* **Cutoffs.** For large `n`, the cutoff `χ_n = λ_n - ∑_i b_{n,i}` is `1` on the part of `U` where
  `|w| ≤ n` and `|w - c i| ≥ 2 / n`, and vanishes near the centers and where `|w| ≥ 2n`. Here
  `λ_n` is a radial cutoff at scale `n` and `b_{n,i}` a radial cutoff about `c i` at scale `1 / n`,
  so `|dχ_n|` is `O(1 / n)` on the annulus `n ≤ |w| ≤ 2n` and `O(n)` on the annuli
  `1 / n ≤ |w - c i| ≤ 2 / n`. The weight `ρ` of the moving ends dominates `|w - c i|⁻²` and
  `(1 + |w|²)⁻¹`, so `ρ⁻¹ |dχ_n|²` is bounded uniformly in `n`, and supported where the height
  `|w| + ∑_i 2 / |w - c i|` is at least `n`. These are the cutoffs of the plane minus finitely
  many points, `TauCeti.exists_cutoff_puncturedPlaneHeight`.
* **Cokernel elements are controlled on a truncation.** For a cokernel element `η` (`C²` on `U`,
  `D_u^* η = 0`, square-integrable on `U`), the adjoint estimate for `χ_n η`, with the weight
  `K ρ⁻¹`, bounds `∫_U ‖η‖²` by a constant times `∫_{Σ_{T+1}} ‖η‖²` plus terms controlled by the
  `L²` norm of `η` where the height is at least `n`, which tends to zero. Peetre's argument,
  `finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le` in
  the namespace `TauCeti.SymplecticForm`, then shows that the orthogonal complement of the range
  is finite-dimensional.
* **The injectivity estimate kills the cokernel.** If the formal adjoint `D_u^*` satisfies an
  injectivity estimate `E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²`, for the energy `E_u(η)` of `η` on the ends
  and on a truncation (`TauCeti.SymplecticForm.adjointEnergy`), then the same cutoffs show that a
  cokernel element vanishes, so the orthogonal complement of the range is zero
  (`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot`).
  This is the form in which the regularity of `u` enters the gluing of Floer cylinders to the ends.

The target is a symplectic vector space. The index of `D_u` is not computed here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendices B and C, on the formal adjoint and
  the Fredholm property of real Cauchy–Riemann operators on punctured Riemann surfaces.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### The `L²` norm from the energies on the ends -/

omit [Fintype ι] in
/-- **The `L²` density on the band of an input end.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of
the input ends be pairwise disjoint, with nonzero scales, and let `‖J(z, u z)‖ ≤ B` on the plane
minus the centers. If `ζ` lies beyond the height `0`, then `|det dφ_i(ζ)| ‖g(φ_i ζ)‖²` is at most
`(1 + B)²` times the energy density at `ζ` of the pulled-back form, for the chart
`φ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i`. -/
private theorem abs_det_mul_norm_sq_le_mul_sobolevDensity_of_movingEnds (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V}
    {B : ℝ} (hB : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (g : ℝ × ℝ → V →L[ℝ] ℝ) (i : ι) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    |(fderiv ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ).det| *
        ‖g (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)‖ ^ 2 ≤
      (1 + B) ^ 2 * sobolevDensity (covectorPullback
        (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ := by
  have hne (j : ι) : Complex.equivRealProdCLM.symm
      (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) ≠ c j := by
    rw [equivRealProdCLM_symm_realChart]
    exact add_mul_cylindricalEndLift_ne hsep (ha i) (by simpa using hζ) j
  have hdet : 0 < (fderiv ℝ (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ).det := by
    rw [det_fderiv_realChart_add_mul_cylindricalEndLift]
    have := sub_ne_zero.2 (hne i)
    positivity
  exact abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart
    (hasDerivAt_add_mul_cylindricalEndLift (c i) (a i) (Complex.equivRealProdCLM.symm ζ)) hdet J
    u g (hB _ hne)

/-- **The `L²` norm on the sphere from the energies.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the
input ends be pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales, let
`J` and `u` be `C¹` along `u` on the plane minus the centers, with `‖J(z, u z)‖ ≤ B` there, and let
`T ≥ 1`. Then for every `C¹` covector field `g` with compact support in the plane minus the
centers, `∫ ‖g‖²` over the plane minus the centers is at most `(1 + B)²` times the energies of the
pulled-back forms on the half-cylinders `s > T` of the ends, plus the `W^{1,2}` energy of `g` on
the truncation `Σ_T`. -/
private theorem setIntegral_norm_sq_le_of_movingEnds (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    {B : ℝ} (hB : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {g : ℝ × ℝ → V →L[ℝ] ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) {T : ℝ} (hT : 1 ≤ T) :
    ∫ z in {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ‖g z‖ ^ 2 ≤
      (1 + B) ^ 2 * ((∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
        ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
        sobolevDensity g z := by
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap
  set S : Set (ℝ × ℝ) := Ioi T ×ˢ Ico 0 1
  have hTr := isCompact_preimage_puncturedSphereTruncation c a T
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  -- The charts `movingEndChart c a` of the ends: `none` is the output end, `some i` the input
  -- end `i`.
  have hcov : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ⊆
      Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T ∪
        ⋃ o, movingEndChart c a o '' S :=
    fun z hz ↦ by
      rcases subset_preimage_puncturedSphereTruncation_union ha T hz with h | h | h
      · exact Or.inl h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨some i, by rwa [movingEndChart_some]⟩)
      · exact Or.inr (mem_iUnion.2 ⟨none, by rwa [movingEndChart_none]⟩)
  -- The pointwise comparison on the band of an end.
  have hFG (o : Option ι) (ζ : ℝ × ℝ) (hζ : ζ ∈ S) :
      |(fderiv ℝ (movingEndChart c a o) ζ).det| * ‖g (movingEndChart c a o ζ)‖ ^ 2 ≤
        (1 + B) ^ 2 * sobolevDensity (covectorPullback (movingEndChart c a o) J' u g) ζ := by
    rcases o with _ | i
    · rw [movingEndChart_none]
      exact abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart J u g inf (hB _
        (equivRealProdCLM_symm_positiveEndChart_inf_ne
          (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i))
          (hT.trans_lt hζ.1)))
    · rw [movingEndChart_some]
      exact abs_det_mul_norm_sq_le_mul_sobolevDensity_of_movingEnds ha hsep hB g i
        ((zero_lt_one.trans_le hT).trans hζ.1)
  -- Change variables along the end charts on the bands, which cover the sphere with `Σ_T`.
  refine (setIntegral_le_sum_setIntegral_add_setIntegral_of_subset_union_iUnion_image volume
    (φ := movingEndChart c a) (φ' := fun o ζ ↦ fderiv ℝ (movingEndChart c a o) ζ) hcov
    hTr.measurableSet
    (measurableSet_Ioi.prod measurableSet_Ico).nullMeasurableSet
    (prod_mono subset_rfl Ico_subset_Icc_self) (fun o ζ _ ↦ ?_) (fun o ↦ ?_)
    (fun z ↦ sq_nonneg ‖g z‖) (fun z _ ↦ norm_sq_le_sobolevDensity g z)
    ((continuous_sobolevDensity hg).continuousOn.integrableOn_compact hTr) hFG
    (fun o ζ ↦ mul_nonneg (sq_nonneg _) (sobolevDensity_nonneg _ ζ)) (fun o ↦ ?_)).trans_eq ?_
  · exact ((contDiff_movingEndChart c a o (n := 1)).differentiable one_ne_zero
      ζ).hasFDerivAt.hasFDerivWithinAt
  · exact injOn_movingEndChart (fun i _ ↦ ha i) _
  · exact (integrableOn_sobolevDensity_covectorPullback_movingEndChart (J := J') (w := u)
      (fun z hz ↦ hJ z hz) (fun z hz ↦ hu z hz) o hg hgc hgU T).const_mul _
  · simp only [Fintype.sum_option, integral_const_mul, ← Finset.mul_sum, movingEndChart_none,
      movingEndChart_some]
    ring

/-! ### `J` is bounded along `u` -/

/-- **`J` is bounded along `u` on a sphere with moving input ends.** Let `J` be continuous along
`u` on the plane minus the centers, equal beyond `s = 2` to continuous families `J_e i (t)` in the
chart of the input end `i` and `J_out (t)` in the positive end chart of the output end, and let
the loops of `u` on the ends converge uniformly to loops continuous on `[0, 1]`. Then
`‖J(z, u z)‖` is bounded on the plane minus the centers. -/
private theorem exists_forall_norm_le_of_movingEnds {ι : Type*} [Finite ι] {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) {x : ι → ℝ → V}
    (hx : ∀ i, ContinuousOn (x i) (Icc 0 1)) {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, Continuous fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xout : ℝ → V} (hxout : ContinuousOn xout (Icc 0 1))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : Continuous fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2) {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContinuousAt (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) z)
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1)) :
    ∃ B, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B := by
  have := Fintype.ofFinite ι
  -- Far out on an end `J` is bounded along the loops of `u`, which converge to the orbit.
  choose Bi hBi using fun i ↦
    isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn (hx i) (hJe i) (hux i)
  choose S hSB using fun i ↦ eventually_atTop.1 (hBi i)
  obtain ⟨Bo, hBo⟩ :=
    isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hxout hJout huxout
  obtain ⟨So, hSBo⟩ := eventually_atTop.1 hBo
  set T : ℝ := 2 + ∑ i, |S i| + |So|
  have hsum : 0 ≤ ∑ i, |S i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hST (i : ι) : S i ≤ T := by
    have := Finset.single_le_sum (f := fun i ↦ |S i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (S i), abs_nonneg So]
  have hSoT : So ≤ T := by linarith [le_abs_self So]
  have h2T : 2 ≤ T := by linarith [abs_nonneg So]
  obtain ⟨B₀, hB₀⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_preimage_puncturedSphereTruncation c a T) fun z hz ↦
      (hJ z (preimage_puncturedSphereTruncation_subset ha T hz)).continuousWithinAt
  have hBsum : 0 ≤ ∑ i, |Bi i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨|B₀| + ∑ i, |Bi i| + |Bo|, fun z hz ↦ ?_⟩
  rcases subset_preimage_puncturedSphereTruncation_union ha T hz with hzT | hzi | hzo
  · linarith [hB₀ z hzT, le_abs_self B₀, abs_nonneg Bo]
  · obtain ⟨i, ⟨s, t⟩, hζ, rfl⟩ := mem_iUnion.1 hzi
    have h1 : T < s := hζ.1
    rw [hJeq i (s, t) (by linarith)]
    have := Finset.single_le_sum (f := fun i ↦ |Bi i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [hSB i s (by linarith [hST i]) t (Ico_subset_Icc_self hζ.2), le_abs_self (Bi i),
      abs_nonneg B₀, abs_nonneg Bo]
  · obtain ⟨⟨s, t⟩, hζ, rfl⟩ := hzo
    have h1 : T < s := hζ.1
    rw [hJoutq (s, t) (by linarith)]
    linarith [hSBo s (by linarith) t (Ico_subset_Icc_self hζ.2), le_abs_self Bo, abs_nonneg B₀]

/-! ### The weight of the adjoint estimate -/

/-- **The weight of the adjoint estimate.** There is `K > 0` such that `K ρ⁻¹`, for the weight `ρ`
of the moving ends, is at least the Jacobian weights `|p - c i|²` and `|p|²` of the end charts
beyond `s = 2`. -/
private theorem exists_weight_of_movingEnds (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) :
    ∃ K : ℝ, 0 < K ∧
      (∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
        ‖Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) - c i‖ ^ 2 ≤
          K * (movingEndsWeight c
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))⁻¹) ∧
      ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ ^ 2 ≤
        K * (movingEndsWeight c (positiveEndChart inf ζ))⁻¹ := by
  set K₁ : ι → ℝ := fun i ↦ (∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4
  have hK₁ (i : ι) : 0 ≤ K₁ i := by positivity
  have hsum : 0 ≤ ∑ i, K₁ i := Finset.sum_nonneg fun i _ ↦ hK₁ i
  refine ⟨(∑ i, K₁ i) + (4 * Fintype.card ι + 1), by positivity, fun i ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · set p := realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ
    have hd := norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub (c i) (a i) ζ
    have hapos := norm_pos_iff.2 (ha i)
    have hne : Complex.equivRealProdCLM.symm p ≠ c i := by
      rw [← sub_ne_zero, ← norm_pos_iff, hd]
      positivity
    have hexp : Real.exp (-(2 * π * ζ.1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pi_pos])
    have h : movingEndsWeight c p * ‖Complex.equivRealProdCLM.symm p - c i‖ ^ 2 ≤ K₁ i :=
      movingEndsWeight_mul_norm_sub_sq_le ha hsep hne (by rw [hd]; nlinarith)
    have hi := Finset.single_le_sum (f := K₁) (fun i _ ↦ hK₁ i) (Finset.mem_univ i)
    rw [← div_eq_mul_inv, le_div_iff₀ (movingEndsWeight_pos c p), mul_comm]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  · set p := positiveEndChart inf ζ
    have hnorm := norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2
    rw [Prod.mk.eta] at hnorm
    have hx : 2 ≤ Real.exp (2 * π) := by linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
    have h₂ : Real.exp (2 * π) * Real.exp (2 * π) ≤ Real.exp (2 * π * ζ.1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
    have h := movingEndsWeight_mul_norm_sq_le (c := c) (z := p)
      fun i ↦ by rw [hnorm]; nlinarith [hout i, norm_nonneg (a i), Real.exp_pos (2 * π)]
    rw [← div_eq_mul_inv, le_div_iff₀ (movingEndsWeight_pos c p)]
    nlinarith

/-- **The a priori estimate on the plane minus the centers.** Let `J` and `u` be `C¹` along `u` on
the plane minus the centers, with `‖J(z, u z)‖ ≤ B` there, let `T ≥ 1`, and let `g` be a `C²`
covector field with compact support there whose energies on the ends and on `Σ_T` are at most
`C (∫ K ρ⁻¹ ‖D_u^* g‖² + ∫_{Σ_{T+1}} ‖g‖²)` for some `K ≥ 0`, as in the adjoint estimate for the
weight `K ρ⁻¹`. Then
`∫ ‖g‖² ≤ max 1 (1 + B)² max C 0 max K 1 (∫ ρ⁻¹ ‖D_u^* g‖² + ∫_{Σ_{T+1}} ‖g‖²)`, the integral on the
left over the plane minus the centers. -/
private theorem setIntegral_norm_sq_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    {B : ℝ} (hB : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B) {C Kw T : ℝ} (hKw : 0 ≤ Kw) (hT : 1 ≤ T)
    {g : ℝ × ℝ → V →L[ℝ] ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hest : (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
        (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
      (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
        sobolevDensity g z ≤
      C * ((∫ z, Kw * (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (T + 1),
          ‖g z‖ ^ 2)) :
    ∫ z in {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ‖g z‖ ^ 2 ≤
      max 1 ((1 + B) ^ 2) * max C 0 * max Kw 1 * ((∫ z, (movingEndsWeight c z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          u g z‖ ^ 2) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (T + 1),
          ‖g z‖ ^ 2) := by
  have hL := setIntegral_norm_sq_le_of_movingEnds ha hsep hout hJ hu hB (hg.of_le one_le_two) hgc
    hgU (T := T) (by linarith)
  set W := ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
    (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2
  have hKW : ∫ z, Kw * (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2 = Kw * W := by
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  rw [hKW] at hest
  have hIoi : MeasurableSet (Ioi T ×ˢ Icc (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Icc
  have hE0 : 0 ≤ (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
      (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z)
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
      ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg hIoi fun ζ _ ↦
      sobolevDensity_nonneg _ ζ) (setIntegral_nonneg hIoi fun ζ _ ↦ sobolevDensity_nonneg _ ζ)
  have hD0 : 0 ≤ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
      sobolevDensity g z :=
    setIntegral_nonneg (isCompact_preimage_puncturedSphereTruncation c a T).measurableSet
      fun z _ ↦ sobolevDensity_nonneg _ z
  have hW0 : 0 ≤ W := integral_nonneg fun z ↦ by have := movingEndsWeight_pos c z; positivity
  have hP0 : 0 ≤ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (T + 1),
      ‖g z‖ ^ 2 :=
    setIntegral_nonneg (isCompact_preimage_puncturedSphereTruncation c a (T + 1)).measurableSet
      fun z _ ↦ sq_nonneg _
  exact le_max_mul_max_mul_max_mul_add_of_le hL hE0 hD0 hKw hW0 hP0 hest

/-- **The `L²` norm of a cokernel element is controlled on a truncation.** Under the hypotheses of
the semi-Fredholm estimate of the formal adjoint on a sphere with moving input ends
(`exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds`),
there are `A` and `T` such that every covector field `η`, `C²` on the plane minus the centers, with
`D_u^* η = 0` there and `‖η‖²` integrable there, satisfies `∫ ‖η‖² ≤ A ∫_{Σ_T} ‖η‖²`, the integral
on the left over the plane minus the centers. The adjoint estimate, with the weight `K ρ⁻¹`, gives
the a priori estimate of
`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff` for the weight `ρ`, which
is then applied to the cutoffs of height `n`. -/
private theorem
    exists_setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_movingEnds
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
      0 atTop (Icc 0 1)) :
    ∃ A T, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄,
      ContDiffOn ℝ 2 η {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
        ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          Ks Kt u η z = 0) →
      IntegrableOn (fun z ↦ ‖η z‖ ^ 2) {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      ∫ z in {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ‖η z‖ ^ 2 ≤
        A * ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T,
          ‖η z‖ ^ 2 := by
  have hρ := isWeight_movingEndsWeight c
  -- The constants: the adjoint estimate for the weight `K ρ⁻¹`, the bound of `J` and the cutoffs.
  obtain ⟨Kw, hKw, hwin, hwout⟩ := exists_weight_of_movingEnds ha hsep hout
  obtain ⟨C, -, T, hT, hest⟩ :=
    ω.exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds
      hH hHs hHout hHouts ha hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq
      hJoutq hK hKout hJ hKs hKt hu hu₂ hu₂out hc hF hFout hux hδ huxout hδout
      (w := fun z ↦ Kw * (movingEndsWeight c z)⁻¹)
      (fun z ↦ by have := movingEndsWeight_pos c z; positivity)
      (continuousOn_const.mul (continuousOn_inv_movingEndsWeight c))
      (fun z _ ↦ by have := movingEndsWeight_pos c z; positivity) hwin hwout
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_movingEnds ha
    (fun i ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx i t).continuousAt).continuousOn)
    (fun i ↦ (hJe i).continuous)
    (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt).continuousOn
    hJout.continuous hJeq hJoutq
    (fun z hz ↦ ((hJ z hz).comp₂ contDiffAt_id (hu z hz)).continuousAt) hux huxout
  obtain ⟨M, hM⟩ :=
    exists_cutoff_puncturedPlaneHeight (injective_of_pairwise_add_le_norm_sub ha hsep)
      (inv_sqrt_movingEndsWeight_le c) fun z i hz ↦ inv_sqrt_movingEndsWeight_le_norm_sub i hz
  have hY (i : ι) : 0 < ‖a i‖ * Real.exp (-(2 * π * (T + 1))) / 2 :=
    half_pos (mul_pos (norm_pos_iff.2 (ha i)) (Real.exp_pos _))
  refine ⟨max 1 ((1 + B) ^ 2) * max C 0 * max Kw 1, T + 1, fun η hη hD hηi ↦
    setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff ω hρ.isOpen
      (fun z _ ↦ movingEndsWeight_pos c z) hJ hu hB (measurable_puncturedPlaneHeight c)
      (hM.mono fun _ ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ.of_le (by simp), h⟩)
      (isCompact_preimage_puncturedSphereTruncation c a (T + 1)).measurableSet ?_
      (N := 2 * Real.exp (2 * π * (T + 1)) +
        ∑ i, 2 / (‖a i‖ * Real.exp (-(2 * π * (T + 1))) / 2)) ?_ (by positivity)
      (fun g hg hgc hgU ↦
        setIntegral_norm_sq_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds ω ha hsep
          hout hJ hu hB hKw.le (one_le_two.trans hT) hg hgc hgU (hest hg hgc hgU)) hη hD hηi⟩
  -- The truncation `Σ_{T+1}` lies in the plane minus the centers, below a height.
  · intro z hz i h
    have := (mem_puncturedSphereTruncation.1 (mem_preimage.1 hz)).1 i
    rw [h, sub_self, norm_zero] at this
    linarith [hY i]
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_puncturedSphereTruncation.1 (mem_preimage.1 hz)
    rw [puncturedPlaneHeight_apply]
    exact add_le_add h2 (Finset.sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_left zero_le_two (hY i) (h1 i))

/-! ### The Fredholm property -/

/-- **The linearized operator on a sphere with moving input ends is Fredholm.** Let the discs
`‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let the Hamiltonians `H i` and `Hout` be jointly `C²`
of period one. For each input end `i`, let `x i` be an orbit of `H i` starting at a nondegenerate
fixed point of its time-one map and let `J_e i` be a `C²` family of almost complex structures
compatible along `x i`; for the output end, let `x_out` and `J_out` be the same data for the
Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end read in its positive end chart. Let `J`
be `J_e i (t)` beyond `s = 2` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of each input
end and `J_out (t)` beyond `s = 2` in the positive end chart `φ'_∞` of the output end, and let the
Floer data `(J, K_s, K_t)` be equal there to the datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Let `u` and `J` along `u` be `C³`, and
`K_s`, `K_t` be `C⁴` along `u`, on the sphere minus its input punctures, the plane minus the
centers `c i`, with `J` compatible along `u` there, and let `u` solve the Floer equation of
`(J, K_s, K_t)` beyond `s = 2` on each end, with loops converging uniformly to the orbits and slice
defects tending uniformly to zero. Then the realization `D_u : W^{1,2}_0 → L²` of the linearized
Floer operator of `(J, K_s, K_t)` for the weight `TauCeti.Floer.movingEndsWeight c` is Fredholm.
The datum `TauCeti.Floer.puncturedSpherePerturbation c a H Hout` itself is the case `K_s`, `K_t`
equal to its components everywhere, for `C⁴` Hamiltonians. -/
theorem isFredholm_floerConformalSobolevOperator_of_movingEnds (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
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
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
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
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      Ks Kt u).IsFredholm := by
  have hJe₁ (i : ι) := (hJe i).of_le one_le_two
  have hKs₂ (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :=
    (hKs z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hKt₂ (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :=
    (hKt z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hJ₁ (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :=
    (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu₁ (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :=
    (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- Beyond `s = 2` the ends avoid the centers, so `u` is `C²` there.
  have hu₂ (i : ι) (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :
      ContDiffAt ℝ 2 u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) :=
    (hu _ fun j ↦ by
      rw [equivRealProdCLM_symm_realChart]
      exact add_mul_cylindricalEndLift_ne hsep (ha i) (by simpa using (by linarith : 0 < ζ.1)) j
      ).of_le (by norm_num)
  have hu₂out (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart inf ζ) :=
    (hu _ (equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i))
      (by linarith))).of_le (by norm_num)
  obtain ⟨A, T, hglob⟩ :=
    exists_setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_movingEnds ω hH hHs
      hHout hHouts ha hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq
      hK hKout hJ₁ hKs₂ hKt₂ hu₁ hu₂ hu₂out hc hF hFout hux hδ huxout hδout
  exact .of_finite_ker_of_isClosed_range_of_finite_orthogonal _
    (finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds ω hH hHs hHout hHouts ha
      hsep hout hX hx hnd hJe₁ hJex hXout hxout hndout (hJout.of_le one_le_two) hJoutx hJeq hJoutq
      hK hKout hJ₁ hKs₂ hKt₂ hu₁ hc hF hFout hux hδ huxout hδout)
    (isClosed_range_floerConformalSobolevOperator_of_movingEnds ω hH hHs hHout hHouts ha hsep
      hout hX hx hnd hJe₁ hJex hXout hxout hndout (hJout.of_le one_le_two) hJoutx hJeq hJoutq
      hK hKout hJ₁ hKs₂ hKt₂ hu₁ hc hF hFout hux hδ huxout hδout)
    (finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le ω
      (isWeight_movingEndsWeight c) hJ hKs hKt hu hc
      (ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout
        (fun i ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx i t).continuousAt).continuousOn) hJe₁
        (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt).continuousOn
        (hJout.of_le one_le_two) hJeq hJoutq hK hKout hJ₁ hKs₂ hKt₂ hu₁ hF hFout hux hδ huxout
        hδout)
      (isCompact_preimage_puncturedSphereTruncation c a T)
      (preimage_puncturedSphereTruncation_subset ha T) hglob)

/-! ### The injectivity estimate kills the cokernel -/

/-- **The injectivity estimate of the formal adjoint kills the cokernel on a sphere with moving
input ends.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie
in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales. Let `J` be `C³` and `K_s`, `K_t` be `C⁴` at the
points `(z, u z)` along a map `u` that is `C³` on the plane minus the centers `c i`, and let the
coefficient field of the linearized Floer operator `D_u` on the conformal jets of the weight
`ρ = TauCeti.Floer.movingEndsWeight c` be essentially bounded there. Suppose that for some `T ≥ 1`
the formal adjoint satisfies the injectivity estimate `E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` for every `C²`
covector field `η` with compact support in the plane minus the centers, where `E_u(η)` is the
energy `TauCeti.SymplecticForm.adjointEnergy` of `η`: the energies of its pullbacks beyond the
height `T` in the end charts `TauCeti.Floer.movingEndChart c a`, plus its `W^{1,2}` energy on the
truncation `Σ_T`. Then the orthogonal complement of the range of the realization
`D_u : W^{1,2}_0 → L²` of `D_u` on the plane minus the centers is zero. -/
theorem orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot (ω : SymplecticForm V)
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {T C : ℝ} (hT : 1 ≤ T)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      adjointEnergy (movingEndChart c a)
          (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u T η ≤
        C * ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).rangeᗮ = ⊥ := by
  have hρ := isWeight_movingEndsWeight c
  have hJ₁ (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :=
    (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu₁ (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :=
    (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- The constants: a bound of `J` along `u` and the cutoffs of the plane minus the centers.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_memLp_floerConformalJetCoeff ω hρ.isOpen
    (fun z hz ↦ ((hJ₁ z hz).comp₂ contDiffAt_id (hu₁ z hz)).continuousAt.continuousWithinAt) hM
  obtain ⟨M, hcut⟩ :=
    exists_cutoff_puncturedPlaneHeight (injective_of_pairwise_add_le_norm_sub ha hsep)
      (inv_sqrt_movingEndsWeight_le c) fun z i hz ↦ inv_sqrt_movingEndsWeight_le_norm_sub i hz
  -- The a priori estimate: `∫ ‖g‖²` is at most `(1 + B)²` times the energies on the bands of the
  -- ends plus the energy on `Σ_T`, and these energies are at most `C ∫ ρ⁻¹ ‖D_u^* g‖²`.
  have hpri : ∀ ⦃g : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 g → HasCompactSupport g →
      tsupport g ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      ∫ z in {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ‖g z‖ ^ 2 ≤
        max 1 ((1 + B) ^ 2) * max C 0 * ((∫ z, (movingEndsWeight c z)⁻¹ *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            Ks Kt u g z‖ ^ 2) + ∫ z in (∅ : Set (ℝ × ℝ)), ‖g z‖ ^ 2) := by
    intro g hg hgc hgU
    have hL := setIntegral_norm_sq_le_of_movingEnds ha hsep hout hJ₁ hu₁ hB (hg.of_le one_le_two)
      hgc hgU hT
    have hest' := hest hg hgc hgU
    rw [adjointEnergy_def, Fintype.sum_option, movingEndChart_none] at hest'
    simp only [movingEndChart_some] at hest'
    have hIoi : MeasurableSet (Ioi T ×ˢ Icc (0 : ℝ) 1) :=
      measurableSet_Ioi.prod measurableSet_Icc
    have h := le_max_mul_max_mul_max_mul_add_of_le (C := C) (k := 1)
      (W := ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) hL
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg hIoi fun ζ _ ↦
          sobolevDensity_nonneg _ ζ)
        (setIntegral_nonneg hIoi fun ζ _ ↦ sobolevDensity_nonneg _ ζ))
      (setIntegral_nonneg (isCompact_preimage_puncturedSphereTruncation c a T).measurableSet
        fun z _ ↦ sobolevDensity_nonneg _ z) zero_le_one
      (integral_nonneg fun z ↦ by have := movingEndsWeight_pos c z; positivity)
      (le_refl (0 : ℝ)) (by rw [one_mul, add_zero]; linarith)
    rw [Measure.restrict_empty, integral_zero_measure]
    simpa only [max_self, mul_one] using h
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos hρ
    hJ hKs hKt hu hM fun η hη hD hηi ↦ ?_
  -- Cutting `η` off along the height and applying the a priori estimate gives `∫ ‖η‖² ≤ 0`.
  have hle := ω.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff hρ.isOpen
    (fun z _ ↦ movingEndsWeight_pos c z) hJ₁ hu₁ hB (measurable_puncturedPlaneHeight c)
    (hcut.mono fun _ ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ.of_le (by simp), h⟩) MeasurableSet.empty
    (empty_subset _) (N := 0) (fun z hz ↦ absurd hz (notMem_empty z)) (by positivity) hpri hη hD
    hηi
  rwa [Measure.restrict_empty, integral_zero_measure, mul_zero] at hle

end TauCeti.SymplecticForm
