/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.ZeroSet
import TauCeti.Analysis.Calculus.FDeriv.Indicator
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Group.Indicator
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Puncture
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Floer solutions near a solution on a punctured surface are zeros of a section

Let `U` be the plane minus finitely many points, with a weight `ρ` of bounded geometry, for instance
the pair of pants with its cylindrical weight, and let `u` be a classical solution of the Floer
equation on `U` with values in a symplectic vector space. This file shows that the increments
`ξ ∈ W^{1,p}_0(U)`, `2 < p < ∞`, for which `u + ξ` is a weak solution are the zeros of a map
`S : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` whose strict derivative at `0` is the linearized operator `D_u`
(`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_forall_eq_zero_iff_of_finite_compl`), when the
Floer data are only controlled over `U`.

The conformal Floer section around `u` is such a map if the derivative of `u` and the Floer data are
controlled at every point of the plane. In general, the values of `u` at the finitely many punctures
are changed so that the derivative vanishes there
(`TauCeti.SymplecticForm.exists_floerConformal_eq_of_finite_compl`), and the data are replaced by
zero at the punctures, which changes neither the weak solutions nor the operator.

So the implicit function theorem describes the weak solutions near `u` by the kernel and the
cokernel of `D_u`: they are isolated if `D_u` is injective with closed range, and form a manifold if
`D_u` is onto and Fredholm. In the second case, with `D_u` of index `n`, a neighbourhood of `0` in
the set of these increments is homeomorphic to an open subset of `ℝⁿ`
(`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floerConformal_of_finite_compl`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix A.3, on moduli spaces near regular
  solutions as zero sets of Fredholm sections.
-/

public section

open MeasureTheory Filter Function Set Topology TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- Replacing the Floer data by zero off `U` replaces the zeroth-order term in the orthonormal frame
by zero off `U`. -/
private theorem floerConformalZerothOrder_indicator :
    ω.floerConformalZerothOrder ρ (U.indicator J) (U.indicator Ks) (U.indicator Kt) =
      U.indicator (ω.floerConformalZerothOrder ρ J Ks Kt) := by
  funext z y
  by_cases hz : z ∈ U
  · simp only [floerConformalZerothOrder_def, floerZerothOrder_def, indicator_of_mem hz]
  · have h0 : ω.hamiltonianVectorField (0 : V → ℝ) = 0 := ω.hamiltonianVectorField_const 0
    simp [floerConformalZerothOrder_def, floerZerothOrder_def, indicator_of_notMem hz, h0]

/-- The version of `exists_hasStrictFDerivAt_forall_eq_zero_iff_of_finite_compl` for Floer data
controlled at every point of the plane, the punctures included. -/
private theorem exists_hasStrictFDerivAt_forall_eq_zero_iff_of_forall
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {B C : ℝ} {K L : ℝ≥0} (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u U)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0) :
    ∃ S : W1p V U ρ p → Lp V p (areaMeasure U ρ), S 0 = 0 ∧
      HasStrictFDerivAt S (ω.floerConformalW1pOperator U ρ p J Ks Kt u) 0 ∧
      ∀ x : W1p V U ρ p, S x = 0 ↔ ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0 := by
  have hUae := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  -- Change `u` at the punctures so that its derivative vanishes there.
  obtain ⟨u', -, hu'B, hu'm, hae, hD, hF, -⟩ :=
    exists_floerConformal_eq_of_finite_compl (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (p := p) hρ hU
      ((hu.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous) huB
  refine ⟨ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt u',
    floerConformalSection_zero .., hD ▸ hasStrictFDerivAt_floerConformalSection_zero hρ hp hpt hJc
      hGc hJ'c hG'c hu'm hu'B hJC hJ hJ'K hJ'u hG hG'K hG'u (fun z ↦ hKs z _) (fun z ↦ hKt z _),
    fun x ↦ ?_⟩
  -- The zeros of the section are weak solutions, since the defect of `u'` vanishes.
  rw [← zero_add (ω.floerConformalSection _ _ _ _ _ _ _),
    add_floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt) hUae hJc hGc
      hρ.isWeight.aemeasurable hu'm hu'B hJC
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)) ?_ x,
    ae_floerConformal_add_congr hρ hae x]
  filter_upwards [Lp.coeFn_zero V p (areaMeasure U ρ), hF, hUae] with z h₁ h₂ hz
  rw [h₁, h₂, huF z hz, smul_zero, Pi.zero_apply]

/-- **Weak solutions near a solution are the zeros of a section, off finitely many punctures.** Let
`ρ` be a weight of bounded geometry on an open set `U` with finite complement, and `2 < p < ∞`. Over
the points of `U`, let `J` and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame be
continuous in `(z, y)`, with `J` bounded, and differentiable in `y` with bounded, uniformly
equicontinuous derivatives `J'` and `G'` continuous in `(z, y)`, and let the Hamiltonian vector
fields of `K_s(z)` and `K_t(z)` be differentiable. Let `u`, continuous on `U` with
`ρ^(-1/2) ∂t u` bounded there, solve the Floer equation on `U`. Then there is a map
`S : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` with `S 0 = 0`, strictly differentiable at `0` with derivative
the linearized operator `D_u`, whose zeros are the elements `x = (ξ, ξ_s, ξ_t)` for which `u + ξ`
solves the Floer equation in the orthonormal frame,
`ρ^(-1/2) ∂s u + ξ_s + J(u + ξ) (ρ^(-1/2) ∂t u + ξ_t) + ρ^(-1/2) G(u + ξ) = 0`, almost
everywhere. The values of `u` and of the Floer data at the punctures do not matter. -/
theorem exists_hasStrictFDerivAt_forall_eq_zero_iff_of_finite_compl
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {B C : ℝ} {K L : ℝ≥0} (hJC : ∀ z ∈ U, ∀ y, ‖J z y‖ ≤ C)
    (hJ : ∀ z ∈ U, ∀ y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z ∈ U, ∀ y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous fun z : U ↦ J' z)
    (hG : ∀ z ∈ U, ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z ∈ U, ∀ y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous fun z : U ↦ G' z)
    (hKs : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u U)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0) :
    ∃ S : W1p V U ρ p → Lp V p (areaMeasure U ρ), S 0 = 0 ∧
      HasStrictFDerivAt S (ω.floerConformalW1pOperator U ρ p J Ks Kt u) 0 ∧
      ∀ x : W1p V U ρ p, S x = 0 ↔ ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0 := by
  have hUae := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  -- Replace the Floer data by zero at the punctures. This does not change the linearized operator.
  have hD : ω.floerConformalW1pOperator U ρ p (U.indicator J) (U.indicator Ks) (U.indicator Kt) u =
      ω.floerConformalW1pOperator U ρ p J Ks Kt u := by
    rw [floerConformalW1pOperator_def, floerConformalW1pOperator_def, jetOperator_congr_ae]
    filter_upwards [hUae] with z hz
    exact ω.floerConformalJetCoeff_congr_data ρ u (indicator_of_mem hz J) (indicator_of_mem hz Ks)
      (indicator_of_mem hz Kt)
  have h0 : ω.hamiltonianVectorField (0 : V → ℝ) = 0 := ω.hamiltonianVectorField_const 0
  have hcongr {F : Type _} [TopologicalSpace F] [Zero F] {f : ℝ × ℝ → V → F}
      (hf : ContinuousOn (uncurry f) (U ×ˢ univ)) :
      ContinuousOn (uncurry (U.indicator f)) (U ×ˢ univ) :=
    hf.congr fun q hq ↦ congrFun (indicator_of_mem hq.1 f) q.2
  -- The conditions on the data, now at every point of the plane: off `U` the data vanish.
  have hG₀ (z : ℝ × ℝ) (y : V) :
      HasFDerivAt (ω.floerConformalZerothOrder ρ (U.indicator J) (U.indicator Ks) (U.indicator Kt)
        z) (U.indicator G' z y) y := by
    rw [floerConformalZerothOrder_indicator]
    exact hasFDerivAt_indicator_apply (hG z · y)
  have hK₀ {K' : ℝ × ℝ → V → ℝ} (hK' : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ
      (ω.hamiltonianVectorField (K' z)) y) (z : ℝ × ℝ) (y : V) :
      DifferentiableAt ℝ (ω.hamiltonianVectorField (U.indicator K' z)) y := by
    by_cases hz : z ∈ U
    · simpa only [indicator_of_mem hz] using hK' z hz y
    · rw [indicator_of_notMem hz, h0]
      exact differentiableAt_const 0
  have huF' : ∀ z ∈ U, ω.floerOperator (U.indicator J) (U.indicator Ks) (U.indicator Kt) u z = 0 :=
    fun z hz ↦ by simpa only [floerOperator_def, indicator_of_mem hz] using huF z hz
  obtain ⟨S, hS0, hS, hSiff⟩ := exists_hasStrictFDerivAt_forall_eq_zero_iff_of_forall (ω := ω)
    (J := U.indicator J) (Ks := U.indicator Ks) (Kt := U.indicator Kt) (J' := U.indicator J')
    (G' := U.indicator G') (B := B) hρ hU hp hpt (hcongr hJc)
    (floerConformalZerothOrder_indicator (ω := ω) ▸ hcongr hGc) (hcongr hJ'c) (hcongr hG'c)
    (fun z y ↦ norm_indicator_apply_le (hJC z · y))
    (fun z y ↦ hasFDerivAt_indicator_apply (hJ z · y))
    (fun z y ↦ (norm_indicator_apply_le (f := J') (hJ'K z · y)).trans_eq
      (max_eq_left K.coe_nonneg))
    hJ'u.indicator hG₀
    (fun z y ↦ (norm_indicator_apply_le (f := G') (hG'K z · y)).trans_eq
      (max_eq_left L.coe_nonneg))
    hG'u.indicator (hK₀ hKs) (hK₀ hKt) hu huB huF'
  refine ⟨S, hS0, hD ▸ hS, fun x ↦ (hSiff x).trans (eventually_congr ?_)⟩
  filter_upwards [hUae] with z hzU
  rw [floerConformalZerothOrder_indicator, indicator_of_mem hzU, indicator_of_mem hzU]

/-- **Near a regular solution the weak solutions are parametrized by `ℝⁿ`, off finitely many
punctures.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_forall_eq_zero_iff_of_finite_compl`, let the
linearized operator `D_u : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` be Fredholm and onto, of index `n`.
Then a neighbourhood of `0` in the set of the `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)` for which
`u + ξ` solves the Floer equation in the orthonormal frame almost everywhere is homeomorphic to an
open subset of `ℝⁿ`. This is a version of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floerConformal` with the conditions on
the data and on `u` required only over `U`. Unlike that theorem, it does not assert that the chart
sends `0` to `0`, and it needs the Hamiltonian vector fields of `K_s(z)` and `K_t(z)` to be
differentiable on all of `V` rather than only along `u`. -/
theorem exists_openPartialHomeomorph_setOf_ae_floerConformal_of_finite_compl
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {B C : ℝ} {K L : ℝ≥0} (hJC : ∀ z ∈ U, ∀ y, ‖J z y‖ ≤ C)
    (hJ : ∀ z ∈ U, ∀ y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z ∈ U, ∀ y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous fun z : U ↦ J' z)
    (hG : ∀ z ∈ U, ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z ∈ U, ∀ y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous fun z : U ↦ G' z)
    (hKs : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u U)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0)
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).IsFredholm)
    (hsurj : Surjective (ω.floerConformalW1pOperator U ρ p J Ks Kt u)) {n : ℕ}
    (hn : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).index = n) :
    ∃ φ : OpenPartialHomeomorph {x : W1p V U ρ p | ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0} (Fin n → ℝ),
      ∃ h0, ⟨0, h0⟩ ∈ φ.source := by
  obtain ⟨F, hF0, hF, hiff⟩ := exists_hasStrictFDerivAt_forall_eq_zero_iff_of_finite_compl hρ hU
    hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hKt hu huB huF
  have hk := ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).finrank_ker_eq_iff_index_eq hsurj).2 hn
  have hφ : ∃ φ : OpenPartialHomeomorph {x | F x = 0} (Fin n → ℝ), ∃ h0, ⟨0, h0⟩ ∈ φ.source :=
    ⟨levelSetChartModel hF (LinearMap.range_eq_top.2 hsurj) hFred.closedComplemented_ker
      hFred.finite_ker hk hF0, hF0, mem_levelSetChartModel_source ..⟩
  refine Eq.subst (motive := fun S : Set (W1p V U ρ p) ↦
    ∃ φ : OpenPartialHomeomorph S (Fin n → ℝ), ∃ h0, ⟨0, h0⟩ ∈ φ.source) ?_ hφ
  exact Set.ext hiff

end TauCeti.SymplecticForm
