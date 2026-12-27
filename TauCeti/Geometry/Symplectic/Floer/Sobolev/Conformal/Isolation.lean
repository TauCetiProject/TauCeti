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
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Regular rigid Floer solutions on a punctured surface are isolated among classical solutions

Let `U` be the plane minus finitely many points, with a weight `ρ` of bounded geometry, for instance
the pair of pants with its cylindrical weight, and let `u` be a classical solution of the Floer
equation on `U` with values in a symplectic vector space. If the linearized operator
`D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)`, `2 < p < ∞`, is injective with closed range, then `0` is
isolated in the zero set of the conformal Floer section around `u`
(`TauCeti.SymplecticForm.not_accPt_setOf_floerConformalSection_eq_zero_of_injective`). The zeros
of that section are classes of weak solutions. This file translates the statement into one about
maps: if classical solutions `w_k` converge to `u` in `W^{1,p}`, that is, the orthonormal jets of
`w_k - u` tend to zero in `Lᵖ(U, ρ ds dt)`, then `w_k = u` on `U` for all large `k`
(`TauCeti.SymplecticForm.eventually_eqOn_of_injective_floerConformalW1pOperator`).

The class `ξ_k` of the orthonormal jet of `w_k - u` is a zero of the section around `u`, since `w_k`
solves the Floer equation, and `ξ_k → 0`. So `ξ_k = 0` for large `k`, that is, `w_k = u` almost
everywhere on `U`, and everywhere on `U` by continuity. The section reads the derivative of `u` and
the Floer data at every point of the plane, while both are only controlled on `U`. The values of `u`
at the finitely many punctures are changed so that the derivative vanishes there
(`TauCeti.SymplecticForm.exists_floerConformal_eq_of_finite_compl`), and the data are replaced by
zero at the punctures, which changes neither the zeros of the section nor the operator.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_eq_zero_of_injective_floerConformalW1pOperator`: a
  solution whose linearization is injective with closed range is isolated among the weak solutions.
* `TauCeti.SymplecticForm.eventually_eqOn_of_injective_floerConformalW1pOperator`: classical
  solutions converging in `W^{1,p}` to a solution whose linearization is injective with closed range
  are eventually equal to it.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix A.3, on moduli spaces near regular
  solutions as zero sets of Fredholm sections.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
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

/-- The version of `exists_pos_forall_eq_zero_of_injective_floerConformalW1pOperator` for Floer data
controlled at every point of the plane, the punctures included. -/
private theorem exists_pos_forall_eq_zero_of_injective_of_forall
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
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0)
    (hinj : Injective (ω.floerConformalW1pOperator U ρ p J Ks Kt u))
    (hclosed : IsClosed (range (ω.floerConformalW1pOperator U ρ p J Ks Kt u))) :
    ∃ r > 0, ∀ x : W1p V U ρ p, ‖x‖ < r →
      (∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0) →
      x = 0 := by
  have hUae := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  -- Change `u` at the punctures so that its derivative vanishes there.
  obtain ⟨u', -, hu'B, hu'm, hae, hD, hF, -⟩ :=
    exists_floerConformal_eq_of_finite_compl (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (p := p) hρ hU
      ((hu.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous) huB
  -- No other zero of the section around `u'` lies in a ball of radius `r` about `0`.
  have hiso := not_accPt_setOf_floerConformalSection_eq_zero_of_injective hρ hp hpt hJc hGc hJ'c
    hG'c hu'm hu'B hJC hJ hJ'K hJ'u hG hG'K hG'u (fun z ↦ hKs z _) (fun z ↦ hKt z _)
    (hD ▸ hinj) (hD ▸ hclosed)
  rw [accPt_iff_frequently_nhdsNE, not_frequently, eventually_nhdsWithin_iff,
    Metric.eventually_nhds_iff_ball] at hiso
  obtain ⟨r, hr, hiso⟩ := hiso
  refine ⟨r, hr, fun x hxr hx ↦ by_contra fun hne ↦ hiso x (by simpa using hxr) hne ?_⟩
  -- A weak solution near `u` is a zero of the section, since the defect of `u'` vanishes.
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  rw [mem_ofPred_eq, ← zero_add (ω.floerConformalSection _ _ _ _ _ _ _)]
  refine (add_floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt) hUae hJc
    hGc hρ.isWeight.aemeasurable hu'm hu'B hJC hJL hGL ?_ x).2
      ((ae_floerConformal_add_congr hρ hae x).2 hx)
  filter_upwards [Lp.coeFn_zero V p (areaMeasure U ρ), hF, hUae] with z h₁ h₂ hz
  rw [h₁, h₂, huF z hz, smul_zero, Pi.zero_apply]

/-- **A rigid regular solution is isolated, off finitely many punctures.** This is
`TauCeti.SymplecticForm.not_accPt_setOf_floerConformalSection_eq_zero_of_injective` for a weight `ρ`
of bounded geometry on an open set `U` with finite complement, with the conditions on the Floer data
and the bound on `ρ^(-1/2) ∂t u` required only over `U`, stated for weak solutions. The Hamiltonian
vector fields of `K_s(z)` and `K_t(z)` are assumed differentiable on all of `V` for `z ∈ U`, whereas
that theorem needs this only along `u`. Let `u`,
continuous on `U`, solve the Floer equation on `U`, with linearized operator
`D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)`, `2 < p < ∞`, injective with closed range; the equation and
the bound on `ρ^(-1/2) ∂t u` are stated with the Fréchet derivative `fderiv` of `u`. Then there is
`r > 0` such that `x = 0` is the only element `x = (ξ, ξ_s, ξ_t)` of `W^{1,p}_0(U)` of norm less
than `r` for which `u + ξ` solves the Floer equation in the orthonormal frame,
`ρ^(-1/2) ∂s u + ξ_s + J(u + ξ) (ρ^(-1/2) ∂t u + ξ_t) + ρ^(-1/2) G(u + ξ) = 0`, almost
everywhere. The values of `u` and of the Floer data at the punctures do not matter. -/
theorem exists_pos_forall_eq_zero_of_injective_floerConformalW1pOperator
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
    (hinj : Injective (ω.floerConformalW1pOperator U ρ p J Ks Kt u))
    (hclosed : IsClosed (range (ω.floerConformalW1pOperator U ρ p J Ks Kt u))) :
    ∃ r > 0, ∀ x : W1p V U ρ p, ‖x‖ < r →
      (∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0) →
      x = 0 := by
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
  obtain ⟨r, hr, h⟩ := exists_pos_forall_eq_zero_of_injective_of_forall (ω := ω)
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
    hG'u.indicator (hK₀ hKs) (hK₀ hKt) hu huB huF' (hD ▸ hinj) (hD ▸ hclosed)
  refine ⟨r, hr, fun x hxr hx ↦ h x hxr ?_⟩
  filter_upwards [hx, hUae] with z hz hzU
  rwa [floerConformalZerothOrder_indicator, indicator_of_mem hzU, indicator_of_mem hzU]

/-- **Classical solutions near a rigid regular solution agree with it.** Let `U` be the plane minus
finitely many points, `ρ` a weight of bounded geometry on `U` and `2 < p < ∞`, and suppose that
every map `ξ` of class `C²` on `U` whose orthonormal jet `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` lies in
`Lᵖ(U, ρ ds dt)` has its class in `W^{1,p}_0(U)`. Let the Floer data `(J, K_s, K_t)` satisfy the
hypotheses of `TauCeti.SymplecticForm.not_accPt_setOf_floerConformalSection_eq_zero_of_injective`
over the points of `U`, with the Hamiltonian vector fields of `K_s(z)` and `K_t(z)` differentiable
on all of `V` for `z ∈ U`, whereas that theorem needs this only along `u`. Let `u`, `C²` on `U`
with `ρ^(-1/2) ∂t u` bounded there, solve the Floer equation on `U`, with linearized operator
`D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` injective with closed range. If `w_k` are solutions of class
`C²` on `U` such that the orthonormal jets of `w_k - u` eventually lie in `Lᵖ(U, ρ ds dt)`, with
norms tending to zero, then `w_k = u` on `U` for all large `k`. -/
theorem eventually_eqOn_of_injective_floerConformalW1pOperator
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hmem : ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 2 ξ U →
      ∀ hj : MemLp (orthonormalJet ρ ξ) p (areaMeasure U ρ),
        hj.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ p)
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
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u U)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0)
    (hinj : Injective (ω.floerConformalW1pOperator U ρ p J Ks Kt u))
    (hclosed : IsClosed (range (ω.floerConformalW1pOperator U ρ p J Ks Kt u)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 2 (w k) U)
    (hwF : ∀ k, ∀ z ∈ U, ω.floerOperator J Ks Kt (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet ρ (w k - u)) p (areaMeasure U ρ))
    (hwlim : Tendsto (fun k ↦ eLpNorm (orthonormalJet ρ (w k - u)) p (areaMeasure U ρ)) l
      (𝓝 0)) :
    ∀ᶠ k in l, EqOn (w k) u U := by
  obtain ⟨r, hr, hiso⟩ := exists_pos_forall_eq_zero_of_injective_floerConformalW1pOperator hρ hU hp
    hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hKt hu.continuousOn huB huF hinj hclosed
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 2 f U) (z : ℝ × ℝ) (hz : z ∈ U) :
      DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hρ.isWeight.isOpen.mem_nhds hz)).differentiableAt two_ne_zero
  -- The class of the jet of `w_k - u` is eventually an element of `W^{1,p}_0(U)` of norm less than
  -- `r`, and `w_k` solves the Floer equation, so that class is zero.
  filter_upwards [hwj, hwlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hr))] with k hk hkr
  have hx := hiso ⟨hk.toLp _, hmem _ ((hw k).sub hu) hk⟩
    (by
      rw [← Submodule.norm_coe, Submodule.coe_mk, Lp.norm_toLp]
      exact ENNReal.toReal_lt_of_lt_ofReal hkr)
    (ae_floerConformal_add_of_floerOperator_eq_zero hρ hp hpt (hd hu) (hd (hw k)) (hwF k)
      hk.coeFn_toLp)
  -- Then `w_k = u` almost everywhere on `U`, hence everywhere by continuity.
  have h0 := eqOn_zero_of_ae_orthonormalJet_eq_zero hρ.isWeight (ξ := w k - u)
    ((hw k).continuousOn.sub hu.continuousOn) <| by
      have h1 : hk.toLp _ = 0 := (Submodule.mk_eq_zero _ _).1 hx
      filter_upwards [hk.coeFn_toLp, Lp.coeFn_zero (V × V × V) p (areaMeasure U ρ)] with z h₁ h₂
      rw [← h₁, h1, h₂, Pi.zero_apply]
  exact fun z hz ↦ sub_eq_zero.1 (h0 hz)

end TauCeti.SymplecticForm
