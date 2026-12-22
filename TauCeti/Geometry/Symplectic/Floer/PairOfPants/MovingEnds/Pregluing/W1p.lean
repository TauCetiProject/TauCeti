/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Uniformly bounded right inverses on `W^{1,p}` along a sphere with moving input ends pre-glued at
an end

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with the
cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`, and an output end at `∞` charted by the
positive end chart `φ'_∞` of the pair of pants; the associativity family of the pair-of-pants
product lives on such spheres. Let `u` solve the Floer equation of data which are those of the
output end of a pair of pants far out on the output end, converging there to an orbit `x`, and let
`v` be a Floer cylinder breaking off there. Gluing the broken configuration starts from the
pre-glued map `w_R = preglueEnd ∞ x u v R` (`TauCeti.Floer.preglueEnd`). The Newton iteration
that corrects `w_R` to a solution works on `W^{1,p}`, `p > 2`, and needs a right inverse of the
linearized operator `D_{w_R} : W^{1,p}_0 → Lᵖ(ρ ds dt)` of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not depend on `R`; the gluing
theorem for the associativity family takes these right inverses as its hypothesis
(`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity`, in the namespace
`TauCeti.SymplecticForm`).

This file proves that if the realizations `D_u : W^{1,p}_0 → Lᵖ(ρ ds dt)` on the sphere minus the
centers and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does `D_{w_R}` for
every large `R`, with a bound independent of `R`, for `2 ≤ p < ∞`
(`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_movingEnds`, in the
namespace `TauCeti.SymplecticForm`). It is the `W^{1,p}` counterpart of the right inverses on
`W^{1,2}` there
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`).

The coefficient field of `D_{w_R}` is glued from those of `D_u` and of the rotated operator of
`D_v`, read through the jet coefficient of the `W^{1,2}` transfer along the output end
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`). The
`W^{1,p}` jet coefficient of the transfer is that one times `(r √ρ) ^ (2 / p - 1)`, and the
conformal factor `r √ρ` tends to `k = 2π √(|ι| + 1)` along the output end
(`TauCeti.Floer.tendsto_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight`). So read
through the `W^{1,p}` jet coefficient the coefficient fields are glued from that of `D_u` and
`k ^ (2 / p - 1)` times the rotated field of `D_v`
(`TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`,
`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`), and the linear gluing
estimate on `W^{1,p}` at the output end applies
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndsOutputGluing_w1p`).

The same holds at each input end `i`, read in its chart `ψ_i = A ∘ φ'_0`, `A(w) = c i + a i w`
(`TauCeti.Floer.movingEndChart c a (some i)`), along the map
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` pre-glued there, when the discs
`|w - c j| < |a j| / 2` of the input ends are pairwise disjoint
(`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_movingEnds`,
in the namespace `TauCeti.SymplecticForm`), the `W^{1,p}` counterpart of the right inverses on
`W^{1,2}` in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd`.
There the cylinder operator glued in is `D_v` followed by the rotation of `J_i(t)` by the unit
tangent of the input end, the glued coefficient field is
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`, and the
conformal factor `r √ρ` tends to `2π` along the input end, the centers being distinct
(`TauCeti.Floer.tendsto_movingEndBandChart_some_scale_mul_sqrt_movingEndsWeight`); so read through
the `W^{1,p}` jet coefficient the rotated field of `D_v` is scaled by `(2π) ^ (2 / p - 1)`, and the
linear gluing estimate on `W^{1,p}` at an end of a sphere with moving input ends applies
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p`).

The target is a symplectic vector space.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- **Uniformly bounded right inverses on `W^{1,p}` along a sphere with moving input ends pre-glued
at its output end.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds` — centers `c i`
in the disc `|w| ≤ 2 exp (2π)`, data on the sphere minus the centers which are those of the output
end of a pair of pants beyond the height `T₀ ≥ 2` of the output end, a map `u` solving the Floer
equation there and converging exponentially to the orbit `x`, and a Floer cylinder `v` of the end
datum breaking off there — if the linearized operators `D_u : W^{1,p}_0 → Lᵖ(ρ ds dt)` on the
sphere minus the centers, for the cylindrical weight `ρ = movingEndsWeight c`, and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then there is a constant `C₁` such that
for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0 → Lᵖ(ρ ds dt)` along the pre-glued map
`w_R = TauCeti.Floer.preglueEnd ∞ x u v R` has a right inverse of norm at most `C₁`. For `p > 2`
these are the right inverses that the Newton iteration of gluing takes as its hypothesis. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p}
    (hQu : (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →L[ℝ]
        ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  -- The coefficient field of `D_{w_R}` is glued from those of `D_u` and of the rotated `D_v`, read
  -- through the jet coefficient of the `W^{1,2}` transfer.
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω hH hHs
      hJq hc hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  have hNB := norm_endModelRotation_comp_floerJetCoeff_le ω (q := inf) hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous
    (U := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) (ρ := movingEndsWeight c)
  have hlim := tendsto_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight c
  have hk : 0 < 2 * π * √(Fintype.card ι + 1) := by positivity
  -- Read through the `W^{1,p}` jet coefficient, the cylinder piece is `l` times the rotated field.
  set l := (2 * π * √(Fintype.card ι + 1)) ^ (2 / p.toReal - 1)
  -- The limit `G` is bounded on `[0, 1]`, as a uniform limit of the bounded rotated field.
  have hGB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := le_of_tendsto
    ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht)) (.of_forall fun s ↦ hNB (s, t))
  have hMG' := (movingEndsOutputBandChart c).tendstoUniformlyOn_comp_areaTransferCoeff (p := p) hk
    hlim hGB (by
      simpa only [movingEndsOutputBandChart_chart, transferCoeff_movingEndsOutputBandChart]
        using hMG)
  simp only [movingEndsOutputBandChart_chart] at hMG'
  -- The linear gluing estimate on `W^{1,p}`, with the right inverse of `D_v` after the inverse of
  -- the rescaled rotation.
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endModelRotation_comp_floerJetCoeff_comp_eq_id ω inf
    (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB (by positivity : l ≠ 0) hQv
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndsOutputGluing_w1p hc hp hpt
      (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG'
      (((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
        (.of_forall fun s t _ ↦ by simp [ContinuousLinearMap.smul_comp]))
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu) hQ₂ B
  -- Far out, fields within `η` of the rotated field through the `W^{1,2}` jet coefficient are
  -- within `δ` of `l` times it through the `W^{1,p}` jet coefficient.
  obtain ⟨η, hη, S, hS⟩ :=
    (movingEndsOutputBandChart c).exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le
      (p := p) (V := V) (W := V) hk hlim (fun _ ↦ 1) ((1 + Bv) * Bv) hδ
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right _ _)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, ContinuousLinearMap.smul_comp]
      refine hS ζ (hRS.trans hζ) _ _ (hNB _) ?_
      rw [transferCoeff_movingEndsOutputBandChart]
      exact (h hζ).trans (min_le_left _ _))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

/-- **Uniformly bounded right inverses on `W^{1,p}` along a sphere with moving input ends pre-glued
at an input end.** Let `2 ≤ p < ∞`. Let the scales `a j` be nonzero and the discs
`|w - c j| < |a j| / 2` pairwise disjoint and contained in the disc `|w| ≤ 2 exp (2π)`, as along the
associativity path, and let `(J, K)`, `u`, `x` and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`: data
on the sphere minus the centers which beyond the height `T₀ > 0` of the input end `i` read as the
end datum `H(t) dt` with the structures `J_i(t)`, a map `u` solving the Floer equation there and
converging exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off
there. If the linearized operators `D_u : W^{1,p}_0 → Lᵖ(ρ ds dt)` on the sphere minus the
centers, for the cylindrical weight `ρ = movingEndsWeight c`, and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ`
have bounded right inverses, then there is a constant `C₁` such that for every large gluing
parameter `R` the linearized operator `D_{w_R} : W^{1,p}_0 → Lᵖ(ρ ds dt)` along the pre-glued map
`w_R = TauCeti.Floer.preglueAffineEnd (c i) (a i) 0 x u v R` has a right inverse of norm at most
`C₁`. For `p > 2` these are the right inverses that the Newton iteration of gluing takes as its
hypothesis. -/
theorem
exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_movingEnds
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJip : Periodic Ji 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) (z, y))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)) →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
        (movingEndsWeight c) p}
    (hQu : (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
      (movingEndsWeight c) p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)) →L[ℝ]
        ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
          (movingEndsWeight c) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
        (movingEndsWeight c) p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (c i) (a i) zero x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  -- The coefficient field of `D_{w_R}` is glued from those of `D_u` and of the rotated `D_v`.
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds ω ha
      hsep i hT₀ hKH hH hHs hJi hJip hJ hJeq hKs hKt hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx
      hdvx hM
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff (Hv := fun p ↦ H p.2)
    (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB
  have hNB (ζ : ℝ × ℝ) := ω.norm_rotation_comp_floerJetCoeff_le (hτ ζ) (hvB ζ)
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous
    (U := {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) (ρ := movingEndsWeight c)
  -- Along the input end the conformal factor `r √ρ` tends to `2π`, the centers being distinct.
  have hlim := tendsto_movingEndBandChart_some_scale_mul_sqrt_movingEndsWeight (c := c) (i := i)
    (fun j _ ↦ ha j) fun _ hj h ↦ hj (injective_of_pairwise_add_le_norm_sub ha hsep h)
  -- Read through the `W^{1,p}` jet coefficient, the cylinder piece is `l` times the rotated field.
  set l := (2 * π) ^ (2 / p.toReal - 1)
  have hl : l ≠ 0 := (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
  -- The limit `G` is bounded on `[0, 1]`, as a uniform limit of the bounded rotated field.
  have hGB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := le_of_tendsto
    ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht)) (.of_forall fun s ↦ hNB (s, t))
  set Φ := movingEndBandChart c a (some i) fun j _ ↦ ha j
  have hMG' := Φ.tendstoUniformlyOn_comp_areaTransferCoeff (p := p) Real.two_pi_pos hlim hGB
    (by simpa only [Φ, movingEndBandChart_chart] using hMG)
  simp only [Φ, movingEndBandChart_chart] at hMG'
  -- The linear gluing estimate on `W^{1,p}` at the input end, after the inverse scaled rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p ha hsep hout (some i) hp
      hpt (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG'
      (((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
        (.of_forall fun s t _ ↦ by simp [ContinuousLinearMap.smul_comp]))
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu)
      (jetOperator_comp_comp_operatorMultiplication_eq_id (hRot.const_smul l)
        (hRot'.const_smul l⁻¹) hFv (.of_forall fun ζ ↦ by
          rw [Pi.smul_apply, Pi.smul_apply, smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ hl,
            one_smul, (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ)])
        (by rwa [floerSobolevOperator_def] at hQv)) B
  -- Far out, closeness through the `W^{1,2}` jet coefficient gives it through the `W^{1,p}` one.
  obtain ⟨η, hη, S, hS⟩ := Φ.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le
    (p := p) (V := V) (W := V) Real.two_pi_pos hlim (fun _ ↦ 1) ((1 + Bv) * Bv) hδ
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right _ _)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, ContinuousLinearMap.smul_comp]
      exact hS ζ (hRS.trans hζ) _ _ (hNB _) ((h hζ).trans (min_le_left _ _)))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

end TauCeti.SymplecticForm
