/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.DenseRange
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Estimate
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Sobolev.Cylinder.LpEstimate
import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Complex.Module.Exp
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The stationary cylinder operator on `W^{1,2}` and `W^{1,p}`, and its invertibility

Let `(V, ω)` be a finite-dimensional symplectic vector space, `J_t` a continuous loop of
`ω`-compatible complex structures and `S_t` a continuous loop of infinitesimally symplectic maps,
the linearized Hamiltonian vector field along an orbit. The stationary cylinder operator

`D ξ = ∂s ξ + J_t (∂t ξ - S_t ξ)`

(`TauCeti.Floer.stationaryCylinderOperator`) is the linearized Floer operator at the stationary
cylinder over the orbit. It is the model operator on every cylindrical end of a punctured Floer
domain, and its invertibility at a nondegenerate orbit is what makes the stationary cylinders of
Floer theory regular and what gluing at an orbit is built on.

This file realizes `D` on the Sobolev space `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`)
and, in a unitary frame, on `W^{1,p}(ℝ × S¹, V)`. At a nondegenerate orbit, `det (1 - Ψ(1)) ≠ 0`
for the return map `Ψ(1)` of `ζ' = S_t ζ`, it proves that `D` is bounded below, and that in a
unitary frame (`J_t = i`) it is an isomorphism onto `L²(ℝ × S¹, V)`, has dense range on
`W^{1,p}(ℝ × S¹, V)` for every `1 < p < ∞`, and is an isomorphism
`W^{1,p}(ℝ × S¹, V) ≃ Lᵖ(ℝ × S¹, V)` for every `2 < p < ∞`.

* `TauCeti.Floer.stationaryJetCoeff` is the coefficient field of `D` on jets,
  `(v, v_s, v_t) ↦ v_s + J_t (v_t - S_t v)`, so that on the jet of a section it gives `D ξ`
  (`TauCeti.Floer.stationaryJetCoeff_jet`). It is essentially bounded on the cylinder
  (`TauCeti.Floer.memLp_stationaryJetCoeff`), and `TauCeti.Floer.stationarySobolevOperator` is the
  resulting bounded operator `W^{1,2} → L²`.
* **Bounded below.** At a nondegenerate orbit the cylinder estimate
  `TauCeti.Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator` controls
  the whole `W^{1,2}` norm of a section by `D`, which gives the semi-Fredholm estimate
  (`TauCeti.Floer.exists_hasSemiFredholmEstimate_stationaryJetCoeff`), and the spectral gap
  estimate bounds the `L²` norm on the whole cylinder. Together they make `D` bounded below on
  `W^{1,2}` (`TauCeti.Floer.exists_forall_norm_le_mul_norm_stationarySobolevOperator`), so it is
  injective with closed range (`TauCeti.Floer.injective_stationarySobolevOperator`,
  `TauCeti.Floer.isClosed_range_stationarySobolevOperator`).
* **Onto in a unitary frame.** Let `F` be a finite-dimensional complex inner product space with
  `J_t = i` and `S_t` a `C¹` loop, infinitesimally symplectic for `Im ⟪·, ·⟫`. The range of `D` is
  dense (`TauCeti.Floer.denseRange_stationarySobolevOperator_ofComplexModule`), the case `p = 2`
  of the dense range theorem on `W^{1,p}` below. Since
  `Im ⟪·, ·⟫` is a symplectic form compatible with `i`, the range is also closed, so `D` is
  bijective (`TauCeti.Floer.bijective_stationarySobolevOperator_ofComplexModule`), and by the open
  mapping theorem it is an isomorphism of Banach spaces (`TauCeti.Floer.stationarySobolevEquiv`).
  For the constant loop `S_t = -π i`, whose return map is `exp (-π i) = -1`, this makes
  `∂s + i ∂t - π` bijective
  (`TauCeti.Floer.bijective_stationarySobolevOperator_neg_pi_smul_ofComplexModule`).
  The determinant condition gives the nondegeneracy hypothesis of the dense range theorem through
  the loop operator `ζ ↦ ζ' - S_t ζ`
  (`TauCeti.CircleSobolev.isInvertible_loopOperator_iff_det_ne_zero`,
  `TauCeti.CircleSobolev.isInvertible_loopOperator_iff`).
* **Bounded below on `W^{1,p}`.** In a unitary frame the bound from below on `W^{1,2}` carries
  over to the realization of `D` on `W^{1,p}(ℝ × S¹, F)` for every `2 < p < ∞`
  (`TauCeti.Floer.exists_forall_norm_le_mul_norm_jetOperator_stationaryJetCoeff_comp_subtypeL`),
  by the transfer theorem from `W^{1,2}` to `W^{1,p}` bounds
  (`TauCeti.CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt`),
  which rests on the interior Calderón–Zygmund estimate
  (`TauCeti.exists_eLpNorm_le_of_hasWeakConjWirtingerDerivOn`).
  The nonlinear Floer section is formed on `W^{1,p}` with `p > 2`.
* **Invertible on `W^{1,p}`.** For every `1 < p < ∞` the range of `D` on `W^{1,p}` is dense
  (`TauCeti.Floer.denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL`): by duality, a
  functional on `Lᵖ` annihilating it is integration against a section in the conjugate `Lᵠ`, and
  such a section vanishes by the same theorem
  `TauCeti.Floer.ae_eq_zero_of_forall_integral_re_inner_stationaryCylinderOperator_eq_zero`, which
  holds in every `Lᵠ`. With the bound from below, `D` is an isomorphism
  `W^{1,p}(ℝ × S¹, F) ≃ Lᵖ(ℝ × S¹, F)` for every `2 < p < ∞`; with the case `p = 2` above, for
  every `2 ≤ p < ∞` (`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`).
* **The stationary cylinder of Floer theory.** At the stationary cylinder `u(s, t) = x(t)` over an
  orbit `x` of a Hamiltonian `H`, the coefficient field of the linearized Floer operator is
  `TauCeti.Floer.stationaryJetCoeff` with `S_t = dX_{H_t}(x(t))`
  (`TauCeti.SymplecticForm.floerJetCoeff_eq_stationaryJetCoeff`), bounded when `x`, `H` and `J`
  are one-periodic (`TauCeti.SymplecticForm.exists_forall_norm_floerJetCoeff_comp_snd_le`), and
  pointwise, where the data, the map and a weight slope `δ` agree with those of the stationary
  cylinder near a point, the zeroth-order part of `D_u - c(s)` is that of
  `∂s + J_t (∂t - (S_t - δ J_t))`
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_sub_smul_eq_of_eventuallyEq`). So when `x` is
  nondegenerate, the realization `D_u` of the linearized Floer operator is bounded below on
  `W^{1,2}` (`exists_forall_norm_le_mul_norm_floerSobolevOperator_of_isNondegenerateFixedPt`) and
  injective (`TauCeti.SymplecticForm.ker_floerSobolevOperator_eq_bot_of_isNondegenerateFixedPt`).
* **The weighted operator in a unitary trivialization.** With the constant weight slope `δ`, the
  weighted operator `D_u - δ` (`TauCeti.SymplecticForm.floerWeightedSobolevOperator`) at the
  stationary cylinder over a loop `x` and with `J = i` is the stationary cylinder operator with
  `S_t = dX_{H_t}(x(t)) - δ i`, because `-δ = i (δ i)`
  (`TauCeti.SymplecticForm.floerJetCoeff_sub_smul_fst_eq_stationaryJetCoeff`). The shift `δ i` is
  infinitesimally symplectic for `Im ⟪·, ·⟫`, so for a one-periodic `C¹` loop `x` the operator is
  an isomorphism as soon as the shifted field has a nondegenerate return map
  (`TauCeti.SymplecticForm.isInvertible_floerWeightedSobolevOperator_comp_snd`); along an orbit of
  `H` this says that `δ` is not an eigenvalue of the asymptotic operator. Without weight, the
  operator `D_u` at the stationary cylinder is an isomorphism on `W^{1,p}` for every `2 ≤ p < ∞`
  as soon as `dX_{H_t}(x(t))` has a nondegenerate return map
  (`TauCeti.SymplecticForm.isInvertible_floerSobolevOperator_comp_snd`).

Surjectivity of `D_u`, which reduces to the unitary case by conjugating with a loop of unitary
frames, is in `TauCeti/Geometry/Symplectic/Floer/Sobolev/UnitaryFrame.lean`, together with its
case of a unitary trivialization, where `ω = Im ⟪·, ·⟫` and `J = i`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the invertibility of `∂s + A` at a nondegenerate orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix B.
-/

public section

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Manifold

namespace TauCeti.Floer

open CylinderSobolev
open StripSobolev (jet jet_apply stripMeasure jetLp jetLp_mem_jetClosure jetOperator_jetLp_ae_eq)

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coefficient field of the stationary cylinder operator `D ξ = ∂s ξ + J_t (∂t ξ - S_t ξ)` on
jets: at `z = (s, t)`, the linear map `(v, v_s, v_t) ↦ v_s + J_t (v_t - S_t v)`. -/
def stationaryJetCoeff (J : ℝ → AlmostComplexStructure V) (S : ℝ → V →L[ℝ] V) (z : ℝ × ℝ) :
    V × V × V →L[ℝ] V :=
  (fst ℝ V V).comp (snd ℝ V (V × V)) + (J z.2).toLinearMap.toContinuousLinearMap.comp
    ((snd ℝ V V).comp (snd ℝ V (V × V)) - (S z.2).comp (fst ℝ V (V × V)))

/-- The coefficient field of the stationary cylinder operator, evaluated on a jet. -/
theorem stationaryJetCoeff_apply (J : ℝ → AlmostComplexStructure V) (S : ℝ → V →L[ℝ] V)
    (z : ℝ × ℝ) (v : V × V × V) :
    stationaryJetCoeff J S z v = v.2.1 + J z.2 (v.2.2 - S z.2 v.1) := by
  simp [stationaryJetCoeff]

/-- The stationary cylinder operator `∂s + J_t (∂t - S_t)` is the first-order operator
`∂s + J_t ∂t - J_t S_t` (`TauCeti.firstOrderJetCoeff`). -/
theorem stationaryJetCoeff_eq_firstOrderJetCoeff (J : ℝ → AlmostComplexStructure V)
    (S : ℝ → V →L[ℝ] V) (z : ℝ × ℝ) :
    stationaryJetCoeff J S z = firstOrderJetCoeff (J z.2).toLinearMap.toContinuousLinearMap
      (-(J z.2).toLinearMap.toContinuousLinearMap.comp (S z.2)) := by
  ext v <;> simp [stationaryJetCoeff_apply, sub_eq_add_neg]

/-- On the jet `(ξ, ∂s ξ, ∂t ξ)` of a section, the coefficient field gives the stationary cylinder
operator `D ξ`. -/
@[simp]
theorem stationaryJetCoeff_jet (J : ℝ → AlmostComplexStructure V) (S : ℝ → V →L[ℝ] V)
    (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    stationaryJetCoeff J S z (jet ξ z) = stationaryCylinderOperator J S ξ z := by
  simp only [stationaryJetCoeff_apply, stationaryCylinderOperator_def, jet_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq]

variable {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}

/-- The coefficient field of the stationary cylinder operator at `(s, t)` depends only on `t`. -/
theorem stationaryJetCoeff_eq_of_snd_eq {z z' : ℝ × ℝ} (h : z.2 = z'.2) :
    stationaryJetCoeff J S z = stationaryJetCoeff J S z' :=
  ContinuousLinearMap.ext fun v ↦ by simp only [stationaryJetCoeff_apply, h]

/-- For continuous loops `J_t` and `S_t`, the coefficient field of the stationary cylinder operator
is continuous. -/
theorem continuous_stationaryJetCoeff
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap) (hSc : Continuous S) :
    Continuous (stationaryJetCoeff J S) := by
  unfold stationaryJetCoeff
  exact continuous_const.add ((hJc.comp continuous_snd).clm_comp (continuous_const.sub
    ((hSc.comp continuous_snd).clm_comp continuous_const)))

/-- For continuous loops `J_t` and `S_t`, the coefficients of the stationary cylinder operator are
essentially bounded on the cylinder. -/
theorem memLp_stationaryJetCoeff
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap) (hSc : Continuous S) :
    MemLp (stationaryJetCoeff J S) ∞ stripMeasure :=
  -- The coefficient field depends only on `t`, through the loops `J_t` and `S_t`.
  memLp_top_of_eq_comp_snd
    ((continuous_stationaryJetCoeff hJc hSc).comp (continuous_const.prodMk continuous_id))
    fun _ ↦ stationaryJetCoeff_eq_of_snd_eq rfl

variable (J S) in
/-- The stationary cylinder operator `D ξ = ∂s ξ + J_t (∂t ξ - S_t ξ)` as an operator from the
Sobolev space `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`) to `L²(ℝ × S¹, V)`. It is `0`
by convention when its coefficients are not essentially bounded on the cylinder. -/
def stationarySobolevOperator : H1 V →L[ℝ] Lp V 2 stripMeasure :=
  (jetOperator 2 stripMeasure (stationaryJetCoeff J S)).comp (H1 V).subtypeL

variable (J S) in
/-- The definition of the Sobolev realization of the stationary cylinder operator: the first-order
operator `TauCeti.jetOperator 2 stripMeasure` of its coefficient field on jets, restricted to
`TauCeti.CylinderSobolev.H1`. -/
theorem stationarySobolevOperator_def :
    stationarySobolevOperator J S =
      (jetOperator 2 stripMeasure (stationaryJetCoeff J S)).comp (H1 V).subtypeL :=
  (rfl)

/-- For continuous loops `J_t` and `S_t`, the Sobolev realization of the stationary cylinder
operator acts pointwise on an `L²` jet `x ∈ H1` by the coefficient field. -/
theorem coeFn_stationarySobolevOperator
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap) (hSc : Continuous S)
    (x : H1 V) :
    stationarySobolevOperator J S x =ᵐ[stripMeasure]
      fun z ↦ stationaryJetCoeff J S z ((x : Lp (V × V × V) 2 stripMeasure) z) :=
  coeFn_jetOperator (p := 2) (memLp_stationaryJetCoeff hJc hSc) x

/-- For continuous loops `J_t` and `S_t`, the Sobolev realization of the stationary cylinder
operator is `D ξ` on the jet of a test section `ξ`. -/
theorem stationarySobolevOperator_jetLp_ae_eq
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap) (hSc : Continuous S)
    (ξ : testSection V) :
    stationarySobolevOperator J S ⟨jetLp 2 (testSection V) ξ, jetLp_mem_jetClosure ξ⟩
      =ᵐ[stripMeasure] stationaryCylinderOperator J S ξ := by
  filter_upwards [jetOperator_jetLp_ae_eq (memLp_stationaryJetCoeff hJc hSc) ξ] with z hz
  rw [stationarySobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hz,
    stationaryJetCoeff_jet]

variable {ω : SymplecticForm V}

/-- **The semi-Fredholm estimate of the stationary cylinder operator.** Let each `J_t` be
`ω`-compatible and depend continuously on `t`, let each `S_t` be infinitesimally symplectic and
`S` continuous, and suppose that `det (1 - Ψ(1)) ≠ 0` for the return map `Ψ(1)` of `ζ' = S_t ζ`.
Then the stationary cylinder operator satisfies the semi-Fredholm estimate
(`TauCeti.CylinderSobolev.HasSemiFredholmEstimate`), with no compact error term:
`∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C ∫ ‖D ξ‖²` over `[a, b] × [0, 1]` for every `C²` section `ξ` of
period one in `t` vanishing for `s ∉ (a, b)`. -/
theorem exists_hasSemiFredholmEstimate_stationaryJetCoeff (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ C, HasSemiFredholmEstimate (stationaryJetCoeff J S) C 0 := by
  have hJc' : Continuous fun p : ℝ × V ↦ J p.1 p.2 := by
    simpa using (hJc.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨C, hC, hest⟩ :=
    exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator hJ hJc' hS hSc hdet
  -- The forms `g_t = ω(·, J_t ·)` are uniformly equivalent to the norm for `t ∈ [0, 1]`.
  obtain ⟨a, ha, b, hb, hab⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm
    isCompact_Icc hJc.continuousOn fun t _ ↦ (hJ t).tames
  obtain ⟨σ, hσ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hSc.continuousOn (s := Icc 0 1))
  refine ⟨(2 + 2 * σ ^ 2) / a * C * b,
    hasSemiFredholmEstimate_iff.2 fun ξ hξ hper s₁ s₂ hs hξ0 ↦ ?_⟩
  set R : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ Icc 0 1
  have hint {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f R :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hdξ : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv two_ne_zero
  have hD : Continuous (stationaryCylinderOperator J S ξ) :=
    continuous_stationaryCylinderOperator hJc hSc (hξ.of_le one_le_two)
  set g : ℝ × ℝ → V → ℝ := fun z v ↦ ω.associatedBilinForm (J z.2) v v
  set G : ℝ × ℝ → ℝ := fun z ↦ (g z (fderiv ℝ ξ z stdComplexLineReal) +
    g z (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) + g z (ξ z)
  have hG : Continuous G := ((continuous_associatedBilinForm_apply_self hJc'
    (hdξ.clm_apply continuous_const)).add (continuous_associatedBilinForm_apply_self hJc'
    ((hdξ.clm_apply continuous_const).sub ((hSc.comp continuous_snd).clm_apply
      hξ.continuous)))).add (continuous_associatedBilinForm_apply_self hJc' hξ.continuous)
  -- On `R`, the `W^{1,2}` density is controlled by `G`, and `g (D ξ)` by `‖D ξ‖²`.
  calc ∫ z in R, (‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2)
      ≤ ∫ z in R, (2 + 2 * σ ^ 2) / a * G z :=
        setIntegral_mono_on (hint (by fun_prop)) (hint (continuous_const.mul hG)) hRm fun z hz ↦ by
          rw [← stdComplexLineReal_eq, ← stdComplexLineImag_eq]
          exact norm_sq_add_norm_sq_add_norm_sq_le ha (fun v ↦ (hab _ hz.2 v).1) (hσ _ hz.2) _ _ _
    _ ≤ (2 + 2 * σ ^ 2) / a * (C * ∫ z in R, g z (stationaryCylinderOperator J S ξ z)) := by
        rw [integral_const_mul]
        gcongr
        exact hest hξ hper hs (fun t ↦ hξ0 s₁ t fun h ↦ lt_irrefl _ h.1)
          (fun t ↦ hξ0 s₂ t fun h ↦ lt_irrefl _ h.2)
    _ ≤ (2 + 2 * σ ^ 2) / a *
          (C * (b * ∫ z in R, ‖stationaryJetCoeff J S z (jet ξ z)‖ ^ 2)) := by
        gcongr
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint (continuous_associatedBilinForm_apply_self hJc' hD))
          (hint (continuous_const.mul ?_)) hRm fun z hz ↦ ?_
        · simp only [stationaryJetCoeff_jet]
          exact hD.norm.pow 2
        · rw [stationaryJetCoeff_jet]
          exact (hab _ hz.2 _).2
    _ ≤ (2 + 2 * σ ^ 2) / a * C * b * ((∫ z in R, ‖stationaryJetCoeff J S z (jet ξ z)‖ ^ 2) +
          ∫ z in Icc (-0 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) := by
        have : 0 ≤ (2 + 2 * σ ^ 2) / a * C * b := by positivity
        nlinarith [mul_nonneg this (integral_nonneg fun z ↦ by positivity :
          0 ≤ ∫ z in Icc (-0 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2)]

/-- **The stationary cylinder operator is bounded below on `W^{1,2}`.** Let each `J_t` be
`ω`-compatible and depend continuously on `t`, let each `S_t` be infinitesimally symplectic and
`S` continuous, and suppose that `det (1 - Ψ(1)) ≠ 0` for the return map `Ψ(1)` of `ζ' = S_t ζ`.
Then the realization `D : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the stationary cylinder operator
satisfies `‖ξ‖_{W^{1,2}} ≤ K ‖D ξ‖_{L²}` for a constant `K`. -/
theorem exists_forall_norm_le_mul_norm_stationarySobolevOperator (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ K : ℝ≥0, ∀ x : H1 V, ‖x‖ ≤ K * ‖stationarySobolevOperator J S x‖ := by
  obtain ⟨C, hest⟩ := exists_hasSemiFredholmEstimate_stationaryJetCoeff hJ hJc hS hSc hdet
  obtain ⟨C', hL2⟩ :=
    exists_integral_norm_sq_le_mul_integral_norm_sq_stationaryCylinderOperator hJ hJc hS hSc hdet
  exact exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL
    (memLp_stationaryJetCoeff hJc hSc) hest fun ξ ↦ by simpa using hL2 ξ ξ.property

/-- **The stationary cylinder operator is injective on `W^{1,2}`.** Under the hypotheses of
`TauCeti.Floer.exists_forall_norm_le_mul_norm_stationarySobolevOperator`, the realization of the
stationary cylinder operator on `W^{1,2}(ℝ × S¹, V)` is injective. -/
theorem injective_stationarySobolevOperator (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    Function.Injective (stationarySobolevOperator J S) := by
  obtain ⟨K, hK⟩ := exists_forall_norm_le_mul_norm_stationarySobolevOperator hJ hJc hS hSc hdet
  exact (ContinuousLinearMap.antilipschitz_of_bound _ hK).injective

/-- **The stationary cylinder operator has closed range.** Under the hypotheses of
`TauCeti.Floer.exists_forall_norm_le_mul_norm_stationarySobolevOperator`, the realization of the
stationary cylinder operator on `W^{1,2}(ℝ × S¹, V)` has closed range in `L²(ℝ × S¹, V)`. -/
theorem isClosed_range_stationarySobolevOperator (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    IsClosed (range (stationarySobolevOperator J S)) := by
  obtain ⟨C, hest⟩ := exists_hasSemiFredholmEstimate_stationaryJetCoeff hJ hJc hS hSc hdet
  exact isClosed_range_jetOperator_comp_subtypeL (memLp_stationaryJetCoeff hJc hSc) hest

end General

section Unitary

/-! ### Invertibility in a unitary frame -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The coefficient fields of the stationary cylinder operators `∂s + i (∂t - A_t)` and
`∂s + i (∂t - B_t)` are within `‖A_t - B_t‖` of each other at `(s, t)`. -/
theorem norm_stationaryJetCoeff_sub_le (A B : ℝ → F →L[ℝ] F) (z : ℝ × ℝ) :
    ‖stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) A z -
      stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) B z‖ ≤
        ‖A z.2 - B z.2‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hv : (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) A z -
      stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) B z) v =
        Complex.I • ((B z.2 - A z.2) v.1) := by
    simp only [sub_apply, stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply,
      smul_sub]
    abel
  rw [hv, norm_smul, Complex.norm_I, one_mul, norm_sub_rev (A z.2)]
  exact ((B z.2 - A z.2).le_opNorm v.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))

/-- **The stationary cylinder operator at a nondegenerate orbit has dense range on `W^{1,p}`.**
Let `F` be a finite-dimensional complex inner product space, with `J_t = i`, and let `S` be a `C¹`
loop of real-linear maps of `F`, infinitesimally symplectic for `Im ⟪·, ·⟫`, with
`det (1 - Ψ(1)) ≠ 0` for the return map `Ψ(1)` of `ζ' = S_t ζ`. Then for every `1 < p < ∞` the
realization `D : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` of `D ξ = ∂s ξ + i (∂t ξ - S_t ξ)` has dense
range: a functional on `Lᵖ` annihilating it is integration against a section in the conjugate
`Lᵠ`, which vanishes by
`TauCeti.Floer.ae_eq_zero_of_forall_integral_re_inner_stationaryCylinderOperator_eq_zero`. -/
theorem denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    DenseRange ((jetOperator p stripMeasure (stationaryJetCoeff
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ S t)).comp
        (W1p F p).subtypeL) := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  set D := (jetOperator p stripMeasure (stationaryJetCoeff
    (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ S t)).comp (W1p F p).subtypeL
  have hM := memLp_stationaryJetCoeff (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    continuous_const hS₁.continuous
  have hnd := (CircleSobolev.isInvertible_loopOperator_iff 1 S).1
    ((CircleSobolev.isInvertible_loopOperator_iff_det_ne_zero 1 S).2 (by simpa using hdet))
  -- Every continuous functional `Λ` annihilating the range of `D` vanishes.
  have hcl : (LinearMap.range (D : W1p F p →ₗ[ℝ] Lp F p stripMeasure)).topologicalClosure = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun f ↦ ?_
    rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
    intro Λ hΛ
    -- `Λ` is integration of `Re ⟪·, η⟫` against a section `η` in `Lᵠ` for the conjugate
    -- exponent `q`.
    have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
    have : p.conjExponent.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp.le).symm
    obtain ⟨η, hη, hηΛ⟩ := Lp.exists_memLp_forall_integral_re_inner_eq (p := p.conjExponent) hp
      hp_top Λ
    have h0 := ae_eq_zero_of_forall_integral_re_inner_stationaryCylinderOperator_eq_zero hS₁ hS
      hnd Fact.out hη fun ξ hξ ↦ by
        rw [← hΛ _ (LinearMap.mem_range_self _ (toW1p p ⟨ξ, hξ⟩)), ← hηΛ]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_jetOperator hM ((toW1p p ⟨ξ, hξ⟩ : W1p F p) :
          Lp (F × F × F) p stripMeasure), StripSobolev.coeFn_jetLp p ⟨ξ, hξ⟩] with z h₁ h₂
        simp only [StripSobolev.coe_toJetClosure, h₂] at h₁
        simp only [D, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, StripSobolev.coe_toJetClosure, h₁, stationaryJetCoeff_jet]
    rw [← hηΛ]
    exact integral_eq_zero_of_ae (h0.mono fun z hz ↦ by simp [hz])
  have hK := Submodule.dense_iff_topologicalClosure_eq_top.2 hcl
  rwa [LinearMap.coe_range] at hK

/-- **The stationary cylinder operator at a nondegenerate orbit has dense range in a unitary
frame.** Let `F` be a finite-dimensional complex inner product space, with `J_t = i`, and let `S`
be a `C¹` loop of real-linear maps of `F`, infinitesimally symplectic for `Im ⟪·, ·⟫`, with
`det (1 - Ψ(1)) ≠ 0` for the return map `Ψ(1)` of `ζ' = S_t ζ`. Then the realization
`D : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of `D ξ = ∂s ξ + i (∂t ξ - S_t ξ)` has dense range. This
is the case `p = 2` of `TauCeti.Floer.denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL`. -/
theorem denseRange_stationarySobolevOperator_ofComplexModule
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0) :
    DenseRange (stationarySobolevOperator
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ S t) :=
  denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL hS₁ hS hdet ENNReal.one_lt_two
    ENNReal.ofNat_ne_top

/-- **The stationary cylinder operator at a nondegenerate orbit is bijective in a unitary frame.**
Under the hypotheses of `TauCeti.Floer.denseRange_stationarySobolevOperator_ofComplexModule`, the
realization `D : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of `D ξ = ∂s ξ + i (∂t ξ - S_t ξ)` is
bijective. -/
theorem bijective_stationarySobolevOperator_ofComplexModule
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0) :
    Function.Bijective (stationarySobolevOperator
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ S t) := by
  set J₀ := AlmostComplexStructure.ofComplexModule F with hJ₀def
  have hSc : Continuous fun t : ℝ ↦ S t := hS₁.continuous
  have hJc : Continuous fun _ : ℝ ↦ J₀.toLinearMap.toContinuousLinearMap := continuous_const
  -- The standard symplectic form `ω₀ = Im ⟪·, ·⟫` of `F`, which is compatible with `J₀ = i`.
  set B : LinearMap.BilinForm ℝ F := LinearMap.mk₂ ℝ (fun v w ↦ (inner ℂ v w).im)
    (fun v v' w ↦ by simp [inner_add_left]) (fun c v w ↦ by
      simp [← Complex.coe_smul, inner_smul_left])
    (fun v w w' ↦ by simp [inner_add_right]) (fun c v w ↦ by
      simp [← Complex.coe_smul, inner_smul_right])
  have hB (v w : F) : B v w = (inner ℂ v w).im := LinearMap.mk₂_apply ..
  have hBJ (v : F) : B v (J₀ v) = ‖v‖ ^ 2 := by
    rw [hB, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  set ω₀ : SymplecticForm F := SymplecticForm.ofTames B
    (fun v ↦ by simp [hB, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])
    fun v hv ↦ by rw [hBJ]; positivity
  have hω₀ (v w : F) : ω₀ v w = (inner ℂ v w).im := SymplecticForm.ofTames_apply _ _ v w
  have hJ₀ : ω₀.Compatible J₀ := .of_tames ((SymplecticForm.invariant_iff _ _).2 fun v w ↦ by
      simp only [hω₀, hJ₀def, AlmostComplexStructure.ofComplexModule_apply, inner_smul_left,
        inner_smul_right]
      simp [← mul_assoc]) (SymplecticForm.tames_ofTames _ _)
  have hSω (t : ℝ) (v w : F) : ω₀ (S t v) w + ω₀ v (S t w) = 0 := by
    simpa only [hω₀] using hS t v w
  -- `D` is injective with closed and dense range.
  refine ⟨injective_stationarySobolevOperator (fun _ ↦ hJ₀) hJc hSω hSc hdet, ?_⟩
  rw [← range_eq_univ, ← (isClosed_range_stationarySobolevOperator (fun _ ↦ hJ₀) hJc hSω hSc
    hdet).closure_eq]
  exact (denseRange_stationarySobolevOperator_ofComplexModule hS₁ hS hdet).closure_range

/-- **The shifted operator `∂s + i ∂t - π` is bijective.** Let `F` be a finite-dimensional complex
inner product space. For the constant loop `S_t = -π i`, whose return map `exp (-π i) = -1` has no
nonzero fixed vector, the realization `D : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of
`D ξ = ∂s ξ + i (∂t ξ + π i ξ) = ∂s ξ + i ∂t ξ - π ξ` is bijective. -/
theorem bijective_stationarySobolevOperator_neg_pi_smul_ofComplexModule :
    Function.Bijective (stationarySobolevOperator
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun _ ↦ -Real.pi •
        (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) := by
  set B := -Real.pi • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
  have h2 : (1 - dysonSeriesLeft (fun _ : ℝ ↦ B) 1 : F →L[ℝ] F) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ F := by
    rw [dysonSeriesLeft_const, one_smul, AlmostComplexStructure.exp_neg_pi_smul_ofComplexModule]
    ext v
    simp [two_smul]
  refine bijective_stationarySobolevOperator_ofComplexModule (S := ContinuousMap.const _ B)
    contDiff_const (fun t v w ↦ ?_) ?_
  · simp [B, AlmostComplexStructure.ofComplexModule_apply, inner_smul_left, inner_smul_right,
      ← Complex.coe_smul]
  · simp only [ContinuousMap.const_apply]
    rw [h2, toLinearMap_smul, coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ two_ne_zero

/-- **The stationary cylinder operator at a nondegenerate orbit, as an isomorphism.** Under the
hypotheses of `TauCeti.Floer.bijective_stationarySobolevOperator_ofComplexModule`, the realization
of `D ξ = ∂s ξ + i (∂t ξ - S_t ξ)` is an isomorphism of Banach spaces
`W^{1,2}(ℝ × S¹, F) ≃ L²(ℝ × S¹, F)`; in particular its inverse is bounded. -/
def stationarySobolevEquiv {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0) :
    H1 F ≃L[ℝ] Lp F 2 stripMeasure :=
  ContinuousLinearEquiv.ofBijective
    (stationarySobolevOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      fun t : ℝ ↦ S t)
    (LinearMap.ker_eq_bot.2 (bijective_stationarySobolevOperator_ofComplexModule hS₁ hS hdet).1)
    (LinearMap.range_eq_top.2 (bijective_stationarySobolevOperator_ofComplexModule hS₁ hS hdet).2)

/-- The isomorphism `TauCeti.Floer.stationarySobolevEquiv` is the Sobolev realization of the
stationary cylinder operator. -/
@[simp]
theorem coe_stationarySobolevEquiv {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0) :
    (stationarySobolevEquiv hS₁ hS hdet : H1 F →L[ℝ] Lp F 2 stripMeasure) =
      stationarySobolevOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        fun t : ℝ ↦ S t :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

/-- The isomorphism `TauCeti.Floer.stationarySobolevEquiv` acts as the Sobolev realization of the
stationary cylinder operator. -/
@[simp]
theorem coeFn_stationarySobolevEquiv {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0) :
    ⇑(stationarySobolevEquiv hS₁ hS hdet) =
      ⇑(stationarySobolevOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        fun t : ℝ ↦ S t) :=
  ContinuousLinearEquiv.coeFn_ofBijective _ _ _

/-- The inverse of `TauCeti.Floer.stationarySobolevEquiv` is a right inverse of the Sobolev
realization of the stationary cylinder operator. -/
@[simp]
theorem stationarySobolevOperator_stationarySobolevEquiv_symm_apply
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0) (η : Lp F 2 stripMeasure) :
    stationarySobolevOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) ((stationarySobolevEquiv hS₁ hS hdet).symm η) = η :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ η

/-- The inverse of `TauCeti.Floer.stationarySobolevEquiv` is a left inverse of the Sobolev
realization of the stationary cylinder operator. -/
@[simp]
theorem stationarySobolevEquiv_symm_stationarySobolevOperator_apply
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0) (ξ : H1 F) :
    (stationarySobolevEquiv hS₁ hS hdet).symm
        (stationarySobolevOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ S t) ξ) = ξ :=
  ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ ξ

/-- **The stationary cylinder operator on `W^{1,p}` in a unitary frame.** Let `F` be a
finite-dimensional complex inner product space, with `J_t = i`, and let `S` be a continuous loop of
real-linear maps of `F`, infinitesimally symplectic for `Im ⟪·, ·⟫`, with `det (1 - Ψ(1)) ≠ 0` for
the return map `Ψ(1)` of `ζ' = S_t ζ`. Then for every `2 < p < ∞` the realization of
`D ξ = ∂s ξ + i (∂t ξ - S_t ξ)` on `W^{1,p}(ℝ × S¹, F)` is bounded below: `‖x‖ ≤ C ‖D x‖`.

See also `TauCeti.Floer.exists_forall_norm_le_mul_norm_stationarySobolevOperator`, the same bound
on `W^{1,2}`. -/
theorem exists_forall_norm_le_mul_norm_jetOperator_stationaryJetCoeff_comp_subtypeL
    {S : ℝ → F →L[ℝ] F} (hSc : Continuous S)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ x : W1p F p, ‖x‖ ≤ C * ‖(jetOperator p stripMeasure
      (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S)).comp
        (W1p F p).subtypeL x‖ := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  set J₀ := AlmostComplexStructure.ofComplexModule F
  have hJc : Continuous fun _ : ℝ ↦ J₀.toLinearMap.toContinuousLinearMap := continuous_const
  obtain ⟨K₀, hK₀⟩ := exists_forall_norm_le_mul_norm_stationarySobolevOperator
    (ω := imInnerSymplecticForm F) (fun _ ↦ imInnerSymplecticForm_compatible) hJc
    (fun t v w ↦ by simpa using hS t v w) hSc hdet
  -- The estimate from below on `W^{1,2}`, read on test sections.
  have h2 : ∀ ξ ∈ testSection F, eLpNorm (jet ξ) 2 stripMeasure ≤
      K₀ * eLpNorm (fun z ↦ stationaryJetCoeff (fun _ ↦ J₀) S z (jet ξ z)) 2 stripMeasure := by
    intro ξ hξ
    have h := hK₀ ⟨jetLp 2 (testSection F) ⟨ξ, hξ⟩, jetLp_mem_jetClosure _⟩
    have he : eLpNorm (fun z ↦ stationaryJetCoeff (fun _ ↦ J₀) S z (jet ξ z)) 2 stripMeasure =
        eLpNorm (stationarySobolevOperator (fun _ ↦ J₀) S
          ⟨jetLp 2 (testSection F) ⟨ξ, hξ⟩, jetLp_mem_jetClosure _⟩) 2 stripMeasure := by
      refine eLpNorm_congr_ae
        ((stationarySobolevOperator_jetLp_ae_eq hJc hSc ⟨ξ, hξ⟩).trans ?_).symm
      exact Filter.Eventually.of_forall fun z ↦ (stationaryJetCoeff_jet _ _ ξ z).symm
    rw [← Submodule.norm_coe, StripSobolev.norm_jetLp, Lp.norm_def, ← he] at h
    have hfin :
        eLpNorm (fun z ↦ stationaryJetCoeff (fun _ ↦ J₀) S z (jet ξ z)) 2 stripMeasure ≠ ∞ :=
      he ▸ Lp.eLpNorm_ne_top _
    rw [← ENNReal.toReal_le_toReal (memLp_jet hξ 2).eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin), ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact h
  -- The bound on the zeroth-order term `-i S_t` over the strip.
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hSc.continuousOn
  refine CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL_of_two_lt
    (B := fun z ↦ -(J₀.toLinearMap.toContinuousLinearMap.comp (S z.2))) (K := K.toNNReal)
    (continuous_stationaryJetCoeff hJc hSc) (fun z v ↦ ?_) (fun z hz ↦ ?_) h2 hp
  · simp [stationaryJetCoeff_apply, J₀, AlmostComplexStructure.ofComplexModule_apply,
      sub_eq_add_neg, add_assoc]
  · rw [norm_neg]
    refine (opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_bound _ zero_le_one fun v ↦ ?_)).trans
      ((hK z.2 hz.2).trans (Real.le_coe_toNNReal K))
    simp [J₀, AlmostComplexStructure.ofComplexModule_apply, norm_smul]

/-- **The stationary cylinder operator at a nondegenerate orbit is invertible on `W^{1,p}`.**
Under the hypotheses of `TauCeti.Floer.denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL`,
for every `2 ≤ p < ∞` the realization `D : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` of
`D ξ = ∂s ξ + i (∂t ξ - S_t ξ)` is an isomorphism of Banach spaces. For `p = 2` it is
`TauCeti.Floer.stationarySobolevEquiv`. For `p > 2` it is bounded below
(`TauCeti.Floer.exists_forall_norm_le_mul_norm_jetOperator_stationaryJetCoeff_comp_subtypeL`), so
injective with closed range, and its range is dense. -/
theorem isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ S t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ((jetOperator p stripMeasure (stationaryJetCoeff
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ S t)).comp
        (W1p F p).subtypeL).IsInvertible := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [← stationarySobolevOperator_def, ← coe_stationarySobolevEquiv hS₁ hS hdet]
    exact ContinuousLinearMap.isInvertible_equiv
  lift p to ℝ≥0 using hpt
  replace hp : 2 < p := by exact_mod_cast hp
  set D := (jetOperator p stripMeasure (stationaryJetCoeff
    (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ S t)).comp (W1p F p).subtypeL
  obtain ⟨C, hC⟩ := exists_forall_norm_le_mul_norm_jetOperator_stationaryJetCoeff_comp_subtypeL
    hS₁.continuous (fun t ↦ hS t) hdet hp
  have hD := ContinuousLinearMap.antilipschitz_of_bound D hC
  -- `D` is injective with closed and dense range.
  have hsurj : Function.Surjective D := by
    rw [← range_eq_univ, ← (hD.isClosed_range D.uniformContinuous).closure_eq]
    exact (denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL hS₁ hS hdet
      (by exact_mod_cast one_lt_two.trans hp) ENNReal.coe_ne_top).closure_range
  exact ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le hsurj hC

end Unitary

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (jet jet_apply stripMeasure jetLp jetLp_mem_jetClosure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The coefficients of the linearization at a stationary cylinder.** Let `x` be an orbit of the
time-dependent Hamiltonian `H` and `u(s, t) = x(t)` the stationary cylinder over it. The coefficient
field on jets of the linearized Floer operator at `u` is that of the stationary cylinder operator
`∂s + J_t(x(t)) (∂t - S_t)` with `S_t = dX_{H_t}(x(t))`. -/
theorem floerJetCoeff_eq_stationaryJetCoeff (ω : SymplecticForm V)
    (J : ℝ → V → AlmostComplexStructure V) (H : ℝ → V → ℝ) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) :
    ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) (fun w ↦ x w.2) =
      Floer.stationaryJetCoeff (fun t ↦ J t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) := by
  funext z
  refine ContinuousLinearMap.ext fun v ↦ ?_
  -- Compare the two operators on the constant section `v.1`, whose derivatives vanish.
  have h := ω.floerLinearization_eq_stationaryCylinderOperator J H hx (fun _ ↦ v.1) z
  rw [floerLinearization_eq_add, Floer.stationaryCylinderOperator_def] at h
  simp only [fderiv_const_apply, zero_apply, map_zero, zero_add, zero_sub] at h
  rw [floerJetCoeff_apply, Floer.stationaryJetCoeff_apply, h]
  simp [sub_eq_add_neg, add_assoc]

/-- **The coefficients of the linearization at a stationary cylinder are bounded.** Along the
stationary cylinder `u(s, t) = x(t)` over a one-periodic orbit `x` of a period-one Hamiltonian
`H_t`, with a period-one family of structures `J_t`, the coefficient field on jets of the
linearized Floer operator is bounded: it only depends on `t`, through the continuous loops
`J_t(x(t))` and `dX_{H_t}(x(t))`. -/
theorem exists_forall_norm_floerJetCoeff_comp_snd_le (ω : SymplecticForm V)
    {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} (hHp : Function.Periodic H 1)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Function.Periodic x 1) (hJp : Function.Periodic J 1)
    (hJc : Continuous fun t ↦ (J t (x t)).toLinearMap.toContinuousLinearMap)
    (hSc : Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) :
    ∃ B, ∀ z, ‖ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) z‖ ≤ B := by
  rw [floerJetCoeff_eq_stationaryJetCoeff ω J H hx]
  -- The coefficient field is a continuous one-periodic function of `t` alone.
  have hg : Function.Periodic (fun t ↦ Floer.stationaryJetCoeff (fun t ↦ J t (x t))
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t)) 1 := fun t ↦
    ContinuousLinearMap.ext fun v ↦ by
      simp only [Floer.stationaryJetCoeff_apply, hJp t, hxp t, hHp t]
  obtain ⟨B, hB⟩ := hg.exists_forall_norm_le one_ne_zero
    ((Floer.continuous_stationaryJetCoeff hJc hSc).comp (continuous_const.prodMk continuous_id))
  refine ⟨B, fun z ↦ ?_⟩
  rw [Floer.stationaryJetCoeff_eq_of_snd_eq (z := z) (z' := (0, z.2)) rfl]
  exact hB z.2

open Topology in
/-- At a point where the Floer data, the map and the weight slope are those of the stationary
cylinder over an orbit `x` of an end Hamiltonian `H`, with almost complex structures `J_t` and
slope `δ`, the zeroth-order part of `D_u - c(s)` is that of `∂s + J_t (∂t - (S_t - δ J_t))`,
`S_t = dX_{H_t}(x(t))`, at `t = z.2`. -/
theorem floerLinearizationCoeff_sub_smul_eq_of_eventuallyEq (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {c : ℝ → ℝ} {Je : ℝ → V → AlmostComplexStructure V} {He : ℝ → V → ℝ} {xe : ℝ → V}
    (hxe : ∀ t, HasDerivAt xe (ω.hamiltonianVectorField (He t) (xe t)) t) {δ : ℝ} {z : ℝ × ℝ}
    (hJz : J z = Je z.2) (hKs : Ks z = 0) (hKt : Kt z = He z.2)
    (hu : u =ᶠ[𝓝 z] fun w ↦ xe w.2) (hc : c z.1 = δ) :
    ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        c z.1 • ContinuousLinearMap.id ℝ V =
      -(Je z.2 (xe z.2)).toLinearMap.toContinuousLinearMap.comp
        (fderiv ℝ (ω.hamiltonianVectorField (He z.2)) (xe z.2) -
          δ • (Je z.2 (xe z.2)).toLinearMap.toContinuousLinearMap) := by
  -- The coefficient only sees the data at `z`, `u z` and `du(z)`, which are stationary.
  have hcoeff : ω.floerLinearizationCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      Ks Kt u z = ω.floerLinearizationCoeff
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ He w.2) (fun w ↦ xe w.2) z := by
    rw [ω.floerLinearizationCoeff_congr_data u
      (J' := fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ He w.2) (by simp only [hJz]) hKs hKt]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [floerLinearizationCoeff_apply, floerLinearizationCoeff_apply, hu.fderiv_eq,
      hu.eq_of_nhds]
  -- At the stationary cylinder, the zeroth-order part is `-J_t S_t`.
  have hstat (v : V) : ω.floerLinearizationCoeff
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ He w.2)
        (fun w ↦ xe w.2) z v =
      -Je z.2 (xe z.2) (fderiv ℝ (ω.hamiltonianVectorField (He z.2)) (xe z.2) v) := by
    have h := congrArg (fun M ↦ M z (v, 0, 0)) (ω.floerJetCoeff_eq_stationaryJetCoeff Je He hxe)
    simpa [floerJetCoeff_apply, Floer.stationaryJetCoeff_apply] using h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [hcoeff, sub_apply, hstat, hc]
  simp only [smul_apply, id_apply, comp_sub, comp_smulₛₗ, RingHom.id_apply, neg_sub, sub_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.apply_apply, smul_neg]
  abel

section Weighted

/-! ### The weighted operator at a stationary cylinder in a unitary trivialization -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω` is
`Im ⟪·, ·⟫`, `H` a one-periodic, jointly `C³` time-dependent Hamiltonian and `x` a one-periodic
`C¹` loop. The linearized Hamiltonian vector fields `S_t = dX_{H_t}(x(t))` form a `C¹` loop on the
circle of maps that are infinitesimally symplectic for `Im ⟪·, ·⟫`: this is the data of the
stationary cylinder operator `∂s + i (∂t - S_t)` at the stationary cylinder over `x`. -/
theorem exists_loop_eq_fderiv_hamiltonianVectorField_of_forall_eq_im_inner
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : ℝ → F → ℝ}
    (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Function.Periodic H 1) {x : ℝ → F}
    (hx : ContDiff ℝ 1 x) (hxp : Function.Periodic x 1) :
    ∃ S : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      (∀ t : ℝ, S t = fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ∧
        (ContDiff ℝ 1 fun t : ℝ ↦ S t) ∧
          ∀ θ v w, (inner ℂ (S θ v) w).im + (inner ℂ v (S θ w)).im = 0 := by
  obtain ⟨S, hS, hS₁⟩ := ω.exists_loop_eq_fderiv_hamiltonianVectorField hH hHp hx hxp
  refine ⟨S, hS, hS₁, fun θ v w ↦ ?_⟩
  induction θ using QuotientAddGroup.induction_on with | H t => ?_
  rw [hS, ← hω, ← hω]
  exact ω.apply_fderiv_hamiltonianVectorField_add
    ((hH.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt v w

/-- **The weighted operator at a stationary cylinder is a stationary cylinder operator.** For the
complex structure `i` of `F`, the coefficient field of `D_u - δ` at the stationary cylinder
`u(s, t) = x(t)`, with Floer data `(i, 0, H_t)`, is that of the stationary cylinder operator
`∂s + i (∂t - (S_t - δ i))` with `S_t = dX_{H_t}(x(t))`, since `-δ = i (δ i)`. The loop `x` need
not be an orbit of `H`. -/
theorem floerJetCoeff_sub_smul_fst_eq_stationaryJetCoeff (ω : SymplecticForm F) (H : ℝ → F → ℝ)
    (x : ℝ → F) (δ : ℝ) (z : ℝ × ℝ) :
    ω.floerJetCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) z - δ • fst ℝ F (F × F) =
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
          δ • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) z := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [floerJetCoeff_const]
  simp [Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply, smul_smul,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-- **The weighted operator at a stationary cylinder is invertible away from the spectrum.** Let
`F` be a finite-dimensional complex inner product space whose symplectic form `ω` is
`Im ⟪·, ·⟫`, let `H` be a one-periodic, jointly `C³` time-dependent Hamiltonian and `x` a
one-periodic `C¹` loop, and let `δ` be a real number such that the shifted field
`dX_{H_t}(x(t)) - δ i` has a nondegenerate return map, `det (1 - Ψ(1)) ≠ 0`; for an orbit `x` of
`H` this says that `δ` is not an eigenvalue of the asymptotic operator at `x`. Then at the
stationary cylinder `u(s, t) = x(t)`, with Floer data `(i, 0, H_t)`, the realization
`D_u - δ : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer operator with the constant
weight slope `δ` is an isomorphism of Banach spaces. -/
theorem isInvertible_floerWeightedSobolevOperator_comp_snd (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : ℝ → F → ℝ}
    (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Function.Periodic H 1) {x : ℝ → F}
    (hx : ContDiff ℝ 1 x) (hxp : Function.Periodic x 1) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) 1 :
          F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    (ω.floerWeightedSobolevOperator
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) fun _ ↦ δ).IsInvertible := by
  -- `S_t = dX_{H_t}(x(t))` is infinitesimally symplectic for `Im ⟪·, ·⟫`, and so is `S_t - δ i`.
  obtain ⟨S, hS, hS₁, hSω⟩ :=
    ω.exists_loop_eq_fderiv_hamiltonianVectorField_of_forall_eq_im_inner hω hH hHp hx hxp
  set S' := S - δ • ContinuousMap.const _ (Complex.I • ContinuousLinearMap.id ℝ F)
  have hS'f : (fun t : ℝ ↦ S' t) = fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
      δ • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap := by
    ext t v
    simp [S', hS, AlmostComplexStructure.ofComplexModule_apply]
  have hS'₁ : ContDiff ℝ 1 fun t : ℝ ↦ S' t :=
    hS₁.sub (contDiff_const (c := δ • Complex.I • ContinuousLinearMap.id ℝ F))
  rw [← hS'f] at hdet
  simp only [floerWeightedSobolevOperator_def, floerJetCoeff_sub_smul_fst_eq_stationaryJetCoeff,
    ← hS'f, ← Floer.stationarySobolevOperator_def]
  exact ⟨Floer.stationarySobolevEquiv hS'₁
    (CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero 1 hSω δ) hdet,
    Floer.coe_stationarySobolevEquiv ..⟩

/-- **The linearized operator at a stationary cylinder is invertible on `W^{1,p}`.** Let `F` be a
finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, let `H` be
a one-periodic, jointly `C³` time-dependent Hamiltonian and `x` a one-periodic `C¹` loop such that
`dX_{H_t}(x(t))` has a nondegenerate return map, `det (1 - Ψ(1)) ≠ 0`, as it does along a
nondegenerate orbit of `H`. Then for every `2 ≤ p < ∞`, at the stationary cylinder
`u(s, t) = x(t)` with Floer data `(i, 0, H_t)`, the realization
`D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` of the linearized Floer operator is an isomorphism of
Banach spaces.

See also `TauCeti.SymplecticForm.isInvertible_floerWeightedSobolevOperator_comp_snd`, the weighted
operator on `W^{1,2}`. -/
theorem isInvertible_floerSobolevOperator_comp_snd (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : ℝ → F → ℝ}
    (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Function.Periodic H 1) {x : ℝ → F}
    (hx : ContDiff ℝ 1 x) (hxp : Function.Periodic x 1)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2)).IsInvertible := by
  -- `S_t = dX_{H_t}(x(t))` is infinitesimally symplectic for `Im ⟪·, ·⟫`.
  obtain ⟨S, hS, hS₁, hSω⟩ :=
    ω.exists_loop_eq_fderiv_hamiltonianVectorField_of_forall_eq_im_inner hω hH hHp hx hxp
  have hSf : (fun t : ℝ ↦ S t) = fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) :=
    funext hS
  -- The coefficient field is that of the stationary cylinder operator of `S`.
  have hM : ω.floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) =
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          fun t : ℝ ↦ S t := funext fun z ↦ by
    simpa [hSf] using ω.floerJetCoeff_sub_smul_fst_eq_stationaryJetCoeff H x 0 z
  rw [← hSf] at hdet
  rw [floerSobolevOperator_def, hM]
  exact Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hS₁ hSω hdet hp hpt

end Weighted

section Stationary

/-! ### The stationary cylinder at a nondegenerate orbit -/

variable (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
  (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
  (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
  {J : ℝ → V → AlmostComplexStructure V}
  (hJc : Continuous fun t ↦ (J t (x t)).toLinearMap.toContinuousLinearMap)
  (hJx : ∀ t, ω.Compatible (J t (x t)))

include hX hH hx hJc hJx in
/-- **The linearized Floer operator at a nondegenerate orbit is bounded below on `W^{1,2}`.**
Let `x` be an orbit of a jointly `C²` time-dependent Hamiltonian `H` whose suspended vector field is
globally Lipschitz, with `x(0)` a nondegenerate fixed point of the time-one map, and let `J_t(y)`
be a family of almost complex structures that is continuous and `ω`-compatible along `x`. At the
stationary cylinder `u(s, t) = x(t)`, the realization `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of
the linearized Floer operator, which is the translation-invariant operator
`∂s + J_t(x(t)) (∂t - dX_{H_t}(x(t)))`, satisfies `‖ξ‖_{W^{1,2}} ≤ K ‖D_u ξ‖_{L²}` for a
constant `K`. -/
theorem exists_forall_norm_le_mul_norm_floerSobolevOperator_of_isNondegenerateFixedPt
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    ∃ C : ℝ≥0, ∀ ξ : H1 V, ‖ξ‖ ≤ C * ‖ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ x w.2) ξ‖ := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  rw [floerSobolevOperator_def, floerJetCoeff_eq_stationaryJetCoeff ω J H hx,
    ← Floer.stationarySobolevOperator_def]
  exact Floer.exists_forall_norm_le_mul_norm_stationarySobolevOperator hJx hJc
    (fun t ↦ ω.apply_fderiv_hamiltonianVectorField_add
      (hH.comp (contDiff_prodMk_right t)).contDiffAt)
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc)
    (ω.det_one_sub_dysonSeriesLeft_ne_zero_of_isNondegenerateFixedPt hX hH hx hnd)

include hX hH hx hJc hJx in
/-- **The linearized Floer operator at a nondegenerate orbit is injective on `W^{1,2}`.** Under the
hypotheses of `exists_forall_norm_le_mul_norm_floerSobolevOperator_of_isNondegenerateFixedPt`,
the realization of the linearized Floer operator at the stationary cylinder `u(s, t) = x(t)` has
trivial kernel. -/
theorem ker_floerSobolevOperator_eq_bot_of_isNondegenerateFixedPt
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2)).ker = ⊥ := by
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_le_mul_norm_floerSobolevOperator_of_isNondegenerateFixedPt ω hX hH hx hJc
      hJx hnd
  exact LinearMap.ker_eq_bot.2 (ContinuousLinearMap.antilipschitz_of_bound _ hC).injective

end Stationary

end TauCeti.SymplecticForm
