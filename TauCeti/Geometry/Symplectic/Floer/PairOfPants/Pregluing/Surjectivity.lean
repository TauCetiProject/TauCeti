/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# Pairs of pants converging to a broken pair of pants are glued solutions

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q` converges exponentially to a
one-periodic orbit `x`, and `v` a Floer cylinder breaking off that end at `x`. Gluing the broken
configuration `(u, v)` starts from the pre-glued pair of pants `w_R = preglueEnd q x u v R`
(`TauCeti.Floer.preglueEnd`). Given right inverses of the linearized operators
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`, `2 < p < ∞`, of norm bounded independently of `R`, the
solutions near `w_R` form a graph over the kernel of `D_{w_R}`, uniformly in `R`: there is `r > 0`
such that the solutions `w_R + ξ` of the Floer equation in the orthonormal frame with `‖ξ‖ ≤ r`
are determined by their kernel components `ξ - Q (D_{w_R} ξ)`, and every kernel element of norm at
most `r / 2` is the kernel component of one of them
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`).
This file proves that a sequence of Floer pairs of pants converging to the broken configuration in
`W^{1,p}` enters that graph: it is eventually in the image of the gluing construction.

Let `w_k` be pairs of pants, `C²` on `S`, solving the Floer equation there, and `R_k → ∞` gluing
parameters such that the orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of the differences
`ξ_k = w_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, with `Lᵖ`
norms tending to zero.

* **The differences lie in `W^{1,p}_0(S)`.** Although `ξ_k` need not vanish near the punctures,
  the class of its jet is an element of `W^{1,p}_0(S)`
  (`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal`), whose norm, the `Lᵖ`
  norm of the jet, tends to zero, so it is eventually at most any given `δ > 0`
  (`TauCeti.Floer.eventually_exists_ae_eq_orthonormalJet_and_norm_le`).
* **The pairs of pants are weak solutions near `w_{R_k}`.** Each `w_k` is a classical solution, so
  `w_{R_k} + ξ_k` solves the Floer equation in the orthonormal frame
  (`TauCeti.SymplecticForm.ae_floerConformal_add_of_floerOperator_eq_zero`).
* **The kernel components tend to zero.** The linearized operators `D_{w_R}` are bounded uniformly
  in `R`, since their coefficient fields are, by the uniform bound on `ρ^(-1/2) ∂t w_R`
  (`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`), and
  the right inverses `Q` have norm at most `C₁`, so the kernel components
  `ξ_k - Q (D_{w_{R_k}} ξ_k)` tend to zero as well.
* **Surjectivity of the gluing construction.** So for every `ε > 0` and every large `k`, `ξ_k` has
  norm at most `ε`, its kernel component has norm at most `ε`, and `ξ_k` is the only solution in
  the ball of radius `r` with that kernel component
  (`TauCeti.SymplecticForm.`
  `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`).
  For `ε ≤ r / 2` this says that `w_k` is the solution which the gluing construction attaches to a
  kernel element of norm at most `r / 2`.

The argument sees the Floer data only through the local surjectivity of gluing, which holds for
data `(J, K_s^R, K_t^R)` whose Hamiltonians depend on the gluing parameter `R` as soon as the
pre-gluing error is exponentially small, and through the bound on the linearized operators, which
only needs bounds on the data uniform in `R`. So the theorem is proved for such data, with the
error estimate as a hypothesis
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_error`),
as for the local surjectivity it rests on. The pair of pants is the case of data independent of
`R`; data with a continuation neck at the height `2R` of the end are another
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Surjectivity`).

This argument adapts the surjectivity of the gluing construction for Floer cylinders
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue`) to the end of a pair of
pants.

The convergence of the jets of `w_k - w_{R_k}` in `Lᵖ(S, ρ ds dt)` is assumed here. Deriving it
from the convergence of the `w_k` to the broken configuration in `C¹` with exponential bounds along
the neck and the ends, the a priori estimate behind the gluing theorem, is not treated here; for
Floer cylinders it is `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`. Nor is
the identification of the kernel of `D_{w_R}` with the gluing parameter. The target is a symplectic
vector space.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`:
  Floer pairs of pants converging to a broken pair of pants in `W^{1,p}` are eventually glued
  solutions.
* `TauCeti.SymplecticForm.`
  `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_error`:
  the same for data depending on the gluing parameter, from the pre-gluing error estimate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- The linearized operators along the pre-glued pairs of pants are bounded uniformly in the gluing
parameter, for Floer data `(J, K_s^R, K_t^R)` whose Hamiltonians may depend on it: their
coefficient fields are bounded by the bounds on `J`, on the derivatives `J'` and `G'_R`, and on
`ρ^(-1/2) ∂t w_R`. -/
private theorem exists_nonneg_eventually_norm_floerConformalW1pOperator_preglueEnd_apply_le
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L)
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ R in atTop, ∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
        (preglueEnd q x u v R) y‖ ≤ b * ‖y‖ := by
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le
    hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hS := ae_areaMeasure_mem (ρ := cylindricalWeight)
    isOpen_thricePuncturedSphereReal.measurableSet
  refine ⟨1 + max CJ 0 + (K * max B' 0 + L), by positivity, ?_⟩
  filter_upwards [hB', eventually_ge_atTop 1] with R hBR hR1 y
  set w := preglueEnd q x u v R
  have hBw : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ max B' 0 :=
    hS.mono fun z hz ↦ (hBR z hz).trans (le_max_left _ _)
  have hM := ω.memLp_top_floerConformalJetCoeff hS hJc hJ'c (hG'c R)
    isWeight_cylindricalWeight.aemeasurable
    (aestronglyMeasurable_preglueEnd hxc hxp hu.continuousOn hv.continuous hvp hR1) hJC hJ'K
    (hG'K R) (fun z ↦ hJ z _) (fun z ↦ hG R z _) (fun z ↦ hKs R z _) (fun z ↦ hKt R z _) hBw
  -- At every point the coefficient field is `(J, J'(·) (ρ^(-1/2) ∂t w) + G'_R)`.
  have hcoeff : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) w z‖ ≤
        1 + max CJ 0 + (K * max B' 0 + L) := by
    filter_upwards [hBw] with z hz
    rw [ω.floerConformalJetCoeff_eq_firstOrderJetCoeff (hJ z _) (hG R z _) (hKs R z _)
      (hKt R z _)]
    exact norm_firstOrderJetCoeff_flip_add_le ((hJC z _).trans (le_max_left _ _)) (hJ'K z _)
      (hG'K R z _) hz
  rw [floerConformalW1pOperator_def, ContinuousLinearMap.comp_apply]
  exact norm_jetOperator_apply_le hM hcoeff _

/-- **Floer pairs of pants converging to a broken pair of pants are glued solutions, from the
pre-gluing error.** Let `2 < p < ∞`, and let `(J, K_s^R, K_t^R)` be Floer data on `S` whose
Hamiltonians may depend on the gluing parameter `R`, under the hypotheses of
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq_of_error`,
in the namespace `TauCeti.SymplecticForm`, with `x`, `u` and `v` of class `C²`. Let `w_k` be maps
of class `C²` on `S` and `R_k → ∞` gluing parameters such that each `w_k` solves the Floer equation
of the data at `R_k` on `S`, and the orthonormal jets of `w_k - w_{R_k}`, for the pre-glued pairs of
pants `w_{R_k} = preglueEnd q x u v R_k`, eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical
weight `ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every
large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` of the data at `R_k` along the pre-glued pair of pants, of norm at most `C₁`. The
class `ξ ∈ W^{1,p}_0(S)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel
component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of
the data at `R_k` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r`
with that kernel component. -/
theorem
exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_error
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t) (hx₂ : ContDiff ℝ 2 x)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y)
    (hF : ∃ CF, ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (preglueEnd q x u v R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
        (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (preglueEnd q x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (preglueEnd q x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                  (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (preglueEnd q x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (preglueEnd q x u v (R k)) ξ) →
            η = ξ := by
  -- The radius `r` and the right inverses of the gluing theorem.
  obtain ⟨r, hr, hev⟩ :=
    exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq_of_error
      ω hx hxp (hu.of_le one_le_two) (hv.of_le one_le_two) hvp hκ hux hdux hvx huB hvB hp hpt hJc
      hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hF hQ
  -- The operators `D_{w_R}` are bounded uniformly in `R`.
  obtain ⟨b, hb0, hb⟩ := exists_nonneg_eventually_norm_floerConformalW1pOperator_preglueEnd_apply_le
    ω hx hxp (hu.of_le one_le_two) (hv.of_le one_le_two) hvp hκ hux hdux hvx huB hvB p hJc hJ'c
    hG'c hJC hJ hJ'K hG hG'K hKs hKt
  have hmax : ∀ᶠ k in l, max 1 (R k) = R k :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ max_eq_right hk
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  set c := 1 + max C₁ 0 * b with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [le_max_right C₁ 0]
  set δ := min r (ε / c)
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  -- The classes `ξ_k ∈ W^{1,p}_0(S)` of the jets of `w_k - w_{R_k}` eventually have `‖ξ_k‖ ≤ δ`.
  have hsmall := eventually_exists_ae_eq_orthonormalJet_and_norm_le hpt
    (f := fun k ↦ w k - preglueEnd q x u v (max 1 (R k)))
    (fun k ↦ (hw k).sub (contDiffOn_preglueEnd hx₂ hxp hu hv hvp (le_max_left _ _)))
    ((hwj.and hmax).mono fun k ⟨h, hk⟩ ↦ by simpa only [hk] using h)
    (hwlim.congr' (hmax.mono fun k hk ↦ by simp only [hk])) hδ
  filter_upwards [hsmall, hmax, hR.eventually hev, hR.eventually hb] with k ⟨ξk, hkae, hk⟩ hkm
    ⟨Q, hQR, hQn, hinj, _⟩ hbk
  simp only [hkm] at hkae
  -- `w_k` is the solution `w_{R_k} + ξ_k` in the orthonormal frame.
  have hwd (f : ℝ × ℝ → V) (hf : ContDiffOn ℝ 2 f thricePuncturedSphereReal) :
      ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt two_ne_zero
  have hξF := ae_floerConformal_add_of_floerOperator_eq_zero hasBoundedGeometry_cylindricalWeight
    hp hpt (hwd _ (contDiffOn_preglueEnd hx₂ hxp hu hv hvp (hkm ▸ le_max_left _ _)))
    (hwd _ (hw k)) (hwF k) hkae
  refine ⟨Q, hQR, hQn, ξk, hkae, ?_, ?_, hξF, fun η hη hηF hηk ↦ ?_⟩
  · exact hk.trans ((min_le_right _ _).trans (div_le_self hε.le hc1))
  · -- The kernel component is at most `(1 + ‖Q‖ b) ‖ξ_k‖ ≤ c δ ≤ ε`.
    calc _ ≤ ‖ξk‖ + ‖Q‖ * (b * ‖ξk‖) := (norm_sub_le _ _).trans (add_le_add_right
            ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hbk _) (norm_nonneg _))) _)
      _ ≤ ‖ξk‖ + max C₁ 0 * (b * ‖ξk‖) := add_le_add_right (mul_le_mul_of_nonneg_right
            (hQn.trans (le_max_left _ _)) (mul_nonneg hb0 (norm_nonneg _))) _
      _ = ‖ξk‖ * c := by rw [hc]; ring
      _ ≤ δ * c := mul_le_mul_of_nonneg_right hk (by linarith)
      _ ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans
            (div_mul_cancel₀ ε (by linarith)).le
  · -- Two solutions in the ball of radius `r` with equal kernel components agree.
    have hle := hinj η ξk hη (hk.trans (min_le_left _ _)) hηF hξF
    rw [hηk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- **Floer pairs of pants converging to a broken pair of pants are glued solutions.** Let
`2 < p < ∞`. Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`, with `u`
and `v` of class `C²`, let `w_k` be maps of class `C²` on `S` solving the Floer equation there, and
`R_k → ∞` gluing parameters such that the orthonormal jets of `w_k - w_{R_k}`, for the pre-glued
pairs of pants `w_{R_k} = preglueEnd q x u v R_k`, eventually lie in `Lᵖ(S, ρ ds dt)` for the
cylindrical weight `ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every
large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` along the pre-glued pair of pants, of norm at most `C₁`. The class
`ξ ∈ W^{1,p}_0(S)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel
component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation in
the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that kernel
component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `r / 2`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd
    (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                  (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v (R k)) ξ) →
            η = ξ :=
  exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_error ω
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (G' := fun _ ↦ G') hx
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
      (contDiff_uncurry_positiveEndHamiltonian hHs) hx)
    hxp hu hv hvp hκ hux hdux hvx huB hvB hp hpt hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K
    hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt)
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le ω hH hHs hJe
      hJeq hK hx hxp (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ hux hdux hvx hdvx p)
    hQ hR hw hwF hwj hwlim

end TauCeti.SymplecticForm
