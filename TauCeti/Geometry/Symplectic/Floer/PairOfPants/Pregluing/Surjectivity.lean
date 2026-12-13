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
parameter: their coefficient fields are bounded by the bounds on `J`, on the derivatives `J'` and
`G'`, and on `ρ^(-1/2) ∂t w_R`. -/
private theorem exists_nonneg_eventually_norm_floerConformalW1pOperator_preglueEnd_apply_le
    (ω : SymplecticForm V) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ R in atTop, ∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) y‖ ≤
        b * ‖y‖ := by
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le
    hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hS := ae_areaMeasure_mem (ρ := cylindricalWeight)
    isOpen_thricePuncturedSphereReal.measurableSet
  refine ⟨1 + max CJ 0 + K * max B' 0 + L, by positivity, ?_⟩
  filter_upwards [hB', eventually_ge_atTop 1] with R hBR hR1 y
  set w := preglueEnd q x u v R
  have hBw : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ max B' 0 :=
    hS.mono fun z hz ↦ (hBR z hz).trans (le_max_left _ _)
  have hM := ω.memLp_top_floerConformalJetCoeff hS hJc hJ'c hG'c
    isWeight_cylindricalWeight.aemeasurable
    (aestronglyMeasurable_preglueEnd hxc hxp hu.continuousOn hv.continuous hvp hR1) hJC hJ'K hG'K
    (fun z ↦ hJ z _) (fun z ↦ hG z _) (fun z ↦ hKs z _) (fun z ↦ hKt z _) hBw
  -- At every point the coefficient field is `(J, J'(·) (ρ^(-1/2) ∂t w) + G')`.
  have hcoeff : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z‖ ≤
        1 + max CJ 0 + K * max B' 0 + L := by
    filter_upwards [hBw] with z hz
    rw [ω.floerConformalJetCoeff_eq_firstOrderJetCoeff (hJ z _) (hG z _) (hKs z _) (hKt z _)]
    refine (norm_firstOrderJetCoeff_le _ _).trans ?_
    have hflip : ‖(J' z (w z)).flip ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1))‖ ≤
        K * max B' 0 :=
      ((J' z (w z)).flip.le_opNorm _).trans (by
        rw [opNorm_flip]
        exact mul_le_mul (hJ'K z _) hz (norm_nonneg _) K.coe_nonneg)
    have := norm_add_le ((J' z (w z)).flip ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)))
      (G' z (w z))
    linarith [hJC z (w z), le_max_left CJ 0, hG'K z (w z)]
  rw [floerConformalW1pOperator_def, ContinuousLinearMap.comp_apply]
  exact norm_jetOperator_apply_le hM hcoeff _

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
            η = ξ := by
  -- The radius `r` and the right inverses of the gluing theorem.
  obtain ⟨r, hr, hev⟩ :=
    exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq ω hH
      hHs hJe hJeq hK hx hxp (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ hux hdux
      hvx hdvx huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  -- The operators `D_{w_R}` are bounded uniformly in `R`.
  obtain ⟨b, hb0, hb⟩ := exists_nonneg_eventually_norm_floerConformalW1pOperator_preglueEnd_apply_le
    ω hx hxp (hu.of_le one_le_two) (hv.of_le one_le_two) hvp hκ hux hdux hvx huB hvB p hJc hJ'c
    hG'c hJC hJ hJ'K hG hG'K hKs hKt
  have hx2 : ContDiff ℝ 2 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
      (contDiff_uncurry_positiveEndHamiltonian hHs) hx
  have hR1 := hR.eventually (eventually_ge_atTop 1)
  have hmax : ∀ᶠ k in l, max 1 (R k) = R k := hR1.mono fun k hk ↦ max_eq_right hk
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  -- Choose `k` so large that `‖ξ_k‖ ≤ δ`, where `δ (1 + max C₁ 0 b) ≤ ε` and `δ ≤ r`.
  set c := 1 + max C₁ 0 * b with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [le_max_right C₁ 0]
  set δ := min r (ε / c)
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  -- The differences `w_k - w_{R_k}`, `C²` on `S` once `R_k ≥ 1`, eventually give elements `ξ_k`
  -- of `W^{1,p}_0(S)` of norm at most `δ`.
  have hsmall := eventually_exists_ae_eq_orthonormalJet_and_norm_le hpt
    (f := fun k ↦ w k - preglueEnd q x u v (max 1 (R k)))
    (fun k ↦ (hw k).sub (contDiffOn_preglueEnd hx2 hxp hu hv hvp (le_max_left _ _)))
    ((hwj.and hmax).mono fun k ⟨h, hk⟩ ↦ by simpa only [hk] using h)
    (hwlim.congr' (hmax.mono fun k hk ↦ by simp only [hk])) hδ
  filter_upwards [hsmall, hmax, hR1, hR.eventually hev, hR.eventually hb] with k
    ⟨ξk, hkae, hk⟩ hkm hkR ⟨Q, hQR, hQn, hinj, _⟩ hbk
  simp only [hkm] at hkae
  have hδc : δ * c ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans
    (div_mul_cancel₀ ε (by linarith)).le
  -- `w_k` is the solution `w_{R_k} + ξ_k` in the orthonormal frame.
  have hwd (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) (f : ℝ × ℝ → V)
      (hf : ContDiffOn ℝ 2 f thricePuncturedSphereReal) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt two_ne_zero
  have hξF := ae_floerConformal_add_of_floerOperator_eq_zero hasBoundedGeometry_cylindricalWeight
    hp hpt (fun z hz ↦ hwd z hz _ (contDiffOn_preglueEnd hx2 hxp hu hv hvp hkR))
    (fun z hz ↦ hwd z hz _ (hw k)) (hwF k) hkae
  have hkr : ‖ξk‖ ≤ r := hk.trans (min_le_left _ _)
  refine ⟨Q, hQR, hQn, ξk, hkae, ?_, ?_, hξF, fun η hη hηF hηk ↦ ?_⟩
  · exact hk.trans ((min_le_right _ _).trans (div_le_self hε.le hc1))
  · -- The kernel component is at most `(1 + ‖Q‖ b) ‖ξ_k‖ ≤ c δ ≤ ε`.
    have hQ₁ : ‖Q‖ ≤ max C₁ 0 := hQn.trans (le_max_left _ _)
    calc _ ≤ ‖ξk‖ + ‖Q‖ * (b * ‖ξk‖) := (norm_sub_le _ _).trans (add_le_add_right
            ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hbk _) (norm_nonneg _))) _)
      _ ≤ ‖ξk‖ + max C₁ 0 * (b * ‖ξk‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hQ₁ (mul_nonneg hb0 (norm_nonneg _))) _
      _ = ‖ξk‖ * c := by rw [hc]; ring
      _ ≤ δ * c := mul_le_mul_of_nonneg_right hk (by linarith)
      _ ≤ ε := hδc
  · -- Two solutions in the ball of radius `r` with equal kernel components agree.
    have hle := hinj η ξk hη hkr hηF hξF
    rw [hηk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

end TauCeti.SymplecticForm
