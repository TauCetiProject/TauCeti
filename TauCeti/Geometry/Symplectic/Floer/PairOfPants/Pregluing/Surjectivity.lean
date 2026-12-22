/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family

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
  (`TauCeti.ConformalSobolev.eventually_exists_ae_eq_orthonormalJet_and_norm_le`).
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

Of the pre-glued pairs of pants `w_R` the argument uses only that they are of class `C²` on `S`
and satisfy the uniform inputs of the Newton iteration. It is therefore the statement for any such
family of approximate solutions on an open set with finite complement on which `C²` maps with `Lᵖ`
orthonormal jets lie in `W^{1,p}_0`
(`TauCeti.SymplecticForm.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`,
in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family`), applied on `S` to `w_R`.
The maps pre-glued at the recentred output end of the input-exchange family are another such family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Surjectivity`), and so are the
capped surfaces pre-glued at their input end, on `ℂ ∖ {1}`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd.Surjectivity`).

This argument adapts the surjectivity of the gluing construction for Floer cylinders
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue`) to the end of a pair of
pants.

The convergence of the jets of `w_k - w_{R_k}` in `Lᵖ(S, ρ ds dt)` is assumed here. Deriving it
from the convergence of the `w_k` to the broken configuration in `C¹` and of their actions at the
ends, the a priori estimate behind the gluing theorem, is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Limit`, which combines it with this file;
for Floer cylinders it is `TauCeti.SymplecticForm.`
`eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`. The
identification of the kernel of `D_{w_R}` with the gluing parameter is not treated here. The target
is a symplectic vector space.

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
  -- This is the statement for families of approximate solutions, applied to `w_R`.
  obtain ⟨CF, hCF⟩ := hF
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx hxp
    (hu.differentiableOn two_ne_zero) (hv.differentiable two_ne_zero) hvp hκ.le huB hvB hux hdux hvx
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt
    (fun _ ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt) hκ
    ((eventually_ge_atTop 1).mono fun _ hR1 ↦ contDiffOn_preglueEnd hx₂ hxp hu hv hvp hR1) hB' hCF
    hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ hR hw hwF hwj hwlim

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
