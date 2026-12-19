/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family

/-!
# Members of the input-exchange family converging to a broken configuration are glued solutions

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`, and its one-dimensional moduli spaces break off Floer cylinders at the
output end, recentred at `c`. Let `u` solve the Floer equation of `K_c` on `S`, converging along the
recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there, as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing`. Given right inverses of
the linearized operators `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`, `2 < p < ∞`, along the maps
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end, of norm bounded
independently of `R`, the solutions of the Floer equation of `K_c` near `w_R` form a graph over the
kernel of `D_{w_R}`, uniformly in `R` (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_exchange`).
This file proves that a sequence of solutions of `K_c` converging to the broken configuration in
`W^{1,p}` enters that graph: it is eventually in the image of the gluing construction.

Let `w_k` be maps of class `C²` on `S` solving the Floer equation of `K_c` there, and `R_k → ∞`
gluing parameters such that the orthonormal jets of the differences `w_k - w_{R_k}` eventually lie
in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, with `Lᵖ` norms tending to zero. Then for every
`ε > 0` and every large `k`, the class `ξ_k ∈ W^{1,p}_0(S)` of the jet of `w_k - w_{R_k}` has norm
at most `ε`, its kernel component has norm at most `ε`, and `ξ_k` is the only solution of the Floer
equation of `K_c` around `w_{R_k}` in the ball of the local surjectivity theorem with that kernel
component (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_exchange`).
So, for `ε` at most half that radius, `w_k` is the solution which the gluing construction attaches
to a small kernel element.

This is the statement for families of approximate solutions on an open set with finite complement
(`TauCeti.SymplecticForm.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`)
applied on `S` (`TauCeti.Floer.finite_compl_thricePuncturedSphereReal`), whose cylindrical weight
has bounded geometry (`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`) and on which every `C²`
map with an `Lᵖ` orthonormal jet has the class of that jet in `W^{1,p}_0(S)`
(`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal`), to the maps `w_R`. These
are of class `C²` on `S` for `R ≥ 1` (`TauCeti.Floer.contDiffOn_preglueAffineEnd_inf`), their
`t`-derivatives in the cylindrical metric are bounded uniformly in `R`
(`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le`), and
their defects for `K_c` are `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)` (in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange`).
It is the counterpart at the recentred output end of the input-exchange family of the statement at
a fixed end of the pair of pants (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`).

The convergence of the jets of `w_k - w_{R_k}` in `Lᵖ(S, ρ ds dt)` is a hypothesis; it does not
involve the Floer data. The uniformly bounded right inverses on `W^{1,p}_0(S)` are a hypothesis as
well; for regular pieces `u` and `v` they are, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`. The target is a
symplectic vector space.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_exchange`:
  members of the input-exchange family converging in `W^{1,p}` to a configuration broken at the
  recentred output end are eventually glued solutions.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {c : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-- **Members of the input-exchange family converging to a broken configuration are glued
solutions.** Let `2 < p < ∞`. Under the hypotheses of
`exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_exchange`, in the
namespace `TauCeti.SymplecticForm`, with `u` and `v` of class `C²`, let `w_k` be maps of class `C²`
on `S` solving the Floer equation of the member `c` of the input-exchange family there, and
`R_k → ∞` gluing parameters such that the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueAffineEnd c 1 ∞ x u v R_k` pre-glued at the recentred output end, eventually lie
in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` of the member `c`, of norm at most `C₁`. The class `ξ ∈ W^{1,p}_0(S)` of the
orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of the member
`c` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that kernel
component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `r / 2`. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) (w k) z =
          0)
    (hwj : ∀ᶠ k in l, MemLp
      (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                  z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                    z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                    z
                  (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) ξ) →
            η = ξ := by
  -- This is the statement for families of approximate solutions, applied to `w_R`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le
    hc₀ hc₁ hx hxp (hu.differentiableOn two_ne_zero) (hv.differentiable two_ne_zero) hvp hκ.le huB
    hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
      ω hH hHs hc₀ hc₁ hJe hJeq hx hxp (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ
      hux hdux hvx hdvx p
  have hx₂ : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hx
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    (Ks := fun _ z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun _ z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
    (G' := fun _ ↦ G') (w := preglueAffineEnd c 1 inf x u v)
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt
    (fun _ ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt) hκ
    ((eventually_ge_atTop 1).mono fun _ hR1 ↦ contDiffOn_preglueAffineEnd_inf one_ne_zero hx₂ hxp
      hv hvp hR1 isOpen_thricePuncturedSphereReal hu)
    hB' hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ hR hw hwF hwj hwlim

end TauCeti.SymplecticForm
