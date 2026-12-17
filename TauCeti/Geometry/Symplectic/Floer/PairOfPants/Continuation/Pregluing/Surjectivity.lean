/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Surjectivity

/-!
# Pairs of pants with a continuation neck converging to a broken configuration are glued solutions

Pair-of-pants products for two choices of end Hamiltonians are compared through the
one-dimensional moduli spaces of pairs of pants with continuation necks. At an end of such a
moduli space a continuation cylinder breaks off an end of a pair of pants. Let `u` be a Floer pair
of pants on `S = ℂ ∖ {0, 1}` for the perturbation with continuation necks with no continuation on
the end `q`, with its end `q` converging exponentially to a one-periodic orbit `x` of the end
Hamiltonian `G'_q`, and let `v` be a continuation cylinder from `G'_q` to `H'_q` converging to `x`
as `s → -∞`, as in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing`.
For a gluing parameter `R` the pre-glued pair of pants `w_R = preglueEnd q x u v R` is an
approximate solution of the datum `K_R` with its continuation neck on `q` at `2R`. Given right
inverses of the linearized operators `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`, `2 < p < ∞`, of norm
bounded independently of `R`, the solutions of the Floer equation of `K_R` near `w_R` form a graph
over the kernel of `D_{w_R}`, uniformly in `R`
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_continuationNecks_preglueEnd_add_sub_apply_eq`).
This file proves that a sequence of pairs of pants with continuation necks converging to the
broken configuration in `W^{1,p}` enters that graph: it is eventually in the image of the gluing
construction.

Let `w_k` be pairs of pants, `C²` on `S`, and `R_k → ∞` gluing parameters such that `w_k` solves
the Floer equation of `K_{R_k}`, the datum with its neck on `q` at `2 R_k`, and the orthonormal
jets of the differences `w_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical
weight `ρ`, with `Lᵖ` norms tending to zero. Then for every `ε > 0` and every large `k`, the class
`ξ_k ∈ W^{1,p}_0(S)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component has
norm at most `ε`, and `ξ_k` is the only solution of the Floer equation of `K_{R_k}` around
`w_{R_k}` in the ball of the gluing theorem with that kernel component
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_continuationNecks_preglueEnd`).
So, for `ε` at most half that radius, `w_k` is the solution which the gluing construction attaches
to a small kernel element.

This is the statement for pairs of pants without continuation necks
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`) for the
datum `K_R`, which depends on the gluing parameter. Like it, it is an instance of the version for
data depending on the gluing parameter, which takes the pre-gluing error as a hypothesis
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_error`),
applied to the error estimate of the datum with a continuation neck
(`TauCeti.SymplecticForm.`
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le`).

The convergence of the jets of `w_k - w_{R_k}` in `Lᵖ(S, ρ ds dt)` is a hypothesis. It does not
involve the Floer data: it follows from the `C¹` convergence of the `w_k` to the broken
configuration with exponential bounds along the neck and the ends
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`). The uniform
right inverses on `W^{1,p}_0(S)` are a hypothesis as well; for regular pieces `u` and `v` they are
`TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_continuationNecks_preglueEnd`.
The target is a symplectic vector space.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_continuationNecks_preglueEnd`:
  pairs of pants with a continuation neck converging to a broken configuration in `W^{1,p}` are
  eventually glued solutions.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of the pair of pants and the
  compatibility of the pair-of-pants product with continuation maps.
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
  {G H : Puncture → ℝ → V → ℝ} {q : Puncture} {L : Puncture → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-- **Pairs of pants with a continuation neck converging to a broken configuration are glued
solutions.** Let `2 < p < ∞`. Under the hypotheses of
`exists_pos_eventually_exists_rightInverse_ae_continuationNecks_preglueEnd_add_sub_apply_eq`, in the
namespace `TauCeti.SymplecticForm`, with `u` and `v` of class `C²`, let `w_k` be maps of class `C²`
on `S` and `R_k → ∞` gluing parameters such that `w_k` solves on `S` the Floer equation of the datum
`K_{R_k}` with its continuation neck on `q` at `2 R_k`, and the orthonormal jets of `w_k - w_{R_k}`,
for the pre-glued pairs of pants `w_{R_k} = preglueEnd q x u v R_k`, eventually lie in
`Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every
large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` of `K_{R_k}` along the pre-glued pair of pants, of norm at most `C₁`. The class
`ξ ∈ W^{1,p}_0(S)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel
component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of
`K_{R_k}` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that
kernel component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction
attaches to a kernel element of norm at most `r / 2`. -/
theorem
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_continuationNecks_preglueEnd
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y 1)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
        (Complex.equivRealProdCLM.symm z) y Complex.I)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
          (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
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
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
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
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                    (Complex.equivRealProdCLM.symm z) y Complex.I)
                  (preglueEnd q x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R k))
                    (Complex.equivRealProdCLM.symm z) y Complex.I)
                  (preglueEnd q x u v (R k)) ξ) →
            η = ξ :=
  exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_error ω
    hx (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
      (contDiff_uncurry_positiveEndHamiltonian hGs) hx)
    hxp hu hv hvp hκ hux hdux hvx huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG' hG'K hG'L
    hKs hKt
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le
      ω hG hH hGs hHs hJe hJeq hx hxp (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ
      hux hdux hvx hdvx p)
    hQ hR hw hwF hwj hwlim

end TauCeti.SymplecticForm
