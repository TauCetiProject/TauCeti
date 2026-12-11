/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution

/-!
# The glued pairs of pants with a continuation neck are transversal and locally unique

Pair-of-pants products for two choices of end Hamiltonians are compared through the
one-dimensional moduli spaces of pairs of pants with continuation necks, at whose ends a
continuation cylinder breaks off an end of a pair of pants. Let `u` be a Floer pair of pants on
`S = ℂ ∖ {0, 1}` for the perturbation with continuation necks with no continuation on the end `q`,
with its end `q` converging exponentially to a one-periodic orbit `x` of the end Hamiltonian
`G'_q`, and let `v` be a continuation cylinder from `G'_q` to `H'_q` converging to `x` as
`s → -∞`, as in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing`.
For a gluing parameter `R` the pre-glued pair of pants `w_R = preglueEnd q x u v R` is an
approximate solution of the datum `K_R` with its continuation neck on `q` at `2R`, a datum that
depends on `R`. Suppose that for every large `R` the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of `K_R` along `w_R`, `2 < p < ∞`, has a right inverse of
norm at most `C₁`. Then the Newton iteration corrects `w_R` to a solution of the Floer equation of
`K_R`, a classical one for data of class `C^ℓ`
(`exists_eventually_exists_floerOperator_eq_zero_continuationNecks_preglueEnd`, in the namespace
`TauCeti.SymplecticForm`). This file proves the two other properties of these glued solutions that
the gluing theorem needs, each uniformly in `R`, in the namespace `TauCeti.SymplecticForm`:

* **Transversality.** There is `r > 0`, independent of `R`, such that the derivative of the
  conformal Floer section of `K_R` around `w_R` has a right inverse of norm at most `2 C₁` at every
  `y` with `‖y‖ ≤ r`, and the glued correction lies in that ball
  (`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_continuationNecks_preglueEnd`).
* **Local surjectivity.** There is `r > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` with
  `‖ξ‖ ≤ r` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: a solution is determined
  by its kernel component, and every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component
  of one
  (`exists_pos_eventually_exists_rightInverse_ae_continuationNecks_preglueEnd_add_sub_apply_eq`).

These are the statements of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution`
for the moving neck. Both are instances of the versions there for data depending on the gluing
parameter, which take the pre-gluing error as a hypothesis, applied to the error estimate of the
datum with a continuation neck
(`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le`,
in the namespace `TauCeti.SymplecticForm`). The uniform right inverses on `W^{1,p}_0(S)` are a
hypothesis here, as in the Newton step.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of the pair of pants and the
  compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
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
/-- **The glued pairs of pants with a continuation neck are transversal.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_continuationNecks_preglueEnd_add`, in the
namespace `TauCeti.SymplecticForm`, there are `C'` and `r > 0` such that for every large gluing
parameter `R` the following hold, for the conformal Floer section `S_R` around the pre-glued pair
of pants `w_R = preglueEnd q x u v R` (`TauCeti.SymplecticForm.floerConformalSection`) of the datum
`K_R` with its continuation neck on `q` at `2R`:

* at every `y ∈ W^{1,p}_0(S)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(S)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of `K_R` in jet form.

So the glued solution is a transversal zero, and so is every zero within `r` of `w_R`; the radius
`r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_continuationNecks_preglueEnd
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
            W1p V thricePuncturedSphereReal cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd q x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
          (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
              ((ξ : Lp (V × V × V) p
                (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
            (J z (preglueEnd q x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
            ω.floerConformalZerothOrder cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y Complex.I) z
              (preglueEnd q x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 :=
  ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_error hx hxp hu hv
    hvp hκ hux hdux hvx huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG' hG'K hG'L hKs hKt
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le
      ω hG hH hGs hHs hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p) hQ

/-- **Near the pair of pants pre-glued to a continuation cylinder, the solutions form a graph over
the kernel.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_continuationNecks_preglueEnd_add`, in the
namespace `TauCeti.SymplecticForm`, there is `r > 0` such that for every large gluing parameter `R`
the linearized operator `D_{w_R}` of the datum `K_R` with its continuation neck on `q` at `2R`,
along the pre-glued pair of pants `w_R = preglueEnd q x u v R`, has a right inverse `Q` of norm at
most `C₁` for which the solutions `w_R + ξ` of the Floer equation of `K_R` in jet form with
`‖ξ‖ ≤ r` are parametrized by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. So every solution within `r` of `w_R` whose kernel component
has norm at most `r / 2` is reached from the solution with kernel component `0` by moving its kernel
component in `ker D_{w_R}`: this is the local form of the surjectivity of the gluing map. -/
theorem exists_pos_eventually_exists_rightInverse_ae_continuationNecks_preglueEnd_add_sub_apply_eq
    (ω : SymplecticForm V) (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ContDiff ℝ 2 (uncurry (G q))) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd q x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd q x u v R) η))‖) ∧
        ∀ k : W1p V thricePuncturedSphereReal cylindricalWeight p,
          ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueEnd q x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd q x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd q x u v R) ξ) = k :=
  exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq_of_error ω
    hx hxp hu hv hvp hκ hux hdux hvx huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG' hG'K hG'L
    hKs hKt
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_continuationNecks_preglueEnd_le
      ω hG hH hGs hHs hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p) hQ

end TauCeti.SymplecticForm
