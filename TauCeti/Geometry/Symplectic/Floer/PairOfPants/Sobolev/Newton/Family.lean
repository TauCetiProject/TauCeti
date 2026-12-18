/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# Transversality along a family of approximate solutions on the pair of pants

Gluing on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, corrects a
family of approximate solutions `w_R` of the Floer equation, indexed by a gluing parameter `R`, to
actual solutions by the Newton iteration along the family
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`, in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family`), for the cylindrical metric
`ρ (ds² + dt²)` of `S` (`TauCeti.Floer.cylindricalWeight`) and `2 < p < ∞`. Its inputs are uniform
in `R`, for Floer data `(J, K_s^R, K_t^R)` whose Hamiltonians may depend on `R`: a defect
`ρ^(-1/2) F_R(w_R)` which is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)`, a bound on `ρ^(-1/2) ∂t w_R` on `S`
independent of `R`, and uniformly bounded right inverses of the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`).

The same uniform inputs make the solutions near `w_R` transversal and locally unique, with
constants independent of `R`. There is a radius `r > 0` such that for every large `R` the derivative
of the conformal Floer section around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`) has a
right inverse of norm at most `2 C₁` on the ball of radius `r`, which contains the Newton
correction; and some right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions
`w_R + ξ` with `‖ξ‖ ≤ r` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`, every kernel
element of norm at most `r / 2` being attained. These are the single-map statements, in the
namespace `TauCeti.SymplecticForm`,
`exists_rightInverse_fderiv_floerConformalSection_of_finite_compl`,
`one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl` and
`exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl`, applied to `S`
(`TauCeti.Floer.finite_compl_thricePuncturedSphereReal`), at a radius chosen once for the whole
family.

Solutions converging to the family enter that graph. If `u_k` are solutions of the data at `R_k`,
of class `C²` on `S`, with `R_k → ∞`, and the orthonormal jets of `u_k - w_{R_k}` tend to zero in
`Lᵖ(S, ρ ds dt)`, then eventually the class `ξ_k ∈ W^{1,p}_0(S)` of that jet and its kernel
component are as small as we like, and `ξ_k` is the only solution in the ball of radius `r` with
its kernel component: `u_k` is the solution that the gluing construction attaches to a small
kernel element. This is the surjectivity of the gluing construction along the family; it uses that
`D_{w_R}` is bounded uniformly in `R`, by the bound on `ρ^(-1/2) ∂t w_R`
(`TauCeti.SymplecticForm.norm_floerConformalW1pOperator_apply_le`).

The pre-glued pair of pants (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing`), also
with a continuation cylinder on its end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing`), and the map
pre-glued at the recentred output end of the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing`) are such families.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection`: the
  solutions within a fixed radius of `w_R` are transversal zeros, uniformly in `R`.
* `exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`: near `w_R` the
  solutions form a graph over a ball in `ker D_{w_R}`, uniformly in `R`.
* `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`: solutions
  converging to the family in `W^{1,p}` are eventually glued solutions.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution and on the surjectivity of the
  gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}

/-- The radius of the Newton contraction, chosen once for a family: there is `r > 0` with
`2 c Λ r ≤ 1` for every `c ≤ C₁`, where `Λ = ‖e‖ (2 K + M max(B', 0) + N)` with `e` the Sobolev
embedding. -/
private theorem exists_pos_forall_two_mul_mul_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (K M N : ℝ≥0)
    (B' C₁ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ≤ C₁,
      2 * c * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
        (2 * K + M * max B' 0 + N)) * r ≤ 1 := by
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * max B' 0 + N)
  refine ⟨1 / (2 * max C₁ 0 * Λ + 1), by positivity, fun c hc ↦ ?_⟩
  calc 2 * c * Λ * (1 / (2 * max C₁ 0 * Λ + 1))
      ≤ 2 * max C₁ 0 * Λ * (1 / (2 * max C₁ 0 * Λ + 1)) := by
        gcongr
        exact hc.trans (le_max_left _ _)
    _ ≤ 1 := by
        rw [mul_one_div]
        exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- **Transversality along a family of approximate solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add` on the pair of
pants `S` with its cylindrical weight, there are `C'` and `r > 0` such that for every large `R`
the following hold, for the conformal Floer section `S_R` of the data at `R` around `w_R`
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(S)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(S)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of the data at `R` in jet form, as in
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`.

The solutions `w_R + y` in jet form are the zeros of `y ↦ c_R + S_R(y)`, with `c_R` the defect of
`w_R` (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`), whose derivative is that of
`S_R`. So the solution given by the Newton iteration is a transversal zero, and so is every zero
within `r` of `0`; the radius `r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    (ω : SymplecticForm V) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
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
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
            W1p V thricePuncturedSphereReal cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)) y).comp
              Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
            (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- The Newton corrections of norm `O(e^{-κ R})`, and a radius `r` independent of `R`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hκ hw hwB hp hpt hF
    hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  obtain ⟨r, hr0, hrΛ⟩ := exists_pos_forall_two_mul_mul_le_one (V := V) p K M N B' C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop C' hκ
  refine ⟨C', r, hr0, ?_⟩
  filter_upwards [hC', hQ, hw, hwB, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨ξ, hξn, hξ⟩ ⟨Q, hQR, hQn⟩ hwR hBR hRr
  refine ⟨fun y hy ↦ ?_, ξ, hξn, hξn.trans hRr.le, hξ⟩
  -- `‖y‖ ≤ r` is small against `‖Q‖ ≤ C₁` and the coefficient bounds.
  have hsmall := (mul_le_mul_of_nonneg_left hy (by positivity)).trans (hrΛ ‖Q‖ hQn)
  -- The right inverse `Q` of `D_{w_R}` gives one of the derivative of the section at `y`.
  obtain ⟨Q', hQ', hQ'n⟩ :=
    exists_rightInverse_fderiv_floerConformalSection_of_finite_compl
      hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
      (hGc R) hJ'c (hG'c R)
      ((hwR.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous)
      hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR hsmall
  exact ⟨Q', hQ', hQ'n.trans (by gcongr)⟩

/-- **Near a family of approximate solutions, the solutions form a graph over the kernel.** Under
the hypotheses of `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`
on the pair of pants `S` with its cylindrical weight, there is `r > 0` such that for every large
`R` the linearized operator `D_{w_R}` of the data at `R` has a right inverse `Q` of norm at most
`C₁` for which the solutions `w_R + ξ` of the Floer equation of the data at `R` in jet form with
`‖ξ‖ ≤ r` are parametrized by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. So every solution within `r` of `w_R` whose kernel component
has norm at most `r / 2` is reached from the solution with kernel component `0` by moving its kernel
component in `ker D_{w_R}`: this is the local form of the surjectivity of the gluing map. -/
theorem exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    (ω : SymplecticForm V) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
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
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((η : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R)
              (Kt R) (w R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R)
              (Kt R) (w R) η))‖) ∧
        ∀ k : W1p V thricePuncturedSphereReal cylindricalWeight p,
          ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (w R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                  (w R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) ξ) =
              k := by
  -- The radius `r` makes the contraction constant `‖Q‖ Λ r` at most `1 / 2`, and the defect
  -- `O(e^{-κ R})` is eventually small against it.
  obtain ⟨r, hr0, hrΛ⟩ := exists_pos_forall_two_mul_mul_le_one (V := V) p K M N B' C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop (8 * max C₁ 0 * CF) hκ
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hF, hQ, hw, hwB, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨hFm, hFn⟩ ⟨Q, hQR, hQn⟩ hwR hBR hRr
  have hwm : AEStronglyMeasurable (w R)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    (hwR.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous
  have hQ₁ : ‖Q‖ ≤ max C₁ 0 := hQn.trans (le_max_left _ _)
  have hQΛ := hrΛ ‖Q‖ hQn
  refine ⟨Q, hQR, hQn, fun ξ η hξ hη hξF hηF ↦ ?_, fun k hk hkr ↦ ?_⟩
  · -- Two solutions in the ball of radius `r` are compared through their kernel components.
    have h :=
      one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl
        hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
        (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) Q
        hξ hη hξF hηF
    nlinarith [norm_nonneg (ξ - η)]
  · -- The defect is small against `r`, so the kernel element `k` is attained.
    have hc : 8 * ‖Q‖ * (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
          (w R) z) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤ r :=
      calc _ ≤ 8 * max C₁ 0 * (CF * exp (-(κ * R))) := by gcongr
        _ = 8 * max C₁ 0 * CF * exp (-(κ * R)) := by ring
        _ ≤ r := hRr.le
    obtain ⟨ξ, hξk, hξF, hξ⟩ :=
      exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl
        hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
        (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR
        hFm hk hkr (r := r / 2) (by linarith) (by nlinarith [norm_nonneg Q])
    refine ⟨ξ, ?_, hξF, hξ⟩
    calc ‖ξ‖ = ‖(ξ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ r := by linarith

/-- The linearized operators along a family of approximate solutions are bounded uniformly in the
gluing parameter, for Floer data `(J, K_s^R, K_t^R)` whose Hamiltonians may depend on it: their
coefficient fields are bounded by the bounds on `J`, on the derivatives `J'` and `G'_R`, and on
`ρ^(-1/2) ∂t w_R`. -/
private theorem eventually_norm_floerConformalW1pOperator_apply_le (ω : SymplecticForm V)
    {w : ℝ → ℝ × ℝ → V} {B' : ℝ}
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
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
    ∀ᶠ R in atTop, ∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) y‖ ≤
        (1 + max CJ 0 + (K * max B' 0 + L)) * ‖y‖ := by
  have hS := ae_areaMeasure_mem (ρ := cylindricalWeight)
    isOpen_thricePuncturedSphereReal.measurableSet
  filter_upwards [hw, hwB] with R hwR hBR y
  exact ω.norm_floerConformalW1pOperator_apply_le isWeight_cylindricalWeight hJc hJ'c (hG'c R)
    ((hwR.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous)
    (fun z y ↦ (hJC z y).trans (le_max_left _ _)) hJ hJ'K (hG R) (hG'K R) (hKs R) (hKt R)
    (hS.mono fun z hz ↦ (hBR z hz).trans (le_max_left _ _)) y

/-- **Solutions converging to a family of approximate solutions are eventually glued solutions.**
Let `2 < p < ∞`, and let `w_R` be a family of approximate solutions of the Floer data
`(J, K_s^R, K_t^R)` on the pair of pants `S`, under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`, with `w_R` of class
`C²` on `S` for every large `R`. Let `u_k` be maps of class `C²` on `S` and `R_k → ∞` gluing
parameters such that each `u_k` solves the Floer equation of the data at `R_k` on `S`, and the
orthonormal jets of `u_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight
`ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` of the data at `R_k`, of norm at most `C₁`. The class `ξ ∈ W^{1,p}_0(S)` of the
orthonormal jet of `u_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of the data at
`R_k` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that
kernel component. For `ε ≤ r / 2`, `u_k` is thus the solution that the gluing construction attaches
to a kernel element of norm at most `r / 2`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    (ω : SymplecticForm V) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContDiffOn ℝ 2 (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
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
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) thricePuncturedSphereReal)
    (huF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
        (u k) z = 0)
    (huj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (u k - w (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hulim : Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (u k - w (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (w (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (u k - w (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (w (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (w (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                (w (R k) z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (w (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                  (w (R k) z + continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (w (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (w (R k)) ξ) →
            η = ξ := by
  have hwc : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal :=
    hw.mono fun _ h ↦ h.continuousOn
  -- The radius `r` and the right inverses of the local surjectivity of gluing.
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq hκ hwc hwB hp
      hpt hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  -- The operators `D_{w_R}` are bounded uniformly in `R`, by `b`.
  have hb := ω.eventually_norm_floerConformalW1pOperator_apply_le hwc hwB p hJc hJ'c hG'c hJC hJ
    hJ'K hG hG'K hKs hKt
  set b := 1 + max CJ 0 + (K * max B' 0 + L)
  have hb0 : 0 ≤ b := by positivity
  -- Beyond `R₀` every `w_R` is `C²` on `S`.
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hw
  have hmax : ∀ᶠ k in l, max R₀ (R k) = R k :=
    (hR.eventually (eventually_ge_atTop R₀)).mono fun k hk ↦ max_eq_right hk
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  set c := 1 + max C₁ 0 * b with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [le_max_right C₁ 0]
  set δ := min r (ε / c)
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  -- The classes `ξ_k ∈ W^{1,p}_0(S)` of the jets of `u_k - w_{R_k}` eventually have `‖ξ_k‖ ≤ δ`.
  have hsmall := eventually_exists_ae_eq_orthonormalJet_and_norm_le
    (f := fun k ↦ u k - w (max R₀ (R k)))
    (fun k ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
      ((hu k).sub (hR₀ _ (le_max_left _ _))))
    ((huj.and hmax).mono fun k ⟨h, hk⟩ ↦ by simpa only [hk] using h)
    (hulim.congr' (hmax.mono fun k hk ↦ by simp only [hk])) hδ
  filter_upwards [hsmall, hmax, hR.eventually hev, hR.eventually hb] with k ⟨ξk, hkae, hk⟩ hkm
    ⟨Q, hQR, hQn, hinj, _⟩ hbk
  simp only [hkm] at hkae
  -- `u_k` is the solution `w_{R_k} + ξ_k` in the orthonormal frame.
  have hwd (f : ℝ × ℝ → V) (hf : ContDiffOn ℝ 2 f thricePuncturedSphereReal) :
      ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt two_ne_zero
  have hξF := ae_floerConformal_add_of_floerOperator_eq_zero hasBoundedGeometry_cylindricalWeight
    hp hpt (hwd _ (hR₀ _ (hkm ▸ le_max_left _ _))) (hwd _ (hu k)) (huF k) hkae
  refine ⟨Q, hQR, hQn, ξk, hkae, ?_, ?_, hξF, fun η hη hηF hηk ↦ ?_⟩
  · exact hk.trans ((min_le_right _ _).trans (div_le_self hε.le hc1))
  · -- The kernel component is at most `(1 + ‖Q‖ b) ‖ξ_k‖ ≤ c δ ≤ ε`.
    calc _ ≤ c * ‖ξk‖ :=
          norm_sub_apply_le_of_opNorm_le_of_norm_le Q (hQn.trans (le_max_left _ _)) (hbk _)
      _ ≤ c * δ := mul_le_mul_of_nonneg_left hk (by linarith)
      _ ≤ c * (ε / c) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · -- Two solutions in the ball of radius `r` with equal kernel components agree.
    have hle := hinj η ξk hη (hk.trans (min_le_left _ _)) hηF hξF
    rw [hηk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

end TauCeti.SymplecticForm
