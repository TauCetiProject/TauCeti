/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# The glued pairs of pants are classical, transversal and locally unique

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q` converges exponentially to a
one-periodic orbit `x`, and `v` a Floer cylinder breaking off that end at `x`, as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing`, and suppose that for every
large gluing parameter `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along
the pre-glued pair of pants `w_R = preglueEnd q x u v R`, `2 < p < ∞`, has a right inverse of norm
at most `C₁`. Then for every large `R` the Newton iteration corrects `w_R` to a solution `w_R + ξ`
of the Floer equation in jet form, with `‖ξ‖ ≤ C' e^{-κ R}`
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`). This
file proves the three properties of these glued solutions that the gluing theorem needs, each
uniformly in `R`, in the namespace `TauCeti.SymplecticForm`:

* **Regularity.** If `J` is of class `C^ℓ` and `K_s`, `K_t` are of class `C^(ℓ+1)` on `S × V`,
  `ℓ ≥ 1`, the glued solution is a `C^ℓ` map solving the Floer equation at every point of `S`,
  within `C' e^{-κ R}` of `w_R` at every point
  (`exists_eventually_exists_contDiffOn_floerOperator_eq_zero_preglueEnd`). This is elliptic
  regularity for solutions in jet form around a `C¹` reference map
  (`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`,
  `TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal`).
* **Transversality.** There is `r > 0`, independent of `R`, such that the derivative of the
  conformal Floer section around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`) has a right
  inverse of norm at most `2 C₁` at every `y` with `‖y‖ ≤ r`, and the glued correction `ξ` lies in
  that ball
  (`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection_preglueEnd`).
  So the glued solution is a transversal zero, and so is every zero within `r` of `w_R`.
* **Local surjectivity.** There is `r > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` with
  `‖ξ‖ ≤ r` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: two of them satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, and every `k ∈ ker D_{w_R}` with
  `‖k‖ ≤ r / 2` is the kernel component of one of them
  (`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`). So
  every solution within `r` of `w_R` whose kernel component has norm at most `r / 2` is reached
  from the solution with kernel component `0` by moving its kernel component.

These are the statements that `TauCeti.Geometry.Symplectic.Floer.Pregluing.Gluing` proves for
broken Floer cylinders, here for the cylindrical metric of the pair of pants. The Newton iteration
reads the derivative of the reference map at every point of the plane, including the two punctures
of `S`, where `w_R` need not be differentiable; the statements off finitely many punctures, such as
`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_finite_compl` and its
companions in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture`, only need
the bound on `ρ^(-1/2) ∂t w_R` on `S`, which
`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le` gives
uniformly in `R`. The uniform right inverses on `W^{1,p}_0(S)` themselves are a hypothesis here, as
in the Newton step.

Transversality and local surjectivity hold more generally for Floer data `(J, K_s^R, K_t^R)` whose
Hamiltonians depend on the gluing parameter `R`, given the pre-gluing error as a hypothesis, as
for the Newton step in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing`
(the theorems with the suffix `_of_error`). The statements above are the case of data independent
of `R`; the pair of pants with a continuation cylinder glued into an end, whose continuation neck
moves with `R`, is another
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.GluedSolution`).

## Main results

* `TauCeti.SymplecticForm.exists_eventually_exists_contDiffOn_floerOperator_eq_zero_preglueEnd`:
  the glued pairs of pants are `C^ℓ` classical solutions near `w_R`.
* `TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection_preglueEnd`:
  the glued pairs of pants are transversal, uniformly in `R`.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`:
  near `w_R` the solutions form a graph over a ball in `ker D_{w_R}`, uniformly in `R`.
* `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_error` and
  `exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq_of_error`
  in the namespace `TauCeti.SymplecticForm`: the same two statements for data depending on `R`,
  given the pre-gluing error.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve, and Section 3.1 and Appendix B.4 on
  elliptic regularity.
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

/-- **The glued pairs of pants are classical solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, let
`1 ≤ ℓ ≤ ∞`, let `J` be of class `C^ℓ` and `K_s`, `K_t` of class `C^(ℓ+1)` on `S × V`. Then there
is `C'` such that for every large `R` some map, of class `C^ℓ` on `S`, solves the Floer equation of
`(J, K_s, K_t)` at every point of `S` and lies within `C' e^{-κ R}` of the pre-glued pair of pants
`w_R = preglueEnd q x u v R` at every point. -/
theorem exists_eventually_exists_contDiffOn_floerOperator_eq_zero_preglueEnd
    (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
      ∀ z, ‖w z - preglueEnd q x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add ω hH hHs
    hJe hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ.continuousOn hGc
    hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  -- The orbit `x` is `C¹`, so the pre-glued map is `C¹` on `S`.
  have hxc : ContDiff ℝ 1 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le (by norm_num)) hx
  -- An almost complex structure squares to `-1`.
  have hJ2 (z : ℝ × ℝ) (y : V) : (J z y).toLinearMap.toContinuousLinearMap *
      (J z y).toLinearMap.toContinuousLinearMap = -1 :=
    ContinuousLinearMap.ext fun w ↦ (J z y).apply_apply w
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 (add_le_add_left hℓ 1)
  refine ⟨‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ * C', ?_⟩
  filter_upwards [hC', eventually_ge_atTop 1] with R ⟨ξ, hξn, hξ⟩ hR1
  have hw : ContDiffOn ℝ 1 (preglueEnd q x u v R) thricePuncturedSphereReal :=
    contDiffOn_preglueEnd hxc hxp hu hv hvp hR1
  -- Elliptic regularity: the solution `w_R + ξ` in jet form is a `C^ℓ` classical solution.
  refine ⟨fun z ↦ preglueEnd q x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight ξ z,
    contDiffOn_add_continuousValue_of_ae_floerConformal hasBoundedGeometry_cylindricalWeight hp
      hpt hJℓ hKsℓ hKtℓ hw (Eventually.of_forall fun z ↦ hJ2 z _) hξ,
    fun z hz ↦ floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
      hasBoundedGeometry_cylindricalWeight hp hpt (hJℓ.of_le hℓ') (hKsℓ.of_le h2) (hKtℓ.of_le h2)
      hw (Eventually.of_forall fun z ↦ hJ2 z _) hξ hz,
    fun z ↦ ?_⟩
  rw [add_sub_cancel_left]
  calc ‖continuousValue p hasBoundedGeometry_cylindricalWeight ξ z‖
      ≤ ‖continuousValue p hasBoundedGeometry_cylindricalWeight ξ‖ :=
        (continuousValue p hasBoundedGeometry_cylindricalWeight ξ).norm_coe_le_norm z
    _ ≤ ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ * ‖ξ‖ :=
        (continuousValue p hasBoundedGeometry_cylindricalWeight).le_opNorm ξ
    _ ≤ ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
        (C' * exp (-(κ * R))) := by gcongr
    _ = _ := by ring

/-- The uniform setup of the Newton step around the pre-glued pairs of pants
`w_R = preglueEnd q x u v R`. There are a bound `B'` and a radius `r > 0`, independent of `R`, such
that `2 c Λ r ≤ 1` for every `c ≤ C₁`, where `Λ = ‖e‖ (2 K + M max(B', 0) + N)` with `e` the
Sobolev embedding, and such that for every large `R` the map `w_R` is measurable for the area
measure and `ρ^(-1/2) ∂t w_R` is bounded by `B'` on `S`. -/
private theorem exists_pos_eventually_aestronglyMeasurable_preglueEnd_and_norm_le
    {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (K M N : ℝ≥0) (C₁ : ℝ) :
    ∃ B' r : ℝ, 0 < r ∧
      (∀ c ≤ C₁, 2 * c * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
        (2 * K + M * max B' 0 + N)) * r ≤ 1) ∧
      ∀ᶠ R in atTop,
        AEStronglyMeasurable (preglueEnd q x u v R)
            (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
          ∀ z ∈ thricePuncturedSphereReal,
            ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1)‖ ≤ B' := by
  obtain ⟨B', hB'⟩ := Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le
    hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * max B' 0 + N)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨B', 1 / (2 * max C₁ 0 * Λ + 1), by positivity, fun c hc ↦ ?_, ?_⟩
  · calc 2 * c * Λ * (1 / (2 * max C₁ 0 * Λ + 1))
        ≤ 2 * max C₁ 0 * Λ * (1 / (2 * max C₁ 0 * Λ + 1)) := by
          gcongr
          exact hc.trans (le_max_left _ _)
      _ ≤ 1 := by
          rw [mul_one_div]
          exact div_le_one_of_le₀ (by linarith) (by positivity)
  · filter_upwards [hB', eventually_ge_atTop 1] with R hBR hR1
    exact ⟨aestronglyMeasurable_preglueEnd hxc hxp hu.continuousOn hv.continuous hvp hR1, hBR⟩

/-- **The glued pairs of pants are transversal, from the pre-gluing error.** Let
`(J, K_s^R, K_t^R)` be Floer data on `S` whose Hamiltonians may depend on the gluing parameter `R`,
under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error`, in the namespace
`TauCeti.SymplecticForm`: for every large `R` the pre-gluing error of
`w_R = preglueEnd q x u v R` is at most `C_F e^{-κ R}` in `Lᵖ(S, ρ ds dt)`, and the linearized
operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the data at `R` has a right inverse of norm at
most `C₁`. Then there are `C'` and `r > 0` such that for every large `R` the following hold, for
the conformal Floer section `S_R` of the data at `R` around `w_R`
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(S)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(S)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of the data at `R` in jet form.

The solutions `w_R + y` in jet form are the zeros of `y ↦ c_R + S_R(y)`, with `c_R` the defect of
`w_R` (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`), whose derivative is that of
`S_R`. So the glued solution is a transversal zero, and so is every zero within `r` of `0`; the
radius `r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_error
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
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
            W1p V thricePuncturedSphereReal cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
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
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
              (preglueEnd q x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- Uniformly in `R`: the glued solutions of norm `O(e^{-κ R})`, and a bound `B'` on the
  -- `t`-derivative of `w_R` in the cylindrical metric on `S`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error
    hx hxp hu hv hvp hκ hux hdux hvx huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L
    hKs hKt hF hQ
  obtain ⟨B', r, hr0, hrΛ, hR⟩ := exists_pos_eventually_aestronglyMeasurable_preglueEnd_and_norm_le
    hx hxp hu hv hvp hκ huB hvB hux hdux hvx p K M N C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop C' hκ
  refine ⟨C', r, hr0, ?_⟩
  filter_upwards [hC', hQ, hR, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨ξ, hξn, hξ⟩ ⟨Q, hQR, hQn⟩ ⟨hw, hBR⟩ hRr
  refine ⟨fun y hy ↦ ?_, ξ, hξn, hξn.trans hRr.le, hξ⟩
  -- `‖y‖ ≤ r` is small against `‖Q‖ ≤ C₁` and the coefficient bounds.
  have hsmall := (mul_le_mul_of_nonneg_left hy (by positivity)).trans (hrΛ ‖Q‖ hQn)
  -- The right inverse `Q` of `D_{w_R}` gives one of the derivative of the section at `y`.
  obtain ⟨Q', hQ', hQ'n⟩ :=
    exists_rightInverse_fderiv_floerConformalSection_of_finite_compl
      hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
      (hGc R) hJ'c (hG'c R) hw hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR
      hsmall
  exact ⟨Q', hQ', hQ'n.trans (by gcongr)⟩

/-- **Near the pre-glued pair of pants, the solutions form a graph over the kernel, from the
pre-gluing error.** Let `(J, K_s^R, K_t^R)` be Floer data on `S` whose Hamiltonians may depend on
the gluing parameter `R`, under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_error`, in the namespace
`TauCeti.SymplecticForm`. There is `r > 0` such that for every large gluing parameter `R` the
linearized operator `D_{w_R}` of the data at `R` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` has a right inverse `Q` of norm at most `C₁` for which the solutions
`w_R + ξ` of the Floer equation of the data at `R` in jet form with `‖ξ‖ ≤ r` are parametrized by
their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq_of_error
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
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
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
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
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
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
              (preglueEnd q x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
              (preglueEnd q x u v R) η))‖) ∧
        ∀ k : W1p V thricePuncturedSphereReal cylindricalWeight p,
          ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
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
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                  (preglueEnd q x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
                (preglueEnd q x u v R) ξ) = k := by
  -- Uniformly in `R`: a defect `O(e^{-κ R})` in `Lᵖ`, and a bound `B'` on the `t`-derivative of
  -- `w_R` in the cylindrical metric on `S`.
  obtain ⟨CF, hCF⟩ := hF
  -- The radius `r` makes the contraction constant `‖Q‖ Λ r` at most `1 / 2`.
  obtain ⟨B', r, hr0, hrΛ, hR⟩ := exists_pos_eventually_aestronglyMeasurable_preglueEnd_and_norm_le
    hx hxp hu hv hvp hκ huB hvB hux hdux hvx p K M N C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop (8 * max C₁ 0 * CF) hκ
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hCF, hQ, hR, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨hFm, hFn⟩ ⟨Q, hQR, hQn⟩ ⟨hw, hBR⟩ hRr
  have hQ₁ : ‖Q‖ ≤ max C₁ 0 := hQn.trans (le_max_left _ _)
  have hQΛ := hrΛ ‖Q‖ hQn
  refine ⟨Q, hQR, hQn, fun ξ η hξ hη hξF hηF ↦ ?_, fun k hk hkr ↦ ?_⟩
  · -- Two solutions in the ball of radius `r` are compared through their kernel components.
    have h :=
      one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl
        hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
        (hGc R) hJ'c (hG'c R) hw hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) Q hξ
        hη hξF hηF
    nlinarith [norm_nonneg (ξ - η)]
  · -- The defect is small against `r`, so the kernel element `k` is attained.
    have hc : 8 * ‖Q‖ * (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
          (preglueEnd q x u v R) z) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤ r :=
      calc _ ≤ 8 * max C₁ 0 * (CF * exp (-(κ * R))) := by gcongr
        _ = 8 * max C₁ 0 * CF * exp (-(κ * R)) := by ring
        _ ≤ r := hRr.le
    obtain ⟨ξ, hξk, hξF, hξ⟩ :=
      exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl
        hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc
        (hGc R) hJ'c (hG'c R) hw hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR
        hFm hk hkr (r := r / 2) (by linarith) (by nlinarith [norm_nonneg Q])
    refine ⟨ξ, ?_, hξF, hξ⟩
    calc ‖ξ‖ = ‖(ξ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ r := by linarith

/-- **The glued pairs of pants are transversal.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, there
are `C'` and `r > 0` such that for every large gluing parameter `R` the following hold, for the
conformal Floer section `S_R` around the pre-glued pair of pants `w_R = preglueEnd q x u v R`
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(S)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(S)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation in jet form, as in
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`.

The solutions `w_R + y` in jet form are the zeros of `y ↦ c_R + S_R(y)`, with `c_R` the defect of
`w_R` (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`), whose derivative is that of
`S_R`. So the glued solution is a transversal zero, and so is every zero within `r` of `0`; the
radius `r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection_preglueEnd
    (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
            W1p V thricePuncturedSphereReal cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd q x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd q x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 :=
  ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_error
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (G' := fun _ ↦ G') hx hxp hu hv hvp hκ hux hdux hvx huB
    hvB hp hpt hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt)
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le ω hH hHs hJe
      hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p) hQ

/-- **Near the pre-glued pair of pants, the solutions form a graph over the kernel.** Under the
hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, there
is `r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` along
the pre-glued pair of pants `w_R = preglueEnd q x u v R` has a right inverse `Q` of norm at most
`C₁` for which the solutions `w_R + ξ` of the Floer equation in jet form with `‖ξ‖ ≤ r` are
parametrized by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. So every solution within `r` of `w_R` whose kernel component
has norm at most `r / 2` is reached from the solution with kernel component `0` by moving its kernel
component in `ker D_{w_R}`: this is the local form of the surjectivity of the gluing map.
Informally, the solution with kernel component `0` is the one the Newton iteration with the right
inverse `Q` produces, whose correction lies in the range of `Q`; this identification is not stated
here. -/
theorem exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq
    (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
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
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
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
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd q x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd q x u v R) η))‖) ∧
        ∀ k : W1p V thricePuncturedSphereReal cylindricalWeight p,
          ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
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
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                  (preglueEnd q x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd q x u v R) ξ) = k :=
  exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq_of_error ω
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (G' := fun _ ↦ G') hx hxp hu hv hvp hκ hux hdux hvx huB
    hvB hp hpt hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt)
    (exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le ω hH hHs hJe
      hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p) hQ

end TauCeti.SymplecticForm
