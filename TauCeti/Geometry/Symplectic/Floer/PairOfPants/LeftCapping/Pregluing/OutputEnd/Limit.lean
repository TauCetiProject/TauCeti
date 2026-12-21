/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.ThinNeck
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Convergence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Surjectivity
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.W1p

/-!
# Capped surfaces converging to a configuration broken at the recentred output end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real
coordinates `ℝ × ℝ ≃ ℂ`. Its one-dimensional moduli spaces break off Floer cylinders at the output
end recentred at `c`, read in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let `w_k` be maps on the capped
surface converging to such a broken configuration: a map `u` on the capped surface, converging
along `ψ` to an orbit `x` and along the positive end chart `φ'_1` of the input end to an orbit `y`,
and a Floer cylinder `v` from `x` to `x₊`, with gluing parameters `R_k → ∞`. That is, `w_k → u` in
`C¹` locally uniformly on the capped surface, the translates `w_k(ψ(s + 2R_k, t))` converge to `v`
in `C¹` locally uniformly, and no energy is lost at the two ends of the `w_k`, whose loops have
actions tending to `A_H(x₊)` along `ψ` and to `A_H(y)` along `φ'_1`. Suppose finally that `u` and
`v` converge exponentially in `C¹` to their asymptotic orbits, as Floer solutions with
nondegenerate asymptotic orbits do. These are the boundary points of the one-dimensional moduli
spaces of the capped family at its recentred output end.

**The a priori estimate.** For `1 ≤ p < ∞` the orthonormal jets of the differences
`w_k - w_{R_k}`, for the pre-glued maps `w_{R_k} = TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R_k`,
eventually lie in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` for the cylindrical weight `ρ_c` of the capped surface
(`TauCeti.Floer.cappedCylindricalWeight`), and their `Lᵖ` norms tend to zero (in the namespace
`TauCeti.SymplecticForm`,
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain_of_tendsto`).
It combines three steps.

* **The limits of `u` and `v`.** Exponential convergence in `C¹` gives the convergence of the loops
  of `u` along `ψ` and `φ'_1` and of `v` at its two ends, at the time `0` and in action
  (`TauCeti.SymplecticForm.`
  `tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn`).
* **Thin necks and ends.** These limits and the convergence of the `w_k` make the neck and the
  ends of the `w_k` exponentially thin, with constants independent of `k`. This is the statement
  for maps on the pair of pants broken at its recentred output end, with the input end at `1` as
  the only other end
  (`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto` in
  the namespace `TauCeti.SymplecticForm`), applied to the restrictions to the pair of pants
  `S = ℂ ∖ {0, 1}`, which lies in the capped surface
  (`TauCeti.Floer.thricePuncturedSphereReal_subset_cappedDomain`).
* **Convergence of the jets.** With one constant and one rate for these bounds and for the
  convergence of `u` and `v`, the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`
  (`TauCeti.Floer.`
  `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain`).

**Surjectivity of gluing.** Far out on the recentred output end and on the input end at `1`, the
capped datum `K_c` is the pair-of-pants datum
(`TauCeti.Floer.cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord`,
`TauCeti.Floer.cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one`). So where the
structures are `J_∞(t)` and `J_1(t)`, solutions `w_k` of the Floer equation of `K_c` read in `ψ`
and in `φ'_1` solve the Floer equations of the end data `(J_∞, H'_∞)` and `(J_1, H'_1)`, for the
end Hamiltonians `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`). The a priori estimate then
applies, and with right inverses of the linearized operators along `w_R` bounded uniformly in
`R`, the surjectivity of gluing at the recentred output end (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_`
`cappedDomain`) says that the `w_k` are eventually the solutions which the gluing construction
attaches to small kernel elements (in the same namespace,
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_`
`cappedLimit`).

**Regular pieces.** The right inverses exist when `u` and `v` are regular, with a bound
independent of `R` (`TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`).
So capped surfaces converging to a configuration of regular pieces broken at the recentred output
end are eventually glued solutions, with no hypothesis on the operators along the pre-glued maps
(`TauCeti.SymplecticForm.CappedDomain.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular`).
Its counterpart for existence is `TauCeti.SymplecticForm.`
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain_of_regular`.

This is the counterpart on the capped surface of the statement for pairs of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Limit`. The target is a symplectic vector
space.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain_`
  `of_tendsto`: the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`.
* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_`
  `cappedLimit`:
  capped surfaces converging to a configuration broken at the recentred
  output end are eventually glued solutions.

In the namespace `TauCeti.SymplecticForm.CappedDomain`:

* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular`:
  the same for regular `u` and `v`, with the right inverses along the pre-glued maps constructed
  instead of assumed.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev ContinuousLinearMap
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Real

section Ends

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The recentred output end of a solution on the capped surface is a Floer cylinder.** Let
`L ≥ 2` and `0 ≤ c ≤ 1`, let `H_∞` be of period one and `C²`, and let the structures be `J_e(t)` at
the points `ψ(ζ) = φ'_∞(ζ) + (c, 0)` of the recentred output end with `ζ.1 ≥ R₁`. If `w` is `C¹` on
the capped surface and solves there the Floer equation of the member `c` of the capped
input-exchange family, then beyond the height `max R₁ 2` its reading `w ∘ ψ` solves the Floer
equation of the end data `(J_e, H'_∞)`: there the capped datum, recentred, is the pair-of-pants
datum. -/
private theorem floerOperator_positiveEndChart_inf_add_eq_zero_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {L c : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w cappedDomain)
    (hwF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        w z = 0)
    {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2)
      (fun ζ ↦ w (positiveEndChart inf ζ + (c, 0))) ζ = 0 := by
  have h2 : 2 ≤ ζ.1 := (le_max_right _ _).trans hζ
  have hmem : positiveEndChart inf ζ + (c, 0) ∈ cappedDomain :=
    thricePuncturedSphereReal_subset_cappedDomain
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
        (by linarith))
  -- The translate `z ↦ w (z + (c, 0))` solves the Floer equation of the translated data at
  -- `φ'_∞(ζ)`, which beyond the height `2` of the output end is the pair-of-pants datum.
  have hF : ω.floerOperator (fun z y ↦ (J (z + (c, 0)) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm (z + (c, 0))) x 1)
      (fun z x ↦
        cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm (z + (c, 0))) x Complex.I)
      (fun z ↦ w (z + (c, 0))) (positiveEndChart inf ζ) = 0 := by
    rw [← hwF _ hmem]
    exact ω.floerOperator_comp_add_right (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) w
      (c, 0) _
  have hwd : DifferentiableAt ℝ (fun z ↦ w (z + (c, 0))) (positiveEndChart inf ζ) :=
    (differentiableAt_comp_add_right (c, 0)).2
      ((hw.differentiableOn one_ne_zero _ hmem).differentiableAt
        (isOpen_cappedDomain.mem_nhds hmem))
  have h := ω.floerOperator_comp_positiveEndChart_eq_of_le (q := inf) (R₁ := max R₁ 2)
    (J := fun z ↦ J (z + (c, 0))) (Je := Je)
    (Ks := fun z x ↦
      cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm (z + (c, 0))) x 1)
    (Kt := fun z x ↦
      cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm (z + (c, 0))) x Complex.I)
    hH hHs (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ))
    (fun z _ hz ↦ by
      have h1 : 1 < (positiveEndCoord inf z).1 := by linarith [le_max_right R₁ 2]
      simp only [cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord hL hc₀ hc₁ h1,
        and_self])
    (max_le hζ h2) hwd
  rw [hF, smul_zero, map_zero, smul_zero, sub_zero] at h
  exact h

/-- **The ends of a solution on the capped surface are Floer cylinders.** Let `L ≥ 2` and
`0 ≤ c ≤ 1`, let `H_∞` and `H_1` be of period one and `C²`, and let the structures be `J_∞(t)` at
the points `ψ(ζ) = φ'_∞(ζ) + (c, 0)` of the recentred output end and `J_1(t)` at the points
`φ'_1(ζ)` of the input end at `1`, for `ζ.1 ≥ R₁`. If `w` is `C¹` on the capped surface and solves
there the Floer equation of the member `c` of the capped input-exchange family, then beyond the
height `max R₁ 2` its readings `w ∘ ψ` and `w ∘ φ'_1` solve the Floer equations of the end data
`(J_∞, H'_∞)` and `(J_1, H'_1)`. -/
private theorem isComplexLinearMap_perturbedFDeriv_ends_of_cappedDomain (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ r ∈ ({inf, one} : Set Puncture), Periodic (H r) 1)
    (hHs : ∀ r ∈ ({inf, one} : Set Puncture), ContDiff ℝ 2 (uncurry (H r))) {L c : ℝ}
    (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq₁ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w cappedDomain)
    (hwF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        w z = 0) :
    (∀ ζ : ℝ × ℝ, max R₁ 2 ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je inf ζ.2 (w (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H inf z.2)
        (fun ζ ↦ w (positiveEndChart inf ζ + (c, 0))) ζ : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ ζ : ℝ × ℝ, max R₁ 2 ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Je one ζ.2 ((w ∘ positiveEndChart one) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H one z.2)
          (w ∘ positiveEndChart one) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have hinf : inf ∈ ({inf, one} : Set Puncture) := mem_insert inf {one}
  have hone : one ∈ ({inf, one} : Set Puncture) := mem_insert_of_mem inf rfl
  refine ⟨fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff (fun p y ↦ Je inf p.2 y) (fun _ _ ↦ 0)
    (fun p ↦ positiveEndHamiltonian H inf p.2) _ ζ).1
      (floerOperator_positiveEndChart_inf_add_eq_zero_of_cappedDomain ω (hH inf hinf)
        (hHs inf hinf) hL hc₀ hc₁ hJeq hw hwF hζ), fun ζ hζ ↦ ?_⟩
  -- On the part `s > 0` of the input end at `1`, the capped datum is the pair-of-pants datum.
  refine (ω.floerOperator_eq_zero_iff (fun p y ↦ Je one p.2 y) (fun _ _ ↦ 0)
    (fun p ↦ positiveEndHamiltonian H one p.2) (w ∘ positiveEndChart one) ζ).1
      (ω.floerOperator_comp_positiveEndChart_eq_zero_of_le (q := one) (R₁ := max R₁ 2)
        (hH one hone) (hHs one hone) (fun ζ hζ ↦ hJeq₁ ζ ((le_max_left _ _).trans hζ))
        (fun z _ hz ↦ ?_) (hw.mono thricePuncturedSphereReal_subset_cappedDomain)
        (fun z hz ↦ hwF z (thricePuncturedSphereReal_subset_cappedDomain hz))
        (max_le hζ ((le_max_right _ _).trans hζ)))
  simp only [cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one
    (by linarith : (0 : ℝ) ≤ L) hc₀ hc₁ (by linarith [le_max_right R₁ 2]), and_self]

/-- **Jets near a capped surface broken at its recentred output end, from two families of
exponential bounds.** The statement of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain`
for orbits `x`, `x₊` of a Hamiltonian `H_∞` and `y` of `H_1`, with the exponential convergence of
`u` and `v` to their asymptotic orbits at the constant `C₀` and the rate `κ₀`, and the bounds on
the neck and the ends of the `w_k` at the constant `C` and the rate `κ`. -/
private theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_le_of_le
    {ω : SymplecticForm V} {ι : Type*} {l : Filter ι} {H : Puncture → ℝ → V → ℝ} {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {C₀ κ₀ C κ ρ : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hH : ContDiff ℝ 1 (uncurry (H inf)))
    {x xp y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H inf t) (x t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H inf t) (xp t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H one t) (y t)) t) (hxper : Periodic x 1)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) cappedDomain) {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (y t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
        C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (xp t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
        C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (xp t))‖ ≤
        C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart one) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart one) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (y t))‖ ≤
        C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure cappedDomain cappedCylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure cappedDomain cappedCylindricalWeight)) l (𝓝 0) := by
  -- One constant `C'` and one rate `κ' = min κ κ₀` for the neck, the ends and the levels.
  obtain ⟨C', hC, hC₀, hC'⟩ : ∃ C', C ≤ C' ∧ C₀ ≤ C' ∧ 0 ≤ C' := ⟨max (max C 0) (max C₀ 0),
    (le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_left _ _)⟩
  exact
    Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain
    (xp := xp) (y := y) (T₁ := ρ) hc₀ hc₁ hpt (lt_min hκ hκ₀) hR
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField hH hx) hxper hu hv hvp hw hwu hdwu hwv hdwv
    (by filter_upwards [hux, eventually_ge_atTop 0] with s hs hs0 t ht
        simpa only [(hx t).deriv] using
          (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [huy, eventually_ge_atTop 0] with s hs hs0 t ht
        simpa only [(hy t).deriv] using
          (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hvx, eventually_le_atBot 0] with s hs hs0 t ht
        simpa only [(hx t).deriv] using
          (hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hvxp, eventually_ge_atTop 0] with s hs hs0 t ht
        simpa only [(hxp t).deriv] using
          (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hwx] with k hk s hs t ht
        simpa only [(hx t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))
    (by filter_upwards [hwxp] with k hk s hs t ht
        simpa only [(hxp t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))
    (by filter_upwards [hwy] with k hk s hs t ht
        simpa only [(hy t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))

end Ends

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **The a priori estimate for capped surfaces converging to a configuration broken at the
recentred output end.** Let `0 ≤ c ≤ 1` and read the output end recentred at `c` in the chart
`ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let `(J_r, H_r)` be end data for the recentred output end `r = ∞` and
the input end `r = 1`, and `K` a compact set, as in
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto`: every
one-periodic orbit of `H_r` in `K` is nondegenerate. Let `x`, `x₊` be one-periodic orbits of `H_∞`
and `y` one of `H_1`, all in `K`. Let `u`, `C¹` on the capped surface `ℂ ∖ {1}`, converge
exponentially in `C¹` to `x` read in `ψ` and to `y` read in `φ'_1`, and let `v`, `C¹` and of period
one in `t`, converge exponentially in `C¹` to `x` as `s → -∞` and to `x₊` as `s → ∞`.

Let `w_k` be maps `C³` on the capped surface whose readings in `ψ` and `φ'_1` lie in `K` beyond the
height `R₁` and solve there the Floer equations of the end data, with actions tending to
`A_H(x₊)` along `ψ` and to `A_H(y)` along `φ'_1`, and `R_k → ∞` gluing parameters, such that
`w_k → u` in `C¹` locally uniformly on the capped surface and the translates `w_k(ψ(s + 2R_k, t))`
converge to `v` in `C¹` locally uniformly.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueAffineEnd c 1 ∞ x u v R_k` pre-glued at the recentred output end, eventually lie
in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` for the cylindrical weight `ρ_c` of the capped surface, and their `Lᵖ`
norms tend to zero. Unlike
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain`,
no bound on the neck and the ends of `w_k` is assumed: it follows from the convergence and the
actions at the ends. -/
theorem
eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ r ∈ ({inf, one} : Set Puncture), ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r ∈ ({inf, one} : Set Puncture), Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r ∈ ({inf, one} : Set Puncture), ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ ({inf, one} : Set Puncture), Periodic (J r) 1) (hK : IsCompact K)
    (hKW : univ ×ˢ K ⊆ W) (hJt : ∀ r ∈ ({inf, one} : Set Puncture), ∀ t, ∀ y ∈ K, ω.Tames (J r t y))
    {L : Puncture → ℝ≥0}
    (hL : ∀ r ∈ ({inf, one} : Set Puncture),
      LipschitzWith (L r) (ω.timeDependentHamiltonianSuspension (H r)))
    (hnd : ∀ r (hr : r ∈ ({inf, one} : Set Puncture)), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H r t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H r) (hL r hr) 0 1) (y 0))
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x xp y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H inf t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K) (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H one t) (y t)) t) (hyper : Periodic y 1)
    (hyK : ∀ t, y t ∈ K) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H one t) (y t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
        C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (xp t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) cappedDomain) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J inf ζ.2 (w k (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H inf z.2)
        (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwKy : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart one) ζ ∈ K)
    (hwFy : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J one ζ.2 ((w k ∘ positiveEndChart one) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H one z.2) (w k ∘ positiveEndChart one) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (H inf) xp)))
    (hAwy : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H one) (fun t ↦ (w k ∘ positiveEndChart one) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H one) y)))
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure cappedDomain cappedCylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure cappedDomain cappedCylindricalWeight)) l (𝓝 0) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hS := thricePuncturedSphereReal_subset_cappedDomain
  have hHc (r) (hr) := (hH r hr).continuous
  have hs : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈ Ioi (0 : ℝ) ×ˢ univ :=
    (eventually_gt_atTop 0).mono fun _ hs t _ ↦ ⟨hs, mem_univ t⟩
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions; the readings of `u` are `C¹` on the half-plane `s > 0`.
  obtain ⟨hux₀, hAux⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn
      (hHc inf (mem_insert _ _)) (isOpen_Ioi.prod isOpen_univ)
      (hu.comp ((contDiff_positiveEndChart inf 1).add contDiff_const).contDiffOn fun _ hz ↦
        hS (positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc hz.1))
      hs hx (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hux
  obtain ⟨huy₀, hAuy⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn
      (hHc one (mem_insert_of_mem _ rfl)) (isOpen_Ioi.prod isOpen_univ)
      (hu.comp (contDiff_positiveEndChart one 1).contDiffOn fun _ hz ↦
        hS (positiveEndChart_mem_thricePuncturedSphereReal hz.1))
      hs hy (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) huy
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    (hHc inf (mem_insert _ _)) hv hx (tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
      (hHc inf (mem_insert _ _)) hv hxp (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The neck and the ends of the `w_k` are exponentially thin: on the pair of pants, which lies
  -- in the capped surface, the input end at `1` is the only end besides the recentred output end.
  obtain ⟨C, κ, hκ, ρ, hρ, hwx, hwxp, hwy⟩ :=
    exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto
      (E := {one}) (y := fun _ ↦ y) hH hHper hW hJ hJper hK hKW hJt hL hnd hx hxper hxK hxp
      hxpper hxpK (by rintro r rfl; exact hy) (fun _ _ ↦ hyper) (fun _ _ ↦ hyK) hc (hu.mono hS) hv
      hux₀ hAux (by rintro r rfl; exact huy₀) (by rintro r rfl; exact hAuy) hAvx hvxp₀ hAvxp hR
      (fun k ↦ (hw k).mono hS) hwK hwF (by rintro r rfl; exact hwKy) (by rintro r rfl; exact hwFy)
      hAwxp (by rintro r rfl; exact hAwy) (hwu.mono hS) (hdwu.mono hS) hwv hdwv
  -- With one constant and one rate for all these bounds, the jets of `w_k - w_{R_k}` tend to zero.
  exact eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_le_of_le
    hc₀ hc₁ hpt hκ₀ hκ hρ ((hH inf (mem_insert _ _)).of_le (by norm_num)) hx hxp hy hxper hu hv
    hvp (fun k ↦ (hw k).of_le (by norm_num)) hR hwu hdwu hwv hdwv hux huy hvx hvxp hwx hwxp
    (hwy one rfl)

/-- **Capped surfaces converging to a configuration broken at the recentred output end are glued
solutions.** Let `u` solve the Floer equation of `K_c = cappedExchangePerturbation H L c`, `L ≥ 2`,
on the capped surface, let `v` be a Floer cylinder breaking off at the recentred output end at an
orbit `x`, and let the remaining hypotheses on `u`, `v`, the structures `J` (equal to `J_∞(t)` and
`J_1(t)` beyond the height `R₁` of the two ends), the right inverses along the pre-glued maps
`w_R = preglueAffineEnd c 1 ∞ x u v R` and the solutions `w_k` of the same equation be those of
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain_of_tendsto`
for the end Hamiltonians `H'_r` and of
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain`.
Then there is `r > 0` such that for every `ε > 0` and every large `k` the class `ξ` of the jet of
`w_k - w_{R_k}` and its kernel component have norm at most `ε` for a right inverse `Q` of norm at
most `C₁`, `w_{R_k} + ξ` solves the Floer equation, and `ξ` is the only solution of norm at most
`r` with that kernel component: `w_k` is eventually a glued solution. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_cappedLimit
    {H : Puncture → ℝ → V → ℝ}
    (hH : ∀ r ∈ ({inf, one} : Set Puncture), ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r ∈ ({inf, one} : Set Puncture), Periodic (H r) 1) {L c : ℝ} (hL : 2 ≤ L)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r ∈ ({inf, one} : Set Puncture), ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJec : Continuous (uncurry fun t y ↦ (Je inf t y).toLinearMap.toContinuousLinearMap))
    (hJeper : ∀ r ∈ ({inf, one} : Set Puncture), Periodic (Je r) 1) (hK : IsCompact K)
    (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r ∈ ({inf, one} : Set Puncture), ∀ t, ∀ y ∈ K, ω.Tames (Je r t y))
    {Λ : Puncture → ℝ≥0} (hΛ : ∀ r ∈ ({inf, one} : Set Puncture), LipschitzWith (Λ r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r (hr : r ∈ ({inf, one} : Set Puncture)), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hΛ r hr) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq₁ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2) {x xp y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H one t) (y t)) t)
    (hyper : Periodic y 1) (hyK : ∀ t, y t ∈ K) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u cappedDomain) (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H one t) (y t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain, ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ)) {CJ : ℝ} {K₀ L₀ M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K₀) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L₀) (hG'L : ∀ z, LipschitzWith N (G' z)) {C₁ : ℝ}
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
        W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiffOn ℝ 3 (w k) cappedDomain)
    (hwF : ∀ k, ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (w k) z = 0)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwKy : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart one) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H inf) xp)))
    (hAwy : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H one)
      (fun t ↦ (w k ∘ positiveEndChart one) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H one) y)))
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v)
        l) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          W1p V cappedDomain cappedCylindricalWeight p,
        (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧
          ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V cappedDomain cappedCylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight))
              =ᵐ[areaMeasure cappedDomain cappedCylindricalWeight]
            orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
            (√(cappedCylindricalWeight z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
              (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z)).toLinearMap
                ((√(cappedCylindricalWeight z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cappedCylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦
                  cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V cappedDomain cappedCylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
              (√(cappedCylindricalWeight z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
                (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cappedCylindricalWeight η z)).toLinearMap
                  ((√(cappedCylindricalWeight z))⁻¹ •
                      fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cappedCylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦
                    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦
                    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
                      Complex.I) z
                  (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cappedCylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦
                  cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦
                  cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) ξ) →
            η = ξ := by
  -- Beyond the height `max R₁ 2`, the readings of the `w_k` in `ψ` and in `φ'_1` solve the Floer
  -- equations of the end data `(J_∞, H'_∞)` and `(J_1, H'_1)`.
  have hends (k : ι) := isComplexLinearMap_perturbedFDeriv_ends_of_cappedDomain ω hHper
    (fun r hr ↦ (hH r hr).of_le (by norm_num)) hL hc₀ hc₁ hJeq hJeq₁ ((hw k).of_le (by norm_num))
    (hwF k)
  -- So the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`.
  obtain ⟨hwj, hwlim⟩ :=
eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain_of_tendsto
      (fun r hr ↦ contDiff_uncurry_positiveEndHamiltonian (hH r hr))
      (fun r hr ↦ periodic_positiveEndHamiltonian (hHper r hr)) hW hJe hJeper hK hKW hJet hΛ hnd
      hc₀ hc₁ hx hxper hxK hxp hxpper hxpK hy hyper hyK (hu.of_le one_le_two)
      (hv.of_le one_le_two) hvp hκ₀ hux huy hvx hvxp hR hw (R₁ := max R₁ 2)
      (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ)) (fun k ↦ (hends k).1)
      (fun k ζ hζ ↦ hwKy k ζ ((le_max_left _ _).trans hζ)) (fun k ↦ (hends k).2) hAwxp hAwy
      hwu hdwu hwv hdwv p hpt
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  exact
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain
    ω (hHper inf (mem_insert _ _)) ((hH inf (mem_insert _ _)).of_le (by norm_num)) hL hc₀ hc₁ hJec
    hJeq hx hxper hu huF hv hvp hvF hκ₀
    (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
    (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
    (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ hR
    (fun k ↦ (hw k).of_le (by norm_num)) hwF hwj hwlim

/-- **The zeroth-order term along the capped surface and the derivatives of the data are
continuous.** For Hamiltonians of period one and class `C³`, a neck length `L > 4` and structures
`J` of class `C¹` on the capped surface, the zeroth-order term of the linearized operators of the
capped datum `K_c` in the cylindrical metric of the capped surface is continuous there, and so are
the derivatives `J'` of `J` and `G'` of that term in the target point, since `K_c` is `C²` on the
capped surface. -/
private theorem continuousOn_floerConformalZerothOrder_and_fderiv_cappedExchange
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {L c : ℝ} (hL : 4 < L)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ)) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (cappedDomain ×ˢ univ) ∧
    ContinuousOn (uncurry J') (cappedDomain ×ˢ univ) ∧
      ContinuousOn (uncurry G') (cappedDomain ×ˢ univ) := by
  -- The capped datum is `C²` on the capped surface.
  have hK₂ (w : ℂ) : ContDiffOn ℝ 2
      (uncurry fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x w)
      (cappedDomain ×ˢ univ) := fun q hq ↦
    (contDiffAt_uncurry_cappedExchangePerturbation (n := 2) hHper
      (fun r ↦ (hH r).of_le (by norm_num)) hL c (mem_cappedDomain.1 hq.1) q.2 w).contDiffWithinAt
  have hρ := hasBoundedGeometry_cappedCylindricalWeight.isWeight
  exact ⟨ω.continuousOn_floerConformalZerothOrder hρ.continuousOn hρ.pos
    (ω.contDiffOn_uncurry_floerZerothOrder isOpen_cappedDomain hJ₁ (hK₂ 1)
      (hK₂ Complex.I)).continuousOn,
    ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder isOpen_cappedDomain
      hρ.continuousOn hρ.pos hJ₁ (hK₂ 1) (hK₂ Complex.I) (fun z _ ↦ hJ z) (fun z _ ↦ hG z)⟩

namespace CappedDomain

/-- **Capped surfaces converging to a configuration broken at the recentred output end are glued
solutions, for regular pieces.** Under the hypotheses of
`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_cappedLimit`,
with every Hamiltonian `H_r` of period one and `C³` and the neck length `L > 4`, as in the
existence theorem from regular pieces, the structures `J` of class `C¹` on the capped surface, and
essentially bounded coefficients of the linearized operators along `u` and `v`, suppose instead
of uniformly bounded right inverses along the pre-glued maps `w_R = preglueAffineEnd c 1 ∞ x u v R`
that `u` and `v` are regular: the linearized operators
`D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` of `K_c` in the cylindrical metric of the
capped surface and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` of the end data `(J_∞, H'_∞)` have bounded right
inverses.

Let `w_k` be solutions of the Floer equation of `K_c` and `R_k → ∞` gluing parameters converging
to the broken configuration `(u, v)` as in that theorem. Then there are `C₁` and `r > 0` such that
for every `ε > 0` and every large `k` the following holds for some right inverse `Q` of
`D_{w_{R_k}}` of norm at most `C₁`. The class `ξ` of the orthonormal jet of `w_k - w_{R_k}` has
norm at most `ε`, its kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`,
`w_{R_k} + ξ` solves the Floer equation of `K_c` in the orthonormal frame, and `ξ` is the only such
solution of norm at most `r` with that kernel component: `w_k` is eventually a glued solution.

The right inverses along `w_R` are those of `TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedExchange`.
The capped datum is `C³` on the capped surface because the Hamiltonians are, so the continuity of
the zeroth-order term of the linearized operators and of the derivatives `J'` and `G'` of the data
in the target point is derived rather than assumed; so is the regularity of the end structures
`J_∞(t)`, which are `J` far out on the recentred output end
(`TauCeti.Floer.contDiff_uncurry_of_eq_positiveEndChart_inf_add`). This is the
surjectivity counterpart of `TauCeti.SymplecticForm.`
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain_of_regular`. -/
theorem
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r ∈ ({inf, one} : Set Puncture), ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : ∀ r ∈ ({inf, one} : Set Puncture), Periodic (Je r) 1) (hK : IsCompact K)
    (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r ∈ ({inf, one} : Set Puncture), ∀ t, ∀ y ∈ K, ω.Tames (Je r t y))
    {Λ : Puncture → ℝ≥0} (hΛ : ∀ r ∈ ({inf, one} : Set Puncture), LipschitzWith (Λ r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r (hr : r ∈ ({inf, one} : Set Puncture)), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hΛ r hr) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq₁ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2) {x xp y : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H one t) (y t)) t)
    (hyper : Periodic y 1) (hyK : ∀ t, y t ∈ K) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u cappedDomain) (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H one t) (y t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain, ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) ∞ (volume.restrict cappedDomain)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₁ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ)) {CJ : ℝ} {K₀ L₀ M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K₀) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L₀) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {Qu : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      W1p V cappedDomain cappedCylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiffOn ℝ 3 (w k) cappedDomain)
    (hwF : ∀ k, ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (w k) z = 0)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwKy : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart one) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H inf) xp)))
    (hAwy : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H one)
      (fun t ↦ (w k ∘ positiveEndChart one) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H one) y)))
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v)
        l) :
    ∃ C₁ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          W1p V cappedDomain cappedCylindricalWeight p,
        (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧
          ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V cappedDomain cappedCylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight))
              =ᵐ[areaMeasure cappedDomain cappedCylindricalWeight]
            orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
            (√(cappedCylindricalWeight z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
              (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z)).toLinearMap
                ((√(cappedCylindricalWeight z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cappedCylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦
                  cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V cappedDomain cappedCylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
              (√(cappedCylindricalWeight z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
                (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cappedCylindricalWeight η z)).toLinearMap
                  ((√(cappedCylindricalWeight z))⁻¹ •
                      fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cappedCylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦
                    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦
                    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
                      Complex.I) z
                  (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cappedCylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦
                  cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦
                  cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) ξ) →
            η = ξ := by
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedExchange
      ω hHper (fun r ↦ (hH r).of_le (by norm_num)) hL hc₀ hc₁ (hJeper inf (mem_insert _ _))
      hJ₁ hJeq hx hxper (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hvBv hκ₀
      (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
      (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
      (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
      (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
      hM hp.le hpt hQu hQv
  obtain ⟨hGc, hJ'c, hG'c⟩ :=
    continuousOn_floerConformalZerothOrder_and_fderiv_cappedExchange hH hHper hL hJ₁ hJ hG
  -- The end structures of the recentred output end are `J` far out, so they are `C¹` as `J` is.
  have hJinf := contDiff_uncurry_of_eq_positiveEndChart_inf_add (R₁ := max R₁ 1)
    (g := fun t y ↦ (Je inf t y).toLinearMap.toContinuousLinearMap) hJ₁
    (fun _ _ ↦ thricePuncturedSphereReal_subset_cappedDomain
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
        (by linarith [le_max_right R₁ 1]))) fun ζ hζ ↦ congrArg
    (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap) (hJeq ζ ((le_max_left _ _).trans hζ))
  exact ⟨C₁,
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_cappedLimit
      (fun r _ ↦ hH r) (fun r _ ↦ hHper r) (by linarith) hc₀ hc₁ hW hJe hJinf.continuous hJeper hK
      hKW hJet hΛ hnd hJeq hJeq₁ hx hxper hxK hxp hxpper hxpK hy hyper hyK hu huF hv hvp hvF hκ₀
      hux huy hvx hvxp huB hvB hp hpt hJ₁.continuousOn hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L
      hKs hKt hQ hR hw hwF hwK hwKy hAwxp hAwy hwu hdwu hwv hdwv⟩

end CappedDomain

end TauCeti.SymplecticForm
