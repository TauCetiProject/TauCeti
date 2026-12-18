/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Error
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.W1p
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family

/-!
# Gluing a Floer cylinder into the input end of the capped surface

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, on the
capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real coordinates `ℝ × ℝ ≃ ℂ`, with
the cylindrical weight `ρ_c(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²` of the capped surface
(`TauCeti.Floer.cappedCylindricalWeight`). Let `(J, K_s, K_t)` be Floer data on the capped surface
which beyond some height `T₀` of the input end at `1`, read in its positive end chart `φ'_1`, are a
family `J_1(t)` of almost complex structures and the pair-of-pants datum, as the members of that
family are (`TauCeti.Floer.cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one`). Let `u`
solve the Floer equation of these data on the capped surface, converging along the input end to an
orbit `x` of `H_1`, and let `v` be a Floer cylinder breaking off there. Gluing the broken
configuration corrects the pre-glued map `w_R = preglueEnd 1 x u v R` (`TauCeti.Floer.preglueEnd`),
which is `u` up to the height `R - 1` of the input end and the translate `v(s - 2R, t)` beyond
`R + 1`, to an actual solution, by the Newton iteration along a family of approximate solutions
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`) for the metric
`ρ_c (ds² + dt²)`, which has bounded geometry on the capped surface
(`TauCeti.Floer.hasBoundedGeometry_cappedCylindricalWeight`), and `2 < p < ∞`. This file supplies
its inputs, uniformly in `R`, and the resulting gluing theorems.

* **Regularity**: `w_R` is as regular as `u`, `v` and `x` on the whole capped surface
  (`TauCeti.Floer.contDiffOn_preglueEnd_one_cappedDomain`).
* **A bounded `t`-derivative in the metric**: `ρ_c^(-1/2) ∂t w_R` is bounded on the capped surface
  independently of `R` (in the namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_cappedDomain`, from
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Error`).
* **A small defect**: `ρ_c^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` for every
  `p` (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain`).
* **Gluing.** Given right inverses of the linearized operator
  `D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`
  (`TauCeti.SymplecticForm.floerConformalW1pOperator`) of norm at most `C₁` for every large `R`,
  some `ξ ∈ W^{1,p}_0(ℂ ∖ {1})` of norm at most `C' e^{-κ R}` makes `w_R + ξ` a solution of the
  Floer equation in jet form almost everywhere on the capped surface (in the namespace
  `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain`), and for
  `C^ℓ` data, `1 ≤ ℓ ≤ ∞`, a classical `C^ℓ` solution on the capped surface lies within
  `C'' e^{-κ R}` of `w_R` at every point
  (`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain`, in the same
  namespace). These are the counterparts on the capped surface of the gluing theorems at a fixed
  end of the pair of pants,
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` and
  `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`.

The estimates reduce to those of the pair of pants `S = ℂ ∖ {0, 1}`, which the capped surface
contains, missing only the point `0`.

* **The weights.** `ρ_c` is at most the cylindrical weight `ρ` of the pair of pants
  (`TauCeti.Floer.cappedCylindricalWeight_le_cylindricalWeight`), so a bound on the derivative of
  `u` in the metric `ρ_c` bounds it in the metric `ρ`. The two weights agree off the disc
  `|w| < 1/2` (`TauCeti.Floer.cappedCylindricalWeight_eq_cylindricalWeight`), and so beyond the
  height `0` of the input end, where `|w - 1| < 1/2`
  (`TauCeti.Floer.cappedCylindricalWeight_positiveEndChart`). Below the height `R - 1`,
  which contains the disc for `R > 1`, `w_R` is `u` near every point.
* **The defect.** Off the null set `{0}`, the Floer operator of `w_R` is the scaled end error of the
  pair of pants read back from the neck `[R - 1, R + 1] × [0, 1]` of the input end
  (`TauCeti.SymplecticForm.exists_eventually_floerOperator_preglueEnd_ae_eq_inv_smul_indicator`),
  and along the band chart of the capped surface (`TauCeti.Floer.cappedBandChart`) its conformal
  scale `r` satisfies `2π ≤ r √ρ_c ≤ 8π`
  (`TauCeti.Floer.two_pi_le_cappedBandChart_scale_mul_sqrt`,
  `TauCeti.Floer.cappedBandChart_scale_mul_sqrt_le`), which converts the bound on the neck into
  the bound in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` (in the namespace `TauCeti.Floer`,
  `memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_of_cappedDomain`).

**Regular pieces.** The uniformly bounded right inverses hold when `u` and `v` are regular: if
`D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded
right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R` (in the
namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_cappedDomain`). So
gluing a Floer cylinder into the input end of a regular solution on the capped surface gives
classical solutions near the pre-glued maps
(`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain_of_regular`, in the
same namespace), the capped-surface counterpart of
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`.

The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain`:
  its pre-gluing error is `O(e^{-κ R})` in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`.
* `exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain`: given
  uniformly bounded right inverses, it is within `C' e^{-κ R}` of a weak solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain`: for `C^ℓ` data, it
  is within `C' e^{-κ R}` of a classical `C^ℓ` solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain_of_regular`: the same
  when `u` and `v` are regular, without assuming right inverses along the pre-glued maps.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace SymplecticForm

open Floer Real

variable [FiniteDimensional ℝ V] {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ}
  {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **The pre-gluing error of the capped surface pre-glued at its input end, in `Lᵖ` of its
cylindrical metric.** Let `H_1` be a `C²` Hamiltonian of period one, and let `(J, K_s, K_t)` be
Floer data on the capped surface `ℂ ∖ {1}` which beyond the height `T₀` of the input end at `1`, in
its positive end chart `φ'_1`, are a continuous family `J_e(t)` of almost complex structures and the
pair-of-pants datum. Let `u` be `C¹` on the capped surface and solve the Floer equation there, with
`u ∘ φ'_1` converging to a one-periodic orbit `x` of `H_1` in `C¹` at the exponential rate `κ > 0`,
and let `v` be a `C¹` Floer cylinder of period one in `t` for `(J_e, H_1)` converging to `x` at the
same rate as `s → -∞`. Then for every exponent `p` and every large `R` the Floer operator of the
pre-glued map `w_R = preglueEnd 1 x u v R`, measured in the cylindrical metric `ρ_c (ds² + dt²)` of
the capped surface, is exponentially small: `ρ_c^(-1/2) F(w_R)` lies in
`Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` with norm at most `C' e^{-κ R}`. For `p > 2` this space is the target of
the linearized operator on `W^{1,p}_0(ℂ ∖ {1})` of this metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`), in which a Newton iteration measures the
defect of an approximate solution. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain
    (ω : SymplecticForm V) (hH : Periodic (H one) 1) (hHs : ContDiff ℝ 2 (uncurry (H one)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (κ * s))
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R) z) p
          (areaMeasure cappedDomain cappedCylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R) z) p
          (areaMeasure cappedDomain cappedCylindricalWeight)).toReal ≤
          C' * exp (-(κ * R)) := by
  have hH1 : positiveEndHamiltonian H one = H one :=
    positiveEndHamiltonian_of_endSign_eq_one H endSign_one
  -- On `S`, the data beyond the height `T₀` of the input end are the pair-of-pants data.
  have hKS (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (h : T₀ ≤ (positiveEndCoord one z).1) :
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I := by
    rw [← positiveEndChart_endBandCoord one (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz)
      one)]
    exact hK _ (by rwa [endBandCoord_apply])
  -- Off `0`, the Floer operator of `w_R` is the scaled end error read back from the neck.
  obtain ⟨c, hc⟩ := exists_eventually_floerOperator_preglueEnd_ae_eq_inv_smul_indicator ω hH hHs
    hJe hJeq hKS (by rwa [hH1]) hxp (hu.mono thricePuncturedSphereReal_subset_cappedDomain)
    (fun z hz ↦ huF z (thricePuncturedSphereReal_subset_cappedDomain hz)) hv hvp
    (by rwa [hH1]) hκ hux (by rwa [hH1]) hvx (by rwa [hH1])
  refine ⟨(128 * π ^ 2) ^ p.toReal⁻¹ * (c / (2 * π)), ?_⟩
  filter_upwards [hc] with R ⟨hcont, hbd, hae⟩
  -- The capped surface is the pair of pants up to the null set `{0}`.
  have hae' := ae_restrict_of_ae (μ := volume) (s := cappedDomain) <| by
    filter_upwards [(ae_restrict_iff' isOpen_thricePuncturedSphereReal.measurableSet).1 hae,
      ae_mem_thricePuncturedSphereReal] with z h hz using h hz
  obtain ⟨h₁, h₂⟩ :=
    memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_of_cappedDomain hcont hbd hae' p
  exact ⟨h₁, h₂.trans_eq (by ring)⟩

/-! ### Gluing -/

/-- **Gluing a Floer cylinder into the input end of the capped surface, given uniformly bounded
right inverses.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain`,
let the derivatives of `u` in the cylindrical metric `ρ_c (ds² + dt²)` of the capped surface
`ℂ ∖ {1}` and of `v` be bounded. Let `2 < p < ∞`, and let the data satisfy the bounds of the Newton
iteration `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` for the weight
`ρ_c`: `J` is bounded, and the derivatives `J'` of `J` and `G'` of the zeroth-order term
`ρ_c^(-1/2) G` in the target point are bounded and Lipschitz in the target point, uniformly on the
plane. Suppose that for every large `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` along the pre-glued map
`w_R = preglueEnd 1 x u v R` has a right inverse of norm at most `C₁`. Then for every large `R`
there is `ξ ∈ W^{1,p}_0(ℂ ∖ {1})` of norm at most `C' e^{-κ R}` such that `w_R + ξ` solves the
Floer equation in jet form, read in the orthonormal frame of the metric, almost everywhere on the
capped surface. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain
    (ω : SymplecticForm V) (hH : Periodic (H one) 1) (hHs : ContDiff ℝ 2 (uncurry (H one)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)) (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
        W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd one x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V cappedDomain cappedCylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
        (√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
          (J z (preglueEnd one x u v R z +
              continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z)).toLinearMap
            ((√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd one x u v R z +
              continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z) = 0 := by
  -- The `t`-derivative of `w_R` in the metric is bounded uniformly in `R`, and its defect is
  -- `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_cappedDomain hx hxp
      (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
      hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain
      ω hH hHs hJe hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ω.exists_eventually_exists_norm_le_ae_floerConformal_add (Ks := fun _ ↦ Ks)
    (Kt := fun _ ↦ Kt) (G' := fun _ ↦ G') hasBoundedGeometry_cappedCylindricalWeight
    finite_compl_cappedDomain hκ ?_ hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ
    hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueEnd_one_cappedDomain (n := 0) (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 (hu.of_le (by norm_num))).continuousOn

/-- **Gluing a Floer cylinder into the input end of the capped surface gives classical
solutions.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain`, with
`1 ≤ ℓ ≤ ∞`, let moreover `u` and `v` be of class `C^ℓ`, the Hamiltonian `H_1` of class `C^(ℓ+1)`,
and on `(ℂ ∖ {1}) × V` the structures `J` of class `C^ℓ` and the Hamiltonians `K_s`, `K_t` of class
`C^(ℓ+1)`. Suppose that for every large `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` along the pre-glued map
`w_R = preglueEnd 1 x u v R` has a right inverse of norm at most `C₁`. Then for every large `R`
there is a map `w`, of class `C^ℓ` on the capped surface, which solves the Floer equation
`∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0` at every point of the capped surface and lies
within `C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : Periodic (H one) 1)
    (hHs : ContDiff ℝ (ℓ + 1) (uncurry (H one)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (cappedDomain ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
        W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd one x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w cappedDomain ∧
      (∀ z ∈ cappedDomain,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
      ∀ z, ‖w z - preglueEnd one x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  -- The `t`-derivative of `w_R` in the metric is bounded uniformly in `R`, and its defect is
  -- `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_cappedDomain hx hxp
      ((hu.of_le hℓ').differentiableOn one_ne_zero) ((hv.of_le hℓ').differentiable one_ne_zero) hvp
      hκ.le huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain
      ω hH (hHs.of_le (WithTop.coe_le_coe.2 h2)) hJe hJeq hK hx hxp (hu.of_le hℓ') huF
      (hv.of_le hℓ') hvp hvF hκ hux hdux hvx hdvx p
  -- The orbit `x` is as regular as `H_1`, so `w_R` is `C^ℓ` on the capped surface.
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField hHs hx).of_le le_self_add
  refine ω.exists_eventually_exists_floerOperator_eq_zero (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt)
    (G' := fun _ ↦ G') hasBoundedGeometry_cappedCylindricalWeight finite_compl_cappedDomain hℓ hκ
    ?_ hB' hp hpt hCF hJℓ (fun _ ↦ hKsℓ) (fun _ ↦ hKtℓ) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L
    (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact contDiffOn_preglueEnd_one_cappedDomain hxℓ hxp hv hvp hR1 hu

/-- **Gluing a Floer cylinder into the input end of a regular solution on the capped surface.**
Under the hypotheses of `exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain`,
with the end structures `J_1(t)` of class `C¹` and of period one, the data equal to the
pair-of-pants data of the input end beyond a height `T₀ ≥ 2`, and essentially bounded coefficients
of the linearized operators along `u` and `v`, suppose instead of uniformly bounded right inverses
along the pre-glued maps that `u` and `v` are regular: the linearized operators
`D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` of the cylindrical metric of the capped surface
and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses. Then for every large `R` there is a
map `w`, of class `C^ℓ` on the capped surface, which solves the Floer equation at every point of
the capped surface and lies within `C' e^{-κ R}` of the pre-glued map `w_R = preglueEnd 1 x u v R`
at every point of the plane. The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_cappedDomain`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ (ℓ + 1) (uncurry (H one)))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (cappedDomain ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Qu : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      W1p V cappedDomain cappedCylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w cappedDomain ∧
      (∀ z ∈ cappedDomain,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
      ∀ z, ‖w z - preglueEnd one x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hS (z) (hz : z ∈ cappedDomain) (y : V) : cappedDomain ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_cappedDomain.mem_nhds hz) univ_mem
  -- Beyond the height `T₀ ≥ 2` of the input end, the end chart stays in the capped surface, where
  -- `u` solves the Floer equation.
  have hmem {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) : positiveEndChart one ζ ∈ cappedDomain :=
    thricePuncturedSphereReal_subset_cappedDomain
      (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_cappedDomain ω
      hH (hHs.of_le h2) hJe hJep (fun z hz y ↦ (hJℓ.contDiffAt (hS z hz y)).of_le hℓ') hT₀ hJeq
      (fun z hz y ↦ (hKsℓ.contDiffAt (hS z hz y)).of_le h2)
      (fun z hz y ↦ (hKtℓ.contDiffAt (hS z hz y)).of_le h2) hK hx hxp (hu.of_le hℓ')
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J Ks Kt u _).1 (huF _ (hmem hζ))) (hv.of_le hℓ')
      hvp hvF hvBv hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain ω hℓ (hH one)
    hHs hJe.continuous hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ
    hKsℓ hKtℓ hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

end SymplecticForm

end TauCeti
