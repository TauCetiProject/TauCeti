/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Patching
import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The cokernel of the linearized operator along a pre-glued PSS plane

Let `u` be a map of the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end,
read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges exponentially to a one-periodic
orbit `x`, and let `v` be a Floer cylinder breaking off that end at `x`. Gluing the broken plane
`(u, v)` starts from the pre-glued plane `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which
is `u` up to the height `R - 1` of the end and the translate `v(s - 2R, t)` beyond `R + 1`.

If `u` and `v` are regular in the sense that the formal adjoints `D^*_u` and `D^*_v` satisfy
injectivity estimates, the formal adjoint along `w_R` satisfies an injectivity estimate whose
constant does not depend on `R`
(`eventually_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`
in the namespace `TauCeti.Floer.PSSPlane`). This file draws the consequence for the
realization `D_{w_R} : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer operator along `w_R` for
the cylindrical weight of the plane: for every large `R` at which its coefficient field on
conformal jets is essentially bounded, the orthogonal complement of its range is zero
(`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot` in the namespace
`TauCeti.Floer.PSSPlane`). So the cokernel of the linearized operator along the pre-glued plane
vanishes for long necks: the range of `D_{w_R}` is dense, and `D_{w_R}` is onto whenever its range
is closed. This is the linear surjectivity on which the gluing of a Floer cylinder to the end of a
regular PSS plane rests.

The proof applies the vanishing of the cokernel of a PSS plane under an injectivity estimate,
`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_positive_eq_bot`, to `w_R`,
which is `C³` when `u`, `v` and the orbit `x` are (`TauCeti.Floer.PSSPlane.contDiff_preglueEnd`).
It is the plane counterpart of the vanishing of the cokernel along a pair of pants pre-glued at an
end (`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot` in the namespace
`TauCeti.SymplecticForm`). Every PSS plane is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the statement covers the negative plane
as well.

The target is a symplectic vector space. A bound on the norm of a right inverse of `D_{w_R}` that
is uniform in `R`, which the Newton iteration needs, is not treated here.

## Main results

* `eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot`, in the namespace
  `TauCeti.Floer.PSSPlane`: for every long neck, the cokernel of the linearized operator along the
  pre-glued plane vanishes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Filter Function Set MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal Real

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The cokernel along the pre-glued PSS plane vanishes for long necks.** Let `H` be a jointly
`C⁴` period-one Hamiltonian, and let `J` be almost complex structures on the positive PSS plane,
`C³` on the plane times `V`, which beyond the height `r` of the end lift
`φ(s, t) = exp (2π (s + i t))` are a `C²` family `J_e(t)`. Let `x` be a one-periodic orbit of `H`.
Let `u` be a `C³` map of the plane which solves the Floer equation of the perturbation of the plane
on the part `‖z‖ > exp (2π r)` of the end, and let `v` be a `C³` Floer cylinder for `J_e(t)` and
`H(t) dt`, of period one in `t`. Suppose that `u ∘ φ` converges to `x` in `C¹` at the exponential
rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support, where `E_u(η)` is the energy of `η` read in the end
  lift beyond the height `T ≥ 0` as the `(0, 1)`-form `η' = η (φ ·) ∘ (a' + b' J)`, plus the energy
  of `η` on the disc `‖z‖ ≤ exp (2π T)`, and `ρ⁻¹ = 1 + ‖z‖²` is the inverse of the cylindrical
  weight;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²`
  covector fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator along `w_R = preglueEnd x u v R` on conformal jets is essentially bounded, the orthogonal
complement of the range of the realization `D_{w_R} : W^{1,2}(ℂ, V) → L²(ℂ, V)` is zero. -/
theorem eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z y, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u)
    (hF : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)},
          sobolevDensity η z ≤
      C₀ * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)) ∞ (volume.restrict univ) →
      (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)).rangeᗮ = ⊥ := by
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    (hHs.of_le (by norm_num)) hx
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates
    ω hH (hHs.of_le (by norm_num)) (fun z y ↦ (hJ z y).of_le (by norm_num)) hJe hJeq hx hxp
    (hu.of_le (by norm_num)) (fun z _ ↦ (hu.of_le (by norm_num)).contDiffAt) hF
    (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued plane is `C³`, and the perturbation of the plane is `C⁴`.
  have hw : ContDiff ℝ 3 (preglueEnd x u v R) := contDiff_preglueEnd hx₃ hxp hu hv hvp hR1
  exact ω.orthogonal_range_floerConformalSobolevOperator_positive_eq_bot
    (fun z ↦ hJ z _) (fun z ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs 1).contDiffAt)
    (fun z ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I).contDiffAt) hw hM hR

end TauCeti.Floer.PSSPlane
