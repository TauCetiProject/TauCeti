/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Cokernel
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The cokernel of the linearized operator along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder
breaking off that end at `x`. Gluing the broken configuration `(u, v)` starts from the pre-glued
pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`), which is `u` up to the
height `R - 1` of the end `q` and the translate `v(s - 2R, t)` beyond `R + 1`.

If `u` and `v` are regular in the sense that the formal adjoints `D^*_u` and `D^*_v` satisfy
injectivity estimates, the formal adjoint along `w_R` satisfies an injectivity estimate whose
constant does not depend on `R`
(`eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`
in the namespace `TauCeti.SymplecticForm`), with the energy of covector fields read in a family of
end charts which is the positive end chart on the end `q` and reaches out along the other ends,
such as the positive end charts themselves or, for the input-exchange family, the recentred chart
of the output end. This file draws the consequence for the realization
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator along `w_R` for the
cylindrical weight: for every large `R` at which its coefficient field is essentially bounded, the
orthogonal complement of its range is zero
(`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot` in the namespace
`TauCeti.SymplecticForm`).
So the cokernel of the linearized operator along the pre-glued map vanishes for long necks: the
range of `D_{w_R}` is dense, and `D_{w_R}` is onto whenever its range is closed. This is the
linear surjectivity on which the gluing of regular broken pairs of pants rests.

The proof applies the vanishing of the cokernel under an injectivity estimate,
`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot`, to
`w_R`, which is `C³` on `S` when `u`, `v` and the orbit `x` are
(`TauCeti.Floer.contDiffOn_preglueEnd`).

The target is a symplectic vector space. A bound on the norm of a right inverse of `D_{w_R}` that
is uniform in `R`, which the Newton iteration needs, is not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The cokernel along the pre-glued pair of pants vanishes for long necks.** Let `H_q` be
jointly `C³` period-one Hamiltonians, and let `(J, K_s, K_t)` be Floer data on `S = ℂ ∖ {0, 1}`,
with `J` `C³` and `K_s`, `K_t` `C⁴` on `S × V`, which far out on the end `q`, beyond the height
`R₁`, are a `C²` family of structures `J_q(t)` and the pair-of-pants perturbation of `H`. Let `x` be
a one-periodic orbit of the positive end Hamiltonian `H'_q`. Let `u` be a map that is `C³` on `S`
and a solution of the Floer equation beyond `R₁` on the end `q`, and let `v` be a `C³` Floer
cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_q` converges to
`x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in `S`, where `E_u(η)` is the energy of `η` read in a
  family `φ` of `C²` end charts beyond the height `T ≥ 0` as the `(0, 1)`-forms
  `η'_p = η (φ p ·) ∘ (a' + b' J)`, plus the energy of `η` on the truncation `S_T`, and `ρ` is
  the cylindrical weight; here `φ q` is the positive end chart `φ'_q`, and every chart `φ p`
  reaches, at `ζ` with `ζ.1 > 0`, at least the height `ζ.1` of the end `p`, as do the positive end
  charts;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²`
  covector fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator along `w_R = preglueEnd q x u v R` on conformal jets is essentially bounded on `S`, the
orthogonal complement of the range of the realization `D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` is
zero. -/
theorem eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) (q : Puncture) {φ : Puncture → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ p, ContDiff ℝ 2 (φ p))
    (hφe : ∀ p, ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ζ.1 ≤ (positiveEndCoord p (φ p ζ)).1)
    (hφq : φ q = positiveEndChart q)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 4 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 4 (uncurry Kt) (z, y))
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ))) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)) ∞
          (volume.restrict thricePuncturedSphereReal) →
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).rangeᗮ = ⊥ := by
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    (contDiff_uncurry_positiveEndHamiltonian (hHs q)) hx
  -- Beyond the height `max R₁ 1` the end chart stays in `S`, where `u` is `C³`, and the data
  -- are those of the end.
  have hR₁ (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : R₁ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have hu₂ (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart q ζ) :=
    (contDiffAt_positiveEndChart_of_contDiffOn hu
      (zero_lt_one.trans_le ((le_max_right _ _).trans hζ))).of_le (by norm_num)
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates
    ω hH (fun p ↦ (hHs p).of_le (by norm_num)) q hφ hφe hφq (R₁ := max R₁ 1)
    (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe (fun ζ hζ ↦ hJeq ζ (hR₁ ζ hζ))
    (fun z hz y ↦ (hKs z hz y).of_le (by norm_num)) (fun z hz y ↦ (hKt z hz y).of_le (by norm_num))
    (fun z hz hzR ↦ hK z hz ((le_max_left _ _).trans hzR)) hx hxp (hu.of_le (by norm_num)) hu₂
    (fun ζ hζ ↦ hF ζ (hR₁ ζ hζ)) (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv
    hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on `S`.
  have hw := contDiffOn_preglueEnd (n := 3) (q := q) hx₃ hxp hu hv hvp hR1
  have hw₃ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  exact ω.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _) hw₃ hM hT hR

end TauCeti.SymplecticForm
