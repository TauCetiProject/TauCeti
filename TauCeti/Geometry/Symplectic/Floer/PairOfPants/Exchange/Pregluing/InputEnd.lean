/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Cokernel
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The input-exchange family pre-glued at an input end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. The one-dimensional moduli spaces of the family break off Floer cylinders
at all three ends. At the output end, recentred at `c`, the linearized operator along the pre-glued
map is onto for long necks
(`eventually_surjective_floerConformalSobolevOperator_exchangePerturbation_preglueAffineEnd` in the
namespace `TauCeti.SymplecticForm`). This file treats the two input ends.

Let `q ≠ ∞` be an input end. Far out on it, beyond the height `0`, every member of the family is
the pair-of-pants datum, in the positive end chart `φ'_q` of the pair of pants
(`TauCeti.Floer.exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord`). Let `u` solve
the Floer equation of `K_c`, converging along the end `q` to an orbit `x`, and let `v` be a Floer
cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueEnd q x u v R` pre-glued at the
end `q` (`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`.

The energy of a covector field `η` is measured as in the semi-Fredholm estimate of the adjoint
along the input-exchange family: on each input end `p` the `W^{1,2}` energy beyond a height `T` of
`η` read in the positive end chart `φ'_p` (`TauCeti.Floer.covectorPullback`), on the output end
that of `η` read in the shifted recentred chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)`, and on the
truncation `S_T` the `W^{1,2}` energy of `η`. These charts reach out along their ends
(`TauCeti.SymplecticForm.contDiff_and_le_fst_positiveEndCoord_update`), and the chart of the
glued end `q` is `φ'_q`, so the estimate along the pre-glued pair of pants applies with this
energy
(`eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`
in the namespace `TauCeti.SymplecticForm`).

* **The adjoint estimate.** If `u` and `v` are regular in the sense of injectivity estimates for
  their formal adjoints, with constants `C₀` and `Cv`, then for every large gluing parameter `R`
  the formal adjoint along `w_R` satisfies the injectivity estimate with the constant
  `8 (C₀ + 320 π² Cv)`, which does not depend on `R`
  (`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd` in the
  namespace `TauCeti.SymplecticForm`).
* **The cokernel vanishes.** Consequently, for every large `R` at which the coefficient field of
  the realization `D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of `K_c`
  along `w_R` is essentially bounded, the orthogonal complement of its range is zero, by
`eventually_orthogonal_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd_eq_bot`
  in the same namespace: the range of `D_{w_R}` is dense, and `D_{w_R}` is onto whenever its
  range is closed.

The target is a symplectic vector space. The closedness of the range of `D_{w_R}`, and a bound on
a right inverse uniform in `R`, are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {c : ℝ} {q : Puncture}

section Adjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The estimate of the formal adjoint along the input-exchange family pre-glued at an input
end.** For `0 ≤ c ≤ 1`, an input end `q ≠ ∞` and one-periodic jointly `C²` Hamiltonians `H`, let
`J(z, y)` be structures, `C¹` on `S × V`, which beyond the height `R₁` of the end `q` are a `C²`
family of structures `J_q(t)`. Let `x` be a one-periodic orbit of the positive end Hamiltonian
`H'_q`. Let `u` be a map that is `C¹` on `S`, `C²` and a solution of the Floer equation of the
input-exchange datum `TauCeti.Floer.exchangePerturbation H c` beyond `R₁` on the end `q`, and let
`v` be a `C²` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in `t`. Suppose that
`u ∘ φ'_q` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as
`s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in `S`, where `E_u(η)` is the energy of `η` read beyond
  the height `T ≥ 0` in the positive end charts `φ'_p` of the input ends and in the shifted
  recentred chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)` of the output end, as the `(0, 1)`-forms
  `η (φ ·) ∘ (a' + b' J)`, plus the energy of `η` on the truncation `S_T`, and `ρ` is the
  cylindrical weight;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R`, the formal adjoint `D^*_{w_R}` of the linearized Floer
operator of the input-exchange datum along the map `w_R = preglueEnd q x u v R` pre-glued at the
end `q` satisfies the injectivity estimate

`E_{w_R}(η) ≤ 8 (C₀ + 320 π² Cv) ∫ ρ⁻¹ ‖D^*_{w_R} η‖²`

for every `C²` covector field `η` with compact support in `S`. The constant does not depend
on `R`. -/
theorem eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu₂ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      8 * (C₀ + 320 * Real.pi ^ 2 * Cv) * ∫ z, (cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd q x u v R) η z‖ ^ 2 := by
  -- Beyond the height `max R₁ 1` of the end `q`, the family is the pair-of-pants datum.
  have hR₁ (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : R₁ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have hK (z : ℝ × ℝ) (hz : max R₁ 1 ≤ (positiveEndCoord q z).1) :=
    exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord (H := H) hc₀ hc₁ hq
      (zero_lt_one.trans_le ((le_max_right _ _).trans hz))
  have hF' (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
    obtain ⟨hKs, hKt⟩ := hK (positiveEndChart q ζ)
      (by rwa [fst_positiveEndCoord_positiveEndChart])
    rw [← ω.perturbedFDeriv_congr
      (Ks := fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
      (Kt := fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
      u hKs hKt]
    exact hF ζ (hR₁ ζ hζ)
  -- The energy is read in the positive end chart of the glued end `q`.
  exact
    eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates
      ω hH hHs q (fun p ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ p).1)
      (fun p ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ p).2) (update_of_ne hq _ _)
      (R₁ := max R₁ 1) hJ hJe (fun ζ hζ ↦ hJeq ζ (hR₁ ζ hζ))
      (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y 1)
      (fun z hz y ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz y Complex.I)
      (fun z _ hz ↦ hK z hz) hx hxp hu (fun ζ hζ ↦ hu₂ ζ (hR₁ ζ hζ)) hF' hv hvp hvF hκ hux hdux
      hvx hdvx hT hC₀ hCv hest hestv

end Adjoint

section Cokernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The cokernel along the input-exchange family pre-glued at an input end vanishes for long
necks.** Let `H_q` be jointly `C⁴` period-one Hamiltonians, `c ∈ [0, 1]` and `q ≠ ∞` an input end.
Let `J` be a family of almost complex structures on `S = ℂ ∖ {0, 1}`, `C³` on `S × V`, which beyond
the height `R₁` of the end `q` is a `C²` family of structures `J_q(t)`. Let `x` be a one-periodic
orbit of the positive end Hamiltonian `H'_q`. Let `u` be a map that is `C³` on `S` and a solution of
the Floer equation of `K_c = exchangePerturbation H c` beyond `R₁` on the end `q`, and let `v` be a
`C³` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_q`
converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and
that `D^*_u` and `D^*_v` satisfy the injectivity estimates of
`eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd`.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator of `(J, K_c)` along `w_R = preglueEnd q x u v R` on conformal jets is essentially bounded
on `S`, the orthogonal complement of the range of the realization
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` is zero. -/
theorem
  eventually_orthogonal_range_floerConformalSobolevOperator_exchangePerturbation_preglueEnd_eq_bot
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hq : q ≠ inf)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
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
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)) ∞ (volume.restrict thricePuncturedSphereReal) →
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd q x u v R)).rangeᗮ = ⊥ := by
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    ((contDiff_uncurry_positiveEndHamiltonian (hHs q)).of_le (by norm_num)) hx
  -- Beyond the height `max R₁ 1` the end chart stays in `S`, where `u` is `C³`.
  have hR₁ (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : R₁ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have hu₂ (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart q ζ) :=
    (contDiffAt_positiveEndChart_of_contDiffOn hu
      (zero_lt_one.trans_le ((le_max_right _ _).trans hζ))).of_le (by norm_num)
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueEnd ω hH
      (fun p ↦ (hHs p).of_le (by norm_num)) hc₀ hc₁ hq (R₁ := max R₁ 1)
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe (fun ζ hζ ↦ hJeq ζ (hR₁ ζ hζ)) hx hxp
      (hu.of_le (by norm_num)) hu₂ (fun ζ hζ ↦ hF ζ (hR₁ ζ hζ)) (hv.of_le (by norm_num)) hvp hvF
      hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on `S`.
  have hw := contDiffOn_preglueEnd (n := 3) (q := q) hx₃ hxp hu hv hvp hR1
  -- Only the energy on the truncation `S_T` enters, as a bound of the `L²` norm there.
  refine
    ω.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_setIntegral_norm_sq_le
      (C := 8 * (C₀ + 320 * Real.pi ^ 2 * Cv)) (fun z hz ↦ hJ z hz _)
      (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ 1)
      (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ Complex.I)
      (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hM hT
      fun _ hη hηc hηS ↦ ?_
  exact ((setIntegral_norm_sq_le_adjointEnergy
    (update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) _
    (preglueEnd q x u v R) T
    ((continuous_sobolevDensity (hη.of_le one_le_two)).continuousOn.integrableOn_compact
      (isCompact_preimage_truncation T))).trans_eq (adjointEnergy_def _ _ _ _ _ _)).trans
    (hR hη hηc hηS)

end Cokernel

end TauCeti.SymplecticForm
