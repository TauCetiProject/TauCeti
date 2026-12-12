/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Adjoint

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Adjoint
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation
import TauCeti.MeasureTheory.Function.L2Space.InnerSL
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite cokernels of the linearized operator

Let `ρ` be a conformal weight on an open set `U` of the plane `ℂ ≅ ℝ × ℝ`, and let
`D_u : W^{1,2}_0(U, V) → L²(U, V)` be the realization
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`) of the linearized Floer operator along a
map `u` into a finite-dimensional symplectic inner product space `(V, ω)`. The weights in use are
the cylindrical weight `(1 + |w|²)⁻¹` of a PSS plane on the whole plane, the weight
`(1 + |w|²)⁻²` of the round sphere, a plane with a point at infinity, and the cylindrical weight of
a sphere with moving input ends on the plane minus the input punctures.

This file proves Peetre's argument for the finiteness of the cokernel of `D_u`, given the one
estimate that depends on the geometry of the ends: an `L²` bound of cokernel elements by their
`L²` norm on a compact subset `K_b` of `U`. Precisely, suppose that every covector field `η`, `C²`
on `U`, with `D_u^* η = 0` on `U` and `‖η‖²` integrable on `U` satisfies
`∫_U ‖η‖² ≤ A ∫_{K_b} ‖η‖²`. Then the orthogonal complement of the range of `D_u` is
finite-dimensional
(`finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le`, in
the namespace `TauCeti.SymplecticForm`). If instead `∫_U ‖η‖² ≤ 0` for every such `η`, the
orthogonal complement is zero
(`orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos`, in the same
namespace).

* **Cokernel elements are regular.** An element `h ∈ L²(U, V)` orthogonal to the range of `D_u`
  agrees almost everywhere on `U` with a covector field `η`, `C²` on `U`, with `D_u^* η = 0` there
  (`TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero`).
* **Cut-off cokernel elements are bounded in `W^{1,2}`.** For a cutoff `χ` equal to `1` on `K_b`
  and supported in a compact subset `L` of `U`, the estimate of the formal adjoint on compact sets,
  `exists_forall_setIntegral_sobolevDensity_le_mul_setIntegral_floerLinearizationAdjoint_add` in
  the namespace `TauCeti.SymplecticForm`, bounds the weighted `W^{1,2}` norm of `χ η` by a
  constant times `∫_U ‖η‖²`, since `D_u^* (χ η)` only involves the derivative of `χ`, and the
  weight is bounded on `L`.
* **Peetre's argument.** By Rellich's theorem
  (`TauCeti.ConformalSobolev.isCompactOperator_restrictWeightedValue_comp_subtypeL`), the
  restrictions of the cut-off cokernel elements of norm at most `R` to `K_b` form a compact
  family. An infinite-dimensional cokernel would contain a sequence of vectors of norm at most `R`
  at mutual distance at least one, two of which are close on `K_b`, hence everywhere by the
  hypothesis.

The bound `∫_U ‖η‖² ≤ A ∫_{K_b} ‖η‖²` itself follows from an a priori estimate
`∫_U ‖g‖² ≤ A (∫ ρ⁻¹ ‖D_u^* g‖² + ∫_{K_b} ‖g‖²)` on compactly supported covector fields `g`, given
cutoffs `χ_n` equal to `1` where a height function is less than `n`, with `ρ^{-1/2} |dχ_n|`
bounded uniformly and supported where the height is at least `n`
(`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff`, in the namespace
`TauCeti.SymplecticForm`). Applied to `χ_n η`, the estimate bounds `∫_U ‖η‖²` up to the `L²` norm
of `η` where the height is at least `n`, which tends to zero; when `J` is bounded along `u`,
`D_u^* (χ_n η)` only involves `dχ_n` since `D_u^* η = 0`. The same holds with `∫_W` for a
measurable subset `W` of `U` in place of `∫_U` on both sides
(`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff_of_subset`).

**An injectivity estimate on an open set kills the cokernel.** If `U` is connected and
`∫_W ‖g‖² ≤ A ∫ ρ⁻¹ ‖D_u^* g‖²` on a nonempty open subset `W` of `U`, the cut-off argument shows
that every cokernel element vanishes on `W`, and unique continuation for the formal adjoint
(`TauCeti.SymplecticForm.eqOn_zero_of_floerLinearizationAdjoint_eq_zero_of_eqOn_zero`) shows that
it vanishes on `U`: the orthogonal complement of the range of `D_u` is zero
(`orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le`, in the
namespace `TauCeti.SymplecticForm`). The estimate need not control `g` near the ends of `U`.

On the plane minus finitely many points, the cutoffs are those of
`TauCeti.exists_cutoff_puncturedPlaneHeight`, with the height
`|w| + ∑ i 2 / |w - c i|` (`TauCeti.puncturedPlaneHeight`). One more fact shared by the domains
feeds the bound, in the namespace `TauCeti.Floer`.

* **The a priori estimate from the semi-Fredholm estimate.** If `∫_U ‖g‖² ≤ b E + D` for the
  energies `E` on the ends and `D` on a truncation, and the semi-Fredholm estimate of `D_u^*` with
  the weight `k ρ⁻¹` bounds `E + D` by `C (k W + P)`, then `∫_U ‖g‖² ≤ A (W + P)` with
  `A = max 1 b max C 0 max k 1` (`TauCeti.Floer.le_max_mul_max_mul_max_mul_add_of_le`).

**A surjective realization bounds the formal adjoint below.** Conversely to the vanishing of the
cokernel under an injectivity estimate of `D_u^*`, if `D_u` is onto then every `C¹` covector field
`η` with compact support in `U` satisfies `∫ ‖η‖² ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²`
(`exists_integral_norm_sq_le_mul_integral_floerLinearizationAdjoint_of_surjective`, in the
namespace `TauCeti.SymplecticForm`). By the open mapping theorem the field `η♯` dual to `η` is
`D_u x` with `‖x‖ ≤ c ‖η♯‖`. On the jets of test sections `ξ`, which are dense in `W^{1,2}_0`,
pairing with `η♯` is `∫ η(D_u ξ) = ∫ (D_u^* η)(ξ)`, which is the pairing of
`ρ^{-1/2} (D_u^* η)♯` with the weighted value `√ρ ξ`; so `‖η♯‖² ≤ ‖ρ^{-1/2} D_u^* η‖ ‖x‖`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendices B and C, on the formal adjoint, the
  regularity of its weak solutions and the Fredholm property of real Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
  {U : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ V] in
/-- The jets in `W^{1,2}` of the cut-offs `χ η` of cokernel elements are bounded: if the weighted
energy of `χ η` is at most `K ∫_U ‖η‖²`, `η` represents `h ∈ L²(U, V)` and `‖h‖ ≤ r`, then the
class of the jet of `χ η` has norm at most `√(max K 0 r²)`. -/
private theorem norm_toLp_jet_le {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    {h : Lp V 2 (volume.restrict U)}
    {η g : ℝ × ℝ → V →L[ℝ] ℝ} (hηae : (fun z ↦ innerSL ℝ (h z)) =ᵐ[volume.restrict U] η)
    (hg : g ∈ testSection (V →L[ℝ] ℝ) U) {K r : ℝ} (hr : ‖h‖ ≤ r)
    (hK : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U →
      ∫ z in U, (ρ z * ‖g z‖ ^ 2 + ‖fderiv ℝ g z (1, 0)‖ ^ 2 + ‖fderiv ℝ g z (0, 1)‖ ^ 2) ≤
        K * ∫ z in U, ‖η z‖ ^ 2) :
    ‖(memLp_jet hρ hg).toLp (jet ρ g)‖ ≤ √(max K 0 * r ^ 2) := by
  obtain ⟨hηn, hηi⟩ := Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq hηae
  have h1 := sq_norm_le_integral hρ hg (memLp_jet hρ hg).coeFn_toLp
  have h4 : ∫ z in U, ‖η z‖ ^ 2 ≤ r ^ 2 := by
    rw [hηn]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  refine Real.le_sqrt_of_sq_le ((h1.trans (hK hηi)).trans ?_)
  calc K * ∫ z in U, ‖η z‖ ^ 2 ≤ max K 0 * ∫ z in U, ‖η z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (setIntegral_nonneg_of_ae_restrict
          (ae_of_all _ fun z ↦ by positivity))
    _ ≤ max K 0 * r ^ 2 := mul_le_mul_of_nonneg_left h4 (le_max_right _ _)

/-- For `A ≥ 0`, `ε = (A |B| + 1)⁻¹` satisfies `A |B| ε² < 1`. -/
private theorem mul_abs_mul_inv_sq_lt_one {A B : ℝ} (hA : 0 ≤ A) :
    A * |B| * ((A * |B| + 1)⁻¹) ^ 2 < 1 := by
  have hpos : 0 < A * |B| + 1 := by positivity
  have hε1 : (A * |B| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [abs_nonneg B])
  have h1 : A * |B| * (A * |B| + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  calc A * |B| * ((A * |B| + 1)⁻¹) ^ 2 = A * |B| * (A * |B| + 1)⁻¹ * (A * |B| + 1)⁻¹ := by ring
    _ ≤ A * |B| * (A * |B| + 1)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hε1 (by positivity)
    _ < 1 := by linarith

/-- **Two cokernel elements close on `K_b` are close.** Let `η₁`, `η₂` be representatives, `C²` on
the open set `U`, of `h₁, h₂ ∈ L²(U, V)` annihilated by `D_u^*` on `U`, and let the `L²` estimate
of cokernel elements on the set `K_b` hold with constant `A`. If cutoffs `g_i` of `η_i` agree with
them on `K_b` and the `L²` norm of `g₁ - g₂` on `K_b` is at most `B ε²`, then
`‖h₁ - h₂‖² ≤ max A 0 |B| ε²`. -/
private theorem norm_sub_sq_le_of_setIntegral_le (ω : SymplecticForm V) (hU : IsOpen U)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) {Kb : Set (ℝ × ℝ)} (hKb : MeasurableSet Kb) {A : ℝ}
    (hglob : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiffOn ℝ 2 η U →
      (∀ z ∈ U, ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0) →
      IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U →
      ∫ z in U, ‖η z‖ ^ 2 ≤ A * ∫ z in Kb, ‖η z‖ ^ 2)
    {h₁ h₂ : Lp V 2 (volume.restrict U)} {η₁ η₂ g₁ g₂ : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη₁ : ContDiffOn ℝ 2 η₁ U) (hη₂ : ContDiffOn ℝ 2 η₂ U)
    (hae₁ : (fun z ↦ innerSL ℝ (h₁ z)) =ᵐ[volume.restrict U] η₁)
    (hae₂ : (fun z ↦ innerSL ℝ (h₂ z)) =ᵐ[volume.restrict U] η₂)
    (hD₁ : ∀ z ∈ U, ω.floerLinearizationAdjoint
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η₁ z = 0)
    (hD₂ : ∀ z ∈ U, ω.floerLinearizationAdjoint
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η₂ z = 0)
    (hg₁ : ∀ z ∈ Kb, g₁ z = η₁ z) (hg₂ : ∀ z ∈ Kb, g₂ z = η₂ z) {B ε : ℝ}
    (hsmall : ∫ z in Kb, ‖(g₁ - g₂) z‖ ^ 2 ≤ B * ε ^ 2) :
    ‖h₁ - h₂‖ ^ 2 ≤ max A 0 * |B| * ε ^ 2 := by
  -- The difference `h₁ - h₂` is represented by `η₁ - η₂`, annihilated by `D_u^*`.
  have hae : (fun z ↦ innerSL ℝ ((h₁ - h₂) z)) =ᵐ[volume.restrict U] η₁ - η₂ := by
    filter_upwards [Lp.coeFn_sub h₁ h₂, hae₁, hae₂] with z h1 h2 h3
    rw [h1, Pi.sub_apply, map_sub, h2, h3, Pi.sub_apply]
  obtain ⟨hdn, hdi⟩ := Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq hae
  have hdD (z : ℝ × ℝ) (hz : z ∈ U) : ω.floerLinearizationAdjoint
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (η₁ - η₂) z = 0 := by
    have hJu : DifferentiableAt ℝ (fun w ↦ (J w (u w)).toLinearMap.toContinuousLinearMap) z :=
      ((hJ z hz).comp₂ contDiffAt_id (hu z hz)).differentiableAt one_ne_zero
    rw [floerLinearizationAdjoint_sub
      ((hη₁.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz))
      ((hη₂.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)) hJu, hD₁ z hz,
      hD₂ z hz, sub_zero]
  have hKeq : ∫ z in Kb, ‖(g₁ - g₂) z‖ ^ 2 = ∫ z in Kb, ‖(η₁ - η₂) z‖ ^ 2 :=
    setIntegral_congr_fun hKb fun z hz ↦ by simp [hg₁ z hz, hg₂ z hz]
  rw [← hdn]
  calc _ ≤ max A 0 * ∫ z in Kb, ‖(η₁ - η₂) z‖ ^ 2 :=
        (hglob (hη₁.sub hη₂) hdD hdi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (setIntegral_nonneg hKb fun _ _ ↦ sq_nonneg _))
    _ ≤ max A 0 * (|B| * ε ^ 2) := by
        rw [← hKeq]
        exact mul_le_mul_of_nonneg_left (hsmall.trans (mul_le_mul_of_nonneg_right
          (le_abs_self B) (sq_nonneg ε))) (le_max_right _ _)
    _ = max A 0 * |B| * ε ^ 2 := by ring

/-- **The weighted energy of a cut-off cokernel element.** Let `J` be `C¹` and `K_s`, `K_t` be
`C²` along a map `u`, `C¹` on the open set `U`, with `J` compatible along `u` there, let `ρ` be a
weight on `U`, and let `χ` be a `C²` cutoff with values in `[0, 1]` whose support is a compact
subset `L` of `U` and whose derivative has norm at most `M`. Then there is `K` such that for every
covector field `η`, `C²` on `U`, with `D_u^* η = 0` on `U` and `‖η‖²` integrable on `U`, the
weighted `W^{1,2}` energy of `χ η` is at most `K ∫_U ‖η‖²`. -/
private theorem exists_integral_weighted_smul_le (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsWeight U ρ)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ U, ω.Compatible (J z (u z)))
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ01 : ∀ z, χ z ∈ Icc 0 1) {L : Set (ℝ × ℝ)}
    (hL : IsCompact L) (hLU : L ⊆ U) (hχL : tsupport χ ⊆ L) {M : ℝ}
    (hχM : ∀ z, ‖fderiv ℝ χ z‖ ≤ M) :
    ∃ K, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiffOn ℝ 2 η U →
      (∀ z ∈ U, ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0) →
      IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U →
      ∫ z in U, (ρ z * ‖χ z • η z‖ ^ 2 + ‖fderiv ℝ (fun z ↦ χ z • η z) z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (fun z ↦ χ z • η z) z (0, 1)‖ ^ 2) ≤ K * ∫ z in U, ‖η z‖ ^ 2 := by
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap
  have hJu (z : ℝ × ℝ) (hz : z ∈ U) : ContinuousAt (fun w ↦ J' w (u w)) z :=
    ((hJ z hz).comp₂ contDiffAt_id (hu z hz)).continuousAt
  -- The weight and `J` along `u` are bounded on the compact set `L`.
  obtain ⟨Rρ, hRρ⟩ := hL.exists_bound_of_continuousOn (hρ.continuousOn.mono hLU)
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn fun z hz ↦ (hJu z (hLU hz)).continuousWithinAt
  obtain ⟨C', hC', hloc⟩ :=
    ω.exists_forall_setIntegral_sobolevDensity_le_mul_setIntegral_floerLinearizationAdjoint_add hL
      (fun z hz ↦ hJ z (hLU hz)) (fun z hz ↦ hKs z (hLU hz)) (fun z hz ↦ hKt z (hLU hz))
      (fun z hz ↦ hu z (hLU hz)) (fun z hz ↦ hc z (hLU hz))
  set R := max Rρ 0 + 1
  set c := (M * (1 + B)) ^ 2
  refine ⟨R * (C' * (c + 1)), fun η hη hD hηi ↦ ?_⟩
  set g : ℝ × ℝ → V →L[ℝ] ℝ := fun z ↦ χ z • η z
  have hg : ContDiff ℝ 2 g :=
    hη.contDiff_smul_of_tsupport_subset hρ.isOpen hχ.contDiffOn (hχL.trans hLU)
  have hgL : tsupport g ⊆ L := (tsupport_smul_subset_left χ η).trans hχL
  -- The weighted energy of `g` lives on `L`, where the weight is at most `max Rρ 0`.
  have hW : ∫ z in U, (ρ z * ‖g z‖ ^ 2 + ‖fderiv ℝ g z (1, 0)‖ ^ 2 +
      ‖fderiv ℝ g z (0, 1)‖ ^ 2) ≤ R * ∫ z in L, sobolevDensity g z := by
    have hg1 := hg.of_le one_le_two
    have := hg1.continuous_fderiv one_ne_zero
    have := hg1.continuous
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hρ.isOpen.measurableSet hLU
      fun z hz ↦ by
        have hz' : z ∉ tsupport g := fun h ↦ hz.2 (hgL h)
        simp [image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz']]
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (setIntegral_nonneg hL.measurableSet fun z _ ↦ sobolevDensity_nonneg g z))).1 ?_
    have hcont : ContinuousOn (fun z ↦ ρ z * ‖g z‖ ^ 2 + ‖fderiv ℝ g z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ g z (0, 1)‖ ^ 2) L := by
      refine (((hρ.continuousOn.mono hLU).mul ?_).add ?_).add ?_ <;> fun_prop
    rw [ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact hL)
      ((ae_restrict_iff' hL.measurableSet).2 (ae_of_all _ fun z hz ↦
        add_nonneg (add_nonneg (mul_nonneg (hρ.pos z (hLU hz)).le (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)))]
    exact setLIntegral_le_ofReal_mul_setIntegral_sobolevDensity hL (le_max_right _ _)
      (fun z hz ↦ (le_abs_self _).trans ((hRρ z hz).trans (le_max_left _ _))) hg1
  -- Since `D_u^* η = 0`, the adjoint of `χ η` only involves the derivative of `χ`.
  have hpt (z : ℝ × ℝ) (hz : z ∈ L) :
      ‖ω.floerLinearizationAdjoint J' Ks Kt u g z‖ ^ 2 + ‖g z‖ ^ 2 ≤ (c + 1) * ‖η z‖ ^ 2 := by
    have hzU := hLU hz
    have hJd : DifferentiableAt ℝ (fun w ↦ J' w (u w)) z :=
      ((hJ z hzU).comp₂ contDiffAt_id (hu z hzU)).differentiableAt one_ne_zero
    have hle := ω.norm_floerLinearizationAdjoint_fun_smul_le_of_eq_zero (Ks := Ks) (Kt := Kt)
      ((hχ.differentiable two_ne_zero) z)
      ((hη.differentiableOn two_ne_zero).differentiableAt (hρ.isOpen.mem_nhds hzU)) hJd (hD z hzU)
    have hle' : ‖ω.floerLinearizationAdjoint J' Ks Kt u g z‖ ≤ M * (1 + B) * ‖η z‖ :=
      hle.trans (by gcongr; exacts [(norm_nonneg _).trans (hχM z), hχM z, hB z hz])
    have hgη : ‖g z‖ ≤ ‖η z‖ := by
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hle' 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hgη 2
    calc _ ≤ (M * (1 + B) * ‖η z‖) ^ 2 + ‖η z‖ ^ 2 := add_le_add h1 h2
      _ = (c + 1) * ‖η z‖ ^ 2 := by ring
  have hT : ∫ z in L, (‖ω.floerLinearizationAdjoint J' Ks Kt u g z‖ ^ 2 + ‖g z‖ ^ 2) ≤
      (c + 1) * ∫ z in U, ‖η z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (ae_of_all _ fun z ↦ by positivity)
      ((hηi.mono_set hLU).const_mul _) ((ae_restrict_iff' hL.measurableSet).2
        (ae_of_all _ hpt))).trans ?_
    exact setIntegral_mono_set (hηi.const_mul _) (ae_of_all _ fun z ↦ by positivity)
      (ae_of_all _ hLU)
  calc _ ≤ R * ∫ z in L, sobolevDensity g z := hW
    _ ≤ R * (C' * ∫ z in L, (‖ω.floerLinearizationAdjoint J' Ks Kt u g z‖ ^ 2 + ‖g z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hloc hg hgL) (by positivity)
    _ ≤ R * (C' * ((c + 1) * ∫ z in U, ‖η z‖ ^ 2)) := by gcongr
    _ = R * (C' * (c + 1)) * ∫ z in U, ‖η z‖ ^ 2 := by ring

/-- **A cutoff of a compact set and the weighted energy of cut-off cokernel elements.** Under the
hypotheses of `exists_integral_weighted_smul_le`, for every compact subset `K_b` of `U` there are
a `C²` cutoff `χ` with values in `[0, 1]`, equal to `1` on `K_b`, with compact support in `U`, and
a constant `K` such that for every covector field `η`, `C²` on `U`, with `D_u^* η = 0` on `U` and
`‖η‖²` integrable on `U`, the weighted `W^{1,2}` energy of `χ η` is at most `K ∫_U ‖η‖²`. -/
private theorem exists_cutoff_integral_weighted_smul_le (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsWeight U ρ)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ U, ω.Compatible (J z (u z))) {Kb : Set (ℝ × ℝ)} (hKb : IsCompact Kb)
    (hKbU : Kb ⊆ U) :
    ∃ (χ : ℝ × ℝ → ℝ) (K : ℝ), ContDiff ℝ 2 χ ∧ (∀ z ∈ Kb, χ z = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiffOn ℝ 2 η U →
        (∀ z ∈ U, ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0) →
        IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U →
        ∫ z in U, (ρ z * ‖χ z • η z‖ ^ 2 + ‖fderiv ℝ (fun z ↦ χ z • η z) z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (fun z ↦ χ z • η z) z (0, 1)‖ ^ 2) ≤ K * ∫ z in U, ‖η z‖ ^ 2 := by
  obtain ⟨χ, hχs, hχr, hχ1, hχc, hχU⟩ := hKb.exists_contDiff_cutoff hρ.isOpen hKbU
  have hχ2 : ContDiff ℝ 2 χ := hχs.of_le (by simp)
  obtain ⟨M, hM⟩ := (hχs.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hχc.fderiv ℝ).norm
  obtain ⟨K, hK⟩ := exists_integral_weighted_smul_le ω hρ hJ hKs hKt hu hc hχ2
    (fun z ↦ hχr (mem_range_self z)) hχc.isCompact hχU subset_rfl (M := M)
    fun z ↦ hM ⟨z, rfl⟩
  exact ⟨χ, K, hχ2, fun z hz ↦ interior_subset (hχ1 hz), hχc, hχU, hK⟩

/-- **Peetre's argument for the cokernel of the linearized operator.** Let `ρ` be a conformal
weight on an open set `U` of the plane, let `J` be `C³` and `K_s`, `K_t` be `C⁴` at the points
`(z, u z)` along a map `u` that is `C³` on `U`, with `J` compatible along `u` on `U`, and let the
coefficient field of `D_u` on conformal jets be essentially bounded on `U`. Suppose that every
covector field `η`, `C²` on `U`, with `D_u^* η = 0` on `U` and `‖η‖²` integrable on `U` satisfies
`∫_U ‖η‖² ≤ A ∫_{K_b} ‖η‖²` for a compact subset `K_b` of `U`. Then the orthogonal complement of
the range of the realization `D_u : W^{1,2}_0(U, V) → L²(U, V)` is finite-dimensional. -/
theorem finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le
    (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 3 u z)
    (hc : ∀ z ∈ U, ω.Compatible (J z (u z)))
    (hM : MemLp (ω.floerConformalJetCoeff ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict U))
    {A : ℝ} {Kb : Set (ℝ × ℝ)} (hKb : IsCompact Kb) (hKbU : Kb ⊆ U)
    (hglob : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiffOn ℝ 2 η U →
      (∀ z ∈ U, ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0) →
      IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U →
      ∫ z in U, ‖η z‖ ^ 2 ≤ A * ∫ z in Kb, ‖η z‖ ^ 2) :
    FiniteDimensional ℝ (ω.floerConformalSobolevOperator U ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ := by
  have hJ1 (z : ℝ × ℝ) (hz : z ∈ U) := (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu1 (z : ℝ × ℝ) (hz : z ∈ U) := (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- The constants: the cutoff, the weighted energy of cut-off cokernel elements, and the compact
  -- restriction to `Kb`.
  obtain ⟨χ, K, hχ2, hχ1, hχc, hχU, hK⟩ := exists_cutoff_integral_weighted_smul_le ω hρ hJ1
    (fun z hz ↦ (hKs z hz).of_le (by norm_num)) (fun z hz ↦ (hKt z hz).of_le (by norm_num))
    hu1 hc hKb hKbU
  obtain ⟨B', hB'⟩ :=
    exists_setIntegral_norm_sq_le_mul_norm_restrictWeightedValue_sq (V := V →L[ℝ] ℝ) hρ hKb hKbU
  have hcpt := isCompactOperator_restrictWeightedValue_comp_subtypeL (V := V →L[ℝ] ℝ) hρ hKb hKbU
  -- An infinite-dimensional cokernel contains vectors of norm at most `Rr` at mutual distance ≥ 1.
  by_contra hfin
  obtain ⟨Rr, f, -, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub hfin
  choose η hηs hηae hηD using fun k ↦
    ω.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u := u) hρ hJ
      (fun z _ ↦ (J z (u z)).toContinuousLinearMap_mul_self) hKs hKt hu hM (f k).property
  -- The jets of their cut-offs are bounded in `W^{1,2}`.
  set g : ℕ → ℝ × ℝ → V →L[ℝ] ℝ := fun k z ↦ χ z • η k z
  have hg (k : ℕ) : ContDiff ℝ 2 (g k) :=
    (hηs k).contDiff_smul_of_tsupport_subset hρ.isOpen hχ2.contDiffOn hχU
  have hgT (k : ℕ) : g k ∈ testSection (V →L[ℝ] ℝ) U :=
    mem_testSection_iff.2 ⟨hg k, hχc.smul_right, (tsupport_smul_subset_left _ _).trans hχU⟩
  set x : ℕ → H1 (V →L[ℝ] ℝ) U ρ := fun k ↦ ⟨(memLp_jet hρ (hgT k)).toLp (jet ρ (g k)),
    jetSubmodule_le_H1 (toLp_jet_mem_jetSubmodule hρ (hgT k))⟩
  have hxb (k : ℕ) : ‖x k‖ ≤ √(max K 0 * Rr ^ 2) := by
    rw [← Submodule.norm_coe]
    exact norm_toLp_jet_le hρ (hηae k) (hgT k) (by rw [Submodule.norm_coe]; exact hfR k)
      (hK (hηs k) (hηD k))
  -- By Rellich's theorem two of them are close on `Kb`, hence close everywhere.
  obtain ⟨k, l, hkl, hdist⟩ := hcpt.exists_dist_lt_of_norm_le hxb
    (by positivity : 0 < (max A 0 * |B'| + 1)⁻¹)
  rw [dist_eq_norm, ← map_sub] at hdist
  have hjet := toLp_jet_sub_ae_eq hρ (hgT k) (hgT l)
  have hgη (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Kb) : g k z = η k z := by
    simp [g, hχ1 z hz]
  have hle := norm_sub_sq_le_of_setIntegral_le ω hρ.isOpen hJ1 hu1 hKb.measurableSet
    hglob (hηs k) (hηs l) (hηae k) (hηae l) (hηD k) (hηD l) (hgη k) (hgη l)
    (B := |B'|) ((hB' ((hg k).continuous.sub (hg l).continuous).continuousOn hjet).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self B') (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2) (abs_nonneg _))))
  rw [← Submodule.coe_sub, Submodule.norm_coe, abs_abs] at hle
  have := hsep hkl.ne
  nlinarith [mul_abs_mul_inv_sq_lt_one (B := B') (le_max_right A 0)]

/-- **A global bound with no compact term kills the cokernel.** Let `ρ` be a conformal weight on an
open set `U` of the plane, let `J` be `C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along
a map `u` that is `C³` on `U`, and let the coefficient field of `D_u` on conformal jets be
essentially bounded on `U`. Suppose that every covector field `η`, `C²` on `U`, with `D_u^* η = 0`
on `U` and `‖η‖²` integrable on `U` satisfies `∫_U ‖η‖² ≤ 0`. Then the orthogonal complement of the
range of the realization `D_u : W^{1,2}_0(U, V) → L²(U, V)` is zero. -/
theorem orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos
    (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict U))
    (hglob : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiffOn ℝ 2 η U →
      (∀ z ∈ U, ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0) →
      IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U → ∫ z in U, ‖η z‖ ^ 2 ≤ 0) :
    (ω.floerConformalSobolevOperator U ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
  -- The cokernel element `h` is a `C²` covector field `η` annihilated by `D_u^*`.
  obtain ⟨η, hη, hηae, hD⟩ :=
    ω.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u := u) hρ hJ
      (fun z _ ↦ (J z (u z)).toContinuousLinearMap_mul_self) hKs hKt hu hM hh
  have hnorm : (fun z ↦ ‖h z‖ ^ 2) =ᵐ[volume.restrict U] fun z ↦ ‖η z‖ ^ 2 :=
    hηae.mono fun z hz ↦ by simp only [← hz, innerSL_apply_norm]
  obtain ⟨-, hηi⟩ := Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq hηae
  have hzero : (fun z ↦ ‖η z‖ ^ 2) =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) hηi).1
      (le_antisymm (hglob hη hD hηi) (integral_nonneg fun z ↦ by positivity))
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [hnorm, hzero] with z hz hz0
  simpa using hz.trans hz0

/-! ### Cokernel elements are controlled on a compact set, from cutoffs -/

/-- **The weighted adjoint of a cut-off cokernel element, pointwise.** Let `J` be `C¹` along a map
`u` that is `C¹` on `U`, with `‖J(z, u z)‖ ≤ B` there, let `η` be `C¹` on `U` with `D_u^* η = 0`
there, and let `χ` be a `C¹` cutoff supported in `U` with `ρ^{-1/2} |dχ| ≤ M` on `S ∩ U` and
`dχ = 0` on `U \ S`. Then `ρ⁻¹ ‖D_u^* (χ η)‖² ≤ M² (1 + B)² ‖η‖²` on `S ∩ U`, and the left side
vanishes off `S ∩ U`. -/
private theorem inv_mul_norm_floerLinearizationAdjoint_smul_sq_le (ω : SymplecticForm V)
    (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} (hρ : ∀ z ∈ U, 0 < ρ z)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) {B : ℝ}
    (hB : ∀ z ∈ U, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiffOn ℝ 1 η U)
    (hD : ∀ z ∈ U, ω.floerLinearizationAdjoint
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U) {S : Set (ℝ × ℝ)} {M : ℝ}
    (hχd : ∀ z ∈ U, (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤ S.indicator (fun _ ↦ M) z) (z : ℝ × ℝ) :
    (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (fun z ↦ χ z • η z) z‖ ^ 2 ≤
      M ^ 2 * (1 + B) ^ 2 * S.indicator (U.indicator fun z ↦ ‖η z‖ ^ 2) z := by
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap
  set D := ‖ω.floerLinearizationAdjoint J' Ks Kt u (fun z ↦ χ z • η z) z‖ with hDdef
  have hR0 : 0 ≤ M ^ 2 * (1 + B) ^ 2 * S.indicator (U.indicator fun z ↦ ‖η z‖ ^ 2) z :=
    mul_nonneg (by positivity)
      (indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _) _)
  by_cases hz : z ∈ U
  · have hJd : DifferentiableAt ℝ (fun w ↦ J' w (u w)) z :=
      ((hJ z hz).comp₂ contDiffAt_id (hu z hz)).differentiableAt one_ne_zero
    have hle := ω.norm_floerLinearizationAdjoint_fun_smul_le_of_eq_zero (Ks := Ks) (Kt := Kt)
      ((hχ.differentiable one_ne_zero) z)
      ((hη.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)) hJd (hD z hz)
    set s := (√(ρ z))⁻¹
    have hs0 : 0 ≤ s := by positivity
    have hs : (ρ z)⁻¹ = s ^ 2 := by rw [inv_pow, Real.sq_sqrt (hρ z hz).le]
    have hB1 : 0 ≤ 1 + B := by
      linarith [hB z hz, norm_nonneg (J z (u z)).toLinearMap.toContinuousLinearMap]
    -- `s ‖D_u^* (χ η)‖ ≤ s ‖dχ‖ (1 + B) ‖η‖`.
    have h1 : s * D ≤ s * ‖fderiv ℝ χ z‖ * ((1 + B) * ‖η z‖) :=
      calc s * D ≤ s * (‖fderiv ℝ χ z‖ * (1 + ‖J' z (u z)‖) * ‖η z‖) :=
            mul_le_mul_of_nonneg_left hle hs0
        _ ≤ s * (‖fderiv ℝ χ z‖ * (1 + B) * ‖η z‖) := by
            gcongr
            exact hB z hz
        _ = _ := by ring
    have h2 := hχd z hz
    have hsD : 0 ≤ s * D := by positivity
    rw [hs, show s ^ 2 * D ^ 2 = (s * D) ^ 2 by ring]
    by_cases hn : z ∈ S
    · rw [indicator_of_mem hn, indicator_of_mem hz]
      rw [indicator_of_mem hn] at h2
      have h3 : s * D ≤ M * ((1 + B) * ‖η z‖) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      calc (s * D) ^ 2 ≤ (M * ((1 + B) * ‖η z‖)) ^ 2 := pow_le_pow_left₀ hsD h3 2
        _ = _ := by ring
    · rw [indicator_of_notMem hn] at h2
      have h0 : s * ‖fderiv ℝ χ z‖ = 0 := le_antisymm h2 (by positivity)
      rw [h0, zero_mul] at h1
      rw [le_antisymm h1 hsD]
      simpa using hR0
  · have hz' : z ∉ tsupport fun z ↦ χ z • η z :=
      fun h ↦ hz (hχU (tsupport_smul_subset_left χ η h))
    rw [hDdef, floerLinearizationAdjoint_of_notMem_tsupport hz', norm_zero]
    simpa using hR0

/-- **The weighted adjoint of a cut-off cokernel element, integrated.** Under the hypotheses of
`inv_mul_norm_floerLinearizationAdjoint_smul_sq_le`, for a measurable set `S`,
`∫ ρ⁻¹ ‖D_u^* (χ η)‖² ≤ M² (1 + B)² ∫_S ‖η‖²`, the integral on the right over the points of `S` in
`U`, when `‖η‖²` is integrable on `U`. -/
private theorem integral_inv_mul_norm_floerLinearizationAdjoint_smul_sq_le (ω : SymplecticForm V)
    (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} (hρ : ∀ z ∈ U, 0 < ρ z)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) {B : ℝ}
    (hB : ∀ z ∈ U, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiffOn ℝ 1 η U)
    (hD : ∀ z ∈ U, ω.floerLinearizationAdjoint
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0)
    (hηi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {M : ℝ}
    (hχd : ∀ z ∈ U, (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤ S.indicator (fun _ ↦ M) z) :
    ∫ z, (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (fun z ↦ χ z • η z) z‖ ^ 2 ≤
      M ^ 2 * (1 + B) ^ 2 * ∫ z in S, U.indicator (fun z ↦ ‖η z‖ ^ 2) z := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun z ↦ ?_)
    (((hηi.integrable_indicator hU.measurableSet).indicator hS).const_mul _)
    (ae_of_all _ fun z ↦ inv_mul_norm_floerLinearizationAdjoint_smul_sq_le ω hU hρ hJ hu hB hη hD
      hχ hχU hχd z)).trans_eq ?_
  · by_cases hz : z ∈ U
    · have := hρ z hz
      positivity
    · rw [floerLinearizationAdjoint_of_notMem_tsupport
        fun h ↦ hz (hχU (tsupport_smul_subset_left χ η h)), norm_zero]
      simp
  · rw [integral_const_mul, integral_indicator hS]

omit [FiniteDimensional ℝ V] in
/-- Where a cutoff `χ` is `1` at the points of `U` of height less than `n`, `∫_U ‖η‖²` is at most
`∫_U ‖χ η‖²` plus the `L²` norm of `η` at the points of `U` of height at least `n`. -/
private theorem setIntegral_norm_sq_le_setIntegral_norm_smul_sq_add {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hUm : MeasurableSet U) (hηi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U) {χ : ℝ × ℝ → ℝ}
    (hgi : Integrable fun z ↦ ‖χ z • η z‖ ^ 2) {h : ℝ × ℝ → ℝ} (hh : Measurable h) {n : ℝ}
    (hχ1 : ∀ z ∈ U, h z < n → χ z = 1) :
    ∫ z in U, ‖η z‖ ^ 2 ≤
      (∫ z in U, ‖χ z • η z‖ ^ 2) + ∫ z in {z | n ≤ h z}, U.indicator (fun z ↦ ‖η z‖ ^ 2) z := by
  set F := U.indicator fun z ↦ ‖η z‖ ^ 2
  have hHn : MeasurableSet {z | n ≤ h z} := measurableSet_le measurable_const hh
  have hind : Integrable ({z | n ≤ h z}.indicator F) :=
    (hηi.integrable_indicator hUm).indicator hHn
  have hF0 (z : ℝ × ℝ) : 0 ≤ F z := indicator_nonneg (fun z _ ↦ sq_nonneg ‖η z‖) z
  calc ∫ z in U, ‖η z‖ ^ 2 ≤ ∫ z in U, (‖χ z • η z‖ ^ 2 + {z | n ≤ h z}.indicator F z) := by
        refine setIntegral_mono_on hηi (hgi.integrableOn.add hind.integrableOn) hUm
          fun z hz ↦ ?_
        by_cases hν : n ≤ h z
        · have hFz : F z = ‖η z‖ ^ 2 := indicator_of_mem hz _
          rw [indicator_of_mem (s := {z | n ≤ h z}) hν, hFz]
          linarith [sq_nonneg ‖χ z • η z‖]
        · simp only [hχ1 z hz (not_le.1 hν), one_smul]
          linarith [indicator_nonneg (fun z (_ : z ∈ {z | n ≤ h z}) ↦ hF0 z) z]
    _ = (∫ z in U, ‖χ z • η z‖ ^ 2) + ∫ z in U, {z | n ≤ h z}.indicator F z :=
        integral_add hgi.integrableOn hind.integrableOn
    _ ≤ _ := by
        gcongr
        exact (setIntegral_le_integral hind (ae_of_all _ (indicator_nonneg fun z _ ↦
          hF0 z))).trans_eq (integral_indicator hHn)

/-- **Cokernel elements are controlled on a subset, from cutoffs.** Let `ρ` be positive on an
open set `U` of the plane, let `J` be `C¹` along a map `u` that is `C¹` on `U`, with
`‖J(z, u z)‖ ≤ B` there, and let `h` be a measurable height on the plane, bounded above on a
measurable subset `K_b` of `U`. Suppose that for every large `n` there is a `C²` cutoff `χ` with
compact support in `U`, equal to `1` at the points of `U` of height less than `n`, with
`ρ^{-1/2} |dχ| ≤ M` at the points of `U` of height at least `n` and `dχ = 0` at the other points
of `U`. Suppose also, for a measurable subset `W` of `U`, the a priori estimate
`∫_W ‖g‖² ≤ A (∫ ρ⁻¹ ‖D_u^* g‖² + ∫_{K_b} ‖g‖²)`, with `A ≥ 0`, for every `C²` covector field
`g` with compact support in `U`. Then every covector field `η`, `C²` on `U`, with `D_u^* η = 0` on
`U` and `‖η‖²` integrable on `U`, satisfies `∫_W ‖η‖² ≤ A ∫_{K_b} ‖η‖²`.

The estimate is applied to the cut-off fields `χ_n η`; the terms coming from the cutoff are
controlled by the `L²` norm of `η` where the height is at least `n`, which tends to zero. For
`W = U` this is `setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff`; for
`K_b = ∅` it says that `η` vanishes on `W`. -/
theorem setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff_of_subset
    (ω : SymplecticForm V) (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} (hρ : ∀ z ∈ U, 0 < ρ z)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) {B : ℝ}
    (hB : ∀ z ∈ U, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {h : ℝ × ℝ → ℝ} (hh : Measurable h) {M : ℝ}
    (hcut : ∀ᶠ n : ℕ in atTop, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ z ∈ U, h z < n → χ z = 1) ∧
      ∀ z ∈ U, (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤ {z | (n : ℝ) ≤ h z}.indicator (fun _ ↦ M) z)
    {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) (hWU : W ⊆ U)
    {Kb : Set (ℝ × ℝ)} (hKb : MeasurableSet Kb) (hKbU : Kb ⊆ U) {N : ℝ}
    (hN : ∀ z ∈ Kb, h z ≤ N) {A : ℝ} (hA : 0 ≤ A)
    (hest : ∀ ⦃g : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ z in W, ‖g z‖ ^ 2 ≤ A * ((∫ z, (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) +
          ∫ z in Kb, ‖g z‖ ^ 2))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiffOn ℝ 2 η U)
    (hD : ∀ z ∈ U, ω.floerLinearizationAdjoint
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0)
    (hηi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U) :
    ∫ z in W, ‖η z‖ ^ 2 ≤ A * ∫ z in Kb, ‖η z‖ ^ 2 := by
  have hUm : MeasurableSet U := hU.measurableSet
  -- The tails of `‖η‖²` on `U` and on `W` where the height is at least `n`.
  set F := U.indicator fun z ↦ ‖η z‖ ^ 2 with hF
  set FW := W.indicator fun z ↦ ‖η z‖ ^ 2 with hFW
  set tail : ℕ → ℝ := fun n ↦ ∫ z in {z | (n : ℝ) ≤ h z}, F z with htail_def
  set tailW : ℕ → ℝ := fun n ↦ ∫ z in {z | (n : ℝ) ≤ h z}, FW z with htailW_def
  have htail : Tendsto tail atTop (𝓝 0) :=
    (tendsto_setIntegral_setOf_le (hηi.integrable_indicator hUm) hh).comp
      tendsto_natCast_atTop_atTop
  have htailW : Tendsto tailW atTop (𝓝 0) :=
    (tendsto_setIntegral_setOf_le ((hηi.mono_set hWU).integrable_indicator hW) hh).comp
      tendsto_natCast_atTop_atTop
  set P := ∫ z in Kb, ‖η z‖ ^ 2
  set c₀ := M ^ 2 * (1 + B) ^ 2 with hc₀
  -- For every large `n`, the estimate of `χ_n η` bounds `∫_W ‖η‖²` by
  -- `A (c₀ tail_n + P) + tailW_n`; letting `n → ∞` gives the claim.
  have hlim : Tendsto (fun n ↦ A * (c₀ * tail n + P) + tailW n) atTop (𝓝 (A * P)) := by
    simpa using (((htail.const_mul c₀).add_const P).const_mul A).add htailW
  refine ge_of_tendsto hlim ?_
  filter_upwards [hcut, eventually_gt_atTop ⌈N⌉₊] with n ⟨χ, hχs, hχc, hχU, hχ1, hχd⟩ hn
  have hNn : N < n := (Nat.le_ceil N).trans_lt (by exact_mod_cast hn)
  set g : ℝ × ℝ → V →L[ℝ] ℝ := fun z ↦ χ z • η z
  have hg : ContDiff ℝ 2 g := hη.contDiff_smul_of_tsupport_subset hU hχs.contDiffOn hχU
  have hgU : tsupport g ⊆ U := (tsupport_smul_subset_left χ η).trans hχU
  -- On `K_b` the cutoff is `1`.
  have hP : ∫ z in Kb, ‖g z‖ ^ 2 = P :=
    setIntegral_congr_fun hKb fun z hz ↦ by
      simp only [g, hχ1 z (hKbU hz) ((hN z hz).trans_lt hNn), one_smul]
  have hest' := hest hg hχc.smul_right hgU
  rw [hP] at hest'
  -- The cutoff costs at most `c₀ tail_n` in the weighted norm of the adjoint.
  have hHn : MeasurableSet {z | (n : ℝ) ≤ h z} := measurableSet_le measurable_const hh
  have hWc := integral_inv_mul_norm_floerLinearizationAdjoint_smul_sq_le ω hU hρ hJ hu hB
    (hη.of_le one_le_two) hD hηi (hχs.of_le one_le_two) hχU hHn hχd
  -- `∫_W ‖η‖² ≤ ∫_W ‖g‖² + tailW_n`, since `g = η` at the points of `W` of height less than `n`.
  have hgi : Integrable fun z ↦ ‖g z‖ ^ 2 := (memLp_two_iff_integrable_sq_norm
    hg.continuous.aestronglyMeasurable).1 (hg.continuous.memLp_of_hasCompactSupport hχc.smul_right)
  have hηg := setIntegral_norm_sq_le_setIntegral_norm_smul_sq_add hW (hηi.mono_set hWU) hgi hh
    fun z hz ↦ hχ1 z (hWU hz)
  -- Name the bounds through the defining equations of `c₀`, `F`, `FW`, `tail` and `tailW`.
  have htn : tail n = ∫ z in {z | (n : ℝ) ≤ h z}, F z := by rw [htail_def]
  have htWn : tailW n = ∫ z in {z | (n : ℝ) ≤ h z}, FW z := by rw [htailW_def]
  rw [← hc₀, ← hF, ← htn] at hWc
  rw [← hFW, ← htWn] at hηg
  nlinarith [mul_le_mul_of_nonneg_left hWc hA]

/-- **Cokernel elements are controlled on a compact set, from cutoffs.** Let `ρ` be positive on an
open set `U` of the plane, let `J` be `C¹` along a map `u` that is `C¹` on `U`, with
`‖J(z, u z)‖ ≤ B` there, and let `h` be a measurable height on the plane, bounded above on a
measurable subset `K_b` of `U`. Suppose that for every large `n` there is a `C²` cutoff `χ` with
compact support in `U`, equal to `1` at the points of `U` of height less than `n`, with
`ρ^{-1/2} |dχ| ≤ M` at the points of `U` of height at least `n` and `dχ = 0` at the other points
of `U`. Suppose also the a priori estimate
`∫_U ‖g‖² ≤ A (∫ ρ⁻¹ ‖D_u^* g‖² + ∫_{K_b} ‖g‖²)`, with `A ≥ 0`, for every `C²` covector field
`g` with compact support in `U`. Then every covector field `η`, `C²` on `U`, with `D_u^* η = 0` on
`U` and `‖η‖²` integrable on `U`, satisfies `∫_U ‖η‖² ≤ A ∫_{K_b} ‖η‖²`.

This is the hypothesis of
`finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le` for
a compact `K_b`, and the case `W = U` of
`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff_of_subset`. -/
theorem setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff
    (ω : SymplecticForm V) (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} (hρ : ∀ z ∈ U, 0 < ρ z)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) {B : ℝ}
    (hB : ∀ z ∈ U, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {h : ℝ × ℝ → ℝ} (hh : Measurable h) {M : ℝ}
    (hcut : ∀ᶠ n : ℕ in atTop, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ z ∈ U, h z < n → χ z = 1) ∧
      ∀ z ∈ U, (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤ {z | (n : ℝ) ≤ h z}.indicator (fun _ ↦ M) z)
    {Kb : Set (ℝ × ℝ)} (hKb : MeasurableSet Kb) (hKbU : Kb ⊆ U) {N : ℝ}
    (hN : ∀ z ∈ Kb, h z ≤ N) {A : ℝ} (hA : 0 ≤ A)
    (hest : ∀ ⦃g : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ z in U, ‖g z‖ ^ 2 ≤ A * ((∫ z, (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) +
          ∫ z in Kb, ‖g z‖ ^ 2))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiffOn ℝ 2 η U)
    (hD : ∀ z ∈ U, ω.floerLinearizationAdjoint
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z = 0)
    (hηi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) U) :
    ∫ z in U, ‖η z‖ ^ 2 ≤ A * ∫ z in Kb, ‖η z‖ ^ 2 :=
  ω.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff_of_subset hU hρ hJ hu
    hB hh hcut hU.measurableSet subset_rfl hKb hKbU hN hA hest hη hD hηi

/-- **An injectivity estimate on an open set kills the cokernel.** Let `ρ` be a conformal weight on
a connected open set `U` of the plane, let `J` be `C³` and `K_s`, `K_t` be `C⁴` at the points
`(z, u z)` along a map `u` that is `C³` on `U`, and let the coefficient field of `D_u` on conformal
jets be essentially bounded on `U`. Let `h` be a measurable height with cutoffs `χ_n` as in
`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff`. Suppose that on a
nonempty open set `W ⊆ U` the formal adjoint satisfies `∫_W ‖g‖² ≤ A ∫ ρ⁻¹ ‖D_u^* g‖²`, with
`A ≥ 0`, for every `C²` covector field `g` with compact support in `U`. Then the orthogonal
complement of the range of the realization `D_u : W^{1,2}_0(U, V) → L²(U, V)` is zero.

A cokernel element is a covector field `η` with `D_u^* η = 0`. Applied to its cut-offs, the
estimate shows that `η` vanishes on `W`, hence on `U` by unique continuation for the formal
adjoint (`TauCeti.SymplecticForm.eqOn_zero_of_floerLinearizationAdjoint_eq_zero_of_eqOn_zero`).
So the estimate need not control `g` on all of `U`. -/
theorem orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le
    (ω : SymplecticForm V) (hUc : IsPreconnected U) {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict U))
    {h : ℝ × ℝ → ℝ} (hh : Measurable h) {M : ℝ}
    (hcut : ∀ᶠ n : ℕ in atTop, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ z ∈ U, h z < n → χ z = 1) ∧
      ∀ z ∈ U, (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤ {z | (n : ℝ) ≤ h z}.indicator (fun _ ↦ M) z)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hWne : W.Nonempty) (hWU : W ⊆ U) {A : ℝ} (hA : 0 ≤ A)
    (hest : ∀ ⦃g : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ z in W, ‖g z‖ ^ 2 ≤ A * ∫ z, (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) :
    (ω.floerConformalSobolevOperator U ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ = ⊥ := by
  have hU := hρ.isOpen
  have hJ1 (z : ℝ × ℝ) (hz : z ∈ U) := (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu1 (z : ℝ × ℝ) (hz : z ∈ U) := (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- A bound of `J` along `u`, from the essential bound of the coefficient field.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_memLp_floerConformalJetCoeff ω hU
    (fun z hz ↦ ((hJ1 z hz).comp₂ contDiffAt_id (hu1 z hz)).continuousAt.continuousWithinAt) hM
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos hρ
    hJ hKs hKt hu hM fun η hη hD hηi ↦ ?_
  -- Cutting `η` off along the height and applying the estimate gives `∫_W ‖η‖² ≤ 0`.
  have hle := ω.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff_of_subset hU
    hρ.pos hJ1 hu1 hB hh hcut hW.measurableSet hWU MeasurableSet.empty (empty_subset _) (N := 0)
    (fun z hz ↦ absurd hz (notMem_empty z)) hA (fun g hg hgc hgS ↦ by
      simpa only [Measure.restrict_empty, integral_zero_measure, add_zero] using hest hg hgc hgS)
    hη hD hηi
  rw [Measure.restrict_empty, integral_zero_measure, mul_zero] at hle
  -- So `η` vanishes on `W`, and by unique continuation on `U`.
  have hW0 : EqOn η 0 W := by
    have hae : (fun z ↦ ‖η z‖ ^ 2) =ᵐ[volume.restrict W] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) (hηi.mono_set hWU)).1
        (le_antisymm hle (integral_nonneg fun z ↦ by positivity))
    exact Measure.eqOn_open_of_ae_eq (hae.mono fun z hz ↦ by simpa using hz) hW
      (hη.continuousOn.mono hWU) continuousOn_const
  have hU0 := eqOn_zero_of_floerLinearizationAdjoint_eq_zero_of_eqOn_zero hU hUc hJ1
    (fun z _ ↦ by ext v; simp) (fun z hz ↦ (hKs z hz).of_le (by norm_num))
    (fun z hz ↦ (hKt z hz).of_le (by norm_num)) (fun z hz ↦ (hu1 z hz).contDiffWithinAt)
    (hη.of_le one_le_two) hD hW hWne hWU hW0
  exact (setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [hU0 hz]).le

/-! ### A surjective realization bounds the formal adjoint below -/

section Surjective

variable {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V} {η : ℝ × ℝ → V →L[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
/-- A set integral over `U` of a function vanishing off `tsupport η ⊆ U` is the integral over the
plane. -/
private theorem setIntegral_eq_integral_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hηU : tsupport η ⊆ U) {f : ℝ × ℝ → E}
    (hf : ∀ z ∉ tsupport η, f z = 0) : ∫ z in U, f z = ∫ z, f z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hf z fun h ↦ hz (hηU h)

/-- The field `ρ^{-1/2} (D_u^* η)♯`, the dual of the formal adjoint scaled by the inverse square
root of the weight, is continuous with compact support when `η` is `C¹` with compact support in
`U` and the data are regular along `u` on `U`. -/
private theorem continuous_and_hasCompactSupport_smul_toDual_symm (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    Continuous (fun z ↦ (√(ρ z))⁻¹ •
        (InnerProductSpace.toDual ℝ V).symm (ω.floerLinearizationAdjoint J Ks Kt u η z)) ∧
      HasCompactSupport (fun z ↦ (√(ρ z))⁻¹ •
        (InnerProductSpace.toDual ℝ V).symm (ω.floerLinearizationAdjoint J Ks Kt u η z)) := by
  have hzero (z : ℝ × ℝ) (hz : z ∉ tsupport η) : (√(ρ z))⁻¹ •
      (InnerProductSpace.toDual ℝ V).symm (ω.floerLinearizationAdjoint J Ks Kt u η z) = 0 := by
    rw [floerLinearizationAdjoint_of_notMem_tsupport hz, map_zero, smul_zero]
  have hsupp : support (fun z ↦ (√(ρ z))⁻¹ •
      (InnerProductSpace.toDual ℝ V).symm (ω.floerLinearizationAdjoint J Ks Kt u η z)) ⊆
        tsupport η := fun z hz ↦ by_contra fun h ↦ hz (hzero z h)
  have hρc : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) U :=
    (hρ.continuousOn.sqrt).inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz)).ne'
  refine ⟨ContinuousOn.continuous_of_tsupport_subset (hρc.smul
    ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (continuous_floerLinearizationAdjoint_of_tsupport_subset hJ hKs hKt hu hη
        hηU)).continuousOn) hρ.isOpen ((closure_minimal hsupp (isClosed_tsupport η)).trans hηU),
    HasCompactSupport.intro hηc.isCompact hzero⟩

/-- The field `ρ^{-1/2} (D_u^* η)♯` is square integrable on `U`. -/
private theorem memLp_smul_toDual_symm_floerLinearizationAdjoint (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ •
      (InnerProductSpace.toDual ℝ V).symm (ω.floerLinearizationAdjoint J Ks Kt u η z)) 2
        (volume.restrict U) :=
  have h := continuous_and_hasCompactSupport_smul_toDual_symm ω hρ hJ hKs hKt hu hη hηc hηU
  (h.1.memLp_of_hasCompactSupport (μ := volume) h.2).restrict U

/-- **Green's formula against the jets of test sections.** For `η` a `C¹` covector field with
compact support in `U`, the pairing in `L²(U, V)` of `η♯` with the realization `D_u` at the jet of a
test section `ξ` is the pairing of `ρ^{-1/2} (D_u^* η)♯` with the weighted value `√ρ ξ` of the
jet: both are `∫ (D_u^* η)(ξ)`. -/
private theorem inner_toLp_floerConformalSobolevOperator_eq_inner_toLp_weightedValueL_of_ae_eq
    (ω : SymplecticForm V) (hρ : IsWeight U ρ) (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U)
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) {y : H1 V U ρ}
    (hy : (y : Lp (V × V × V) 2 (volume.restrict U)) =ᵐ[volume.restrict U] jet ρ ξ) :
    inner ℝ ((hη.continuous.memLp_toDual_symm_of_hasCompactSupport hηc).toLp _)
        (ω.floerConformalSobolevOperator U ρ J Ks Kt u y) =
      inner ℝ ((memLp_smul_toDual_symm_floerLinearizationAdjoint ω hρ hJ hKs hKt hu hη hηc
          hηU).toLp _) (weightedValueL V U ρ y) := by
  set y₀ : H1 V U ρ := ⟨(memLp_jet hρ hξ).toLp (jet ρ ξ),
    jetSubmodule_le_H1 (toLp_jet_mem_jetSubmodule hρ hξ)⟩
  obtain rfl : y = y₀ := Subtype.ext (Lp.ext (hy.trans (memLp_jet hρ hξ).coeFn_toLp.symm))
  have hη2 : MemLp _ 2 (volume.restrict U) :=
    hη.continuous.memLp_toDual_symm_of_hasCompactSupport hηc
  -- Both pairings are `∫ (D_u^* η)(ξ)`.
  have hgreen := ω.integral_apply_floerLinearization_eq_integral_floerLinearizationAdjoint_apply
    (J := J) (Ks := Ks) (Kt := Kt) (u := u) (η := η) (ξ := ξ)
    (fun z hz ↦ hJ z (hηU hz.1)) (fun z hz ↦ hKs z (hηU hz.1)) (fun z hz ↦ hKt z (hηU hz.1))
    (fun z hz ↦ hu z (hηU hz.1)) (fun z _ ↦ hη.contDiffAt)
    (fun z _ ↦ ((mem_testSection_iff.1 hξ).1.of_le one_le_two).contDiffAt)
    (hηc.isCompact.inter_right (isClosed_tsupport ξ))
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hL : ∫ z in U, inner ℝ (hη2.toLp _ z)
      ((ω.floerConformalSobolevOperator U ρ J Ks Kt u y₀ : Lp V 2 (volume.restrict U)) z) =
      ∫ z in U, η z (ω.floerLinearization J Ks Kt u ξ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hη2.coeFn_toLp,
      ω.floerConformalSobolevOperator_toLp_jet_ae_eq hρ hM hξ] with z h₁ h₂
    rw [h₁, h₂, InnerProductSpace.toDual_symm_apply]
  have hR : ∫ z in U, inner ℝ ((memLp_smul_toDual_symm_floerLinearizationAdjoint ω hρ hJ hKs hKt
        hu hη hηc hηU).toLp _ z) ((weightedValueL V U ρ y₀ : Lp V 2 (volume.restrict U)) z) =
      ∫ z in U, ω.floerLinearizationAdjoint J Ks Kt u η z (ξ z) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_smul_toDual_symm_floerLinearizationAdjoint ω hρ hJ hKs hKt hu hη hηc
      hηU).coeFn_toLp, coeFn_weightedValueL y₀, (memLp_jet hρ hξ).coeFn_toLp,
      ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ h₃ hz
    rw [h₁, h₂]
    simp [y₀, h₃, jet_apply, inner_smul_left, inner_smul_right,
      (Real.sqrt_pos.2 (hρ.pos z hz)).ne']
  rw [hL, hR, setIntegral_eq_integral_of_tsupport_subset hηU fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_apply],
    setIntegral_eq_integral_of_tsupport_subset hηU fun z hz ↦ by
      rw [floerLinearizationAdjoint_of_notMem_tsupport hz, zero_apply], hgreen]

/-- **Green's formula on `W^{1,2}_0`.** For `η` a `C¹` covector field with compact support in `U`,
the pairing in `L²(U, V)` of `η♯` with the realization `D_u` at any `x ∈ W^{1,2}_0(U, V)` is the
pairing of `ρ^{-1/2} (D_u^* η)♯` with the weighted value of `x`: both are continuous in `x`, and
they agree on the dense jets of test sections. -/
private theorem inner_toLp_floerConformalSobolevOperator_eq_inner_toLp_weightedValueL
    (ω : SymplecticForm V) (hρ : IsWeight U ρ) (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) (x : H1 V U ρ) :
    inner ℝ ((hη.continuous.memLp_toDual_symm_of_hasCompactSupport hηc).toLp _)
        (ω.floerConformalSobolevOperator U ρ J Ks Kt u x) =
      inner ℝ ((memLp_smul_toDual_symm_floerLinearizationAdjoint ω hρ hJ hKs hKt hu hη hηc
          hηU).toLp _) (weightedValueL V U ρ x) := by
  refine congrFun (((continuous_const.inner
    (ω.floerConformalSobolevOperator U ρ J Ks Kt u).continuous).ext_on
      dense_setOf_mem_jetSubmodule (continuous_const.inner (weightedValueL V U ρ).continuous))
        fun y hy ↦ ?_) x
  obtain ⟨ξ, hξ, hyξ⟩ := mem_jetSubmodule_iff.1 hy
  exact inner_toLp_floerConformalSobolevOperator_eq_inner_toLp_weightedValueL_of_ae_eq ω hρ hJ
    hKs hKt hu hM hη hηc hηU hξ hyξ

/-- The squared norm of the class of `ρ^{-1/2} (D_u^* η)♯` in `L²(U, V)` is `∫ ρ⁻¹ ‖D_u^* η‖²`. -/
private theorem norm_toLp_smul_toDual_symm_floerLinearizationAdjoint_sq (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    ‖(memLp_smul_toDual_symm_floerLinearizationAdjoint ω hρ hJ hKs hKt hu hη hηc hηU).toLp _‖ ^ 2 =
      ∫ z, (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 := by
  set hg := memLp_smul_toDual_symm_floerLinearizationAdjoint ω hρ hJ hKs hKt hu hη hηc hηU
  rw [← (Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq (h := hg.toLp _)
      (η := fun z ↦ innerSL ℝ (hg.toLp _ z)) (Filter.EventuallyEq.refl _ _)).1,
    ← setIntegral_eq_integral_of_tsupport_subset hηU fun z hz ↦ by
      rw [floerLinearizationAdjoint_of_notMem_tsupport hz, norm_zero, zero_pow two_ne_zero,
        mul_zero]]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, ae_restrict_mem hρ.isOpen.measurableSet] with z hz hzU
  rw [innerSL_apply_norm, hz]
  simp [norm_smul, mul_pow, Real.sq_sqrt (hρ.pos z hzU).le]

/-- **A surjective realization bounds the formal adjoint below.** Let the coefficients `J` be `C¹`
and the Hamiltonians `K_s`, `K_t` be `C²` at the points `(z, u z)` along a map `u` that is `C¹` on
`U`. If the realization `D_u : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer operator is
onto, then there is `C ≥ 0` such that every `C¹` covector field `η` with compact support in `U`
satisfies

`∫ ‖η‖² ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²`.

With the semi-Fredholm estimate of the formal adjoint, this gives the injectivity estimate of the
formal adjoint along a map whose linearized operator is onto. -/
theorem exists_integral_norm_sq_le_mul_integral_floerLinearizationAdjoint_of_surjective
    (ω : SymplecticForm V) (hρ : IsWeight U ρ) (hJ : ∀ z ∈ U, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z)
    (hD : Surjective (ω.floerConformalSobolevOperator U ρ J Ks Kt u)) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ U →
      ∫ z, ‖η z‖ ^ 2 ≤ C * ∫ z, (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 := by
  set D := ω.floerConformalSobolevOperator U ρ J Ks Kt u
  set W := weightedValueL V U ρ
  obtain ⟨c, hc, hpre⟩ := D.exists_preimage_norm_le hD
  refine ⟨(c * ‖W‖) ^ 2, by positivity, fun η hη hηc hηU ↦ ?_⟩
  have hη2 : MemLp _ 2 (volume.restrict U) :=
    hη.continuous.memLp_toDual_symm_of_hasCompactSupport hηc
  set h := hη2.toLp _
  set g := (memLp_smul_toDual_symm_floerLinearizationAdjoint ω hρ hJ hKs hKt hu hη hηc
    hηU).toLp _
  -- The squared norms of `h = η♯` and of `g = ρ^{-1/2} (D_u^* η)♯`.
  have hh : ∫ z, ‖η z‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [← (Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq
      hη2.innerSL_toLp_toDual_symm_ae_eq).1]
    exact (setIntegral_eq_integral_of_tsupport_subset hηU fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, zero_pow two_ne_zero]).symm
  have hgn : ‖g‖ ^ 2 = ∫ z, (ρ z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2 :=
    norm_toLp_smul_toDual_symm_floerLinearizationAdjoint_sq ω hρ hJ hKs hKt hu hη hηc hηU
  -- `‖h‖² ≤ (c ‖W‖ ‖g‖)²`, from `h = D x` with `‖x‖ ≤ c ‖h‖`.
  obtain ⟨x, hx, hxn⟩ := hpre h
  have hkey : ‖h‖ ^ 2 ≤ ‖g‖ * ‖W‖ * (c * ‖h‖) := by
    by_cases hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U)
    · calc ‖h‖ ^ 2 = inner ℝ h (D x) := by rw [hx, real_inner_self_eq_norm_sq]
        _ = inner ℝ g (W x) :=
          inner_toLp_floerConformalSobolevOperator_eq_inner_toLp_weightedValueL ω hρ hJ hKs hKt
            hu hM hη hηc hηU x
        _ ≤ ‖g‖ * ‖W x‖ := real_inner_le_norm _ _
        _ ≤ ‖g‖ * (‖W‖ * (c * ‖h‖)) :=
          mul_le_mul_of_nonneg_left ((W.le_opNorm x).trans
            (mul_le_mul_of_nonneg_left hxn (norm_nonneg _))) (norm_nonneg _)
        _ = ‖g‖ * ‖W‖ * (c * ‖h‖) := by ring
    · -- Otherwise `D = 0`, and `h = D x` vanishes.
      have hD0 : D = 0 := by
        simp only [D, floerConformalSobolevOperator_def, jetOperator_of_not_memLp hM,
          ContinuousLinearMap.zero_comp]
      rw [← hx, hD0, zero_apply, norm_zero, zero_pow two_ne_zero]
      positivity
  -- Dividing by `‖h‖`.
  rw [hh, ← hgn]
  have h0 : 0 ≤ ‖g‖ * ‖W‖ * c := by positivity
  have hle : ‖h‖ ≤ ‖g‖ * ‖W‖ * c := by
    rcases (norm_nonneg h).eq_or_lt with h0' | hpos
    · rw [← h0']
      exact h0
    · nlinarith
  nlinarith [norm_nonneg h, norm_nonneg g]

end Surjective

end TauCeti.SymplecticForm

namespace TauCeti.Floer

/-! ### The a priori estimate from the semi-Fredholm estimate -/

/-- **The a priori estimate from the semi-Fredholm estimate, arithmetically.** If
`X ≤ b E + D` with `E, D ≥ 0`, and `E + D ≤ C (k W + P)` with `k, W, P ≥ 0`, then
`X ≤ max 1 b max C 0 max k 1 (W + P)`. Here `X = ∫_U ‖g‖²` is bounded by the energies `E` on the
ends and `D` on a truncation, with `b = (1 + B)²` for a bound `B` of `J` along `u`, and the
semi-Fredholm estimate of the formal adjoint, for the weight `k ρ⁻¹`, bounds these energies by
`C (k ∫ ρ⁻¹ ‖D_u^* g‖² + ∫_{K_b} ‖g‖²)`. This gives the a priori estimate of
`TauCeti.SymplecticForm.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff`. -/
theorem le_max_mul_max_mul_max_mul_add_of_le {X b E D C k W P : ℝ} (hX : X ≤ b * E + D)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hk : 0 ≤ k) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hest : E + D ≤ C * (k * W + P)) :
    X ≤ max 1 b * max C 0 * max k 1 * (W + P) := by
  have hm1 : 1 ≤ max 1 b := le_max_left _ _
  have hmb : b ≤ max 1 b := le_max_right _ _
  have hC : C * (k * W + P) ≤ max C 0 * (max k 1 * (W + P)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [le_max_left k 1, le_max_right k 1])
        (le_max_right _ _))
  nlinarith [mul_le_mul_of_nonneg_right hmb hE, mul_le_mul_of_nonneg_right hm1 hD,
    mul_le_mul_of_nonneg_left (hest.trans hC) (by positivity : (0 : ℝ) ≤ max 1 b)]

end TauCeti.Floer
