/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CircleMapDecomposition
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
import TauCeti.Geometry.Manifold.DeRham.Harmonic.Gaffney
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# The global Coulomb gauge with bounded harmonic part

Let `M` be a closed connected oriented Riemannian manifold of dimension at least two, modelled on
`ℝⁿ`. A smooth circle-valued map `u` acts on the real one-forms `θ`, that is on the connections
`d + i θ` of a Hermitian line, by `θ ↦ θ - λ_u` with `λ_u = -i dlog u` its real logarithmic
derivative (`ContMDiffMap.circleLogDeriv`). This file normalizes `θ` under this action.

The exact part of `θ` is removed by a map `exp (i g)`, which gives the Coulomb gauge `d*θ = 0`
(`TauCeti.SmoothForm.exists_codifferential_sub_mextDerivₗ_eq_zero`). What is left is the harmonic
part `H θ`, on which the maps `exp (i g)` do not act, and which the other components of
`C^∞(M, U(1))` translate by the lattice `2π H¹(M; ℤ)`. Its coordinates are its periods on the
integral homology classes `c₁, …, c_b` dual to the integral basis of `H¹_dR(M)`, the
**harmonic periods** of `θ` (`TauCeti.harmonicPeriods`).

* **Existence.** For every `θ` there is `u` with `d*(θ - λ_u) = 0` and the harmonic periods of
  `θ - λ_u` in `[0, 2π)`.
* **Uniqueness.** Such a `u` is unique up to a constant factor in `U(1)`.
* **The estimate.** A one-form is bounded in `L²` by its exterior derivative, its codifferential
  and its harmonic periods. So the representatives above are bounded in `L²` in terms of the
  curvature `dθ` alone, which is how sequences of connections with bounded curvature are compared.

## Main definitions

* `TauCeti.harmonicPeriods`: the periods of the harmonic part of a one-form on the integral
  homology classes.
* `TauCeti.harmonicPeriodsEquiv`: the harmonic periods as linear coordinates on the harmonic
  one-forms.

## Main results

* `TauCeti.harmonicPeriods_coe`: the harmonic periods of a closed one-form are the coordinates of
  its de Rham class in the integral basis.
* `TauCeti.harmonicPeriods_eq_zero_iff`: they vanish exactly when the harmonic part does.
* `TauCeti.exists_codifferential_sub_circleLogDeriv_eq_zero_and_harmonicPeriods_mem_Ico`:
  existence of the normalized Coulomb gauge.
* `TauCeti.exists_circle_forall_eq_mul_of_harmonicPeriods_mem_Ico`: its uniqueness up to constants.
* `TauCeti.exists_forall_abs_integral_alternatingFormInner_le`: the `L²` pairing of a one-form with
  a harmonic one-form is bounded by its harmonic periods.
* `TauCeti.exists_norm_toL2Form_le_mul_add_norm_harmonicPeriods`: the `L²` estimate for one-forms.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, §4.1, p. 10.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.3.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold Real

namespace TauCeti

open deRhamCohomology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  [PathConnectedSpace M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : 0 + 1 + 1 + l = m) (hkl' : 0 + 1 + (l + 1) = m)

/-! ### Harmonic periods -/

/-- **The harmonic periods of a one-form** `θ` on a closed connected oriented Riemannian manifold of
dimension at least two: the periods of its harmonic part `H θ` on the integral homology classes
`c₁, …, c_b` of `TauCeti.deRhamCohomology.integralHomologyClass`, the coordinates of the class of
`H θ` in the integral basis of `H¹_dR(M)`. -/
def harmonicPeriods : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1 →ₗ[ℝ]
    (Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) → ℝ) :=
  haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  (integralBasis 𝓘(ℝ, CoordinateSpace n) M).equivFun.toLinearMap ∘ₗ
    harmonicForms.toDeRhamCohomology o hkl' ∘ₗ harmonicProjection o hkl hkl'

/-- Exact one-forms have zero harmonic periods. -/
@[simp]
theorem harmonicPeriods_mextDerivₗ (f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0) :
    harmonicPeriods o hkl hkl' (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 f) = 0 := by
  simp [harmonicPeriods]

/-- Coexact one-forms have zero harmonic periods. -/
@[simp]
theorem harmonicPeriods_codifferential
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1 + 1)) :
    harmonicPeriods o hkl hkl' (SmoothForm.codifferential o hkl β) = 0 := by
  simp [harmonicPeriods]

section Basis

variable [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

/-- The harmonic periods of `θ` are the coordinates of the class of `H θ` in the integral basis. -/
theorem harmonicPeriods_eq_equivFun (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) :
    harmonicPeriods o hkl hkl' θ = (integralBasis 𝓘(ℝ, CoordinateSpace n) M).equivFun
      (harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' θ)) :=
  (rfl)

/-- The `j`-th harmonic period of `θ` is the period of `H θ` on the `j`-th integral homology
class. -/
theorem harmonicPeriods_apply (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1)
    (j : Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1))) :
    harmonicPeriods o hkl hkl' θ j =
      homologyPeriod (harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' θ))
        (integralHomologyClass 𝓘(ℝ, CoordinateSpace n) M j) := by
  rw [harmonicPeriods_eq_equivFun, Basis.equivFun_apply, integralBasis_repr_apply]

/-- The harmonic periods of a closed one-form are the coordinates of its de Rham class in the
integral basis. -/
theorem harmonicPeriods_coe (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M 1) :
    harmonicPeriods o hkl hkl' (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) =
      (integralBasis 𝓘(ℝ, CoordinateSpace n) M).equivFun
        (deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) 1 φ) := by
  rw [harmonicPeriods_eq_equivFun, harmonicForms.toDeRhamCohomology_harmonicProjection]

/-- The harmonic periods of `-i dlog u` are the coordinates of its class in the integral basis. -/
theorem harmonicPeriods_circleLogDeriv (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯) :
    harmonicPeriods o hkl hkl' u.circleLogDeriv =
      (integralBasis 𝓘(ℝ, CoordinateSpace n) M).equivFun u.circleLogDerivClass := by
  rw [ContMDiffMap.circleLogDerivClass_def, ← harmonicPeriods_coe o hkl hkl']

/-- The harmonic periods of `-i dlog u` are `2π` times the integral periods of `u`. -/
theorem harmonicPeriods_circleLogDeriv_apply
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯)
    (j : Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1))) :
    harmonicPeriods o hkl hkl' u.circleLogDeriv j =
      (circlePeriodHom 𝓘(ℝ, CoordinateSpace n) M u).toAdd
        (integralHomologyClass 𝓘(ℝ, CoordinateSpace n) M j) * (2 * π) := by
  rw [harmonicPeriods_circleLogDeriv, Basis.equivFun_apply, integralBasis_repr_apply,
    homologyPeriod_circleLogDerivClass]

end Basis

/-- The harmonic periods of a one-form vanish exactly when its harmonic part does. -/
theorem harmonicPeriods_eq_zero_iff {θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1} :
    harmonicPeriods o hkl hkl' θ = 0 ↔ harmonicProjection o hkl hkl' θ = 0 := by
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  rw [harmonicPeriods_eq_equivFun, LinearEquiv.map_eq_zero_iff,
    map_eq_zero_iff _ (harmonicForms.toDeRhamCohomology_injective o hkl')]

/-- The harmonic periods of a one-form are those of its harmonic part. -/
@[simp]
theorem harmonicPeriods_harmonicProjection (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) :
    harmonicPeriods o hkl hkl'
        (harmonicProjection o hkl hkl' θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) =
      harmonicPeriods o hkl hkl' θ := by
  simp only [harmonicPeriods, LinearMap.comp_apply, harmonicProjection_coe]

/-- **The harmonic periods are linear coordinates on the harmonic one-forms**: every vector of
`ℝᵇ` is the vector of harmonic periods of exactly one harmonic one-form. -/
def harmonicPeriodsEquiv : harmonicForms o hkl' ≃ₗ[ℝ]
    (Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) → ℝ) :=
  haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  harmonicFormsEquivDeRhamCohomology o hkl' ≪≫ₗ
    (integralBasis 𝓘(ℝ, CoordinateSpace n) M).equivFun

/-- The coordinates of a harmonic one-form are its harmonic periods. -/
theorem harmonicPeriodsEquiv_apply (α : harmonicForms o hkl') :
    harmonicPeriodsEquiv o hkl' α =
      harmonicPeriods o hkl hkl' (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) := by
  simp only [harmonicPeriodsEquiv, harmonicPeriods, LinearEquiv.trans_apply,
    harmonicFormsEquivDeRhamCohomology_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    harmonicProjection_coe]

/-- The harmonic one-form with coordinates `v` has harmonic periods `v`. -/
@[simp]
theorem harmonicPeriods_harmonicPeriodsEquiv_symm
    (v : Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) → ℝ) :
    harmonicPeriods o hkl hkl'
      ((harmonicPeriodsEquiv o hkl').symm v : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) = v := by
  rw [← harmonicPeriodsEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The harmonic one-form with the harmonic periods of `θ` is the harmonic part of `θ`. -/
@[simp]
theorem harmonicPeriodsEquiv_symm_harmonicPeriods
    (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) :
    (harmonicPeriodsEquiv o hkl').symm (harmonicPeriods o hkl hkl' θ) =
      harmonicProjection o hkl hkl' θ := by
  rw [LinearEquiv.symm_apply_eq, harmonicPeriodsEquiv_apply o hkl hkl',
    harmonicPeriods_harmonicProjection]

/-! ### The normalized Coulomb gauge -/

/-- **The global Coulomb gauge with harmonic part in the fundamental parallelotope.** On a closed
connected oriented Riemannian manifold of dimension at least two, every smooth one-form `θ` is
carried by a smooth circle-valued map `u` to a coclosed form `θ - λ_u`, `λ_u = -i dlog u`, with
harmonic periods in `[0, 2π)`. -/
theorem exists_codifferential_sub_circleLogDeriv_eq_zero_and_harmonicPeriods_mem_Ico
    (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) :
    ∃ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯,
      SmoothForm.codifferential o hkl' (θ - u.circleLogDeriv) = 0 ∧
        ∀ j, harmonicPeriods o hkl hkl' (θ - u.circleLogDeriv) j ∈ Ico 0 (2 * π) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  -- A product `w` of the generators moves the harmonic part into the parallelotope.
  obtain ⟨N, hN⟩ := exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico
    (circlePeriodHom_basedCircleGenerator (I := 𝓘(ℝ, CoordinateSpace n)) x₀)
    (harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' θ))
  set w := ∏ i, basedCircleGenerator 𝓘(ℝ, CoordinateSpace n) x₀ i ^ N i
  -- A gauge transformation `exp (i g)` then removes the exact part, and keeps the harmonic part.
  obtain ⟨f, -, hf⟩ :=
    SmoothForm.exists_codifferential_sub_mextDerivₗ_eq_zero o hkl' (θ - w.circleLogDeriv)
  set g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨_, SmoothForm.contMDiff_apply_zero f⟩ with hg
  have hu : θ - (w * g.circleExp).circleLogDeriv =
      θ - w.circleLogDeriv - mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 f := by
    rw [ContMDiffMap.circleLogDeriv_mul, ContMDiffMap.circleLogDeriv_circleExp, hg,
      ← SmoothForm.eq_ofFunction, sub_sub]
  refine ⟨w * g.circleExp, hu ▸ hf, fun j ↦ ?_⟩
  rw [hu, map_sub, harmonicPeriods_mextDerivₗ, sub_zero, map_sub, harmonicPeriods_circleLogDeriv,
    harmonicPeriods_eq_equivFun, ← map_sub, Basis.equivFun_apply]
  exact hN j

/-- **Uniqueness of the normalized Coulomb gauge.** Two smooth circle-valued maps `u` and `v` that
carry a one-form `θ` to coclosed forms with harmonic periods in `[0, 2π)` differ by a constant
factor in `U(1)`. -/
theorem exists_circle_forall_eq_mul_of_harmonicPeriods_mem_Ico
    {θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1}
    {u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯}
    (hu : SmoothForm.codifferential o hkl' (θ - u.circleLogDeriv) = 0)
    (hu' : ∀ j, harmonicPeriods o hkl hkl' (θ - u.circleLogDeriv) j ∈ Ico 0 (2 * π))
    (hv : SmoothForm.codifferential o hkl' (θ - v.circleLogDeriv) = 0)
    (hv' : ∀ j, harmonicPeriods o hkl hkl' (θ - v.circleLogDeriv) j ∈ Ico 0 (2 * π)) :
    ∃ z : Circle, ∀ x, v x = z * u x := by
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  -- `w = v / u` has `λ_w = (θ - λ_u) - (θ - λ_v)`.
  have hw : (v * u⁻¹).circleLogDeriv = (θ - u.circleLogDeriv) - (θ - v.circleLogDeriv) := by
    rw [ContMDiffMap.circleLogDeriv_mul, ContMDiffMap.circleLogDeriv_inv]
    abel
  -- Its harmonic periods are multiples of `2π` in `(-2π, 2π)`, hence zero, and so is its class.
  have hper : harmonicPeriods o hkl hkl' (v * u⁻¹).circleLogDeriv = 0 := by
    funext j
    have h := harmonicPeriods_circleLogDeriv_apply o hkl hkl' (v * u⁻¹) j
    set N : ℤ := (circlePeriodHom 𝓘(ℝ, CoordinateSpace n) M (v * u⁻¹)).toAdd
      (integralHomologyClass 𝓘(ℝ, CoordinateSpace n) M j)
    have h' := h
    rw [hw, map_sub, Pi.sub_apply] at h'
    have h₁ : (-1 : ℝ) < N := by nlinarith [(hu' j).1, (hv' j).2, Real.pi_pos]
    have h₂ : (N : ℝ) < 1 := by nlinarith [(hu' j).2, (hv' j).1, Real.pi_pos]
    have hN : N = 0 := by
      have h₁' : -1 < N := by exact_mod_cast h₁
      have h₂' : N < 1 := by exact_mod_cast h₂
      omega
    rw [h, hN, Int.cast_zero, zero_mul, Pi.zero_apply]
  -- So `λ_w` is a harmonic form with zero class: it vanishes, and `w` is constant.
  have hharm : (v * u⁻¹).circleLogDeriv ∈ harmonicForms o hkl' :=
    (mem_harmonicForms_add_one_iff o hkl' _).2
      ⟨(mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1
          ((mem_closedForms _ _).2 (v * u⁻¹).mextDeriv_circleLogDeriv),
        by rw [hw, map_sub, hu, hv, sub_zero]⟩
  rw [harmonicPeriods_eq_zero_iff] at hper
  have hzero : (v * u⁻¹).circleLogDeriv = 0 := by
    rw [← coe_harmonicProjection_of_mem o hkl hkl' hharm, hper, Submodule.coe_zero]
  obtain ⟨z, hz⟩ := ContMDiffMap.circleLogDeriv_eq_zero_iff.1 hzero
  refine ⟨z, fun x ↦ ?_⟩
  have hx := hz x
  rwa [ContMDiffMap.coe_mul, ContMDiffMap.coe_inv, Pi.mul_apply, Pi.inv_apply,
    mul_inv_eq_iff_eq_mul] at hx

/-! ### The estimate -/

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceHarmonicCoulombGauge :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

open compactlySupportedForms

/-- The `L²` class of a smooth form on the compact manifold `M`. -/
local notation "⟦" α "⟧₂" =>
  toL2Form 𝓘(ℝ, CoordinateSpace n) M _ (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M _ α)

/-- The `L²` norm of the harmonic part of a one-form is bounded by its harmonic periods, since the
harmonic forms are finite-dimensional. -/
theorem exists_norm_toL2Form_harmonicProjection_le :
    ∃ C, ∀ θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1,
      ‖⟦(harmonicProjection o hkl hkl' θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1)⟧₂‖ ≤
        C * ‖harmonicPeriods o hkl hkl' θ‖ := by
  -- The harmonic form with given periods, as a linear map from `ℝᵇ` to `L²`.
  let S : (Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) → ℝ) →ₗ[ℝ]
      L2Form 𝓘(ℝ, CoordinateSpace n) M (0 + 1) :=
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (0 + 1) ∘ₗ
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (0 + 1)).toLinearMap ∘ₗ
        (harmonicForms o hkl').subtype ∘ₗ (harmonicPeriodsEquiv o hkl').symm.toLinearMap
  refine ⟨‖S.toContinuousLinearMap‖, fun θ ↦ ?_⟩
  have hS : S (harmonicPeriods o hkl hkl' θ) = ⟦(harmonicProjection o hkl hkl' θ :
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (0 + 1))⟧₂ := by
    simp only [S, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      harmonicPeriodsEquiv_symm_harmonicPeriods, Submodule.subtype_apply]
  rw [← hS]
  exact S.toContinuousLinearMap.le_opNorm _

/-- The `L²` pairing `∫ ⟨θ, α⟩ dV` of a one-form `θ` with a fixed harmonic one-form `α` is bounded
by the harmonic periods of `θ`, since only the harmonic part of `θ` pairs with `α`. -/
theorem exists_forall_abs_integral_alternatingFormInner_le (α : harmonicForms o hkl') :
    ∃ C, ∀ θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1,
      |∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 1 (θ.val x) (α.val.val x)
        ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M| ≤ C * ‖harmonicPeriods o hkl hkl' θ‖ := by
  obtain ⟨C, hC⟩ := exists_norm_toL2Form_harmonicProjection_le o hkl hkl'
  refine ⟨C * ‖⟦α.val⟧₂‖, fun θ ↦ ?_⟩
  rw [(harmonicProjection_eq_harmonicProjection_iff o hkl hkl').1
    (harmonicProjection_coe o hkl hkl' (harmonicProjection o hkl hkl' θ)).symm _ α.property,
    ← inner_toL2Form_ofCompactSpace, mul_right_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC θ) (norm_nonneg _))

/-- **The `L²` estimate for one-forms.** On a closed connected oriented Riemannian manifold of
dimension at least two there is a constant `C` such that every smooth one-form `θ` satisfies
`‖θ‖ ≤ C (‖dθ‖ + ‖d*θ‖ + ‖harmonicPeriods θ‖)`, with `L²` norms of forms and the sup norm of the
harmonic periods. In Coulomb gauge, `d*θ = 0`, the middle term vanishes. -/
theorem exists_norm_toL2Form_le_mul_add_norm_harmonicPeriods :
    ∃ C ≥ 0, ∀ θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1,
      ‖⟦θ⟧₂‖ ≤ C * (‖⟦mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 1 θ⟧₂‖ +
        ‖⟦SmoothForm.codifferential o hkl' θ⟧₂‖ + ‖harmonicPeriods o hkl hkl' θ‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_toL2Form_sub_harmonicProjection_sq_le o hkl hkl'
  obtain ⟨C₂, h₂⟩ := exists_norm_toL2Form_harmonicProjection_le o hkl hkl'
  refine ⟨max √C₁ C₂, le_max_of_le_left (Real.sqrt_nonneg _), fun θ ↦ ?_⟩
  -- `‖dθ‖² + ‖d*θ‖² ≤ (‖dθ‖ + ‖d*θ‖)²`.
  have hle := Real.le_sqrt_of_sq_le ((h₁ θ).trans (mul_le_mul_of_nonneg_left
    (pow_add_pow_le (norm_nonneg _) (norm_nonneg _) two_ne_zero) hC₁.le))
  rw [Real.sqrt_mul hC₁.le, Real.sqrt_sq (by positivity), toL2Form_ofCompactSpace_sub] at hle
  rw [mul_add]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((h₂ θ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))

end TauCeti
