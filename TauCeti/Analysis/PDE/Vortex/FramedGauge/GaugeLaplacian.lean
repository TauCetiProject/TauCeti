/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Normalized
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart
public import TauCeti.Analysis.PDE.Vortex.Gauge.Laplacian
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Smooth dependence of the gauge Laplacian and its inverse on the field

At a continuous field `x = (b₁, b₂, p, q)` of `A_m^k = x_m + H^k(ℂ)⁴`, `k ≥ 2`, the gauge
Laplacian `d₀* d₀ = -Δ + (p² + q²)` is an isomorphism from the real elements of `H^(j+2)(ℂ)` onto
those of `H^j(ℂ)` for `j ≤ k` (`TauCeti.Vortex.realGaugeLaplacian`). It is built by the closed
graph and open mapping theorems at one field at a time, so nothing is known about how it varies
with `x`. Its inverse solves the Coulomb condition `d₀* d₀ u = d₀* v` that removes the
infinitesimal gauge part `d₀ u` from a variation `v`, for instance from the velocity of a family
of vortices moving with their divisor. This file shows that along a smooth family of fields the
gauge Laplacian and its inverse are smooth families of operators.

**The real chart.** On the Bessel-potential scale the infinitesimal gauge action
`d₀ : H^(k+2)(ℂ) → H^(k+1)(ℂ)⁴` and its adjoint `d₀* : H^(k+1)(ℂ)⁴ → H^k(ℂ)` at `x_m + y`
(`TauCeti.Vortex.sobolevGaugeDirection`, `TauCeti.Vortex.sobolevGaugeAdjoint`) depend
analytically on the complexified coordinates `y`
(`TauCeti.Vortex.contDiff_sobolevGaugeDirection`, `TauCeti.Vortex.contDiff_sobolevGaugeAdjoint`).
At real coordinates `u ∈ (H^(k+1)_ℝ)⁴`, the real part of their composite, restricted to the real
elements of `H^(k+2)(ℂ)`, is the operator `TauCeti.Vortex.realSobolevGaugeLaplacian`, which is
therefore real-analytic in `u` (`TauCeti.Vortex.contDiff_realSobolevGaugeLaplacian`).

**Comparison.** For `k ≥ 2`, at the real coordinates of a field `x` of `A_m^(k+1)`, this operator
is the gauge Laplacian `realGaugeLaplacian` from `H^(k+2)` to `H^k`
(`TauCeti.Vortex.realSobolevGaugeLaplacian_realSubRef`). Both are characterized through
continuous representatives: the composite sends a real `F` with continuous representative `g`,
of class `C²`, to the class of `-Δg + (p² + q²) g`
(`TauCeti.Vortex.coeFn_inclusionLp_sobolevGaugeAdjoint_sobolevGaugeDirection_ae_eq`), and Green's
identity against test functions turns this into the weak equation that determines
`realGaugeLaplacian` (`TauCeti.Vortex.realGaugeLaplacian_eq_iff`).

**Families.** Consequently, for a family of fields of `A_m^(k+1)` whose real coordinates depend
`Cⁿ` on a parameter, the gauge Laplacians form a `Cⁿ` family of operators
(`TauCeti.Vortex.contDiff_realGaugeLaplacian`), and so do their inverses
(`TauCeti.Vortex.contDiff_realGaugeLaplacian_symm`), since inversion of operators is smooth at
isomorphisms. In particular, along the normalized plane vortices `y_c` with divisor coefficients
`c ∈ ℂᵐ`, which form a smooth family in every Sobolev space
(`TauCeti.Vortex.SobolevFieldSpace.contDiff_subRef_normalizedVortex`), the inverse of the gauge
Laplacian is a smooth function of `c`, collisions of zeros included
(`TauCeti.Vortex.contDiff_realGaugeLaplacian_symm_normalizedVortex`).

## Main definitions

* `TauCeti.Vortex.realSobolevGaugeLaplacian`: the gauge Laplacian `d₀* d₀` in the real chart of
  the fields, as a bounded operator from the real elements of `H^(k+2)(ℂ)` to those of `H^k(ℂ)`.

## Main results

* `TauCeti.Vortex.contDiff_realSobolevGaugeLaplacian`: it is real-analytic in the real coordinates
  of the field.
* `TauCeti.Vortex.realSobolevGaugeLaplacian_realSubRef`: at the real coordinates of a field it is
  the gauge Laplacian `realGaugeLaplacian`.
* `TauCeti.Vortex.contDiff_realGaugeLaplacian`, `TauCeti.Vortex.contDiff_realGaugeLaplacian_symm`:
  the gauge Laplacian and its inverse along a `Cⁿ` family of fields are `Cⁿ`.
* `TauCeti.Vortex.contDiff_realGaugeLaplacian_symm_normalizedVortex`: the inverse of the gauge
  Laplacian is smooth over the divisor space along the normalized plane vortices.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory
open scoped BesselPotentialSpace ContDiff Laplacian

namespace TauCeti.Vortex

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ}

/-! ### The gauge Laplacian in the real chart -/

variable (f m) in
/-- **The gauge Laplacian in the real chart.** For `k ≥ 1` and real coordinates
`u ∈ (H^(k+1)_ℝ)⁴` of a field `x_m + u`, the gauge Laplacian `d₀* d₀` at `x_m + u` as a bounded
real-linear operator from the real elements of `H^(k+2)(ℂ)` to those of `H^k(ℂ)`: the real part
of the composite of `sobolevGaugeAdjoint` and `sobolevGaugeDirection` at the complexified
coordinates. For `k ≥ 2`, at the real coordinates of a field it is `realGaugeLaplacian`
(`realSobolevGaugeLaplacian_realSubRef`), and it depends analytically on `u`
(`contDiff_realSobolevGaugeLaplacian`). -/
def realSobolevGaugeLaplacian (hk : 1 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le) :
    realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)) →L[ℝ]
      realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k) :=
  (realPartCLM ℂ k.cast_nonneg).comp
    ((((sobolevGaugeAdjoint f m hk (coordInclusion ℂ _ u)).comp
        (sobolevGaugeDirection f m hk (coordInclusion ℂ _ u))).restrictScalars ℝ).comp
      ((realSubmodule ℂ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 + 1)).subtypeL.comp
        (realSubmoduleCongr ℂ (by push_cast; ring) (Nat.cast_nonneg _)
          (by positivity)).toContinuousLinearMap))

/-- The defining formula of `realSobolevGaugeLaplacian`: the real part of `d₀* d₀ F` at the
complexified coordinates, with `F` read in `H^(k+1+1)(ℂ)`. -/
theorem realSobolevGaugeLaplacian_apply (hk : 1 ≤ k)
    (u : Fin 4 → realSubmodule ℂ (k.cast_add_one_pos (α := ℝ)).le)
    (F : realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))) :
    realSobolevGaugeLaplacian f m hk u F = realPartCLM ℂ k.cast_nonneg
      (sobolevGaugeAdjoint f m hk (coordInclusion ℂ _ u)
        (sobolevGaugeDirection f m hk (coordInclusion ℂ _ u)
          (realSubmoduleCongr ℂ (by push_cast; ring) (Nat.cast_nonneg _)
            (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 + 1) F))) :=
  (rfl)

/-- **The gauge Laplacian depends analytically on the field.** As a map from the real coordinates
`u ∈ (H^(k+1)_ℝ)⁴` of `x_m + u` to the bounded operators from the real elements of `H^(k+2)(ℂ)`
to those of `H^k(ℂ)`, `realSobolevGaugeLaplacian` is real-analytic. -/
theorem contDiff_realSobolevGaugeLaplacian (hk : 1 ≤ k) :
    ContDiff ℝ ω (realSobolevGaugeLaplacian f m hk) := by
  have hG : ContDiff ℝ ω fun y : Fin 4 → H^{(k : ℝ) + 1}(ℂ) ↦
      ((sobolevGaugeAdjoint f m hk y).comp (sobolevGaugeDirection f m hk y)).restrictScalars ℝ := by
    have h := (ContinuousLinearMap.restrictScalarsL ℂ H^{(k : ℝ) + 1 + 1}(ℂ) H^{(k : ℝ)}(ℂ) ℝ
      ℝ).contDiff.comp (((contDiff_sobolevGaugeAdjoint (f := f) (m := m) hk).clm_comp
        (contDiff_sobolevGaugeDirection (f := f) (m := m) hk)).restrict_scalars ℝ)
    rwa [ContinuousLinearMap.coe_restrict_scalarsL'] at h
  exact contDiff_const.clm_comp ((hG.comp (coordInclusion ℂ _).contDiff).clm_comp contDiff_const)

/-! ### Comparison with the gauge Laplacian of a field -/

/-- **Green's identity for the gauge Laplacian.** For a `C²` function `g` and a smooth compactly
supported `φ`, `∫ g · d₀* d₀ φ = ∫ (-Δg + (p² + q²) g) φ` at any continuous field. -/
private theorem integral_mul_gaugeAdjoint_gaugeDirection_eq {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Continuous x) {g φ : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ z, g z * gaugeAdjoint x (gaugeDirection x φ) z =
      ∫ z, (-Δ g z + (x z 2 ^ 2 + x z 3 ^ 2) * g z) * φ z := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hV : Continuous fun z ↦ (x z 2 ^ 2 + x z 3 ^ 2) * g z :=
    ((((EuclideanSpace.proj 2).continuous.comp hx).pow 2).add
      (((EuclideanSpace.proj 3).continuous.comp hx).pow 2)).mul hg.continuous
  have hint₁ : Integrable fun z ↦ Δ φ z * g z :=
    (hφ2.continuous_laplacian.mul hg.continuous).integrable_of_hasCompactSupport
      hc.laplacian.mul_right
  have hint₂ : Integrable fun z ↦ φ z * Δ g z :=
    (hφ.continuous.mul hg.continuous_laplacian).integrable_of_hasCompactSupport hc.mul_right
  have hint₃ : Integrable fun z ↦ (x z 2 ^ 2 + x z 3 ^ 2) * g z * φ z :=
    (hV.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  -- Green's second identity moves the Laplacian from `φ` to `g`.
  have hgreen : ∫ z, Δ φ z * g z = ∫ z, φ z * Δ g z := by
    let ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤ :=
      ⟨φ, hφ.of_le (by simp), hc, Set.subset_univ _⟩
    have h := hg.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    simp only [smul_eq_mul] at h
    exact h
  calc ∫ z, g z * gaugeAdjoint x (gaugeDirection x φ) z
      = ∫ z, ((x z 2 ^ 2 + x z 3 ^ 2) * g z * φ z - Δ φ z * g z) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only
          rw [gaugeAdjoint_gaugeDirection _ hφ2.contDiffAt]
          ring)
    _ = (∫ z, (x z 2 ^ 2 + x z 3 ^ 2) * g z * φ z) - ∫ z, Δ φ z * g z := integral_sub hint₃ hint₁
    _ = (∫ z, (x z 2 ^ 2 + x z 3 ^ 2) * g z * φ z) - ∫ z, φ z * Δ g z := by rw [hgreen]
    _ = ∫ z, ((x z 2 ^ 2 + x z 3 ^ 2) * g z * φ z - φ z * Δ g z) := (integral_sub hint₃ hint₂).symm
    _ = ∫ z, (-Δ g z + (x z 2 ^ 2 + x z 3 ^ 2) * g z) * φ z :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only
          ring)

/-- **The real gauge Laplacian is `realGaugeLaplacian`.** For `k ≥ 2`, at the real coordinates
of a field `x` of `A_m^(k+1)`, the gauge Laplacian in the real chart is the gauge Laplacian
`d₀* d₀ = -Δ + (p² + q²)` of `x` from the real elements of `H^(k+2)(ℂ)` onto those of
`H^k(ℂ)`. -/
theorem realSobolevGaugeLaplacian_realSubRef (hk : 2 ≤ k)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) :
    realSobolevGaugeLaplacian f m (one_le_two.trans hk) (x.realSubRef _) =
      (realGaugeLaplacian (f := f) (m := m) (k := k + 1) (j := k) (by omega) (by omega)
        (by rw [Nat.cast_succ]; exact x.mem_framedFieldSpace) x.continuous :
          realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)) →L[ℝ]
          realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (Module.finrank ℝ ℂ : ℝ) < 2 * k := finrank_real_complex_lt_two_mul (by linarith)
  ext F : 1
  -- The continuous representative `g` of `F` is `C²`, and the composite computes `d₀* d₀ g`.
  set g := continuousRep F
  have hg : ContDiff ℝ 2 g := contDiff_continuousRep (n := 2)
    (by rw [Complex.finrank_real_complex]; push_cast; linarith) F
  have hL :
      continuousRep (realSobolevGaugeLaplacian f m (one_le_two.trans hk) (x.realSubRef _) F) =
        fun z ↦ -Δ g z + (x z 2 ^ 2 + x z 3 ^ 2) * g z := by
    have hx := x.continuous
    refine continuousRep_eq_of_ae_eq hs (hg.continuous_laplacian.neg.add
      (((((EuclideanSpace.proj 2).continuous.comp hx).pow 2).add
        (((EuclideanSpace.proj 3).continuous.comp hx).pow 2)).mul hg.continuous)) ?_
    have hu (a : Fin 4) : ⇑(inclusionLp (by positivity)
        (coordInclusion ℂ (k.cast_add_one_pos (α := ℝ)).le (x.realSubRef _) a)) =ᵐ[volume]
          fun z ↦ (((⇑x - referenceField f m) z a : ℝ) : ℂ) := by
      rw [coordInclusion_apply, SobolevFieldSpace.coe_realSubRef]
      simpa using SobolevFieldSpace.coeFn_inclusionLp_subRef (k.cast_add_one_pos (α := ℝ)).le x a
    have hst : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 1 + 1 := by push_cast; ring
    have h₀ : (0 : ℝ) ≤ (k : ℝ) + 1 + 1 := by positivity
    have hv : ⇑(inclusionLp h₀
        (realSubmoduleCongr ℂ hst (Nat.cast_nonneg (k + 2)) h₀ F : H^{(k : ℝ) + 1 + 1}(ℂ)))
          =ᵐ[volume] fun z ↦ (g z : ℂ) := by
      rw [inclusionLp_realSubmoduleCongr]
      exact coeFn_inclusionLp_ae_eq_continuousRep
        (finrank_real_complex_lt_two_mul (by push_cast; linarith)) F
    rw [realSobolevGaugeLaplacian_apply]
    filter_upwards [coeFn_inclusionLp_realPartCLM (h := k.cast_nonneg) _,
      coeFn_inclusionLp_sobolevGaugeAdjoint_sobolevGaugeDirection_ae_eq (f := f) (m := m)
        (one_le_two.trans hk) hu hv hg] with z h₁ h₂
    rw [h₁, h₂, add_sub_cancel, Complex.ofReal_re]
  symm
  rw [ContinuousLinearEquiv.coe_coe, realGaugeLaplacian_eq_iff (by omega) (by omega) hk]
  intro φ hφ hc
  rw [hL]
  exact integral_mul_gaugeAdjoint_gaugeDirection_eq x.continuous hg hφ hc

/-! ### Families of fields -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞}

/-- **The gauge Laplacian along a smooth family of fields.** For `k ≥ 2` and fields `x p` of
`A_m^(k+1)` whose real coordinates depend `Cⁿ` on the parameter `p`, the gauge Laplacians
`d₀* d₀` at `x p`, from the real elements of `H^(k+2)(ℂ)` onto those of `H^k(ℂ)`, form a `Cⁿ`
family of operators. -/
theorem contDiff_realGaugeLaplacian (hk : 2 ≤ k) {x : P → SobolevFieldSpace f m ((k : ℝ) + 1)}
    (hx : ContDiff ℝ n fun p ↦ (x p).realSubRef (k.cast_add_one_pos (α := ℝ)).le) :
    ContDiff ℝ n fun p ↦ (realGaugeLaplacian (f := f) (m := m) (k := k + 1) (j := k) (by omega)
      (by omega) (by rw [Nat.cast_succ]; exact (x p).mem_framedFieldSpace) (x p).continuous :
        realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)) →L[ℝ]
          realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k)) := by
  rw [funext fun p ↦ (realSobolevGaugeLaplacian_realSubRef hk (x p)).symm]
  exact ((contDiff_realSobolevGaugeLaplacian _).of_le le_top).comp hx

/-- **The inverse of the gauge Laplacian along a smooth family of fields.** For `k ≥ 2` and fields
`x p` of `A_m^(k+1)` whose real coordinates depend `Cⁿ` on the parameter `p`, the inverses of the
gauge Laplacians `d₀* d₀` at `x p`, from the real elements of `H^k(ℂ)` onto those of `H^(k+2)(ℂ)`,
form a `Cⁿ` family of operators. -/
theorem contDiff_realGaugeLaplacian_symm (hk : 2 ≤ k)
    {x : P → SobolevFieldSpace f m ((k : ℝ) + 1)}
    (hx : ContDiff ℝ n fun p ↦ (x p).realSubRef (k.cast_add_one_pos (α := ℝ)).le) :
    ContDiff ℝ n fun p ↦ ((realGaugeLaplacian (f := f) (m := m) (k := k + 1) (j := k) (by omega)
      (by omega) (by rw [Nat.cast_succ]; exact (x p).mem_framedFieldSpace) (x p).continuous).symm :
        realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k) →L[ℝ]
          realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))) := by
  refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
  have h := (contDiffAt_map_inverse (realGaugeLaplacian (f := f) (m := m) (k := k + 1) (j := k)
    (by omega) (by omega) (by rw [Nat.cast_succ]; exact (x p).mem_framedFieldSpace)
      (x p).continuous)).comp p (contDiff_realGaugeLaplacian hk hx).contDiffAt
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using h

/-- **The inverse of the gauge Laplacian over the divisor space.** For `m ≥ 1` and `k ≥ 2`, the
inverse of the gauge Laplacian `d₀* d₀` at the normalized plane vortex `y_c` of `A_m^(k+1)` with
divisor coefficients `c ∈ ℂᵐ`, from the real elements of `H^k(ℂ)` onto those of `H^(k+2)(ℂ)`, is
a smooth function of `c`, collisions of zeros included. -/
theorem contDiff_realGaugeLaplacian_symm_normalizedVortex (hm : 0 < m) (f : ContDiffBump (0 : ℝ))
    (hk : 2 ≤ k) :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦
      ((realGaugeLaplacian (f := f) (m := m) (k := k + 1) (j := k) (by omega) (by omega)
        (by
          rw [Nat.cast_succ]
          exact (SobolevFieldSpace.normalizedVortex hm f _ c).mem_framedFieldSpace)
        (SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).continuous).symm :
          realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k) →L[ℝ]
          realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))) := by
  refine contDiff_realGaugeLaplacian_symm hk ?_
  have h := (realPartPi ℂ (k.cast_add_one_pos (α := ℝ)).le (ι := Fin 4)).contDiff.comp
    (SobolevFieldSpace.contDiff_subRef_normalizedVortex hm f (k.cast_add_one_pos (α := ℝ)).le)
  convert h using 1
  funext c
  ext j : 1
  rw [SobolevFieldSpace.realSubRef_eq_realPartCLM_subRef, Function.comp_apply, realPartPi_apply]

end TauCeti.Vortex
