/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Normalized
public import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart
public import TauCeti.Analysis.PDE.Vortex.Gauge.Laplacian
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.PDE.Vortex.Divisor.RealCoordinates
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Smooth dependence of the gauge Laplacian and its inverse on the field

At a continuous field `x = (b₁, b₂, p, q)` of `A_m^k = x_m + H^k(ℂ)⁴`, `k ≥ 2`, the gauge
Laplacian `d₀* d₀ = -Δ + (p² + q²)` is an isomorphism from the real elements of `H^(j+2)(ℂ)` onto
those of `H^j(ℂ)` for `j ≤ k` (`TauCeti.Vortex.realGaugeLaplacian`). It is built by the closed
graph and open mapping theorems at one field at a time, so nothing is known about how it varies
with `x`. Its inverse solves the Coulomb condition `d₀* d₀ u = d₀* v` that removes the
infinitesimal gauge part `d₀ u` from a variation `v`, for instance from the velocity of a family
of vortices moving with their divisor. This file shows that along a smooth family of fields the
gauge Laplacian and its inverse are smooth families of operators, and deduces that the gauge
velocity of the normalized plane vortices is smooth in their divisor.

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

**The gauge velocity.** The velocity of the normalized vortices in a direction `v ∈ ℂᵐ` is
`∂_v y_c = E⁻¹ v + d₀ u_c(v)`, with `E⁻¹ v` in the kernel of the gauge-fixed operator at `y_c` and
`u_c(v)` the gauge velocity (`TauCeti.Vortex.gaugeVelocity`), the decaying solution of the Coulomb
condition `d₀* d₀ u = d₀* ∂_v y_c`. It lies in every `H^s(ℂ)`, and
`TauCeti.Vortex.realSobolevGaugeVelocity` is the resulting bounded real-linear map from the
directions `v` to the real elements of `H^s(ℂ)`. In `H^(k+2)`, `k ≥ 2`, it is the composite
`(d₀* d₀)⁻¹ ∘ d₀* ∘ ∂_c y_c` of the inverse of the gauge Laplacian at `y_c`, the real gauge-fixing
row at `y_c` and the derivative of the real coordinates of `y_c` in `A_m^(k+1)`
(`TauCeti.Vortex.realSobolevGaugeVelocity_eq_realGaugeLaplacian_symm_comp`): the continuous
representatives of both sides solve the Coulomb condition weakly. Each of the three factors is
smooth in `c`, so the gauge velocity is a smooth function of the divisor coefficients in every
`H^s(ℂ)`, collisions of zeros included (`TauCeti.Vortex.contDiff_realSobolevGaugeVelocity`).
By the Sobolev embedding of smooth families in `H^s(ℂ)`, `s > n + 1`, into `Cⁿ` functions of the
parameter and the point, the gauge velocity `u_c(v)(z)` is then jointly smooth in `c`, `v` and `z`
(`TauCeti.Vortex.contDiff_gaugeVelocity_uncurry`). So are the kernel fields `E⁻¹ v = ∂_v y_c -
d₀ u_c(v)` of the gauge-fixed operator at `y_c`
(`TauCeti.Vortex.contDiff_normalizedVortexKernelEquiv_symm_uncurry`), since the normalized vortices
are jointly smooth in the divisor and the point.

## Main definitions

* `TauCeti.Vortex.realSobolevGaugeLaplacian`: the gauge Laplacian `d₀* d₀` in the real chart of
  the fields, as a bounded operator from the real elements of `H^(k+2)(ℂ)` to those of `H^k(ℂ)`.
* `TauCeti.Vortex.realSobolevGaugeVelocity`: the gauge velocity of the normalized vortex `y_c`,
  as a bounded real-linear map from the directions `v ∈ ℂᵐ` to the real elements of `H^s(ℂ)`.

## Main results

* `TauCeti.Vortex.contDiff_realSobolevGaugeLaplacian`: it is real-analytic in the real coordinates
  of the field.
* `TauCeti.Vortex.realSobolevGaugeLaplacian_realSubRef`: at the real coordinates of a field it is
  the gauge Laplacian `realGaugeLaplacian`.
* `TauCeti.Vortex.contDiff_realGaugeLaplacian`, `TauCeti.Vortex.contDiff_realGaugeLaplacian_symm`:
  the gauge Laplacian and its inverse along a `Cⁿ` family of fields are `Cⁿ`.
* `TauCeti.Vortex.contDiff_realGaugeLaplacian_symm_normalizedVortex`: the inverse of the gauge
  Laplacian is smooth over the divisor space along the normalized plane vortices.
* `TauCeti.Vortex.realSobolevGaugeVelocity_eq_realGaugeLaplacian_symm_comp`: the gauge velocity
  is `(d₀* d₀)⁻¹ ∘ d₀* ∘ ∂_c y_c`.
* `TauCeti.Vortex.contDiff_realSobolevGaugeVelocity`: the gauge velocity is smooth over the
  divisor space in every `H^s(ℂ)`.
* `TauCeti.Vortex.contDiff_gaugeVelocity_uncurry`: the gauge velocity is jointly smooth in the
  divisor, the direction and the point.
* `TauCeti.Vortex.contDiff_normalizedVortexKernelEquiv_symm_uncurry`: so are the kernel fields at
  the normalized vortices.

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
      rw [coordInclusion_apply]
      exact (SobolevFieldSpace.coeFn_inclusionLp_realSubRef
        (k.cast_add_one_pos (α := ℝ)).le x a).trans (.of_forall fun z ↦ by simp)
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
  rw [hL, integral_mul_gaugeAdjoint_gaugeDirection (hφ.of_le (by simp))]
  exact integral_mul_neg_laplacian_add_mul_eq_integral_neg_laplacian_add_mul_mul hg φ hφ hc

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
  simpa only [ContinuousLinearMap.inverse_equiv] using
    (contDiff_realGaugeLaplacian hk hx).clm_inverse fun _ ↦ ContinuousLinearMap.isInvertible_equiv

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
          realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))) :=
  contDiff_realGaugeLaplacian_symm hk
    (SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm f _)

/-! ### The gauge velocity of the normalized vortices -/

section GaugeVelocity

variable (hm : 0 < m) {s : ℝ}

/-- **The gauge velocity in `H^s`.** For `m ≥ 1` and `s ≥ 0`, the gauge velocity
`u_c(v) = gaugeVelocity hm c v` of the normalized vortex `y_c`, as a bounded real-linear map from
the directions `v ∈ ℂᵐ` to the real elements of `H^s(ℂ)`: the element whose `L²` function is
`u_c(v)` (`coeFn_inclusionLp_realSobolevGaugeVelocity`). It depends smoothly on `c`
(`contDiff_realSobolevGaugeVelocity`). -/
def realSobolevGaugeVelocity (h : 0 ≤ s) (c : Fin m → ℂ) :
    (Fin m → ℂ) →L[ℝ] realSubmodule ℂ h :=
  LinearMap.toContinuousLinearMap
    { toFun v := ⟨_, ofRealSobolevFunction_mem_realSubmodule
        (gaugeVelocity_mem_realSobolevFunctions hm c v s)⟩
      map_add' v w := Subtype.ext <| by
        rw [Submodule.coe_add]
        dsimp only
        rw [← ofRealSobolevFunction_add]
        congr 1
        exact (gaugeVelocity hm c).map_add v w
      map_smul' t v := Subtype.ext <| by
        rw [RingHom.id_apply, Submodule.coe_smul_of_tower]
        dsimp only
        rw [← Complex.coe_smul t (ofRealSobolevFunction h _), ← ofRealSobolevFunction_smul]
        congr 1
        exact (gaugeVelocity hm c).map_smul t v }

/-- The `L²` function of `realSobolevGaugeVelocity hm h c v` is the gauge velocity
`gaugeVelocity hm c v`. -/
theorem coeFn_inclusionLp_realSobolevGaugeVelocity (h : 0 ≤ s) (c v : Fin m → ℂ) :
    inclusionLp h (realSobolevGaugeVelocity hm h c v : H^{s}(ℂ)) =ᵐ[volume]
      fun z ↦ (gaugeVelocity hm c v z : ℂ) :=
  coeFn_inclusionLp_ofRealSobolevFunction h _

/-- A real element of `H^s(ℂ)` is `realSobolevGaugeVelocity hm h c v` exactly when its `L²`
function is the gauge velocity `gaugeVelocity hm c v`. -/
theorem eq_realSobolevGaugeVelocity_iff (h : 0 ≤ s) {c v : Fin m → ℂ} {F : realSubmodule ℂ h} :
    F = realSobolevGaugeVelocity hm h c v ↔
      inclusionLp h (F : H^{s}(ℂ)) =ᵐ[volume] fun z ↦ (gaugeVelocity hm c v z : ℂ) := by
  refine ⟨fun hF ↦ hF ▸ coeFn_inclusionLp_realSobolevGaugeVelocity hm h c v, fun hF ↦ ?_⟩
  exact Subtype.ext (ext_of_ae_eq_inclusionLp h
    (hF.trans (coeFn_inclusionLp_realSobolevGaugeVelocity hm h c v).symm))

/-- For `s > 1`, the continuous representative of `realSobolevGaugeVelocity hm h c v` is the
gauge velocity `gaugeVelocity hm c v`. -/
@[simp]
theorem continuousRep_realSobolevGaugeVelocity (hs : 1 < s) {h : 0 ≤ s} (c v : Fin m → ℂ) :
    continuousRep (realSobolevGaugeVelocity hm h c v) = gaugeVelocity hm c v :=
  continuousRep_eq_of_ae_eq (finrank_real_complex_lt_two_mul hs)
    (contDiff_gaugeVelocity hm c v).continuous (coeFn_inclusionLp_realSobolevGaugeVelocity hm h c v)

/-- **The gauge velocity solves the Coulomb condition in `H^(k+2)`.** For `m ≥ 1` and `k ≥ 2`,
the gauge velocity of the normalized vortex `y_c` is
`u_c = (d₀* d₀)⁻¹ ∘ d₀* ∘ ∂_c y_c`: the inverse of the gauge Laplacian at `y_c` in `A_m^(k+1)`,
applied to the real gauge-fixing row at `y_c` of the derivative of the real coordinates of `y_c`
in `c`. -/
theorem realSobolevGaugeVelocity_eq_realGaugeLaplacian_symm_comp (f : ContDiffBump (0 : ℝ))
    (hk : 2 ≤ k) (c : Fin m → ℂ) :
    realSobolevGaugeVelocity hm (Nat.cast_nonneg (k + 2)) c =
      ((realGaugeLaplacian (f := f) (m := m) (k := k + 1) (j := k) (by omega) (by omega)
          (by
            rw [Nat.cast_succ]
            exact (SobolevFieldSpace.normalizedVortex hm f _ c).mem_framedFieldSpace)
          (SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).continuous).symm :
            realSubmodule ℂ (k.cast_nonneg : (0 : ℝ) ≤ k) →L[ℝ]
            realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))).comp
        ((realSobolevGaugeAdjoint f m hk
            ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)).comp
          (fderiv ℝ (fun c' ↦ (SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c').realSubRef
            (k.cast_add_one_pos (α := ℝ)).le) c)) := by
  ext1 v
  set u := gaugeVelocity hm c v
  have hu : ContDiff ℝ 2 u := (contDiff_gaugeVelocity hm c v).of_le (by simp)
  symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, realGaugeLaplacian_symm_apply_eq_iff (by omega) (by omega) hk,
    continuousRep_realSobolevGaugeVelocity hm (by norm_cast; omega),
    continuousRep_realSobolevGaugeAdjoint hk,
    SobolevFieldSpace.continuousRepField_fderiv_realSubRef_normalizedVortex hm f
      (by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          linarith)]
  intro φ hφ hc
  -- Green's identity moves `d₀* d₀` onto `u`, which solves `d₀* d₀ u = d₀* ∂_v y_c`.
  rw [integral_mul_gaugeAdjoint_gaugeDirection (hφ.of_le (by simp)),
    integral_mul_neg_laplacian_add_mul_eq_integral_neg_laplacian_add_mul_mul hu φ hφ hc]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [SobolevFieldSpace.coe_normalizedVortex]
  rw [← gaugeAdjoint_gaugeDirection _ hu.contDiffAt, gaugeAdjoint_gaugeDirection_gaugeVelocity]

/-- **The gauge velocity is smooth over the divisor space.** For `m ≥ 1` and `s ≥ 0`, the gauge
velocity of the normalized vortex `y_c`, as a bounded real-linear map from the directions
`v ∈ ℂᵐ` to the real elements of `H^s(ℂ)`, is a smooth function of the divisor coefficients
`c ∈ ℂᵐ`, collisions of zeros included. -/
theorem contDiff_realSobolevGaugeVelocity (h : 0 ≤ s) :
    ContDiff ℝ ∞ (realSobolevGaugeVelocity hm h) := by
  set k := max 2 ⌈s⌉₊
  have hk : 2 ≤ k := le_max_left _ _
  have hsk : s ≤ ((k + 2 : ℕ) : ℝ) := by
    have : (⌈s⌉₊ : ℝ) ≤ k := by exact_mod_cast le_max_right 2 ⌈s⌉₊
    push_cast
    linarith [Nat.le_ceil s]
  -- The gauge velocity in `H^s` is the one in `H^(k+2)` followed by the inclusion.
  set R : realSubmodule ℂ (Nat.cast_nonneg (k + 2) : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)) →L[ℝ]
      realSubmodule ℂ h :=
    (realPartCLM ℂ h).comp (((inclusion hsk).restrictScalars ℝ).comp (realSubmodule ℂ _).subtypeL)
  have hR : realSobolevGaugeVelocity hm h =
      fun c ↦ R.comp (realSobolevGaugeVelocity hm (Nat.cast_nonneg (k + 2)) c) := by
    funext c
    refine ContinuousLinearMap.ext fun v ↦ ((eq_realSobolevGaugeVelocity_iff hm h).2 ?_).symm
    filter_upwards [coeFn_inclusionLp_realPartCLM (h := h)
        (inclusion hsk (realSobolevGaugeVelocity hm (Nat.cast_nonneg (k + 2)) c v : H^{_}(ℂ))),
      coeFn_inclusionLp_realSobolevGaugeVelocity hm (Nat.cast_nonneg (k + 2)) c v] with z h₁ h₂
    simp only [R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Submodule.subtypeL_apply, h₁, inclusionLp_inclusion, h₂, Complex.ofReal_re]
  -- In `H^(k+2)` the gauge velocity is `(d₀* d₀)⁻¹ ∘ d₀* ∘ ∂_c y_c`, a composite of smooth maps.
  have hy := SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm (default : ContDiffBump
    (0 : ℝ)) (k.cast_add_one_pos (α := ℝ)).le
  have hU : ContDiff ℝ ∞ (realSobolevGaugeVelocity hm (Nat.cast_nonneg (k + 2))) := by
    rw [funext (realSobolevGaugeVelocity_eq_realGaugeLaplacian_symm_comp hm default hk)]
    exact (contDiff_realGaugeLaplacian_symm_normalizedVortex hm default hk).clm_comp
      ((((contDiff_realSobolevGaugeAdjoint hk).of_le le_top).comp hy).clm_comp
        (hy.fderiv_right le_rfl))
  rw [hR]
  exact contDiff_const.clm_comp hU

/-- **The gauge velocity is jointly smooth.** For `m ≥ 1`, the gauge velocity `u_c(v)(z)` of the
normalized vortex `y_c` is a smooth function of the divisor coefficients `c`, the direction `v` and
the point `z` together, collisions of zeros included. -/
theorem contDiff_gaugeVelocity_uncurry :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ ↦ gaugeVelocity hm p.1 p.2.1 p.2.2 := by
  refine contDiff_infty.2 fun n ↦ ?_
  have h₀ : (0 : ℝ) ≤ n + 2 := by positivity
  have hn : (Module.finrank ℝ ℂ : ℝ) + 2 * n < 2 * (n + 2) := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  -- In `H^(n+2)` the gauge velocity is smooth in `(c, v)`, and the Sobolev embedding of a `Cⁿ`
  -- family in `H^(n+2)` is `Cⁿ` jointly in the parameter and the point.
  have hU : ContDiff ℝ n fun p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ ↦
      (realSobolevGaugeVelocity hm h₀ p.1 p.2.1 : H^{(n : ℝ) + 2}(ℂ)) :=
    ((realSubmodule ℂ h₀).subtypeL.contDiff.comp
      ((((contDiff_realSobolevGaugeVelocity hm h₀).comp contDiff_fst).clm_apply
        (contDiff_fst.comp contDiff_snd)).of_le (by exact_mod_cast le_top)))
  have h := ContDiff.toZeroAtInfty_apply hn hU (contDiff_snd.comp contDiff_snd)
  convert Complex.reCLM.contDiff.comp h using 1
  ext p
  simp only [Function.comp_apply, Complex.reCLM_apply]
  rw [toZeroAtInfty_coe_apply_eq_continuousRep, continuousRep_realSobolevGaugeVelocity hm
    (by linarith), Complex.ofReal_re]

/-- **The kernel fields are jointly smooth.** For `m ≥ 1`, the kernel field `E_c⁻¹ v` of the
gauge-fixed operator at the normalized vortex `y_c` with divisor coordinates `v`
(`TauCeti.Vortex.normalizedVortexKernelEquiv`), evaluated at the point `z`, is a smooth function of
`c`, `v` and `z` together, collisions of zeros included. -/
theorem contDiff_normalizedVortexKernelEquiv_symm_uncurry :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ ↦
      ((normalizedVortexKernelEquiv hm p.1).symm p.2.1 : ℂ → EuclideanSpace ℝ (Fin 4)) p.2.2 := by
  -- The kernel field is the velocity `∂_v y_c` minus the infinitesimal gauge transformation of
  -- the gauge velocity `u_c(v)`, both jointly smooth.
  have hK (p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) :
      ((normalizedVortexKernelEquiv hm p.1).symm p.2.1 : ℂ → EuclideanSpace ℝ (Fin 4)) p.2.2 =
        fderiv ℝ (fun c' ↦ normalizedVortex c' p.2.2) p.1 p.2.1 -
          gaugeDirection (normalizedVortex p.1) (gaugeVelocity hm p.1 p.2.1) p.2.2 := by
    rw [eq_sub_iff_add_eq,
      congrFun (fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm p.1 p.2.1) p.2.2,
      Pi.add_apply]
  simp_rw [hK]
  have hy : ContDiff ℝ ∞ (Function.uncurry fun (p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ)
      (c' : Fin m → ℂ) ↦ normalizedVortex c' p.2.2) :=
    contDiff_normalizedVortex_uncurry.comp (contDiff_snd.prodMk (contDiff_snd.comp
      (contDiff_snd.comp contDiff_fst)))
  have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ) (z : ℂ) ↦
      gaugeVelocity hm p.1 p.2.1 z) :=
    (contDiff_gaugeVelocity_uncurry hm).comp
      (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
  have hdu (w : ℂ) : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ ↦
      fderiv ℝ (gaugeVelocity hm p.1 p.2.1) p.2.2 w :=
    (hu.fderiv (contDiff_snd.comp contDiff_snd) le_rfl).clm_apply contDiff_const
  have hu' : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ ↦
      gaugeVelocity hm p.1 p.2.1 p.2.2 :=
    contDiff_gaugeVelocity_uncurry hm
  have hx (i : Fin 4) : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × (Fin m → ℂ) × ℂ ↦
      normalizedVortex p.1 p.2.2 i :=
    contDiff_euclidean.1 (contDiff_normalizedVortex_uncurry.comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))) i
  refine ((hy.fderiv contDiff_fst le_rfl).clm_apply (contDiff_fst.comp contDiff_snd)).sub
    (contDiff_euclidean.2 fun i ↦ ?_)
  fin_cases i
  · simpa using (hdu 1).neg
  · simpa using (hdu Complex.I).neg
  · simpa using (hu'.mul (hx 3)).neg
  · simpa using hu'.mul (hx 2)

end GaugeVelocity

end TauCeti.Vortex
