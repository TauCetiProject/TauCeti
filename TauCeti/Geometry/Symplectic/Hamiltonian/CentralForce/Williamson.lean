/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Nondegenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.SingularPoint.Williamson
import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.SingularPoint

/-!
# The Williamson types of the circular orbits of a planar central force

Let `F = (H, L)` be the energy–momentum map of a planar central force
(`TauCeti.centralForceEnergyMomentumMap`), with mass `m > 0`, `H = ‖p‖² / (2m) + U(‖q‖)` and `L` the
angular momentum. A point `x = (q, p)` of a circular orbit, `⟪q, p⟫ = 0` with `r = ‖q‖` a critical
point of the effective potential `U_L(r) = L² / (2 m r²) + U(r)`, is a point of rank one of `F`,
and it is a nondegenerate point exactly when `U_L''(r) ≠ 0`
(`TauCeti.isNondegeneratePoint_centralForceEnergyMomentumMap_iff`).

This file computes its Williamson type. The critical functions at `x` are the multiples of
`H - Ω L`, `Ω = L / (m r²)`
(`TauCeti.comp_centralForceEnergyMomentumMap_eq_smul_of_comp_fderiv_eq_zero`), so the transversal
Hessians span the line of the transversal Hessian of `H - Ω L`, whose normal form gives the type.

* At a nondegenerate minimum of the effective potential, `U_L''(r) > 0`, the transversal Hessian
  of `H - Ω L` is a positive multiple of the elliptic block `(x² + y²) / 2` of a Darboux basis
  (`exists_isDarbouxBasis_hessianQuadraticForm_centralForceHamiltonian_sub_eq_smul_elliptic`),
  and the type is one elliptic block, `(k_e, k_h, k_f) = (1, 0, 0)`
  (`TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero`).
* At a nondegenerate maximum, `U_L''(r) < 0`, it is a positive multiple of the hyperbolic block
  `x y` of a Darboux basis
  (`exists_isDarbouxBasis_hessianQuadraticForm_centralForceHamiltonian_sub_eq_smul_hyperbolic`),
  and the type is one hyperbolic block, `(0, 1, 0)`
  (`TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero`).

Both match the dimension count `k_e + k_h + 2 k_f = n - r = 2 - 1`. Since the type is unique and
only nondegenerate points have one, the type of a circular orbit is `(1, 0, 0)` exactly at a
nondegenerate minimum and `(0, 1, 0)` exactly at a nondegenerate maximum of the effective
potential (`TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero_iff`,
`TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero_iff`). This refines the
spectral description of the linearized radial motion in
`TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Stability`: elliptic at minima and
hyperbolic at maxima.

## Main results

* `TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero`: a nondegenerate minimum
  of the effective potential is of elliptic type.
* `TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero`: a nondegenerate maximum
  of the effective potential is of hyperbolic type.
* `TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero_iff`,
  `TauCeti.hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero_iff`: the type is
  determined by the sign of `U_L''(r)`.

## References

* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Chapter 1.
* E. Miranda and N. T. Zung, *Equivariant normal form for nondegenerate singular orbits of
  integrable Hamiltonian systems*, Annales scientifiques de l'École Normale Supérieure 37 (2004),
  819–839, Section 2.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (b : OrthonormalBasis (Fin 2) ℝ V) {m : ℝ} {U : ℝ → ℝ} {x : V × V}

/-- At a point of a circular orbit, the energy–momentum map is nondegenerate exactly when
`U_L''(‖q‖) ≠ 0`; here the circular-orbit condition is `U'(‖q‖) = L² / (m ‖q‖³)`. -/
private theorem isNondegeneratePoint_centralForceEnergyMomentumMap_iff_of_deriv_eq (hm : m ≠ 0)
    (hU : ContDiffAt ℝ 2 U ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : deriv U ‖x.1‖ = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3)) :
    stdSymplecticForm.IsNondegeneratePoint (centralForceEnergyMomentumMap b m U) x ↔
      iteratedDeriv 2 (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖ ≠ 0 :=
  isNondegeneratePoint_centralForceEnergyMomentumMap_iff b hm hq hU h0
    ((deriv_effectivePotential_eq_zero_iff (hU.differentiableAt two_ne_zero)
      (norm_ne_zero_iff.2 hq)).2 hU')

/-- At a nondegenerate point of a circular orbit, if the transversal Hessian of the critical
function `H - Ω L` is a nonzero multiple `ν B` of a quadratic form `B` on the transversal plane,
then the transversal Hessians span the line of `B`, so the point has the Williamson type of `B`. -/
private theorem hasWilliamsonTypeAt_centralForceEnergyMomentumMap_of_forall_eq_mul (hm : m ≠ 0)
    (hU : ContDiffAt ℝ 2 U ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : deriv U ‖x.1‖ = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3))
    (hnd : iteratedDeriv 2 (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖ ≠ 0)
    {B : Fin 1 → QuadraticForm ℝ ((stdSymplecticForm (V := V)).ReducedSpace
      (fderiv ℝ (centralForceEnergyMomentumMap b m U) x).ker)} {ν : ℝ} (hν : ν ≠ 0)
    (hH : ∀ u : (fderiv ℝ (centralForceEnergyMomentumMap b m U) x).ker,
      hessianQuadraticForm (fun y ↦ centralForceHamiltonian m U y -
        angularMomentum (b 0) (b 1) x / (m * ‖x.1‖ ^ 2) * angularMomentum (b 0) (b 1) y) x u =
          ν * B 0 (Submodule.Quotient.mk u))
    {kₑ kₕ k_f : ℕ}
    (hP : ((stdSymplecticForm (V := V)).reduction _).HasWilliamsonType B kₑ kₕ k_f) :
    stdSymplecticForm.HasWilliamsonTypeAt (centralForceEnergyMomentumMap b m U) x kₑ kₕ k_f := by
  have hUd : HasDerivAt U (deriv U ‖x.1‖) ‖x.1‖ := (hU.differentiableAt two_ne_zero).hasDerivAt
  have hnd' :=
    (isNondegeneratePoint_centralForceEnergyMomentumMap_iff_of_deriv_eq b hm hU hq h0 hU').2 hnd
  -- Each transversal Hessian is the multiple `ℓ(1, 0) ν` of `B 0`.
  have hfam (ℓ : {ℓ : (Fin 2 → ℝ) →L[ℝ] ℝ //
      ℓ.comp (fderiv ℝ (centralForceEnergyMomentumMap b m U) x) = 0}) (hQ) :
      stdSymplecticForm.reducedQuadraticForm (fderiv ℝ (centralForceEnergyMomentumMap b m U) x).ker
        (hessianQuadraticForm (ℓ.val ∘ centralForceEnergyMomentumMap b m U) x) hQ =
          (ℓ.val (Pi.single 0 1) * ν) • B 0 := by
    ext y
    induction y using Submodule.Quotient.induction_on with
    | H u =>
      rw [SymplecticForm.reducedQuadraticForm_mk,
        comp_centralForceEnergyMomentumMap_eq_smul_of_comp_fderiv_eq_zero b hUd hq h0 hU'
          ℓ.property,
        hessianQuadraticForm_smul, smul_apply, hH u]
      simp [mul_assoc]
  -- The critical functional `ℓ₀` with `ℓ₀ ∘ F = H - Ω L` has transversal Hessian `ν • B 0`.
  obtain ⟨ℓ₀, hℓ₀, hcomp⟩ :=
    exists_comp_fderiv_centralForceEnergyMomentumMap_eq_zero_and_comp_eq b hUd hq h0 hU'
  refine SymplecticForm.hasWilliamsonTypeAt_iff.2
    ⟨hnd', (SymplecticForm.hasWilliamsonType_iff_of_span_eq ?_).2 hP⟩
  rw [Set.range_unique (f := B), Fin.default_eq_zero]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨ℓ, rfl⟩
    dsimp only
    rw [hfam]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    refine (Submodule.smul_mem_iff _ hν).1 (Submodule.subset_span ⟨⟨ℓ₀, hℓ₀⟩, ?_⟩)
    ext y
    induction y using Submodule.Quotient.induction_on with
    | H u =>
      simp only [SymplecticForm.reducedQuadraticForm_mk, hcomp, smul_apply, smul_eq_mul]
      exact hH u

/-- **A stable circular orbit has Williamson type `(1, 0, 0)`.** At a point `x = (q, p)` of a
circular orbit of a planar central force with `m > 0`, `⟪q, p⟫ = 0` and
`U'(‖q‖) = L² / (m ‖q‖³)`, at which `‖q‖` is a nondegenerate minimum of the effective potential,
`U_L''(‖q‖) > 0`, the energy–momentum map has a nondegenerate point of Williamson type
`(1, 0, 0)`: its transversal Hessians span the line of one elliptic block. -/
theorem hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero (hm : 0 < m)
    (hU : ContDiffAt ℝ 2 U ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : deriv U ‖x.1‖ = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3))
    (hmin : 0 < iteratedDeriv 2 (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖) :
    stdSymplecticForm.HasWilliamsonTypeAt (centralForceEnergyMomentumMap b m U) x 1 0 0 := by
  obtain ⟨e, ν, he, hν, hH⟩ :=
    exists_isDarbouxBasis_hessianQuadraticForm_centralForceHamiltonian_sub_eq_smul_elliptic b hm
      hU hq h0 hU' hmin
  exact hasWilliamsonTypeAt_centralForceEnergyMomentumMap_of_forall_eq_mul b hm.ne' hU hq h0 hU'
    hmin.ne' hν.ne' hH he.hasWilliamsonType_elliptic

/-- **An unstable circular orbit has Williamson type `(0, 1, 0)`.** At a point `x = (q, p)` of a
circular orbit of a planar central force with `m > 0`, `⟪q, p⟫ = 0` and
`U'(‖q‖) = L² / (m ‖q‖³)`, at which `‖q‖` is a nondegenerate maximum of the effective potential,
`U_L''(‖q‖) < 0`, the energy–momentum map has a nondegenerate point of Williamson type
`(0, 1, 0)`: its transversal Hessians span the line of one hyperbolic block. -/
theorem hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero (hm : 0 < m)
    (hU : ContDiffAt ℝ 2 U ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : deriv U ‖x.1‖ = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3))
    (hmax : iteratedDeriv 2 (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖ < 0) :
    stdSymplecticForm.HasWilliamsonTypeAt (centralForceEnergyMomentumMap b m U) x 0 1 0 := by
  obtain ⟨e, ν, he, hν, hH⟩ :=
    exists_isDarbouxBasis_hessianQuadraticForm_centralForceHamiltonian_sub_eq_smul_hyperbolic b hm
      hU hq h0 hU' hmax
  exact hasWilliamsonTypeAt_centralForceEnergyMomentumMap_of_forall_eq_mul b hm.ne' hU hq h0 hU'
    hmax.ne hν.ne' hH he.hasWilliamsonType_hyperbolic

/-- **The Williamson type of a circular orbit is elliptic exactly at a minimum.** At a point
`x = (q, p)` of a circular orbit of a planar central force with `m > 0`, the energy–momentum map
has Williamson type `(1, 0, 0)` exactly when `U_L''(‖q‖) > 0`. -/
theorem hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero_iff (hm : 0 < m)
    (hU : ContDiffAt ℝ 2 U ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : deriv U ‖x.1‖ = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3)) :
    stdSymplecticForm.HasWilliamsonTypeAt (centralForceEnergyMomentumMap b m U) x 1 0 0 ↔
      0 < iteratedDeriv 2 (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖ := by
  refine ⟨fun h ↦ ?_,
    hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero b hm hU hq h0 hU'⟩
  -- Otherwise the point is of the hyperbolic type `(0, 1, 0)`, or degenerate.
  rcases lt_trichotomy (iteratedDeriv 2
    (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖) 0 with hmax | hzero | hmin
  · exact absurd (h.unique (hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero b hm hU
      hq h0 hU' hmax)).1 one_ne_zero
  · exact absurd hzero ((isNondegeneratePoint_centralForceEnergyMomentumMap_iff_of_deriv_eq b hm.ne'
      hU hq h0 hU').1 h.isNondegeneratePoint)
  · exact hmin

/-- **The Williamson type of a circular orbit is hyperbolic exactly at a maximum.** At a point
`x = (q, p)` of a circular orbit of a planar central force with `m > 0`, the energy–momentum map
has Williamson type `(0, 1, 0)` exactly when `U_L''(‖q‖) < 0`. -/
theorem hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero_iff (hm : 0 < m)
    (hU : ContDiffAt ℝ 2 U ‖x.1‖) (hq : x.1 ≠ 0) (h0 : ⟪x.1, x.2⟫_ℝ = 0)
    (hU' : deriv U ‖x.1‖ = angularMomentum (b 0) (b 1) x ^ 2 / (m * ‖x.1‖ ^ 3)) :
    stdSymplecticForm.HasWilliamsonTypeAt (centralForceEnergyMomentumMap b m U) x 0 1 0 ↔
      iteratedDeriv 2 (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖ < 0 := by
  refine ⟨fun h ↦ ?_,
    hasWilliamsonTypeAt_centralForceEnergyMomentumMap_zero_one_zero b hm hU hq h0 hU'⟩
  -- Otherwise the point is degenerate, or of the elliptic type `(1, 0, 0)`.
  rcases lt_trichotomy (iteratedDeriv 2
    (effectivePotential m (angularMomentum (b 0) (b 1) x) U) ‖x.1‖) 0 with hmax | hzero | hmin
  · exact hmax
  · exact absurd hzero ((isNondegeneratePoint_centralForceEnergyMomentumMap_iff_of_deriv_eq b hm.ne'
      hU hq h0 hU').1 h.isNondegeneratePoint)
  · exact absurd (h.unique (hasWilliamsonTypeAt_centralForceEnergyMomentumMap_one_zero_zero b hm hU
      hq h0 hU' hmin)).1 zero_ne_one

end TauCeti
