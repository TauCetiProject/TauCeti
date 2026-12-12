/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
public import TauCeti.Geometry.Symplectic.Floer.StripAction.Isotropic
import TauCeti.Analysis.ODE.BoundaryValue
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Exponential decay of Floer half-strips at a nondegenerate chord

Let `(V, ω)` be a finite-dimensional symplectic vector space, `L₀` and `L₁` isotropic subspaces,
for instance Lagrangian ones, and `H : ℝ → V → ℝ` a `C²` Hamiltonian. A *chord* from `L₀` to `L₁`
is a solution `x` of `x' = X_{H_t}(x)` with `x 0 ∈ L₀` and `x 1 ∈ L₁`. It is *nondegenerate* when
the propagator `Ψ = TauCeti.dysonSeriesLeft S` of the linearized equation `ζ' = S_t ζ`,
`S_t = dX_{H_t}(x(t))`, satisfies `Ψ(1) L₀ ∩ L₁ = 0`: the linearized flow moves `L₀` off `L₁`.
For Lagrangian subspaces this is the transversality of the time-one image of `L₀` to `L₁`, the
condition under which `x` is a generator of the Floer complex of the pair, and it makes `x` an
isolated critical point of the action of paths from `L₀` to `L₁`.

This file proves the strip counterparts of the exponential decay results of
`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay` for cylinders. The two estimates near the
chord are the cases of
`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_forall_norm_le` and
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_forall_norm_le` for the boundary
condition `ξ 0 ∈ L₀`, `ξ 1 ∈ L₁`, whose linearized a priori estimate is
`TauCeti.exists_forall_norm_le_mul_integral_norm_of_disjoint`.

**Paths near a nondegenerate chord.** There are `δ > 0` and `C ≥ 0` such that every `C¹` path `γ`
from `L₀` to `L₁` which is `δ`-close to `x` satisfies `‖γ - x‖ ≤ C ∫₀¹ ‖γ' - X_{H_t}(γ)‖`
(`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_disjoint`) and
`|A_H(γ) - A_H(x)| ≤ C ∫₀¹ ‖γ' - X_{H_t}(γ)‖²`
(`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_disjoint`). In the second
estimate the action `A_H(γ) = ½ ∫₀¹ ω(γ, γ') + ∫₀¹ H_t(γ)` of
`TauCeti.SymplecticForm.hamiltonianAction` has no term linear in `γ - x`, because the endpoint terms
`ω(x, γ - x)` vanish at `t = 0` and `t = 1` on the isotropic `L₀` and `L₁`.

**Exponential decay of the energy.** Let `u` be a `C²` solution of the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the half-strip `(a, ∞) × [0, 1]`, with `u(s, 0) ∈ L₀`,
`u(s, 1) ∈ L₁`, uniformly tame `J` and finite energy, whose paths `u(s, ·)` converge uniformly
on `[0, 1]` to the nondegenerate chord `x`. Then the actions `A(s)` of the paths `u(s, ·)`
converge exponentially fast to `A_H(x)`
(`TauCeti.SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint`), and
the energy of `u` over `[s, ∞) × [0, 1]`, which is `A_H(x) - A(s)`, decays exponentially in `s`
(`SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint`).
These are the cases of
`SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le` and
`exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le` for this
boundary condition: the primitive `ω(γ, γ')` vanishes along the horizontal sides in the isotropic
`L₀` and `L₁` (`TauCeti.SymplecticForm.integral_symplecticForm_deriv_eq_of_isIsotropic`), so they
contribute equally to the area.

**Exponential convergence.** If moreover `∂_s u` is bounded, the paths converge to `x`
exponentially fast: eventually `‖u(s, t) - x(t)‖ ≤ C exp (-κ s)` for `t ∈ [0, 1]`
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp_of_disjoint`), by the case of
`TauCeti.SymplecticForm.exists_eventually_norm_sub_le_exp_of_forall_norm_le` for this boundary
condition. The slice estimates are likewise the cases of the `_of_forall_norm_le` statements of
`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay`.

Finite-energy Floer strips between Lagrangians in a symplectic manifold are read in this linear
model near their ends; the exponential convergence of their ends to the generating chords is what
places the moduli spaces of strips counted by the Floer differential in weighted Sobolev spaces.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_forall_norm_sub_le_mul_integral_of_disjoint`: a path from `L₀` to `L₁` near a
  nondegenerate chord is uniformly within a constant times the `L¹` norm of its defect.
* `exists_abs_hamiltonianAction_sub_le_of_disjoint`: the action difference near a nondegenerate
  chord is bounded by the squared `L²` norm of the defect.
* `exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_disjoint`: the action
  defect of a path of a Floer strip near a nondegenerate chord is bounded by the energy of its
  slice.
* `exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint`: such a path is
  uniformly within a constant times the square root of the energy of its slice.
* `exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint`: such a
  path is close to the chord in terms of the energy of a window `[s, s + h]` and a bound on `∂_s u`.
* `exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint`: the actions of the paths of
  a finite-energy Floer half-strip asymptotic to a nondegenerate chord converge exponentially fast
  to the action of the chord.
* `exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint`: the energy of a
  finite-energy Floer half-strip asymptotic to a nondegenerate chord decays exponentially.
* `exists_pos_eventually_norm_sub_le_exp_of_disjoint`: a finite-energy Floer half-strip with
  bounded `∂_s u` converges exponentially to its nondegenerate asymptotic chord.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the exponential convergence of finite-energy strips at transverse intersections).
* J. Robbin and D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire **18** (2001), 573–612.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the action estimate behind exponential decay, for cylinders).
-/

public section

open Set Filter Topology MeasureTheory Function intervalIntegral Metric
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {x : ℝ → V} {L₀ L₁ : Submodule ℝ V}

/-- At an orbit `x` of `X_{H_t}` with `Ψ(1) L₀ ∩ L₁ = 0`, the linearized equation
`ξ' = S_t ξ + f`, `S_t = dX_{H_t}(x(t))`, satisfies `‖ξ t‖ ≤ C₀ ∫₀¹ ‖f‖` on `[0, 1]` for its
solutions from `L₀` to `L₁`. -/
private theorem exists_forall_norm_le_mul_integral_norm_of_disjoint_map
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      w 0 ∈ L₀ ∧ w 1 ∈ L₁ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖ := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc) zero_le_one hnd
  exact ⟨C₀, hC₀, fun w f hf hw h ↦ hA hf hw h.1 h.2⟩

/-- **Paths near a nondegenerate chord.** Let `H` be a `C²` Hamiltonian and let `x` be a chord of
its Hamiltonian vector field from `L₀` to `L₁`, nondegenerate in the sense that the propagator `Ψ`
of the linearized equation `ζ' = dX_{H_t}(x(t)) ζ` satisfies `Ψ(1) L₀ ∩ L₁ = 0`. Then there are
`δ > 0` and `C ≥ 0` such that every path `γ` with continuous derivative `γ'`, `γ 0 ∈ L₀`,
`γ 1 ∈ L₁` and `‖γ t - x t‖ ≤ δ` on `[0, 1]` satisfies
`‖γ t - x t‖ ≤ C ∫₀¹ ‖γ' - X_{H_s}(γ)‖ ds` on `[0, 1]`. In particular `x` is the only chord from
`L₀` to `L₁` in this neighbourhood. -/
theorem exists_forall_norm_sub_le_mul_integral_of_disjoint (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      γ 0 ∈ L₀ → γ 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ t - x t‖ ≤ C * ∫ s in (0 : ℝ)..1, ‖γ' s - ω.hamiltonianVectorField (H s) (γ s)‖ := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_forall_norm_sub_le_mul_integral_of_forall_norm_le hH hx hC₀ hA
  exact ⟨δ, hδ, C, hC, fun hγ' hγ hγ0 hγ1 ↦ h hγ' hγ ⟨sub_mem hγ0 hx0, sub_mem hγ1 hx1⟩⟩

/-- **The action near a nondegenerate chord.** Let `L₀` and `L₁` be isotropic, let `H` be a `C²`
Hamiltonian and let `x` be a chord of its Hamiltonian vector field from `L₀` to `L₁` with
`Ψ(1) L₀ ∩ L₁ = 0` for the propagator `Ψ` of the linearized equation `ζ' = dX_{H_t}(x(t)) ζ`. Then
there are `δ > 0` and `C ≥ 0` such that every path `γ` with continuous derivative `γ'`,
`γ 0 ∈ L₀`, `γ 1 ∈ L₁` and `‖γ t - x t‖ ≤ δ` on `[0, 1]` satisfies
`|A_H(γ) - A_H(x)| ≤ C ∫₀¹ ‖γ' - X_{H_t}(γ)‖² dt`. -/
theorem exists_abs_hamiltonianAction_sub_le_of_disjoint (hL₀ : ω.IsIsotropic L₀)
    (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      γ 0 ∈ L₀ → γ 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) →
      |ω.hamiltonianAction H γ - ω.hamiltonianAction H x| ≤
        C * ∫ t in (0 : ℝ)..1, ‖γ' t - ω.hamiltonianVectorField (H t) (γ t)‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  -- The endpoint terms `ω(x, ξ)` vanish on the isotropic `L₀` and `L₁`.
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_abs_hamiltonianAction_sub_le_of_forall_norm_le hH hx hC₀ hA
    fun w hw ↦ by rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]
  exact ⟨δ, hδ, C, hC, fun hγ' hγ hγ0 hγ1 ↦ h hγ' hγ ⟨sub_mem hγ0 hx0, sub_mem hγ1 hx1⟩⟩

variable {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V} {a c M : ℝ}

/-- **The action defect of a Floer slice near a nondegenerate chord.** Let `L₀` and `L₁` be
isotropic, `H` a `C²` Hamiltonian, `x` a nondegenerate chord from `L₀` to `L₁` as in
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_disjoint`, and `c > 0` and `M`
tameness constants. Then there are `δ > 0` and `K > 0` with the following property. Let `u` be `C¹`
on an open set containing the line `{s} × ℝ`, with `u(s, 0) ∈ L₀` and `u(s, 1) ∈ L₁`, solving the
Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` along the slice at `s` for almost complex
structures satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there. If the path `u(s, ·)` is
`δ`-close to `x` on `[0, 1]`, its action is within `K` times the energy of its slice:
`|A_H(u(s, ·)) - A_H(x)| ≤ K ∫₀¹ e(s, t) dt`. The constants depend only on `ω`, `H`, `x`, `L₀`,
`L₁`, `c` and `M`, not on `u`, `J` or `s`. -/
theorem exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_disjoint
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 < K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      u (s, 0) ∈ L₀ → u (s, 1) ∈ L₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      |ω.hamiltonianAction H (fun t ↦ u (s, t)) - ω.hamiltonianAction H x| ≤
        K * ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  -- The endpoint terms `ω(x, ξ)` vanish on the isotropic `L₀` and `L₁`.
  obtain ⟨δ, hδ, K, hK, h⟩ :=
    exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx
      hC₀ hA (fun w hw ↦ by
        rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]) c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hsU hu0 hu1 ↦ h hU hu hsU ⟨sub_mem hu0 hx0, sub_mem hu1 hx1⟩⟩

/-- **A Floer slice near a nondegenerate chord.** Let `H` be a `C²` Hamiltonian, `x` a
nondegenerate chord from `L₀` to `L₁` as in
`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_disjoint`, and `c > 0` and `M`
tameness constants. There are `δ > 0` and `K ≥ 0`, depending only on `ω`, `H`, `x`, `L₀`, `L₁`,
`c` and `M`, such that every path `u(s, ·)` from `L₀` to `L₁` of a Floer solution which is
`δ`-close to `x` on `[0, 1]` is uniformly within `K` times the square root of the energy of its
slice: `‖u(s, t) - x(t)‖ ≤ K √(∫₀¹ e(s, t) dt)` for `t ∈ [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      u (s, 0) ∈ L₀ → u (s, 1) ∈ L₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ K *
        √(∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨δ, hδ, K, hK, h⟩ :=
    exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx hC₀
      hA c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hsU hu0 hu1 ↦ h hU hu hsU ⟨sub_mem hu0 hx0, sub_mem hu1 hx1⟩⟩

/-- **A path near a nondegenerate chord from the energy of a window.** Let `H` be a `C²`
Hamiltonian, `x` a nondegenerate chord from `L₀` to `L₁` as in
`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_disjoint`, and `c > 0` and `M`
tameness constants. There are `δ > 0` and `K ≥ 0`, depending only on `ω`, `H`, `x`, `L₀`, `L₁`,
`c` and `M`, with the following property. Let `u` be `C¹` on an open set containing
`[s, s + h] × ℝ`, `h > 0`, with `u(r, 0) ∈ L₀` and `u(r, 1) ∈ L₁` for `r ∈ [s, s + h]`, solving the
Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[s, s + h] × [0, 1]` for almost complex
structures satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there, `δ`-close to `x` there,
and with `‖∂_s u‖ ≤ L` there. Then for `t ∈ [0, 1]`, `‖u(s, t) - x(t)‖ ≤ L h + K √(W / h)`, where
`W` is the energy of `u` over `[s, s + h] × [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s h L : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U →
      Icc s (s + h) ×ˢ univ ⊆ U → 0 < h → (∀ r ∈ Icc s (s + h), u (r, 0) ∈ L₀) →
      (∀ r ∈ Icc s (s + h), u (r, 1) ∈ L₁) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) / h) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨δ, hδ, K, hK, hwin⟩ :=
    exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH
      hx hC₀ hA c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hR hh hu0 hu1 ↦ hwin hU hu hR hh fun r hr ↦
    ⟨sub_mem (hu0 r hr) hx0, sub_mem (hu1 r hr) hx1⟩⟩

/-- The uniform limit on `[0, 1]` of paths from `L₀` to `L₁` runs from `L₀` to `L₁`. -/
private theorem mem_and_mem_of_tendstoUniformlyOn
    (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀) (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) : x 0 ∈ L₀ ∧ x 1 ∈ L₁ :=
  ⟨L₀.isClosed_of_finiteDimensional.mem_of_tendsto (hux.tendsto_at (left_mem_Icc.2 zero_le_one))
      ((eventually_gt_atTop a).mono hu0),
    L₁.isClosed_of_finiteDimensional.mem_of_tendsto (hux.tendsto_at (right_mem_Icc.2 zero_le_one))
      ((eventually_gt_atTop a).mono hu1)⟩

/-- **Exponential convergence of the action at a nondegenerate chord.** Let `L₀` and `L₁` be
isotropic, `H` a `C²` Hamiltonian, and `u` a `C²` solution of the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the half-strip `s > a`, with `u(s, 0) ∈ L₀` and
`u(s, 1) ∈ L₁`, almost complex structures satisfying `c ‖v‖² ≤ ω(v, J z v)` and
`‖J z v‖ ≤ M ‖v‖` with `c > 0`, and finite energy. Suppose that the paths `u(s, ·)` converge
uniformly on `[0, 1]` as `s → ∞` to a chord `x` of `X_{H_t}` which is nondegenerate: the
propagator `Ψ` of `ζ' = dX_{H_t}(x(t)) ζ` satisfies `Ψ(1) L₀ ∩ L₁ = 0`. Then the actions of the
paths converge exponentially fast to the action of `x`: eventually
`|A_H(x) - A_H(u(s, ·))| ≤ C exp (-κ s)`, for some `κ > 0`. -/
theorem exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀)
    (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop,
      |ω.hamiltonianAction H x - ω.hamiltonianAction H (fun t ↦ u (s, t))| ≤
        C * Real.exp (-(κ * s)) := by
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  -- The endpoint terms `ω(x, ξ)` and the primitive along the horizontal sides vanish on the
  -- isotropic `L₀` and `L₁`.
  exact exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le hH hx hC₀ hA
    (fun w hw ↦ by rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]) hu
    (fun s hs ↦ ⟨sub_mem (hu0 s hs) hx0, sub_mem (hu1 s hs) hx1⟩)
    (fun _ _ hs₁ h ↦ integral_symplecticForm_deriv_eq_of_isIsotropic hL₀ hL₁ h
      (fun s hs ↦ hu0 s (hs₁.trans_le hs.1)) fun s hs ↦ hu1 s (hs₁.trans_le hs.1))
    hc hJc hJM hfloer hE hux

/-- **Exponential decay of the energy at a nondegenerate chord.** Let `L₀` and `L₁` be isotropic,
`H` a `C²` Hamiltonian, and `u` a `C²` solution of the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the half-strip `s > a`, with `u(s, 0) ∈ L₀` and
`u(s, 1) ∈ L₁`, almost complex structures satisfying `c ‖v‖² ≤ ω(v, J z v)` and
`‖J z v‖ ≤ M ‖v‖` with `c > 0`, and finite energy. Suppose that the paths `u(s, ·)` converge
uniformly on `[0, 1]` as `s → ∞` to a chord `x` of `X_{H_t}` which is nondegenerate: the
propagator `Ψ` of `ζ' = dX_{H_t}(x(t)) ζ` satisfies `Ψ(1) L₀ ∩ L₁ = 0`. Then the energy of `u`
over `[s, ∞) × [0, 1]` is eventually at most `C exp (-κ s)`, for some `κ > 0`. -/
theorem exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀)
    (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∫⁻ z in Ici s ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal (C * Real.exp (-(κ * s))) := by
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  exact exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le hH hx
    hC₀ hA
    (fun w hw ↦ by rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]) hu
    (fun s hs ↦ ⟨sub_mem (hu0 s hs) hx0, sub_mem (hu1 s hs) hx1⟩)
    (fun _ _ hs₁ h ↦ integral_symplecticForm_deriv_eq_of_isIsotropic hL₀ hL₁ h
      (fun s hs ↦ hu0 s (hs₁.trans_le hs.1)) fun s hs ↦ hu1 s (hs₁.trans_le hs.1))
    hc hJc hJM hfloer hE hux

/-- **Exponential convergence at a nondegenerate chord.** Under the hypotheses of
`SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint`,
suppose moreover that `∂_s u` is bounded by `L` on the half-strip. Then the paths `u(s, ·)`
converge to the nondegenerate chord `x` exponentially fast: for some `κ > 0` and `C`, eventually
`‖u(s, t) - x(t)‖ ≤ C exp (-κ s)` for every `t ∈ [0, 1]`. -/
theorem exists_pos_eventually_norm_sub_le_exp_of_disjoint {L : ℝ}
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀)
    (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hL : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)) := by
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨κ₀, hκ₀, C₀, hdecay⟩ :=
    exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint hL₀ hL₁ hH hu hu0
      hu1 hc hJc hJM hfloer hE hx hnd hux
  obtain ⟨C₁, hC₁, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨C, hC⟩ := exists_eventually_norm_sub_le_exp_of_forall_norm_le hH hx hC₁ hA
    (hu.of_le (by norm_num)) (fun s hs ↦ ⟨sub_mem (hu0 s hs) hx0, sub_mem (hu1 s hs) hx1⟩) hc hJc
    hJM hfloer hL hux hdecay
  exact ⟨κ₀ / 3, by positivity, C, hC⟩

end TauCeti.SymplecticForm
