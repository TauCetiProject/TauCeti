/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
public import TauCeti.Geometry.Symplectic.Floer.StripAction.Isotropic
import TauCeti.Analysis.ODE.BoundaryValue
import TauCeti.Analysis.SpecificLimits.DiscreteGronwall
import TauCeti.Analysis.SpecificLimits.ShiftDoubling
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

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
The action `A(s)` increases in `s`, and near `x` its distance to `A_H(x)` is at most `K` times the
energy of the slice at `s`, which is `A'(s)`; this makes the deficit `A_H(x) - A(s)` halve over
every step of length `K`. No limit of the actions is needed in advance: an excess
`A(s) - A_H(x) > 0` would double over every step (`TauCeti.le_of_forall_two_mul_sub_le_sub`),
against the bound on `A` given by the finite energy.

**Exponential convergence.** If moreover `∂_s u` is bounded, the paths converge to `x`
exponentially fast: eventually `‖u(s, t) - x(t)‖ ≤ C exp (-κ s)` for `t ∈ [0, 1]`
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp_of_disjoint`).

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
  obtain ⟨δ, hδ, C₁, hC₁, hB⟩ :=
    exists_abs_hamiltonianAction_sub_le_of_disjoint hL₀ hL₁ hH hx hx0 hx1 hnd
  refine ⟨δ, hδ, C₁ * ((1 + M ^ 2) / c) + 1, by positivity,
    fun {u J U s} hU hu hsU hu0 hu1 hJc hJM hfloer hclose ↦ ?_⟩
  have hγ' : Continuous fun t ↦ fderiv ℝ u (s, t) (0, 1) :=
    continuous_slice_of_continuousOn
      ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const) hsU
  have hγ (t : ℝ) : HasDerivAt (fun t ↦ u (s, t)) (fderiv ℝ u (s, t) (0, 1)) t :=
    hasDerivAt_slice_right ((hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsU t)))
  have hint := integral_norm_sq_sub_le_mul_setIntegral_floerEnergyDensity hH hU hu hsU hc hJc hJM
    hfloer
  have hg0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc t ht)) (hfloer t ht)
  calc _ ≤ C₁ * ((1 + M ^ 2) / c * ∫ t in Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) :=
        (hB hγ' hγ hu0 hu1 hclose).trans (mul_le_mul_of_nonneg_left hint hC₁)
    _ ≤ _ := by
        rw [← mul_assoc, add_mul, one_mul]
        exact le_add_of_nonneg_right hg0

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
  obtain ⟨δ, hδ, C, hC, hB⟩ := exists_forall_norm_sub_le_mul_integral_of_disjoint hH hx hx0 hx1 hnd
  refine ⟨δ, hδ, C * √((1 + M ^ 2) / c), by positivity,
    fun {u J U s} hU hu hsU hu0 hu1 hJc hJM hfloer hclose t ht ↦ ?_⟩
  set η : ℝ → ℝ := fun t ↦ ‖fderiv ℝ u (s, t) (0, 1) - ω.hamiltonianVectorField (H t) (u (s, t))‖
  have hγ' : Continuous fun t ↦ fderiv ℝ u (s, t) (0, 1) :=
    continuous_slice_of_continuousOn
      ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const) hsU
  have hγ (t : ℝ) : HasDerivAt (fun t ↦ u (s, t)) (fderiv ℝ u (s, t) (0, 1)) t :=
    hasDerivAt_slice_right ((hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsU t)))
  have hηc : Continuous η :=
    (continuous_sliceDefect_slice (X := fun t ↦ ω.hamiltonianVectorField (H t)) hU hu
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous hsU).norm.congr fun t ↦ by
        rw [sliceDefect_def]
  -- By Cauchy–Schwarz, the `L¹` norm of the defect is at most its `L²` norm.
  have hCS := integral_le_sqrt_mul_sqrt_integral_sq zero_le_one
    ((hηc.pow 2).intervalIntegrable 0 1)
  rw [sub_zero, Real.sqrt_one, one_mul] at hCS
  have hint := integral_norm_sq_sub_le_mul_setIntegral_floerEnergyDensity hH hU hu hsU hc hJc hJM
    hfloer
  calc ‖u (s, t) - x t‖ ≤ C * ∫ t in (0 : ℝ)..1, η t := hB hγ' hγ hu0 hu1 hclose t ht
    _ ≤ C * √((1 + M ^ 2) / c * ∫ t in Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) :=
        mul_le_mul_of_nonneg_left (hCS.trans (Real.sqrt_le_sqrt hint)) hC
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), mul_assoc]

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
  obtain ⟨δ, hδ, K, hK, hnear⟩ :=
    exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint hH hx hx0 hx1 hnd
      c M hc
  refine ⟨δ, hδ, K, hK, fun {u J U s h L} hU hu hR hh hu0 hu1 hJc hJM hfloer hclose hL t ht ↦ ?_⟩
  have hRU : Icc s (s + h) ×ˢ Icc (0 : ℝ) 1 ⊆ U :=
    fun z hz ↦ hR ⟨hz.1, mem_univ _⟩
  obtain ⟨σ, hσ, hσle⟩ := ω.exists_mem_Icc_mul_setIntegral_floerEnergyDensity_le
    (Ks := fun _ _ ↦ 0) hU hu contDiffOn_const
    (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))).contDiffOn hh hRU
  -- The slice at `σ` has energy at most `W / h`, so it is uniformly close to `x`.
  have hσx := hnear hU hu (fun t ↦ hR ⟨hσ, mem_univ t⟩) (hu0 σ hσ) (hu1 σ hσ)
    (fun t ht ↦ hJc _ ⟨hσ, ht⟩) (fun t ht ↦ hJM _ ⟨hσ, ht⟩) (fun t ht ↦ hfloer _ ⟨hσ, ht⟩)
    (fun t ht ↦ hclose _ ⟨hσ, ht⟩) t ht
  -- Along `[s, σ]` the path moves by at most `L (σ - s) ≤ L h`.
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (s, t) ⟨⟨le_rfl, by linarith⟩, ht⟩)
  have hmv : ‖u (σ, t) - u (s, t)‖ ≤ L * h := by
    have hd (r : ℝ) (hr : r ∈ Icc s σ) :
        HasDerivAt (fun r ↦ u (r, t)) (fderiv ℝ u (r, t) (1, 0)) r :=
      hasDerivAt_slice_left ((hu.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hR ⟨⟨hr.1, hr.2.trans hσ.2⟩, mem_univ t⟩)))
    have h' := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r ↦ u (r, t))
      (fun r hr ↦ (hd r hr).hasDerivWithinAt)
      (fun r hr ↦ hL (r, t) ⟨⟨hr.1, hr.2.le.trans hσ.2⟩, ht⟩) σ ⟨hσ.1, le_rfl⟩
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) hL0)
  calc ‖u (s, t) - x t‖ ≤ ‖u (s, t) - u (σ, t)‖ + ‖u (σ, t) - x t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) / h) :=
        add_le_add (by rwa [norm_sub_rev]) (hσx.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((le_div_iff₀' hh).2 hσle)) hK))

/-- The uniform limit on `[0, 1]` of paths from `L₀` to `L₁` runs from `L₀` to `L₁`. -/
private theorem mem_and_mem_of_tendstoUniformlyOn
    (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀) (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) : x 0 ∈ L₀ ∧ x 1 ∈ L₁ :=
  ⟨L₀.isClosed_of_finiteDimensional.mem_of_tendsto (hux.tendsto_at (left_mem_Icc.2 zero_le_one))
      ((eventually_gt_atTop a).mono hu0),
    L₁.isClosed_of_finiteDimensional.mem_of_tendsto (hux.tendsto_at (right_mem_Icc.2 zero_le_one))
      ((eventually_gt_atTop a).mono hu1)⟩

/-- Under the hypotheses of
`TauCeti.SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint`, there
are `s₀ > a` and `K > 0` such that beyond `s₀` the distance of the action `A_H(u(s, ·))` to
`A_H(x)` is at most `K` times the energy of the slice at `s`. -/
private theorem exists_forall_abs_hamiltonianAction_sub_le_mul_setIntegral_of_disjoint
    {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀)
    (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ s₀, a < s₀ ∧ ∃ K, 0 < K ∧ ∀ s, s₀ ≤ s →
      |ω.hamiltonianAction H (fun t ↦ u (s, t)) - ω.hamiltonianAction H x| ≤
        K * ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨δ, hδ, K, hKpos, hslice⟩ :=
    exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_disjoint hL₀ hL₁ hH
      hx hx0 hx1 hnd c M hc
  -- Eventually the paths are `δ`-close to `x`.
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hux δ hδ)
  refine ⟨max s₁ (a + 1), (lt_add_one a).trans_le (le_max_right _ _), K, hKpos, fun s hs ↦ ?_⟩
  have hsa : a < s := (lt_add_one a).trans_le ((le_max_right _ _).trans hs)
  refine hslice (isOpen_Ioi.prod isOpen_univ) (hu.of_le (by norm_num))
    (fun t ↦ ⟨hsa, mem_univ t⟩) (hu0 s hsa) (hu1 s hsa) (fun t ht ↦ hJc _ ⟨hsa, ht⟩)
    (fun t ht ↦ hJM _ ⟨hsa, ht⟩) (fun t ht ↦ hfloer _ ⟨hsa, ht⟩) fun t ht ↦ ?_
  have h := hs₁ s ((le_max_left _ _).trans hs) t ht
  rw [dist_comm, dist_eq_norm] at h
  exact h.le

/-- Along a Floer strip of finite energy on `(a, ∞) × [0, 1]`, the action of the paths beyond
`s₀ > a` exceeds that at `s₀` by at most the energy of the half-strip. -/
private theorem hamiltonianAction_le_add_toReal_of_isIsotropic {u : ℝ × ℝ → V}
    {J : ℝ × ℝ → AlmostComplexStructure V} (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ))
    (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀) (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {s₀ b : ℝ} (hs₀ : a < s₀) (hb : s₀ ≤ b) :
    ω.hamiltonianAction H (fun t ↦ u (b, t)) ≤ ω.hamiltonianAction H (fun t ↦ u (s₀, t)) +
      (∫⁻ z in Ioi a ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)).toReal := by
  have hsub : Icc s₀ b ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi a ×ˢ Icc 0 1 :=
    prod_mono (fun r hr ↦ hs₀.trans_le hr.1) le_rfl
  have h := setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_isIsotropic
    (fun z hz ↦ hJ z (hsub hz)) hL₀ hL₁ hH (isOpen_Ioi.prod isOpen_univ) hu hb
    (hsub.trans (prod_mono le_rfl (subset_univ _))) (fun r hr ↦ hu0 r (hs₀.trans_le hr.1))
    (fun r hr ↦ hu1 r (hs₀.trans_le hr.1)) fun z hz ↦ hfloer z (hsub hz)
  have h' := (ENNReal.ofReal_le_iff_le_toReal hE).1 (h.symm.trans_le (lintegral_mono_set hsub))
  linarith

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
  set A : ℝ → ℝ := fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))
  set a₀ := ω.hamiltonianAction H x
  have hH1 : ContDiff ℝ 1 (uncurry H) := hH.of_le (by norm_num)
  have hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z) := fun z hz ↦
    tames_of_mul_norm_sq_le hc (hJc z hz)
  obtain ⟨s₀, hs₀a, K, hKpos, hfle⟩ :=
    exists_forall_abs_hamiltonianAction_sub_le_mul_setIntegral_of_disjoint hL₀ hL₁ hH hu hu0 hu1
      hc hJc hJM hfloer hx hnd hux
  have hmono : MonotoneOn A (Ioi a) :=
    monotoneOn_hamiltonianAction_of_floer_of_isIsotropic isOpen_Ioi hL₀ hL₁ hH1 hu hu0 hu1 hJ
      hfloer
  -- Over a step of length `K` the excess `A - a₀` at least doubles forwards and the deficit
  -- `a₀ - A` at least halves.
  have hdbl (s : ℝ) (hs : s₀ ≤ s) :
      2 * (A s - a₀) ≤ A (s + K) - a₀ ∧ A s - a₀ ≤ 2 * (A (s + K) - a₀) := by
    have hIcc : Icc s (s + K) ⊆ Ioi a := fun r hr ↦ (hs₀a.trans_le hs).trans_le hr.1
    obtain ⟨hint, heq⟩ := integrableOn_and_integral_setIntegral_floerEnergyDensity_eq_of_isIsotropic
      hL₀ hL₁ hH1 (isOpen_Ioi.prod isOpen_univ) hu (by linarith : s ≤ s + K)
      (prod_mono hIcc (subset_univ _)) (fun r hr ↦ hu0 r (hIcc hr)) fun r hr ↦ hu1 r (hIcc hr)
    exact two_mul_sub_le_and_sub_le_two_mul_of_abs_sub_le_mul hKpos (hmono.mono hIcc)
      (fun r hr ↦ hfle r (hs.trans hr.1)) hint heq
  -- By the finite energy, `A` is bounded above beyond `s₀`, so the excess vanishes.
  have hle (s : ℝ) (hs : s₀ ≤ s) : A s ≤ a₀ :=
    le_of_forall_two_mul_sub_le_sub hKpos (hmono.mono fun r hr ↦ hs₀a.trans_le hr)
      (fun b hb ↦ hamiltonianAction_le_add_toReal_of_isIsotropic hL₀ hL₁ hH1 hu hu0 hu1 hJ hfloer
        hE hs₀a hb) (fun r hr ↦ (hdbl r hr).1) hs
  -- The deficit halves over every step of length `K`, so it decays exponentially.
  have hdecay (s : ℝ) (hs : s₀ ≤ s) :=
    le_div_mul_exp_of_antitoneOn (E := fun s ↦ a₀ - A s) (q := 1 / 2) (T := K) (by norm_num)
      (by norm_num)
      (fun s hs s' hs' h ↦ sub_le_sub_left (hmono (hs₀a.trans_le hs) (hs₀a.trans_le hs') h) _)
      (sub_nonneg.2 (hle s₀ le_rfl)) (fun s hs ↦ by linarith [(hdbl s hs).2]) hs
  refine ⟨Real.log 2 / K, div_pos (Real.log_pos one_lt_two) hKpos,
    2 * (a₀ - A s₀) * Real.exp (Real.log 2 / K * s₀),
    (eventually_ge_atTop s₀).mono fun s hs ↦ ?_⟩
  have hexp : Real.log (1 / 2) / K * (s - s₀) = Real.log 2 / K * s₀ + -(Real.log 2 / K * s) := by
    rw [one_div, Real.log_inv]
    ring
  rw [abs_of_nonneg (sub_nonneg.2 (hle s hs))]
  refine (hdecay s hs).trans_eq ?_
  rw [hexp, Real.exp_add]
  ring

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
  obtain ⟨κ, hκ, C, hdecay⟩ :=
    exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint hL₀ hL₁ hH hu hu0 hu1 hc
      hJc hJM hfloer hE hx hnd hux
  -- The actions converge to the action of `x`, and the energy beyond `s` is their increase.
  have hA : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)) := by
    have hup : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hκ))).const_mul C
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ ↦ norm_nonneg _) (hdecay.mono fun s hs ↦ ?_) hup)
    rwa [Real.norm_eq_abs, abs_sub_comm]
  refine ⟨κ, hκ, C, (hdecay.and (eventually_gt_atTop a)).mono fun s hs ↦ ?_⟩
  rw [setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction_of_isIsotropic hL₀ hL₁
    (hH.of_le (by norm_num)) hu hu0 hu1
    (fun z hz ↦ tames_of_mul_norm_sq_le hc (hJc z hz)) hfloer hs.2 hA]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hs.1)

/-- On a half-strip `(a, ∞) × [0, 1]` on which `u` solves the Floer equation for tame almost complex
structures, the energy over a window `[s, s + h] × [0, 1]`, `s > a`, is at most the energy over
`[s, ∞) × [0, 1]`. -/
private theorem ofReal_setIntegral_floerEnergyDensity_le {u : ℝ × ℝ → V}
    {J : ℝ × ℝ → AlmostComplexStructure V} (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {s h : ℝ} (hsa : a < s) :
    ENNReal.ofReal (∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ∫⁻ z in Ici s ×ˢ Icc (0 : ℝ) 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  have hmem (z : ℝ × ℝ) (hz : z ∈ Icc s (s + h) ×ˢ Icc 0 1) : z ∈ Ioi a ×ˢ Icc 0 1 :=
    ⟨hsa.trans_le hz.1.1, hz.2⟩
  have hRint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
      (Icc s (s + h) ×ˢ Icc (0 : ℝ) 1) :=
    ((ω.continuousOn_floerEnergyDensity (isOpen_Ioi.prod isOpen_univ) hu contDiffOn_const
      (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))).contDiffOn).mono
      fun z hz ↦ ⟨(hmem z hz).1, mem_univ _⟩).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [ofReal_integral_eq_lintegral_ofReal hRint ((ae_restrict_iff' (measurableSet_Icc.prod
    measurableSet_Icc)).2 (Eventually.of_forall fun z hz ↦ ω.floerEnergyDensity_nonneg
      (tames_of_mul_norm_sq_le hc (hJc z (hmem z hz))) (hfloer z (hmem z hz))))]
  exact lintegral_mono_set (prod_mono Icc_subset_Ici_self le_rfl)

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
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  have hu1' : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ) := hu.of_le (by norm_num)
  have hopen : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨κ₀, hκ₀, C₀, hdecay⟩ :=
    exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint hL₀ hL₁ hH hu hu0
      hu1 hc hJc hJM hfloer hE hx hnd hux
  obtain ⟨δ, hδ, K, hK, hwin⟩ :=
    exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint hH hx
      hx0 hx1 hnd c M hc
  have hclose : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ :=
    (Metric.tendstoUniformlyOn_iff.1 hux δ hδ).mono fun s hs t ht ↦ by
      rw [← dist_eq_norm, dist_comm]
      exact (hs t ht).le
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hdecay.and (hclose.and (eventually_gt_atTop a)))
  set C₁ := max C₀ 0
  refine ⟨κ₀ / 3, by positivity, K * √C₁ + L, (eventually_ge_atTop s₀).mono fun s hs ↦ ?_⟩
  obtain ⟨hdec, -, hsa⟩ := hs₀ s hs
  -- Compare with the energy of the window `[s, s + h]`, for the step `h = exp (-κ₀ s / 3)`.
  set h := Real.exp (-(κ₀ / 3 * s)) with hhdef
  have hh : 0 < h := Real.exp_pos _
  have hh3 : Real.exp (-(κ₀ * s)) = h * h ^ 2 := by
    rw [hhdef, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hR : Icc s (s + h) ×ˢ (univ : Set ℝ) ⊆ Ioi a ×ˢ univ :=
    prod_mono (fun r hr ↦ hsa.trans_le hr.1) le_rfl
  have hmem (z : ℝ × ℝ) (hz : z ∈ Icc s (s + h) ×ˢ Icc 0 1) : z ∈ Ioi a ×ˢ Icc 0 1 :=
    ⟨hsa.trans_le hz.1.1, hz.2⟩
  -- The energy over `[s, s + h] × [0, 1]` is at most the energy beyond `s`.
  have hRle : ∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1, e z ≤ C₁ * Real.exp (-(κ₀ * s)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((ofReal_setIntegral_floerEnergyDensity_le hH hu1' hc hJc hfloer hsa).trans
        (hdec.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))))
  have hWh : (∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1, e z) / h ≤ C₁ * h ^ 2 :=
    (div_le_iff₀ hh).2 (hRle.trans_eq (by rw [hh3]; ring))
  intro t ht
  refine (hwin hopen hu1' hR hh (fun r hr ↦ hu0 r (hsa.trans_le hr.1))
    (fun r hr ↦ hu1 r (hsa.trans_le hr.1)) (fun z hz ↦ hJc z (hmem z hz))
    (fun z hz ↦ hJM z (hmem z hz)) (fun z hz ↦ hfloer z (hmem z hz))
    (fun z hz ↦ (hs₀ z.1 (hs.trans hz.1.1)).2.1 z.2 hz.2) (fun z hz ↦ hL z (hmem z hz)) t
    ht).trans ?_
  calc L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1, e z) / h) ≤
        L * h + K * √(C₁ * h ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWh) hK) _
    _ = (K * √C₁ + L) * Real.exp (-(κ₀ / 3 * s)) := by
        rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq hh.le]
        ring

end TauCeti.SymplecticForm
