/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.ODE.PeriodicOrbitLimit.Accumulation
import TauCeti.Analysis.ODE.PeriodicOrbitLimit.Convergence
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.Order.Monotone.Basic

/-!
# Periodic orbits at the ends of finite-energy Floer half-cylinders

Let `(V, ω)` be a symplectic vector space, `H : ℝ → V → ℝ` a `C¹` Hamiltonian, `1`-periodic in
time, and `u` a solution of the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the
half-cylinder `s > a`, for the cylindrical perturbation `K = H_t dt`, with `1`-periodic loops
`t ↦ u(s, t)` in a compact set. The almost complex structures `J z` may depend on the domain point
and are uniformly tame: `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` with `c > 0`. This is the
situation on a cylindrical end of a punctured Floer domain, such as an input end of a pair of
pants, after the target has been localized to a coordinate chart.

On such an end, the defect `∂_t u - X_{H_t}(u)` of the loops from Hamilton's equation is the
`∂_t` component of the perturbed derivative `du - X_K`, so its squared `L²` norm over the
half-cylinder is bounded by `(1 + M²) / c` times the energy
(`TauCeti.SymplecticForm.lintegral_norm_sq_sliceDefect_le`). Consequently, if the energy is finite:

* there are `s_n → ∞`, with `s_n > a`, such that the loops `t ↦ u(s_n, t)` converge uniformly to
  a `1`-periodic orbit `x` of the Hamiltonian vector field, `x' = X_{H_t}(x)`
  (`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_of_floer`);
* if `u` is `C²`, the actions `A_H(u(s, ·))` of the loops increase with `s` on any open interval
  where `u` solves the equation
  (`TauCeti.SymplecticForm.monotoneOn_hamiltonianAction_of_floer`), and they tend to the action
  `A_H(x)` of such an orbit as `s → ∞`
  (`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendsto_hamiltonianAction_of_floer`), since
  the actions of loops with vanishing defect converge to the action of their limit
  (`TauCeti.SymplecticForm.tendsto_hamiltonianAction_of_tendsto_integral_norm_sq_sliceDefect`);
* the energy of `u` over `[b, ∞) × [0, 1]` is then `A_H(x) - A_H(u(b, ·))`
  (`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction`),
  so an energy bound `E ≥ 0` confines all actions `A_H(u(s, ·))` to `[A_H(x) - E, A_H(x)]`
  (`TauCeti.SymplecticForm.hamiltonianAction_mem_Icc_of_tendsto_hamiltonianAction`).

The same holds at the negative end of a `C²` solution on the half-cylinder `s < a`, with
`s → -∞`
(`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendsto_hamiltonianAction_atBot_of_floer`).
Reflecting `s` does not change the loops or their defects
(`TauCeti.setLIntegral_norm_sq_sliceDefect_comp_neg_fst`), so the orbit comes from the reflected
statement for loops with square-integrable defect
(`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_Iio_ne_top`), while the
actions, which increase with `s` on any interval of `s`-values, converge as `s → -∞`.

These are the asymptotic orbits through which the actions of the generators enter the energy
identity `E = A₁ + A₂ - A₀ + ω(A) - ∫ R_K` of a pair of pants, and the first step of Floer
breaking at an end. For these statements no nondegeneracy of the orbits, and no bound on the
derivative of `u`, is assumed; accordingly the orbit is obtained along a sequence, while the limit
of the actions holds along the whole end.

Under further assumptions, the loops converge for all `s → ∞`. Suppose that the derivative of
`u` is bounded on the half-cylinder, that the suspension of the Hamiltonian vector field is
globally Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit in `K` is
nondegenerate, meaning that its initial point is a nondegenerate fixed point of the time-one map
of the Hamiltonian evolution. Then the loops `t ↦ u(s, t)` converge uniformly to a single
`1`-periodic orbit as `s → ∞`
(`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_floer`). This is the
asymptotic condition `u(s, ·) → x` at the ends of the Floer trajectories and pairs of pants which
are counted in the Floer complex and its product. Nondegenerate fixed points of the time-one map
are isolated (`TauCeti.IsNondegenerateFixedPt.eventually_not_isFixedPt`), and periodic solutions
through isolated fixed points are isolated among the periodic solutions
(`TauCeti.exists_pos_forall_periodic_eq_of_eventually_not_isFixedPt`), so nondegenerate orbits are
isolated (`TauCeti.SymplecticForm.exists_pos_forall_eq_of_isNondegenerateFixedPt`). So the
statement is an
instance of the convergence theorem `TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_atTop`
for loops with square-integrable defect.

**The negative end.** Under the same assumptions, the loops of a solution on a half-cylinder
`s < a` converge uniformly to a single `1`-periodic orbit as `s → -∞`
(`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_atBot_of_floer`), the negative
end of a Floer trajectory and the output end of a pair of pants; without them they accumulate at
a periodic orbit along a sequence
(`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_of_floer_Iio`). Both follow
from the reflected convergence theorems for loops with square-integrable defect. If `u` is `C²`
and the actions tend to `L` as `s → -∞`, then for `b < a` the energy of `u` over
`(-∞, b] × [0, 1]` is `A_H(u(b, ·)) - L`
(`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_hamiltonianAction`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
  {a c M : ℝ} {K : Set V}

/-- The defect of the loops of `u` from Hamilton's equation `x' = X_{H_t}(x)` is the `∂_t`
component `∂_t u - X_{H_t}(u)` of the perturbed derivative for the cylindrical perturbation
`K = H_t dt`. -/
theorem sliceDefect_hamiltonianVectorField (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z =
      ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z stdComplexLineImag := by
  rw [perturbedFDeriv_apply_stdComplexLineImag, sliceDefect_def, stdComplexLineImag_eq]

/-- **The energy controls the defect.** For a solution of the Floer equation for the cylindrical
perturbation `K = H_t dt` on a measurable set `U`, with almost complex structures satisfying
`c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there, the integral of `‖∂_t u - X_{H_t}(u)‖²` over
`U` is at most `(1 + M²) / c` times the energy over `U`. -/
theorem lintegral_norm_sq_sliceDefect_le {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) (hJM : ∀ z ∈ U, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫⁻ z in U, ENNReal.ofReal
        (‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖ ^ 2) ≤
      ENNReal.ofReal ((1 + M ^ 2) / c) *
        ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  refine le_trans (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_)
    (ω.setLIntegral_norm_sq_add_norm_sq_perturbedFDeriv_le hU hc hJc hJM hfloer)
  rw [sliceDefect_hamiltonianVectorField]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **Finite energy gives a square-integrable defect.** Under the hypotheses of
`TauCeti.SymplecticForm.lintegral_norm_sq_sliceDefect_le`, if the energy over `U` is finite, then
so is the integral of `‖∂_t u - X_{H_t}(u)‖²` over `U`. -/
theorem lintegral_norm_sq_sliceDefect_ne_top {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) (hJM : ∀ z ∈ U, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in U,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∫⁻ z in U, ENNReal.ofReal
        (‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖ ^ 2) ≠ ⊤ :=
  ((lintegral_norm_sq_sliceDefect_le hU hc hJc hJM hfloer).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE.lt_top)).ne

/-- **Periodic orbits at the end of a finite-energy Floer half-cylinder.** Let `H` be a `C¹`
Hamiltonian, `1`-periodic in time, and let `u` be `C¹` on the half-cylinder `s > a`, with
`1`-periodic loops `t ↦ u(s, t)` in a compact set `K`, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(a, ∞) × [0, 1]` for uniformly tame almost complex
structures `J z`. If the energy of `u` over `(a, ∞) × [0, 1]` is finite, then there are
`s_n → ∞`, with `s_n > a`, such that the loops `t ↦ u(s_n, t)` converge uniformly to a
`1`-periodic orbit `x` of the Hamiltonian vector field. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_of_floer (hH : ContDiff ℝ 1 (uncurry H))
    (hHper : Periodic H 1) (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, a < φ n) ∧ Tendsto φ atTop atTop ∧
        TendstoUniformly (fun n t ↦ u (φ n, t)) x atTop := by
  obtain ⟨x, hxper, hx, φ, hφa, hφ, hux, -⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_ne_top hu hper hK huK
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
      (fun v t ↦ by simp only [hHper t])
      (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Ioi.prod measurableSet_Icc) hc hJc
        hJM hfloer hE)
  exact ⟨x, hxper, hx, φ, hφa, hφ, hux⟩

/-- **The energy of a Floer half-cylinder.** Let `u` be a `C²` solution of the Floer equation on
`(a, ∞) × [0, 1]` with `1`-periodic loops and tame almost complex structures. If the actions
`A_H(u(s, ·))` tend to `L` as `s → ∞`, then for `b > a` the energy of `u` over `[b, ∞) × [0, 1]` is
`L - A_H(u(b, ·))`. -/
theorem setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {b L : ℝ} (hb : a < b)
    (hL : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop (𝓝 L)) :
    ∫⁻ z in Ici b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (L - ω.hamiltonianAction H (fun t ↦ u (b, t))) :=
  ω.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction_of_integral_eq hH hu
    (fun _ _ hs₁ h ↦ ω.integral_symplecticForm_deriv_eq_of_eqOn h fun s hs ↦ by
      simpa using hper s (hs₁.trans_le hs.1) 0) hJ hfloer hb hL

/-- **The action window of a Floer half-cylinder.** Let `u` be a `C²` solution of the Floer equation
on `(a, ∞) × [0, 1]` with `1`-periodic loops and tame almost complex structures, with energy at most
`E` there. If the actions `A_H(u(s, ·))` tend to `L` as `s → ∞`, then for every `s > a` they lie in
`[L - max E 0, L]`: the action increases with `s`, by at most the energy. -/
theorem hamiltonianAction_mem_Icc_of_tendsto_hamiltonianAction
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {E L : ℝ} (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ ENNReal.ofReal E)
    (hL : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop (𝓝 L))
    {s : ℝ} (hs : a < s) :
    ω.hamiltonianAction H (fun t ↦ u (s, t)) ∈ Icc (L - max E 0) L := by
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer isOpen_Ioi hH hu hper hJ hfloer
  refine ⟨?_, ge_of_tendsto hL ((eventually_ge_atTop s).mono fun s' h ↦
    hmono hs (hs.trans_le h) h)⟩
  -- The energy over `[s, ∞) × [0, 1]` is the difference of the limit and the action at `s`.
  have hle := (setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction hH hu hper hJ
    hfloer hs hL).symm.le.trans
      ((lintegral_mono_set (prod_mono (Ici_subset_Ioi.2 hs) subset_rfl)).trans hE)
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h | h
  · linarith [le_max_left E 0]
  · linarith [le_max_right E 0]

/-- **The action along loops with vanishing defect.** Let `H` be a `C¹` Hamiltonian and let `u` be
`C¹` on the half-cylinder `s > a`, with loops in a compact set `K`. If the loops at `s_i > a`
converge pointwise to a solution `x` of `x' = X_{H_t}(x)` and the `L²` norms of their defects
`∂_t u - X_{H_t}(u)` tend to `0`, then their actions tend to the action of `x`. -/
theorem tendsto_hamiltonianAction_of_tendsto_integral_norm_sq_sliceDefect
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {φ : ι → ℝ} (hφa : ∀ i, a < φ i)
    (hdef : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1,
      ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (φ i, t)‖ ^ 2) l (𝓝 0))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hux : ∀ t, Tendsto (fun i ↦ u (φ i, t)) l (𝓝 (x t))) :
    Tendsto (fun i ↦ ω.hamiltonianAction H (fun t ↦ u (φ i, t))) l
      (𝓝 (ω.hamiltonianAction H x)) := by
  set X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  have hX : Continuous (uncurry X) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
  have hloop : ∀ i, Continuous fun t ↦ u (φ i, t) := fun i ↦
    continuous_slice_of_continuousOn hu.continuousOn fun t ↦ ⟨hφa i, mem_univ t⟩
  have hdefc : ∀ i, Continuous fun t ↦ sliceDefect X u (φ i, t) := fun i ↦
    continuous_sliceDefect_slice (isOpen_Ioi.prod isOpen_univ) hu hX fun t ↦ ⟨hφa i, mem_univ t⟩
  -- Integrals of continuous functions of `(t, u(s_i, t))` over a period converge.
  have hdct : ∀ Φ : ℝ × V → ℝ, Continuous Φ →
      Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, Φ (t, u (φ i, t))) l
        (𝓝 (∫ t in (0 : ℝ)..1, Φ (t, x t))) := fun Φ hΦ ↦
    tendsto_intervalIntegral_comp_of_tendsto (y := fun i t ↦ u (φ i, t)) hΦ hK
      (fun i ↦ (hloop i).continuousOn) (fun i t _ ↦ huK _ (hφa i) t) fun t _ ↦ hux t
  -- The pairing of the loops with their defects tends to `0`.
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hpair : Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, ω (u (φ i, t)) (sliceDefect X u (φ i, t)))
      l (𝓝 0) :=
    tendsto_integral_apply_of_tendsto_integral_norm (y := fun i t ↦ u (φ i, t))
      (fun i t ↦ hR _ (huK _ (hφa i) t)) hdefc
      (tendsto_integral_norm_sliceDefect_of_tendsto_integral_norm_sq (fun _ ↦ hu) hX hφa hdef
        le_rfl zero_le_one le_rfl)
  -- Hence the actions converge.
  have hω1 := hdct (fun p ↦ ω p.2 (X p.1 p.2)) (ω.continuous_apply_comp continuous_snd hX)
  have hH1 := hdct (uncurry H) hH.continuous
  have hlim := ((hω1.add hpair).const_mul (1 / 2 : ℝ)).add hH1
  have hxd : ∀ t, deriv x t = X t (x t) := fun t ↦ (hx t).deriv
  have hxA : ω.hamiltonianAction H x = 1 / 2 * ((∫ t in (0 : ℝ)..1, ω (x t) (X t (x t))) + 0) +
      ∫ t in (0 : ℝ)..1, H t (x t) := by
    rw [add_zero, hamiltonianAction_def, loopArea_def]
    simp only [hxd]
  rw [hxA]
  refine hlim.congr fun i ↦ ?_
  have hs := hφa i
  have hderiv : ∀ t, deriv (fun t ↦ u (φ i, t)) t = X t (u (φ i, t)) + sliceDefect X u (φ i, t) :=
    fun t ↦ (hasDerivAt_slice_add_sliceDefect (hu.differentiableOn one_ne_zero) hs t).deriv
  have hi₁ : IntervalIntegrable (fun t ↦ ω (u (φ i, t)) (X t (u (φ i, t)))) volume 0 1 :=
    (ω.continuous_apply_comp (hloop i) (hX.comp (continuous_id.prodMk (hloop i)))
      ).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t ↦ ω (u (φ i, t)) (sliceDefect X u (φ i, t))) volume 0 1 :=
    (ω.continuous_apply_comp (hloop i) (hdefc i)).intervalIntegrable _ _
  simp only [hamiltonianAction_def, loopArea_def, hderiv, map_add,
    intervalIntegral.integral_add hi₁ hi₂, uncurry_apply_pair]

/-- **The asymptotic action of a finite-energy Floer half-cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_of_floer`, if `u` is moreover
`C²`, then there is a `1`-periodic orbit `x` of the Hamiltonian vector field such that the loops
`t ↦ u(s_n, t)` converge uniformly to `x` along some `s_n → ∞` with `s_n > a`, and the actions
`A_H(u(s, ·))` tend to the action `A_H(x)` as `s → ∞`. -/
theorem exists_periodic_hasDerivAt_tendsto_hamiltonianAction_of_floer
    (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1) (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      (∃ φ : ℕ → ℝ, (∀ n, a < φ n) ∧ Tendsto φ atTop atTop ∧
        TendstoUniformly (fun n t ↦ u (φ n, t)) x atTop) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H x)) := by
  obtain ⟨x, hxper, hx, φ, hφa, hφ, hux, hdef⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_ne_top (hu.of_le one_le_two) hper hK
      huK (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
      (fun v t ↦ by simp only [hHper t])
      (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Ioi.prod measurableSet_Icc) hc hJc
        hJM hfloer hE)
  refine ⟨x, hxper, hx, ⟨φ, hφa, hφ, hux⟩, ?_⟩
  have hseq := tendsto_hamiltonianAction_of_tendsto_integral_norm_sq_sliceDefect hH
    (hu.of_le one_le_two) hK huK hφa hdef hx hux.tendsto_at
  -- The actions increase along the end, so their limit along `s_n` is their limit as `s → ∞`.
  have hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z) := fun z hz ↦
    tames_of_mul_norm_sq_le hc (hJc z hz)
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer isOpen_Ioi hH hu hper hJ hfloer
  set A : ℝ → ℝ := fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))
  have hAmono : Monotone fun s ↦ A (max s (a + 1)) :=
    (hmono.mono (Ici_subset_Ioi.2 (lt_add_one a))).comp_sup_right
  have hAeq : (fun s ↦ A (max s (a + 1))) =ᶠ[atTop] A :=
    (eventually_ge_atTop (a + 1)).mono fun s hs ↦ by simp only [max_eq_left hs]
  refine (tendsto_congr' hAeq).1 ((tendsto_iff_tendsto_subseq_of_monotone hAmono hφ).2 ?_)
  exact hseq.congr' (hφ.eventually hAeq.symm)

/-- **Convergence of a finite-energy Floer half-cylinder to a nondegenerate orbit.** Under the
hypotheses of `TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_of_floer`, suppose
moreover that the derivative of `u` is bounded on the half-cylinder, that the suspension of the
Hamiltonian vector field is globally Lipschitz, so that its evolution `φ` is defined, and that every
`1`-periodic orbit `x` of the Hamiltonian vector field in `K` is nondegenerate: `x(0)` is a
nondegenerate fixed point of the time-one map `φ(0, 1)`. Then the loops `t ↦ u(s, t)` converge
uniformly, as `s → ∞`, to a single `1`-periodic orbit. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_floer
    (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1)
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hK : IsCompact K) (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {C : ℝ} (hC : ∀ z ∈ Ioi a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      TendstoUniformly (fun s t ↦ u (s, t)) x atTop := by
  refine exists_periodic_hasDerivAt_tendstoUniformly_atTop hu hper hK huK
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
    (fun v t ↦ by simp only [hHper t])
    (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Ioi.prod measurableSet_Icc) hc hJc hJM
      hfloer hE) hC fun x hxper hx hxK ↦ ?_
  obtain ⟨ε, hε, h⟩ := ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hx (hnd x hxper hx hxK)
  exact ⟨ε, hε, fun y hyper hy _ hyx ↦ h y hyper hy (hyx 0)⟩

/-! ### The negative end

On the half-cylinder `s < a`, the negative end of a Floer trajectory or the output end of a pair
of pants, the loops of a finite-energy solution approach periodic orbits as `s → -∞`. The defect
`∂_t u - X_{H_t}(u)` does not see the direction of `s`, so the accumulation and convergence of the
loops follow from the reflected statements for loops with square-integrable defect; the actions
of the loops decrease to the action of the limiting orbit. -/

/-- **Periodic orbits at the negative end of a finite-energy Floer half-cylinder.** Let `H` be a
`C¹` Hamiltonian, `1`-periodic in time, and let `u` be `C¹` on the half-cylinder `s < a`, with
`1`-periodic loops `t ↦ u(s, t)` in a compact set `K`, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, a) × [0, 1]` for uniformly tame almost complex
structures `J z`. If the energy of `u` over `(-∞, a) × [0, 1]` is finite, then there are
`s_n → -∞`, with `s_n < a`, such that the loops `t ↦ u(s_n, t)` converge uniformly to a
`1`-periodic orbit `x` of the Hamiltonian vector field. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_of_floer_Iio (hH : ContDiff ℝ 1 (uncurry H))
    (hHper : Periodic H 1) (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1) (hK : IsCompact K)
    (huK : ∀ s, s < a → ∀ t, u (s, t) ∈ K) (hc : 0 < c)
    (hJc : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Iio a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, φ n < a) ∧ Tendsto φ atTop atBot ∧
        TendstoUniformly (fun n t ↦ u (φ n, t)) x atTop := by
  obtain ⟨x, hxper, hx, φ, hφa, hφ, hux, -⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_Iio_ne_top hu hper hK huK
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
      (fun v t ↦ by simp only [hHper t])
      (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Iio.prod measurableSet_Icc) hc hJc
        hJM hfloer hE)
  exact ⟨x, hxper, hx, φ, hφa, hφ, hux⟩

/-- **The energy of a Floer half-cylinder at the negative end.** Let `u` be a `C²` solution of
the Floer equation on `(-∞, a) × [0, 1]` with `1`-periodic loops and tame almost complex
structures. If the actions `A_H(u(s, ·))` tend to `L` as `s → -∞`, then for `b < a` the energy of
`u` over `(-∞, b] × [0, 1]` is `A_H(u(b, ·)) - L`. -/
theorem setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_hamiltonianAction
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 2 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hJ : ∀ z ∈ Iio a ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Iio a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {b L : ℝ} (hb : b < a)
    (hL : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot (𝓝 L)) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (ω.hamiltonianAction H (fun t ↦ u (b, t)) - L) := by
  have hRsub (n : ℕ) : Icc (b - n) b ×ˢ Icc (0 : ℝ) 1 ⊆ Iio a ×ˢ Icc 0 1 :=
    Set.prod_mono (fun s h ↦ h.2.trans_lt hb) le_rfl
  have hRU (n : ℕ) : Icc (b - n) b ×ˢ Icc (0 : ℝ) 1 ⊆ Iio a ×ˢ univ :=
    (hRsub n).trans (Set.prod_mono le_rfl (subset_univ _))
  -- Exhaust the half-cylinder by the rectangles `[b - n, b] × [0, 1]`, on which the energy is the
  -- change of action.
  exact setLIntegral_Iic_prod_eq_ofReal_of_tendsto (Eventually.of_forall fun n ↦
    ω.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub (fun z hz ↦ hJ z (hRsub n hz))
      hH (isOpen_Iio.prod isOpen_univ) hu (sub_le_self b n.cast_nonneg) (hRU n)
      (fun s h ↦ by simpa using hper s (h.2.trans_lt hb) 0) fun z hz ↦ hfloer z (hRsub n hz)) hL

/-- **The negative end of a finite-energy Floer half-cylinder.** The counterpart of
`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendsto_hamiltonianAction_of_floer` for the
half-cylinder `s < a`: if `u` is a `C²` solution of the Floer equation on `(-∞, a) × [0, 1]` with
`1`-periodic loops in a compact set, uniformly tame almost complex structures and finite energy,
then there is a `1`-periodic orbit `x` of the Hamiltonian vector field such that the loops
`t ↦ u(s_n, t)` converge uniformly to `x` along some `s_n → -∞` with `s_n < a`, and the actions
`A_H(u(s, ·))` tend to the action `A_H(x)` as `s → -∞`. -/
theorem exists_periodic_hasDerivAt_tendsto_hamiltonianAction_atBot_of_floer
    (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1) (hu : ContDiffOn ℝ 2 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1) (hK : IsCompact K)
    (huK : ∀ s, s < a → ∀ t, u (s, t) ∈ K) (hc : 0 < c)
    (hJc : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Iio a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      (∃ φ : ℕ → ℝ, (∀ n, φ n < a) ∧ Tendsto φ atTop atBot ∧
        TendstoUniformly (fun n t ↦ u (φ n, t)) x atTop) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot
        (𝓝 (ω.hamiltonianAction H x)) := by
  obtain ⟨x, hxper, hx, φ, hφa, hφ, hux, hdef⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_lintegral_Iio_ne_top (hu.of_le one_le_two) hper
      hK huK (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
      (fun v t ↦ by simp only [hHper t])
      (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Iio.prod measurableSet_Icc) hc hJc
        hJM hfloer hE)
  refine ⟨x, hxper, hx, ⟨φ, hφa, hφ, hux⟩, ?_⟩
  -- The loops of `u` at `s_n` are those of the reflected map `(s, t) ↦ u(-s, t)` at `-s_n > -a`,
  -- with the same defects.
  have hseq := tendsto_hamiltonianAction_of_tendsto_integral_norm_sq_sliceDefect hH
    (contDiffOn_comp_neg_fst (hu.of_le one_le_two)) hK
    (fun s hs ↦ huK (-s) (neg_lt.1 hs)) (φ := fun n ↦ -φ n) (fun n ↦ neg_lt_neg (hφa n))
    (by simpa using hdef) hx (by simpa using hux.tendsto_at)
  -- The actions increase along the end, so their limit along `s_n` is their limit as `s → -∞`.
  have hJ : ∀ z ∈ Iio a ×ˢ Icc 0 1, ω.Tames (J z) := fun z hz ↦
    tames_of_mul_norm_sq_le hc (hJc z hz)
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer isOpen_Iio hH hu hper hJ hfloer
  set A : ℝ → ℝ := fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))
  have hb : ∀ s, -max s (-a + 1) < a := fun s ↦
    neg_lt.1 ((lt_add_one (-a)).trans_le (le_max_right _ _))
  have hAanti : Antitone fun s ↦ A (-max s (-a + 1)) := fun s₁ s₂ h ↦
    hmono (hb s₂) (hb s₁) (neg_le_neg (max_le_max h le_rfl))
  have hAeq : (fun s ↦ A (-max s (-a + 1))) =ᶠ[atTop] fun s ↦ A (-s) :=
    (eventually_ge_atTop (-a + 1)).mono fun s hs ↦ by simp only [max_eq_left hs]
  have hφ' : Tendsto (fun n ↦ -φ n) atTop atTop := tendsto_neg_atBot_atTop.comp hφ
  have htop : Tendsto (fun s ↦ A (-s)) atTop (𝓝 (ω.hamiltonianAction H x)) :=
    (tendsto_congr' hAeq).1 ((tendsto_iff_tendsto_subseq_of_antitone hAanti hφ').2
      (hseq.congr' (hφ'.eventually hAeq.symm)))
  simpa [Function.comp_def] using htop.comp tendsto_neg_atBot_atTop

/-- **Convergence at the negative end of a finite-energy Floer half-cylinder.** Under the
hypotheses of `TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_of_floer_Iio`,
suppose moreover that the derivative of `u` is bounded on the half-cylinder, that the suspension
of the Hamiltonian vector field is globally Lipschitz, so that its evolution `φ` is defined, and
that every `1`-periodic orbit `x` of the Hamiltonian vector field in `K` is nondegenerate: `x(0)`
is a nondegenerate fixed point of the time-one map `φ(0, 1)`. Then the loops `t ↦ u(s, t)`
converge uniformly, as `s → -∞`, to a single `1`-periodic orbit. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_atBot_of_floer
    (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1)
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hK : IsCompact K) (huK : ∀ s, s < a → ∀ t, u (s, t) ∈ K) (hc : 0 < c)
    (hJc : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Iio a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {C : ℝ} (hC : ∀ z ∈ Iio a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      TendstoUniformly (fun s t ↦ u (s, t)) x atBot := by
  refine exists_periodic_hasDerivAt_tendstoUniformly_atBot hu hper hK huK
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
    (fun v t ↦ by simp only [hHper t])
    (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Iio.prod measurableSet_Icc) hc hJc hJM
      hfloer hE) hC fun x hxper hx hxK ↦ ?_
  -- A nondegenerate orbit is isolated.
  obtain ⟨ε, hε, h⟩ := ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hx (hnd x hxper hx hxK)
  exact ⟨ε, hε, fun y hyper hy _ hyx ↦ h y hyper hy (hyx 0)⟩

end TauCeti.SymplecticForm
