/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ChordLimit
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic

/-!
# Hamiltonian chords at the ends of finite-energy Floer half-strips

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H : ℝ → V → ℝ` a `C¹`
time-dependent Hamiltonian, and `L₀`, `L₁` closed subsets of `V`, for instance Lagrangian
submanifolds. Let `u` be a solution of the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on
the half-strip `(a, ∞) × [0, 1]`, with boundary values `u(s, 0) ∈ L₀` and `u(s, 1) ∈ L₁` and image
in a compact set `K`, for uniformly tame almost complex structures `J z`:
`c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` with `c > 0`. As in
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic`, the map `u` is taken `C¹` on the open
half-plane `s > a`, and only its values on the half-strip enter the statements.

On such a half-strip the defect `∂_t u - X_{H_t}(u)` of the paths `t ↦ u(s, t)` from Hamilton's
equation is bounded in `L²` by the energy
(`TauCeti.SymplecticForm.lintegral_norm_sq_sliceDefect_le`, which holds on any measurable set).
So if the energy is finite, then there are a Hamiltonian chord `x` from `L₀` to `L₁` in `K`, that
is a solution of `x' = X_{H_t}(x)` on `[0, 1]` with `x(0) ∈ L₀` and `x(1) ∈ L₁`, and times
`s_n → ∞` along which the paths `t ↦ u(s_n, t)` converge to `x` uniformly on `[0, 1]`
(`TauCeti.SymplecticForm.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_floer`). The same
holds at the negative end of a solution on `(-∞, a) × [0, 1]`, with `s_n → -∞`
(`TauCeti.SymplecticForm.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_floer_Iio`).

These are the chords at the ends of the strips counted by the Floer differential of a pair of
Lagrangians, the generators of the Floer complex; they are the counterparts for strips of the
periodic orbits at the ends of finite-energy Floer half-cylinders
(`TauCeti.SymplecticForm.exists_periodic_hasDerivAt_tendstoUniformly_of_floer`). No nondegeneracy of
the chords, and no bound on the derivative of `u`, is assumed; accordingly the chord is obtained
along a sequence.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988),
  the convergence of finite-energy strips at their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
  {a c M : ℝ} {K L₀ L₁ : Set V}

/-- **Hamiltonian chords at the end of a finite-energy Floer half-strip.** Let `H` be a `C¹`
Hamiltonian, `L₀` and `L₁` closed sets, and let `u` be `C¹` on the half-plane `s > a`, solving
the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(a, ∞) × [0, 1]` for uniformly tame
almost complex structures `J z`, with `u(s, 0) ∈ L₀`, `u(s, 1) ∈ L₁` and `u(s, t)` in a compact
set `K` there. If the energy of `u` over `(a, ∞) × [0, 1]` is finite, then there are a Hamiltonian
chord `x` from `L₀` to `L₁` in `K` and times `s_n → ∞`, with `s_n > a`, such that the paths
`t ↦ u(s_n, t)` converge to `x` uniformly on `[0, 1]`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_floer (hH : ContDiff ℝ 1 (uncurry H))
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, a < s → u (s, 0) ∈ L₀) (hu₁ : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt x (ω.hamiltonianVectorField (H t) (x t)) (Icc 0 1) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, a < φ n) ∧ Tendsto φ atTop atTop ∧
        TendstoUniformlyOn (fun n t ↦ u (φ n, t)) x atTop (Icc 0 1) :=
  TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_ne_top hu
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous hK huK
    hL₀ hL₁ hu₀ hu₁
    (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Ioi.prod measurableSet_Icc) hc hJc hJM
      hfloer hE)

/-- **Hamiltonian chords at the negative end of a finite-energy Floer half-strip.** Let `H` be a
`C¹` Hamiltonian, `L₀` and `L₁` closed sets, and let `u` be `C¹` on the half-plane `s < a`,
solving the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, a) × [0, 1]` for uniformly
tame almost complex structures `J z`, with `u(s, 0) ∈ L₀`, `u(s, 1) ∈ L₁` and `u(s, t)` in a
compact set `K` there. If the energy of `u` over `(-∞, a) × [0, 1]` is finite, then there are a
Hamiltonian chord `x` from `L₀` to `L₁` in `K` and times `s_n → -∞`, with `s_n < a`, such that the
paths `t ↦ u(s_n, t)` converge to `x` uniformly on `[0, 1]`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_floer_Iio
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hK : IsCompact K)
    (huK : ∀ s, s < a → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, s < a → u (s, 0) ∈ L₀) (hu₁ : ∀ s, s < a → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Iio a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt x (ω.hamiltonianVectorField (H t) (x t)) (Icc 0 1) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, φ n < a) ∧ Tendsto φ atTop atBot ∧
        TendstoUniformlyOn (fun n t ↦ u (φ n, t)) x atTop (Icc 0 1) :=
  TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_Iio_ne_top hu
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous hK huK
    hL₀ hL₁ hu₀ hu₁
    (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Iio.prod measurableSet_Icc) hc hJc hJM
      hfloer hE)

end TauCeti.SymplecticForm
