/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ChordLimit
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
import TauCeti.Dynamics.Flow.TimeDependent.Chord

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

Under further assumptions, the paths converge for all `s → ∞`. Suppose that the derivative of `u`
is bounded on the half-strip, that the suspension of the Hamiltonian vector field is globally
Lipschitz (in place of the `C¹` assumption on `H`), so that its time-one map `φ` is defined, and
that the initial point `x(0)` of every chord in `K` is an isolated point of the intersection
`L₀ ∩ φ⁻¹(L₁)`. For Lagrangian `L₀` and `L₁` this holds when `φ(L₀)` meets `L₁` transversally, the
nondegeneracy of the chords
(`TauCeti.IsNondegenerateChord.eventually_timeDependentFlowOf_apply_ne_apply` on manifolds). Then
the paths `t ↦ u(s, t)` converge uniformly on `[0, 1]` to a single chord as `s → ∞`
(`TauCeti.SymplecticForm.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atTop_of_floer`), and
as `s → -∞` at the negative end
(`TauCeti.SymplecticForm.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atBot_of_floer`). This
is the asymptotic condition `u(s, ·) → x_±` at the ends of the strips counted by the Floer
differential. Such chords are isolated among the chords
(`TauCeti.exists_pos_forall_eqOn_of_eventually_notMem`), so these statements are instances of the
convergence theorems for paths with square-integrable defect
(`TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atTop` and
`TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atBot`).

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988),
  the convergence of finite-energy strips at their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Topology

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

/-- A Hamiltonian whose suspended vector field is Lipschitz has a jointly continuous Hamiltonian
vector field. -/
private theorem continuous_uncurry_hamiltonianVectorField_of_lipschitzWith {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) :
    Continuous (uncurry fun t x ↦ ω.hamiltonianVectorField (H t) x) :=
  (continuous_snd.comp hL.continuous).congr fun ⟨t, x⟩ ↦ by simp

/-- Hamiltonian chords through isolated points of `L₀ ∩ φ⁻¹(L₁)`, for the time-one map `φ` of `H`,
are isolated among the Hamiltonian chords from `L₀` to `L₁`. -/
private theorem exists_pos_forall_eqOn_of_eventually_notMem_timeDependentHamiltonianFlow
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {x : ℝ → V}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt x (ω.hamiltonianVectorField (H t) (x t)) (Icc 0 1) t)
    (hiso : ∀ᶠ p in 𝓝[≠] x 0, p ∉ L₀ ∩ ω.timeDependentHamiltonianFlow H hL 0 1 ⁻¹' L₁) :
    ∃ ε > 0, ∀ y : ℝ → V, y 0 ∈ L₀ → y 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, y t ∈ K) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt y (ω.hamiltonianVectorField (H t) (y t)) (Icc 0 1) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (y t) (x t) < ε) → EqOn y x (Icc 0 1) := by
  rw [timeDependentHamiltonianFlow_eq] at hiso
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_eqOn_of_eventually_notMem _ hx hiso
  exact ⟨ε, hε, fun y hy₀ hy₁ _ hy hyx ↦ h y hy₀ hy₁ hy (hyx 0 (left_mem_Icc.2 zero_le_one))⟩

/-- **Finite-energy Floer half-strips converge to isolated chords.** Let `H` be a Hamiltonian,
`L₀` and `L₁` closed sets, and let `u` be `C¹` on the half-plane `s > a`, solving
the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(a, ∞) × [0, 1]` for uniformly tame
almost complex structures `J z`, with `u(s, 0) ∈ L₀`, `u(s, 1) ∈ L₁` and `u(s, t)` in a compact
set `K` there. Suppose that the energy of `u` over the half-strip is finite, that its derivative
is bounded there, that the suspension of the Hamiltonian vector field is globally Lipschitz, so
that the time-one map `φ` of `H` is defined, and that the initial point of every Hamiltonian chord
from `L₀` to `L₁` in `K` is an isolated point of `L₀ ∩ φ⁻¹(L₁)`. Then the paths `t ↦ u(s, t)`
converge uniformly on `[0, 1]`, as `s → ∞`, to a single Hamiltonian chord `x`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atTop_of_floer
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, a < s → u (s, 0) ∈ L₀) (hu₁ : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {C : ℝ} (hC : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ u z‖ ≤ C)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ x : ℝ → V, x 0 ∈ L₀ → x 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt x (ω.hamiltonianVectorField (H t) (x t)) (Icc 0 1) t) →
      ∀ᶠ p in 𝓝[≠] x 0, p ∉ L₀ ∩ ω.timeDependentHamiltonianFlow H hL 0 1 ⁻¹' L₁) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt x (ω.hamiltonianVectorField (H t) (x t)) (Icc 0 1) t) ∧
      TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1) :=
  TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atTop hu
    (continuous_uncurry_hamiltonianVectorField_of_lipschitzWith hL) hK huK
    hL₀ hL₁ hu₀ hu₁
    (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Ioi.prod measurableSet_Icc) hc hJc hJM
      hfloer hE) hC fun x hx₀ hx₁ hxK hx ↦
    exists_pos_forall_eqOn_of_eventually_notMem_timeDependentHamiltonianFlow hL hx
      (hnd x hx₀ hx₁ hxK hx)

/-- **Finite-energy Floer half-strips converge to isolated chords at the negative end.** Let
`H` be a Hamiltonian, `L₀` and `L₁` closed sets, and let `u` be `C¹` on the half-plane
`s < a`, solving the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(-∞, a) × [0, 1]` for
uniformly tame almost complex structures `J z`, with `u(s, 0) ∈ L₀`, `u(s, 1) ∈ L₁` and `u(s, t)`
in a compact set `K` there. Suppose that the energy of `u` over the half-strip is finite, that its
derivative is bounded there, that the suspension of the Hamiltonian vector field is globally
Lipschitz, so that the time-one map `φ` of `H` is defined, and that the initial point of every
Hamiltonian chord from `L₀` to `L₁` in `K` is an isolated point of `L₀ ∩ φ⁻¹(L₁)`. Then the paths
`t ↦ u(s, t)` converge uniformly on `[0, 1]`, as `s → -∞`, to a single Hamiltonian chord `x`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atBot_of_floer
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hK : IsCompact K)
    (huK : ∀ s, s < a → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, s < a → u (s, 0) ∈ L₀) (hu₁ : ∀ s, s < a → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Iio a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Iio a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {C : ℝ} (hC : ∀ z ∈ Iio a ×ˢ Icc 0 1, ‖fderiv ℝ u z‖ ≤ C)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ x : ℝ → V, x 0 ∈ L₀ → x 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt x (ω.hamiltonianVectorField (H t) (x t)) (Icc 0 1) t) →
      ∀ᶠ p in 𝓝[≠] x 0, p ∉ L₀ ∩ ω.timeDependentHamiltonianFlow H hL 0 1 ⁻¹' L₁) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt x (ω.hamiltonianVectorField (H t) (x t)) (Icc 0 1) t) ∧
      TendstoUniformlyOn (fun s t ↦ u (s, t)) x atBot (Icc 0 1) :=
  TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atBot hu
    (continuous_uncurry_hamiltonianVectorField_of_lipschitzWith hL) hK huK
    hL₀ hL₁ hu₀ hu₁
    (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Iio.prod measurableSet_Icc) hc hJc hJM
      hfloer hE) hC fun x hx₀ hx₁ hxK hx ↦
    exists_pos_forall_eqOn_of_eventually_notMem_timeDependentHamiltonianFlow hL hx
      (hnd x hx₀ hx₁ hxK hx)

end TauCeti.SymplecticForm
