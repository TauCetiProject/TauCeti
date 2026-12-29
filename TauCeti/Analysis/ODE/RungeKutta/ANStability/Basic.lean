/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Inner
import TauCeti.Topology.Instances.Matrix

/-!
# AN- and BN-stability of Runge–Kutta methods

For the linear test equation `y' = λ(t) y` on `ℂ`, one step of size `h` of a Runge–Kutta method
from `y` multiplies `y` by `K(Z) = 1 + bᵀ Z (1 - A Z)⁻¹ 𝟙`, where `Z = diag z`,
`z i = h λ(t + c i h)` and `det (1 - A Z) ≠ 0`. The method is AN-stable when `‖K(Z)‖ ≤ 1`
whenever every `z i` has nonpositive real part (and `z i = z j` whenever the nodes `c i` and `c j`
agree), so that the step does not expand solutions of any dissipative linear equation, autonomous
or not.

The vector `u = (1 - A Z)⁻¹ 𝟙` of stage values satisfies `u = 𝟙 + A (z ⊙ u)`, and the energy
identity `ButcherTableau.norm_add_weighted_sum_sq` on `ℂ`, viewed as a real inner product space,
gives
`‖K‖² = 1 + 2 ∑ i, b i Re (z i) ‖u i‖² - ∑ i j, M i j ⟪z i u i, z j u j⟫_ℝ`
with `M` the algebraic-stability matrix. Hence an algebraically stable tableau is AN-stable.
Conversely, if `‖K(ε ζ)‖ ≤ 1` for all small `ε > 0` whenever `Re ζ ≤ 0`, then letting `z` tend
to `0` along `-ε eᵢ` and `i ε ξ` (with `u → 𝟙`) recovers `b i ≥ 0` and `ξᵀ M ξ ≥ 0`. For pairwise
distinct nodes AN-stability gives this hypothesis, so AN-stability is equivalent to algebraic
stability.

A tableau is BN-stable when two of its steps on `ℂ`, for a field that is dissipative at every
time, differ by at most the difference of their starting values. Algebraic stability gives
BN-stability by `ButcherTableau.norm_sub_le_of_isAlgebraicallyStable`. Conversely, any admissible
`z` is realised by a linear field `f r v = λ r v` with `λ (c i) = z i`, whose step from `1` is
`K(Z)`, so BN-stability gives AN-stability, and hence, for pairwise distinct nodes, algebraic
stability.

## Main declarations

* `TauCeti.ButcherTableau.anStabilityFunction`: the factor `K(Z)` of one step.
* `TauCeti.ButcherTableau.IsANStable`: AN-stability.
* `TauCeti.ButcherTableau.IsBNStable`: BN-stability on `ℂ`.

## Main results

* `TauCeti.ButcherTableau.eventually_det_one_sub_mul_diagonal_ne_zero`: the stage matrix is
  invertible near zero along each ray.
* `TauCeti.ButcherTableau.isAlgebraicallyStable_of_anStabilityFunction_le`: a bound on `‖K(Z)‖`
  for all small diagonal `Z` with entries in the closed left half-plane and
  `det (1 - A Z) ≠ 0` implies algebraic stability without restrictions on the nodes.

* `TauCeti.ButcherTableau.norm_one_add_sum_sq`: the identity for `‖K‖²` above.
* `TauCeti.ButcherTableau.isANStable_of_isAlgebraicallyStable`: algebraic stability implies
  AN-stability.
* `TauCeti.ButcherTableau.isAlgebraicallyStable_of_eventually_anStabilityFunction_le`: if
  `‖K(ε ζ)‖ ≤ 1` for small `ε > 0` whenever `Re ζ ≤ 0`, the tableau is algebraically stable.
* `TauCeti.ButcherTableau.isAlgebraicallyStable_of_isANStable`: for pairwise distinct nodes,
  AN-stability implies algebraic stability.
* `TauCeti.ButcherTableau.isANStable_of_isBNStable`: BN-stability implies AN-stability.
* `TauCeti.ButcherTableau.isANStable_iff_isAlgebraicallyStable`: the two are equivalent for
  pairwise distinct nodes.
* `TauCeti.ButcherTableau.isBNStable_iff_isAlgebraicallyStable`: for pairwise distinct nodes,
  BN-stability is equivalent to algebraic stability.

## References

* K. Burrage and J. C. Butcher, *Stability criteria for implicit Runge–Kutta methods*,
  SIAM J. Numer. Anal. **16** (1979), 46–57.
* K. Dekker, [*On the iteration error in algebraically stable Runge–Kutta methods*](
  https://ir.cwi.nl/pub/6716), Report NW 138/82, Mathematisch Centrum, Amsterdam, 1982,
  Section 2 and Theorem 2.1.
-/

public section

open Filter Topology Matrix
open scoped InnerProductSpace

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The **AN-stability function** `K(Z) = 1 + bᵀ Z (1 - A Z)⁻¹ 𝟙` of the diagonal matrix
`Z = diag z`. For `y' = λ(t) y` on `ℂ` with `z i = h λ(t + c i h)` and `det (1 - A Z) ≠ 0`, one
step of size `h` from `y` leads to `K(Z) y`. -/
noncomputable def anStabilityFunction (z : Fin s → ℂ) : ℂ :=
  1 + ∑ i, (T.b i : ℂ) * z i *
    ((1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z)⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) i

/-- Unfolding `anStabilityFunction`, with no condition on `det (1 - A Z)`. -/
theorem anStabilityFunction_def (z : Fin s → ℂ) :
    T.anStabilityFunction z = 1 + ∑ i, (T.b i : ℂ) * z i *
      ((1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z)⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) i :=
  (rfl)

/-- The AN-stability function at `z = 0` is `1`. -/
@[simp]
theorem anStabilityFunction_zero : T.anStabilityFunction 0 = 1 := by
  simp [anStabilityFunction_def]

/-- Where `det (1 - A Z) = 0`, the AN-stability function takes the junk value `1`. -/
theorem anStabilityFunction_of_det_eq_zero {z : Fin s → ℂ}
    (hz : (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z).det = 0) : T.anStabilityFunction z = 1 := by
  rw [anStabilityFunction_def, nonsing_inv_apply_not_isUnit _ (by simp [hz])]
  simp

/-- A tableau is **AN-stable** when `‖K(Z)‖ ≤ 1` for every `z` with nonpositive real parts,
equal entries at equal nodes, and `det (1 - A Z) ≠ 0` (Burrage and Butcher, 1979). -/
def IsANStable : Prop :=
  ∀ z : Fin s → ℂ, (∀ i, (z i).re ≤ 0) → (∀ i j, T.c i = T.c j → z i = z j) →
    (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 → ‖T.anStabilityFunction z‖ ≤ 1

variable {T}

/-- Unfolding `IsANStable`. -/
theorem isANStable_iff : T.IsANStable ↔
    ∀ z : Fin s → ℂ, (∀ i, (z i).re ≤ 0) → (∀ i j, T.c i = T.c j → z i = z j) →
      (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 → ‖T.anStabilityFunction z‖ ≤ 1 :=
  Iff.rfl

/-- The entries of `(1 - A Z) u` are `u i - ∑ j, A i j (z j u j)`. -/
private theorem one_sub_mul_diagonal_mulVec_apply (z u : Fin s → ℂ) (i : Fin s) :
    ((1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z) *ᵥ u) i =
      u i - ∑ j, (T.A i j : ℂ) * (z j * u j) := by
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  simp only [mulVec, dotProduct, mul_diagonal, map_apply, mul_assoc]

/-- The equation `u = 𝟙 + A (z ⊙ u)` says `(1 - A Z) u = 𝟙`. -/
private theorem one_sub_mul_diagonal_mulVec_eq_one_iff {z u : Fin s → ℂ} :
    (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z) *ᵥ u = (fun _ ↦ 1) ↔
      ∀ i, u i = 1 + ∑ j, (T.A i j : ℂ) * (z j * u j) := by
  simp only [funext_iff, one_sub_mul_diagonal_mulVec_apply, sub_eq_iff_eq_add]

/-- The vector `u = (1 - A Z)⁻¹ 𝟙` solves `u i = 1 + ∑ j, A i j (z j u j)` when
`det (1 - A Z) ≠ 0`. -/
theorem one_sub_mul_diagonal_inv_mulVec_apply {z : Fin s → ℂ}
    (hz : (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0) (i : Fin s) :
    ((1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z)⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) i =
      1 + ∑ j, (T.A i j : ℂ) * (z j *
        ((1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z)⁻¹ *ᵥ fun _ ↦ (1 : ℂ)) j) := by
  refine one_sub_mul_diagonal_mulVec_eq_one_iff.mp ?_ i
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz), one_mulVec]

/-- `K(Z)` computed from any solution `u` of `u i = 1 + ∑ j, A i j (z j u j)`, when
`det (1 - A Z) ≠ 0`. -/
theorem anStabilityFunction_eq_of_forall_eq {z u : Fin s → ℂ}
    (hz : (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0)
    (hu : ∀ i, u i = 1 + ∑ j, (T.A i j : ℂ) * (z j * u j)) :
    T.anStabilityFunction z = 1 + ∑ i, (T.b i : ℂ) * z i * u i := by
  have hu' : (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z)⁻¹ *ᵥ (fun _ ↦ (1 : ℂ)) = u := by
    rw [← one_sub_mul_diagonal_mulVec_eq_one_iff.mpr hu, mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz), one_mulVec]
  rw [anStabilityFunction, hu']

/-- With `d = 1`, `h = 1` and slopes `z j u j`, the stage value `d + h • ∑ j, A i j • (z j u j)` of
the energy identity on `ℂ` is `u i`. -/
private theorem one_add_one_smul_sum {u z : Fin s → ℂ}
    (hu : ∀ i, u i = 1 + ∑ j, (T.A i j : ℂ) * (z j * u j)) (i : Fin s) :
    (1 : ℂ) + (1 : ℝ) • ∑ j, T.A i j • (z j * u j) = u i := by
  simp only [one_smul, Complex.real_smul, hu i]

/-- **The AN-stability identity.** If `u i = 1 + ∑ j, A i j (z j u j)` for every `i`, then
`‖1 + ∑ i, b i z i u i‖² = 1 + 2 ∑ i, b i Re (z i) ‖u i‖² - ∑ i j, M i j ⟪z i u i, z j u j⟫_ℝ`,
where `M` is the algebraic-stability matrix and `ℂ` is a real inner product space. -/
theorem norm_one_add_sum_sq {z u : Fin s → ℂ}
    (hu : ∀ i, u i = 1 + ∑ j, (T.A i j : ℂ) * (z j * u j)) :
    ‖1 + ∑ i, (T.b i : ℂ) * z i * u i‖ ^ 2 =
      1 + 2 * ∑ i, T.b i * (z i).re * ‖u i‖ ^ 2 -
        ∑ i, ∑ j, T.algStabMatrix i j * ⟪z i * u i, z j * u j⟫_ℝ := by
  have h := T.norm_add_weighted_sum_sq (1 : ℂ) 1 fun i ↦ z i * u i
  simp only [norm_one, one_pow, one_mul, mul_one, one_smul, Complex.real_smul, ← hu,
    Complex.real_inner_mul_self_left] at h
  simp only [mul_assoc, h]

/-- **Algebraic stability implies AN-stability** (Burrage and Butcher, 1979). The condition on
equal nodes is not used. -/
theorem isANStable_of_isAlgebraicallyStable (hT : T.IsAlgebraicallyStable) : T.IsANStable := by
  intro z hz _ hdet
  have hu := one_sub_mul_diagonal_inv_mulVec_apply hdet
  set u := (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z)⁻¹ *ᵥ fun _ ↦ (1 : ℂ)
  rw [anStabilityFunction_eq_of_forall_eq hdet hu]
  have := norm_add_weighted_sum_le_of_isAlgebraicallyStable hT zero_le_one
    (d := (1 : ℂ)) (v := fun i ↦ z i * u i) fun i ↦ by
      rw [one_add_one_smul_sum hu i, Complex.real_inner_mul_self_left]
      exact mul_nonpos_of_nonpos_of_nonneg (hz i) (sq_nonneg _)
  simpa only [one_smul, Complex.real_smul, norm_one, mul_assoc] using this

/-! ### The converse -/

/-- Along a fixed direction the stage matrix depends continuously on the scale. -/
private theorem continuous_one_sub_mul_diagonal (ζ : Fin s → ℂ) :
    Continuous (fun t : ℝ ↦ 1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (t : ℂ) * ζ i) :=
  continuous_const.sub (continuous_const.mul (Continuous.matrix_diagonal
    (continuous_pi fun _ ↦ Complex.continuous_ofReal.mul continuous_const)))

/-- Along `z = t ζ` with `t → 0`, the matrix `1 - A Z` is eventually invertible. -/
theorem eventually_det_one_sub_mul_diagonal_ne_zero (ζ : Fin s → ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (t : ℂ) * ζ i).det ≠ 0 := by
  exact (T.continuous_one_sub_mul_diagonal ζ).matrix_det.continuousAt.eventually_ne (by simp)

/-- As `ε → 0` the stage vector at `z = ε ζ` tends to the constant vector `𝟙`. -/
private theorem tendsto_one_sub_mul_diagonal_inv_mulVec (ζ : Fin s → ℂ) :
    Tendsto (fun ε : ℝ ↦ (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (ε : ℂ) * ζ i)⁻¹ *ᵥ
      fun _ ↦ (1 : ℂ)) (𝓝 0) (𝓝 fun _ ↦ 1) := by
  set N : ℝ → Matrix (Fin s) (Fin s) ℂ :=
    fun ε ↦ 1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (ε : ℂ) * ζ i
  have hN : Continuous N := T.continuous_one_sub_mul_diagonal ζ
  have hN0 : N 0 = 1 := by simp [N]
  have h1 : Tendsto (fun ε ↦ (N ε)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa [hN0] using ((hN.continuousAt (x := 0)).matrix_inv (by simp [hN0])).tendsto
  have h2 := ((continuous_id.matrix_mulVec
    (continuous_const (y := fun _ : Fin s ↦ (1 : ℂ)))).tendsto 1).comp h1
  simpa [N, Function.comp_def] using h2

/-- Along `z = ε ζ` with `ε > 0` small, `‖K(ε ζ)‖ ≤ 1` and `norm_one_add_sum_sq` give
`2 ∑ i, b i Re (ζ i) ‖u i‖² ≤ ε ∑ i j, M i j ⟪ζ i u i, ζ j u j⟫_ℝ` for
`u = (1 - ε A diag ζ)⁻¹ 𝟙`. -/
private theorem eventually_two_mul_sum_le_mul_sum {ζ : Fin s → ℂ}
    (hT : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖T.anStabilityFunction fun i ↦ (ε : ℂ) * ζ i‖ ≤ 1)
    {u : ℝ → Fin s → ℂ}
    (hu : ∀ ε, u ε = (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (ε : ℂ) * ζ i)⁻¹ *ᵥ
      fun _ ↦ (1 : ℂ)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ∑ i, T.b i * (ζ i).re * ‖u ε i‖ ^ 2 ≤
      ε * ∑ i, ∑ j, T.algStabMatrix i j * ⟪ζ i * u ε i, ζ j * u ε j⟫_ℝ := by
  filter_upwards [self_mem_nhdsWithin, hT,
    nhdsWithin_le_nhds (T.eventually_det_one_sub_mul_diagonal_ne_zero ζ)] with ε hε hK hdet
  have hε : 0 < ε := Set.mem_Ioi.mp hε
  have heq : ∀ i, u ε i = 1 + ∑ j, (T.A i j : ℂ) * ((ε : ℂ) * ζ j * u ε j) := fun i ↦ by
    simp only [hu]
    exact one_sub_mul_diagonal_inv_mulVec_apply hdet i
  rw [anStabilityFunction_eq_of_forall_eq hdet heq] at hK
  have hsq := pow_le_one₀ (n := 2) (norm_nonneg _) hK
  rw [norm_one_add_sum_sq heq] at hsq
  have hP : ∑ i, T.b i * ((ε : ℂ) * ζ i).re * ‖u ε i‖ ^ 2 =
      ε * ∑ i, T.b i * (ζ i).re * ‖u ε i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.re_ofReal_mul]; ring
  have hQ : ∑ i, ∑ j, T.algStabMatrix i j * ⟪(ε : ℂ) * ζ i * u ε i, (ε : ℂ) * ζ j * u ε j⟫_ℝ =
      ε * (ε * ∑ i, ∑ j, T.algStabMatrix i j * ⟪ζ i * u ε i, ζ j * u ε j⟫_ℝ) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← Complex.real_smul, ← Complex.real_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hP, hQ] at hsq
  nlinarith

/-- Along `z = ε ζ` with `ε → 0⁺`, the inequality of `eventually_two_mul_sum_le_mul_sum` passes to
the limit `u → 𝟙`. -/
private theorem sum_mul_re_nonpos_and {ζ : Fin s → ℂ}
    (hT : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖T.anStabilityFunction fun i ↦ (ε : ℂ) * ζ i‖ ≤ 1) :
    ∑ i, T.b i * (ζ i).re ≤ 0 ∧
      ((∀ i, (ζ i).re = 0) → 0 ≤ ∑ i, ∑ j, T.algStabMatrix i j * ⟪ζ i, ζ j⟫_ℝ) := by
  set u : ℝ → Fin s → ℂ := fun ε ↦
    (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (ε : ℂ) * ζ i)⁻¹ *ᵥ fun _ ↦ (1 : ℂ)
  have hle := T.eventually_two_mul_sum_le_mul_sum hT (u := u) fun _ ↦ rfl
  have hu : Tendsto u (𝓝[>] 0) (𝓝 fun _ ↦ 1) :=
    (T.tendsto_one_sub_mul_diagonal_inv_mulVec ζ).mono_left nhdsWithin_le_nhds
  set P : (Fin s → ℂ) → ℝ := fun v ↦ ∑ i, T.b i * (ζ i).re * ‖v i‖ ^ 2
  set Q : (Fin s → ℂ) → ℝ := fun v ↦
    ∑ i, ∑ j, T.algStabMatrix i j * ⟪ζ i * v i, ζ j * v j⟫_ℝ
  have hP : Tendsto (fun ε ↦ P (u ε)) (𝓝[>] 0) (𝓝 (∑ i, T.b i * (ζ i).re)) := by
    have hPc : Continuous P := by fun_prop
    have h := (hPc.tendsto _).comp hu
    rwa [show P (fun _ ↦ 1) = ∑ i, T.b i * (ζ i).re by simp [P]] at h
  have hQ : Tendsto (fun ε ↦ Q (u ε)) (𝓝[>] 0)
      (𝓝 (∑ i, ∑ j, T.algStabMatrix i j * ⟪ζ i, ζ j⟫_ℝ)) := by
    have hQc : Continuous Q := by fun_prop
    have h := (hQc.tendsto _).comp hu
    rwa [show Q (fun _ ↦ 1) = ∑ i, ∑ j, T.algStabMatrix i j * ⟪ζ i, ζ j⟫_ℝ by simp [Q]] at h
  refine ⟨?_, fun h0 ↦ ?_⟩
  · have hlim := (hP.const_mul 2).sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul hQ)
    rw [zero_mul, sub_zero] at hlim
    have := le_of_tendsto hlim (hle.mono fun ε hε ↦ sub_nonpos.mpr hε)
    linarith
  · refine ge_of_tendsto hQ ?_
    filter_upwards [hle, self_mem_nhdsWithin] with ε hε hpos
    simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero] at hε
    exact nonneg_of_mul_nonneg_right hε (Set.mem_Ioi.mp hpos)

/-- **A tableau whose AN-stability function is bounded by `1` near `0` is algebraically stable.**
If `‖K(ε ζ)‖ ≤ 1` for all small `ε > 0` whenever every `ζ i` has nonpositive real part, then the
tableau is algebraically stable (Burrage and Butcher, 1979). No condition on the nodes is
needed. -/
theorem isAlgebraicallyStable_of_eventually_anStabilityFunction_le
    (hT : ∀ ζ : Fin s → ℂ, (∀ i, (ζ i).re ≤ 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖T.anStabilityFunction fun i ↦ (ε : ℂ) * ζ i‖ ≤ 1) :
    T.IsAlgebraicallyStable := by
  classical
  refine ⟨fun i ↦ ?_, ?_⟩
  · -- `z = -ε eᵢ` recovers `b i ≥ 0`.
    have := (T.sum_mul_re_nonpos_and (ζ := fun j ↦ if j = i then -1 else 0)
      (hT _ fun j ↦ by split_ifs <;> simp)).1
    simpa [apply_ite Complex.re] using this
  · -- `z = i ε ξ` recovers `ξᵀ M ξ ≥ 0`.
    refine .of_dotProduct_mulVec_nonneg ?_ fun ξ ↦ ?_
    · ext i j
      simp only [conjTranspose_apply, star_trivial, algStabMatrix_apply]
      ring
    · have := (T.sum_mul_re_nonpos_and (ζ := fun j ↦ Complex.I * ξ j)
        (hT _ fun j ↦ by simp)).2 fun j ↦ by simp
      convert this using 1
      simp only [dotProduct, mulVec, Finset.mul_sum, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.inner_mul_mul_of_norm_eq_one Complex.norm_I]
      simp [Complex.inner]
      ring

/-- **The Burrage–Butcher criterion for small arguments** (Hairer and Wanner, Theorem IV.12.13): if
there exists `ε > 0` such that `‖K(Z)‖ ≤ 1` for every `z` with `Re (z j) ≤ 0`, `‖z j‖ < ε`, and
`det (1 - A Z) ≠ 0`, then the tableau is algebraically stable. No condition on the nodes is
needed. -/
theorem isAlgebraicallyStable_of_anStabilityFunction_le {ε : ℝ} (hε : 0 < ε)
    (hT : ∀ z : Fin s → ℂ, (∀ j, (z j).re ≤ 0) → (∀ j, ‖z j‖ < ε) →
      (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 → ‖T.anStabilityFunction z‖ ≤ 1) :
    T.IsAlgebraicallyStable := by
  refine isAlgebraicallyStable_of_eventually_anStabilityFunction_le fun ζ hζ ↦ ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, ‖(t : ℂ) * ζ j‖ < ε := by
    rw [eventually_all]
    intro j
    have hlim : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) * ζ j‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ ‖(t : ℂ) * ζ j‖) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hsmall,
    nhdsWithin_le_nhds (T.eventually_det_one_sub_mul_diagonal_ne_zero ζ)] with t ht hlt hdet
  refine hT _ (fun j ↦ ?_) hlt hdet
  rw [Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Set.mem_Ioi.mp ht).le (hζ j)

/-- **AN-stability implies algebraic stability for pairwise distinct nodes** (Burrage and
Butcher, 1979). -/
theorem isAlgebraicallyStable_of_isANStable (hc : Function.Injective T.c) (hT : T.IsANStable) :
    T.IsAlgebraicallyStable :=
  isAlgebraicallyStable_of_anStabilityFunction_le zero_lt_one fun z hz _ hdet ↦
    hT z hz (fun i j hij ↦ by rw [hc hij]) hdet

/-- For a tableau with pairwise distinct nodes, AN-stability is equivalent to algebraic
stability (Burrage and Butcher, 1979). -/
theorem isANStable_iff_isAlgebraicallyStable (hc : Function.Injective T.c) :
    T.IsANStable ↔ T.IsAlgebraicallyStable :=
  ⟨isAlgebraicallyStable_of_isANStable hc, isANStable_of_isAlgebraicallyStable⟩

/-! ### BN-stability -/

variable (T) in
/-- A tableau is **BN-stable** when, on `ℂ` viewed as a real inner product space, two steps of
size `h ≥ 0` for a field `f` that is dissipative at every time differ by at most the difference
of their starting values (Burrage and Butcher, 1979). -/
def IsBNStable : Prop :=
  ∀ f : ℝ → ℂ → ℂ, (∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) →
    ∀ (t h : ℝ) (y y' : ℂ) (k k' : Fin s → ℂ), 0 ≤ h → T.IsStage f t y h k →
      T.IsStage f t y' h k' →
        ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖

/-- Unfolding `IsBNStable`. -/
theorem isBNStable_iff : T.IsBNStable ↔
    ∀ f : ℝ → ℂ → ℂ, (∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) →
      ∀ (t h : ℝ) (y y' : ℂ) (k k' : Fin s → ℂ), 0 ≤ h → T.IsStage f t y h k →
        T.IsStage f t y' h k' →
          ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖ :=
  Iff.rfl

/-- **Algebraic stability implies BN-stability**: the case `F = ℂ` of
`norm_sub_le_of_isAlgebraicallyStable`. -/
theorem isBNStable_of_isAlgebraicallyStable (hT : T.IsAlgebraicallyStable) : T.IsBNStable :=
  fun _ hf _ _ _ _ _ _ hh hk hk' ↦
    norm_sub_le_of_isAlgebraicallyStable hT (fun _ ↦ hf _ _ _) hh hk hk'

/-- **BN-stability implies AN-stability** (Dekker, 1982, Theorem 2.1). -/
theorem isANStable_of_isBNStable (hT : T.IsBNStable) : T.IsANStable := by
  classical
  intro z hz hzc hdet
  have hu := one_sub_mul_diagonal_inv_mulVec_apply hdet
  set u := (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z)⁻¹ *ᵥ fun _ ↦ (1 : ℂ)
  -- The linear field `f r v = λ r v`, with `λ (c i) = z i` (well defined since `z` agrees at equal
  -- nodes) and `λ r = 0` at the other times, is dissipative. `k = z ⊙ u` is a stage vector from
  -- `1` with step `1`, `0` is one from `0`, and the step from `1` is `K(Z)`.
  set l : ℝ → ℂ := fun r ↦ if h : ∃ i, T.c i = r then z h.choose else 0
  have hl (i : Fin s) : l (T.c i) = z i := by
    have h : ∃ j, T.c j = T.c i := ⟨i, rfl⟩
    simp only [l, h, ↓reduceDIte]
    exact hzc _ _ (Exists.choose_spec (p := fun j ↦ T.c j = T.c i) _)
  have hf (r : ℝ) (v w : ℂ) : ⟪l r * v - l r * w, v - w⟫_ℝ ≤ 0 := by
    rw [← mul_sub, Complex.real_inner_mul_self_left]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    simp only [l]
    split_ifs <;> simp [hz]
  have hk : T.IsStage (fun r v ↦ l r * v) 0 1 1 fun i ↦ z i * u i :=
    isStage_iff.mpr fun i ↦ by
      simp only [zero_add, mul_one, hl, one_smul, Complex.real_smul, ← hu i]
  have hk' : T.IsStage (fun r v ↦ l r * v) 0 0 1 fun _ ↦ 0 := isStage_iff.mpr fun i ↦ by simp
  have := hT _ hf 0 1 1 0 _ _ zero_le_one hk hk'
  rw [anStabilityFunction_eq_of_forall_eq hdet hu]
  simpa [Complex.real_smul, mul_assoc] using this

/-- For a tableau with pairwise distinct nodes, BN-stability is equivalent to algebraic
stability (Burrage and Butcher, 1979). -/
theorem isBNStable_iff_isAlgebraicallyStable (hc : Function.Injective T.c) :
    T.IsBNStable ↔ T.IsAlgebraicallyStable :=
  ⟨fun hT ↦ isAlgebraicallyStable_of_isANStable hc (isANStable_of_isBNStable hT),
    isBNStable_of_isAlgebraicallyStable⟩

end TauCeti.ButcherTableau
