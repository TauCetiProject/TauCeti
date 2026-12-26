/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.TFAE
public import TauCeti.Analysis.ODE.RungeKutta.ANStability
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Instances.Matrix

/-!
# B-stability, A-stability, and the Burrage–Butcher equivalence

A Runge–Kutta tableau `T` is **B-stable** (`TauCeti.ButcherTableau.IsBStable`) when, on every
real inner product space, for every dissipative field `f` (`⟪f r u - f r v, u - v⟫_ℝ ≤ 0`), every
step `h ≥ 0`, and every pair of stage vectors from starting values `y` and `y'`, the updated values
differ by at most `‖y - y'‖`. Although `IsBStable` quantifies over spaces in `Type`, orthogonal
projection onto the finite-dimensional span of `y`, `y'`, and the stage vectors lifts contractivity
to every real inner product space in any universe (`TauCeti.ButcherTableau.IsBStable.norm_sub_le`).

This file connects B-stability, AN-stability, A-stability, and algebraic stability:

* Algebraic stability implies B-stability (`isBStable_of_isAlgebraicallyStable`).
* B-stability implies BN-stability on `ℂ` (`IsBStable.isBNStable`) and hence AN-stability for
  arbitrary nodes (`isANStable_of_isBStable`).
* AN-stability implies A-stability whenever `1 - z A` is invertible on the closed left half-plane
  (`isAStable_of_isANStable`, via the pointwise lemma `mem_stabilityRegion_of_isANStable`).
* If `‖K(Z)‖ ≤ 1` for all nonsingular `Z = diag z` with `Re (z j) ≤ 0` and `‖z j‖ < ε` for some
  `ε > 0`, then the tableau is algebraically stable
  (`isAlgebraicallyStable_of_anStabilityFunction_le`), with no condition on the nodes.
* For tableaux with pairwise distinct nodes, algebraic stability, B-stability, and AN-stability are
  equivalent (`isAlgebraicallyStable_tfae`, together with the pairwise equivalences
  `isBStable_iff_isAlgebraicallyStable`, `isBStable_iff_isANStable`, and
  `isBStable_iff_isBNStable`).

Sharpness checks at the end verify that the trapezoidal rule is A-stable yet neither AN-stable nor
B-stable (with explicit witness `z = (-5, 0)`, where `det (1 - A Z) = 1` and `K(Z) = -3 / 2`), that
the invertibility hypothesis in `isAStable_of_isANStable` cannot be dropped, that pairwise distinct
nodes are necessary in `isAlgebraicallyStable_tfae`, and that `0 < ε` is necessary in
`isAlgebraicallyStable_of_anStabilityFunction_le`.

## Main declarations

* `TauCeti.ButcherTableau.IsBStable`: B-stability of a Butcher tableau.

## Main results

* `TauCeti.ButcherTableau.isBStable_of_isAlgebraicallyStable`: algebraic stability implies
  B-stability.
* `TauCeti.ButcherTableau.IsBStable.norm_sub_le`: universe-polymorphic contractivity of a B-stable
  tableau on every real inner product space.
* `TauCeti.ButcherTableau.isANStable_of_isBStable`: B-stability implies AN-stability for arbitrary
  nodes.
* `TauCeti.ButcherTableau.isAStable_of_isANStable`: AN-stability implies A-stability when `1 - z A`
  is invertible on the closed left half-plane.
* `TauCeti.ButcherTableau.isAlgebraicallyStable_of_anStabilityFunction_le`: the Burrage–Butcher
  small-argument criterion for algebraic stability.
* `TauCeti.ButcherTableau.isAlgebraicallyStable_tfae`: equivalence of algebraic stability,
  B-stability, and AN-stability for tableaux with pairwise distinct nodes.
* `TauCeti.trapezoid_not_isANStable` and `TauCeti.trapezoid_not_isBStable`: the trapezoidal rule has
  `K(z₀, z₁) = (1 + z₀ / 2) / (1 - z₁ / 2)` (`TauCeti.anStabilityFunction_trapezoid`) and is
  neither AN-stable nor B-stable.

## References

* K. Burrage and J. C. Butcher, *Stability criteria for implicit Runge–Kutta methods*,
  SIAM J. Numer. Anal. **16** (1979), 46–57.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer Series in Computational Mathematics 14,
  Springer, 1996, Section IV.12, Definitions 12.2 and 12.10, Theorems 12.4, 12.11, and 12.13, and
  Corollary 12.14, pp. 181–186.
-/

public section

open Filter Matrix Topology
open scoped InnerProductSpace

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-! ### B-stability -/

/-- A tableau is **B-stable** when, on every real inner product space, for every dissipative field
`f` (satisfying `⟪f r u - f r v, u - v⟫_ℝ ≤ 0` for all `r`, `u`, `v`), every step `h ≥ 0`, and
every pair of stage vectors from `y` and `y'`, the updated values differ by at most `‖y - y'‖`
(Hairer and Wanner, Definition IV.12.2). -/
def IsBStable : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : ℝ → H → H) (t h : ℝ)
    (y y' : H) (k k' : Fin s → H),
    (∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) → 0 ≤ h → T.IsStage f t y h k →
      T.IsStage f t y' h k' →
      ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖

variable {T}

/-- Unfolding `IsBStable`. -/
theorem isBStable_iff : T.IsBStable ↔
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : ℝ → H → H) (t h : ℝ)
      (y y' : H) (k k' : Fin s → H),
      (∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) → 0 ≤ h → T.IsStage f t y h k →
        T.IsStage f t y' h k' →
        ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖ :=
  Iff.rfl

/-- **Algebraic stability implies B-stability** (Burrage and Butcher, 1979; Hairer and Wanner,
Theorem IV.12.4). -/
theorem isBStable_of_isAlgebraicallyStable (hT : T.IsAlgebraicallyStable) : T.IsBStable :=
  fun _ _ _ _ _ _ _ _ _ _ hf hh hk hk' ↦
    norm_sub_le_of_isAlgebraicallyStable hT (fun _ ↦ hf _ _ _) hh hk hk'

/-- B-stability implies BN-stability on `ℂ`. -/
theorem IsBStable.isBNStable (hT : T.IsBStable) : T.IsBNStable :=
  isBNStable_iff.mpr fun f hf t h y y' k k' hh hk hk' ↦ hT ℂ f t h y y' k k' hf hh hk hk'

/-- Orthogonal projection of a dissipative field onto a finite-dimensional subspace `V`, transported
via a linear isometry `e : V ≃ₗᵢ[ℝ] H`, remains dissipative. -/
private theorem dissipative_proj_conj {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (e : V ≃ₗᵢ[ℝ] H) {f : ℝ → E → E} (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0)
    (r : ℝ) (u v : H) :
    ⟪e (V.orthogonalProjectionOnto (f r (e.symm u : E))) -
      e (V.orthogonalProjectionOnto (f r (e.symm v : E))), u - v⟫_ℝ ≤ 0 := by
  have h1 : e (V.orthogonalProjectionOnto (f r (e.symm u : E))) -
      e (V.orthogonalProjectionOnto (f r (e.symm v : E))) =
      e (V.orthogonalProjectionOnto (f r (e.symm u : E) - f r (e.symm v : E))) := by
    rw [← map_sub, ← map_sub]
  have h2 : u - v = e (e.symm u - e.symm v) := by
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
  rw [h1, h2, e.inner_map_map, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact hf r (e.symm u : E) (e.symm v : E)

/-- Transporting a stage vector lying inside a subspace `V` along a linear isometry `e : V ≃ₗᵢ[ℝ] H`
yields a stage vector for the orthogonally projected field. -/
private theorem isStage_proj_conj {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (e : V ≃ₗᵢ[ℝ] H) {f : ℝ → E → E} {t h : ℝ} {y : V} {k : Fin s → V}
    (hk : T.IsStage f t (y : E) h (fun i ↦ (k i : E))) :
    T.IsStage (fun r u ↦ e (V.orthogonalProjectionOnto (f r (e.symm u : E)))) t (e y) h
      (fun i ↦ e (k i)) := by
  refine isStage_iff.mpr fun i ↦ ?_
  have harg : (e.symm (e y + h • ∑ j, T.A i j • e (k j)) : E) =
      (y : E) + h • ∑ j, T.A i j • (k j : E) := by
    simp only [map_add, map_smul, map_sum, e.symm_apply_apply, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_sum]
  rw [harg, ← isStage_iff.mp hk i, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- **Universe-polymorphic contractivity of a B-stable tableau.** A B-stable tableau is contractive
on every real inner product space in any universe: the starting values and stage vectors span a
finite-dimensional subspace `V`, and orthogonal projection onto `V` reduces the step to
`EuclideanSpace ℝ (Fin (Module.finrank ℝ V))`. -/
theorem IsBStable.norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hT : T.IsBStable) {f : ℝ → E → E} {t h : ℝ} {y y' : E} {k k' : Fin s → E}
    (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) (hh : 0 ≤ h)
    (hk : T.IsStage f t y h k) (hk' : T.IsStage f t y' h k') :
    ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖ := by
  let S : Set E := {y, y'} ∪ Set.range k ∪ Set.range k'
  have hS : S.Finite := ((Set.finite_singleton y').insert y).union (Set.finite_range k)
    |>.union (Set.finite_range k')
  let V : Submodule ℝ E := Submodule.span ℝ S
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := (stdOrthonormalBasis ℝ V).repr
  let yV : V := ⟨y, Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl)))⟩
  let yV' : V := ⟨y', Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl)))⟩
  let kV : Fin s → V := fun i ↦ ⟨k i, Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  let kV' : Fin s → V := fun i ↦ ⟨k' i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  have hstep := hT (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
    (fun r u ↦ e (V.orthogonalProjectionOnto (f r (e.symm u : E)))) t h (e yV) (e yV')
    (fun i ↦ e (kV i)) (fun i ↦ e (kV' i)) (dissipative_proj_conj V e hf) hh
    (isStage_proj_conj V e hk) (isStage_proj_conj V e hk')
  have hL : (e yV + h • ∑ i, T.b i • e (kV i)) - (e yV' + h • ∑ i, T.b i • e (kV' i)) =
      e ((yV + h • ∑ i, T.b i • kV i) - (yV' + h • ∑ i, T.b i • kV' i)) := by
    simp only [map_sub, map_add, map_smul, map_sum]
  rw [hL, ← map_sub, e.norm_map, e.norm_map] at hstep
  simpa [yV, yV', kV, kV'] using hstep

/-! ### Implications between B-, AN-, A-, and algebraic stability -/

/-- **B-stability implies AN-stability**, for arbitrary nodes (Hairer and Wanner,
Theorem IV.12.11). -/
theorem isANStable_of_isBStable (hT : T.IsBStable) : T.IsANStable :=
  isANStable_of_isBNStable hT.isBNStable

/-- For an AN-stable tableau, every `z` in the closed left half-plane at which `1 - z A` is
invertible belongs to the stability region. -/
theorem mem_stabilityRegion_of_isANStable (hT : T.IsANStable) {z : ℂ} (hz : z.re ≤ 0)
    (hdet : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : z ∈ T.stabilityRegion := by
  refine mem_stabilityRegion_iff.mpr ⟨hdet, ?_⟩
  rw [← T.anStabilityFunction_const]
  refine isANStable_iff.mp hT (fun _ ↦ z) (fun _ ↦ hz) (fun _ _ _ ↦ rfl) ?_
  rwa [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

/-- **AN-stability implies A-stability** when `1 - z A` is invertible on the closed left half-plane
(Hairer and Wanner, Theorem IV.12.11 and (12.16)). The invertibility hypothesis is required because
`IsAStable` includes nonsingularity of `1 - z A` on `{z | z.re ≤ 0}`. -/
theorem isAStable_of_isANStable (hT : T.IsANStable)
    (hdet : ∀ z : ℂ, z.re ≤ 0 → (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : T.IsAStable :=
  isAStable_iff.mpr fun _ hz ↦ mem_stabilityRegion_of_isANStable hT hz (hdet _ hz)

/-- B-stability implies A-stability when `1 - z A` is invertible on the closed left half-plane. -/
theorem isAStable_of_isBStable (hT : T.IsBStable)
    (hdet : ∀ z : ℂ, z.re ≤ 0 → (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : T.IsAStable :=
  isAStable_of_isANStable (isANStable_of_isBStable hT) hdet

/-- Algebraic stability implies A-stability when `1 - z A` is invertible on the closed left
half-plane. -/
theorem isAStable_of_isAlgebraicallyStable (hT : T.IsAlgebraicallyStable)
    (hdet : ∀ z : ℂ, z.re ≤ 0 → (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : T.IsAStable :=
  isAStable_of_isANStable (isANStable_of_isAlgebraicallyStable hT) hdet

/-- The AN-stability function at `z = 0` is `1`. -/
@[simp]
theorem anStabilityFunction_zero : T.anStabilityFunction 0 = 1 := by
  simp [anStabilityFunction_def]

/-- Where `det (1 - A Z) = 0`, the AN-stability function takes the junk value `1`. -/
theorem anStabilityFunction_of_det_eq_zero {z : Fin s → ℂ}
    (hz : (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal z).det = 0) : T.anStabilityFunction z = 1 := by
  rw [anStabilityFunction_def, nonsing_inv_apply_not_isUnit _ (by simp [hz])]
  simp

/-- Along `z = t ζ` with `t → 0`, the matrix `1 - A Z` is eventually invertible. -/
private theorem eventually_det_one_sub_mul_diagonal_ne_zero (ζ : Fin s → ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (t : ℂ) * ζ i).det ≠ 0 := by
  have hN : Continuous
      (fun t : ℝ ↦ 1 - T.A.map ((↑) : ℝ → ℂ) * diagonal fun i ↦ (t : ℂ) * ζ i) :=
    continuous_const.sub (continuous_const.mul (Continuous.matrix_diagonal
      (continuous_pi fun _ ↦ Complex.continuous_ofReal.mul continuous_const)))
  exact hN.matrix_det.continuousAt.eventually_ne (by simp)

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

/-! ### Equivalence for pairwise distinct nodes -/

/-- **Equivalence of algebraic stability, B-stability, and AN-stability** for tableaux with pairwise
distinct nodes (Burrage and Butcher, 1979; Hairer and Wanner, Corollary IV.12.14). -/
theorem isAlgebraicallyStable_tfae (hc : Function.Injective T.c) :
    [T.IsAlgebraicallyStable, T.IsBStable, T.IsANStable].TFAE := by
  tfae_have 1 → 2 := isBStable_of_isAlgebraicallyStable
  tfae_have 2 → 3 := isANStable_of_isBStable
  tfae_have 3 → 1 := isAlgebraicallyStable_of_isANStable hc
  tfae_finish

/-- For a tableau with pairwise distinct nodes, B-stability is equivalent to algebraic stability. -/
theorem isBStable_iff_isAlgebraicallyStable (hc : Function.Injective T.c) :
    T.IsBStable ↔ T.IsAlgebraicallyStable :=
  (isAlgebraicallyStable_tfae hc).out 2 1

/-- For a tableau with pairwise distinct nodes, B-stability is equivalent to AN-stability. -/
theorem isBStable_iff_isANStable (hc : Function.Injective T.c) :
    T.IsBStable ↔ T.IsANStable :=
  (isAlgebraicallyStable_tfae hc).out 2 3

/-- For a tableau with pairwise distinct nodes, B-stability is equivalent to BN-stability on `ℂ`. -/
theorem isBStable_iff_isBNStable (hc : Function.Injective T.c) :
    T.IsBStable ↔ T.IsBNStable :=
  ⟨IsBStable.isBNStable,
    fun h ↦ isBStable_of_isAlgebraicallyStable ((isBNStable_iff_isAlgebraicallyStable hc).mp h)⟩

end ButcherTableau

/-! ### The trapezoidal rule and sharpness checks -/

open ButcherTableau

/-- For the trapezoidal tableau, `det (1 - A Z) = 1 - z 1 / 2`. -/
theorem det_one_sub_mul_diagonal_trapezoid (z : Fin 2 → ℂ) :
    (1 - trapezoid.A.map ((↑) : ℝ → ℂ) * diagonal z).det = 1 - z 1 / 2 := by
  simp [det_fin_two, div_eq_mul_inv, mul_comm]

/-- The AN-stability function of the trapezoidal rule is `(1 + z 0 / 2) / (1 - z 1 / 2)` for
`z 1 ≠ 2`. -/
theorem anStabilityFunction_trapezoid {z : Fin 2 → ℂ} (hz : z 1 ≠ 2) :
    trapezoid.anStabilityFunction z = (1 + z 0 / 2) / (1 - z 1 / 2) := by
  have hz' : 1 - z 1 / 2 ≠ 0 := fun h ↦ hz (by linear_combination -2 * h)
  have hdet : (1 - trapezoid.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 := by
    rwa [det_one_sub_mul_diagonal_trapezoid]
  let u : Fin 2 → ℂ := ![1, (1 + z 0 / 2) / (1 - z 1 / 2)]
  have hu : ∀ i, u i = 1 + ∑ j, (trapezoid.A i j : ℂ) * (z j * u j) := fun i ↦ by
    fin_cases i
    · simp [u, Fin.sum_univ_two]
    · simp only [u, Fin.mk_one, cons_val_one, cons_val_fin_one, trapezoid_A, of_apply, cons_val',
        Fin.sum_univ_two, cons_val_zero, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, mul_one]
      field_simp
      ring
  rw [anStabilityFunction_eq_of_forall_eq hdet hu]
  simp only [u, trapezoid_b, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one]
  field_simp
  ring

/-- **The trapezoidal rule is not AN-stable.** At `z = (-5, 0)`, the matrix `1 - A Z` has
determinant `1` and `K(-5, 0) = -3 / 2`, which has norm `3 / 2 > 1`. -/
theorem trapezoid_not_isANStable : ¬trapezoid.IsANStable := by
  intro hAN
  let z : Fin 2 → ℂ := ![-5, 0]
  have hdet : (1 - trapezoid.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 := by
    rw [det_one_sub_mul_diagonal_trapezoid]
    norm_num [z]
  have hK : trapezoid.anStabilityFunction z = -3 / 2 := by
    rw [anStabilityFunction_trapezoid (by norm_num [z])]
    norm_num [z]
  have hle := isANStable_iff.mp hAN z (fun i ↦ by fin_cases i <;> norm_num [z])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij) hdet
  rw [hK] at hle
  norm_num at hle

/-- **The trapezoidal rule is not B-stable.** -/
theorem trapezoid_not_isBStable : ¬trapezoid.IsBStable :=
  fun h ↦ trapezoid_not_isANStable (isANStable_of_isBStable h)

/-- A-stability does not imply AN-stability or B-stability: the trapezoidal rule is A-stable yet
neither AN-stable nor B-stable. -/
example : trapezoid.IsAStable ∧ ¬trapezoid.IsANStable ∧ ¬trapezoid.IsBStable :=
  ⟨trapezoid_isAStable, trapezoid_not_isANStable, trapezoid_not_isBStable⟩

/-- Sharpness of the invertibility hypothesis in `ButcherTableau.isAStable_of_isANStable`: the
tableau `A = diag (1, -1)`, `b = (1, 0)`, `c = (0, 1)` is algebraically stable, B-stable, and
AN-stable, yet not A-stable because `det (1 - z A)` vanishes at `z = -1`. -/
example :
    let T : ButcherTableau 2 := ⟨!![1, 0; 0, -1], ![1, 0], ![0, 1]⟩
    T.IsAlgebraicallyStable ∧ T.IsBStable ∧ T.IsANStable ∧ ¬T.IsAStable := by
  intro T
  have hAlg : T.IsAlgebraicallyStable := by
    refine isAlgebraicallyStable_iff_dotProduct_mulVec_nonneg.mpr ⟨fun i ↦ ?_, fun ξ ↦ ?_⟩
    · fin_cases i <;> norm_num [T]
    · simp only [dotProduct, mulVec, Fin.sum_univ_two, algStabMatrix_apply, T,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val']
      nlinarith [sq_nonneg (ξ 0)]
  refine ⟨hAlg, isBStable_of_isAlgebraicallyStable hAlg, isANStable_of_isAlgebraicallyStable hAlg,
    fun hA ↦ ?_⟩
  have hdet := (mem_stabilityRegion_iff.mp (isAStable_iff.mp hA (-1) (by norm_num))).left
  have hzero : (1 - (-1 : ℂ) • T.A.map ((↑) : ℝ → ℂ)).det = 0 := by
    simp [T, det_fin_two]
  exact hdet hzero

/-- Sharpness of `Function.Injective T.c` in `ButcherTableau.isAlgebraicallyStable_tfae`: the
tableau `A = 1`, `b = (2, -1)`, `c = (1, 1)` is B-stable and AN-stable, yet not algebraically
stable because `b 1 = -1 < 0`. -/
example :
    let T : ButcherTableau 2 := ⟨!![1, 0; 0, 1], ![2, -1], ![1, 1]⟩
    T.IsBStable ∧ T.IsANStable ∧ ¬T.IsAlgebraicallyStable := by
  intro T
  have hB : T.IsBStable := by
    intro H _ _ f t h y y' k k' hf hh hk hk'
    have hstage : ∀ (u : H) (m : Fin 2 → H), T.IsStage f t u h m →
        u + h • ∑ i, T.b i • m i = u + h • m 0 := by
      intro u m hm
      have h0 : m 0 = f (t + h) (u + h • m 0) := by
        simpa [T, Fin.sum_univ_two] using isStage_iff.mp hm 0
      have h1 : m 1 = f (t + h) (u + h • m 1) := by
        simpa [T, Fin.sum_univ_two] using isStage_iff.mp hm 1
      have hu : u + h • m 0 = u + h • m 1 := by
        have hle := one_sub_mul_mul_norm_sub_le_of_eq_add_smul (μ := 0) hh
          (by simpa using hf (t + h) (u + h • m 0) (u + h • m 1))
          (congrArg (fun w ↦ u + h • w) h0) (congrArg (fun w ↦ u + h • w) h1)
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))
      have hm1 : m 1 = m 0 := h1.trans (hu ▸ h0.symm)
      have hsum : ∑ i, T.b i • m i = m 0 := by
        simp only [Fin.sum_univ_two, T, Matrix.cons_val_zero, Matrix.cons_val_one, hm1]
        module
      rw [hsum]
    rw [hstage y k hk, hstage y' k' hk']
    have hk0 : y + h • k 0 = y + h • f (t + h) (y + h • k 0) :=
      congrArg (fun w ↦ y + h • w) (by simpa [T, Fin.sum_univ_two] using isStage_iff.mp hk 0)
    have hk0' : y' + h • k' 0 = y' + h • f (t + h) (y' + h • k' 0) :=
      congrArg (fun w ↦ y' + h • w) (by simpa [T, Fin.sum_univ_two] using isStage_iff.mp hk' 0)
    simpa using one_sub_mul_mul_norm_sub_le_of_eq_add_smul (μ := 0) hh
      (by simpa using hf (t + h) (y + h • k 0) (y' + h • k' 0)) hk0 hk0'
  refine ⟨hB, isANStable_of_isBStable hB, fun hAlg ↦ ?_⟩
  have := hAlg.weights_nonneg 1
  norm_num [T] at this

/-- Sharpness of `0 < ε` in `ButcherTableau.isAlgebraicallyStable_of_anStabilityFunction_le`: at
`ε = 0`, the explicit Euler tableau satisfies `‖K(Z)‖ ≤ 1` for all `z` with `‖z j‖ ≤ 0` (namely
`z = 0`), yet is not algebraically stable. -/
example :
    (∀ z : Fin 1 → ℂ, (∀ j, (z j).re ≤ 0) → (∀ j, ‖z j‖ ≤ 0) →
      (1 - explicitEuler.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 →
      ‖explicitEuler.anStabilityFunction z‖ ≤ 1) ∧ ¬explicitEuler.IsAlgebraicallyStable := by
  refine ⟨fun z _ h0 _ ↦ ?_, fun hAlg ↦ ?_⟩
  · have hz : z = 0 := funext fun j ↦ norm_le_zero_iff.mp (h0 j)
    simp [hz]
  · have h := hAlg.posSemidef.diag_nonneg (i := 0)
    norm_num [algStabMatrix_apply] at h

end TauCeti
