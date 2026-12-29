/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Projection.Inner

/-!
# B-stability of Runge–Kutta methods

A B-stable tableau gives contractive updates for dissipative fields. Algebraic stability
implies this property by the energy inequality in
`TauCeti.ButcherTableau.norm_sub_le_of_isAlgebraicallyStable`.

The definition quantifies over real inner product spaces in `Type`.
`TauCeti.ButcherTableau.IsBStable.norm_sub_le` gives the same estimate in every universe by
projecting onto the finite-dimensional span of the two initial points and stage vectors.

## References

* K. Burrage and J. C. Butcher, *Stability criteria for implicit Runge–Kutta methods*,
  SIAM J. Numer. Anal. **16** (1979), 46–57.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer Series in Computational Mathematics 14,
  Springer, 1996, Section IV.12, Definitions 12.2 and 12.10, Theorems 12.4, 12.11, and 12.13, and
  Corollary 12.14, pp. 181–186.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- A tableau is **B-stable** when, on every real inner product space `H : Type`,
for every dissipative field `f`, every nonnegative step and every pair of stage vectors,
the updated values differ by at most the distance of their initial points (Hairer and Wanner,
Definition IV.12.2). For arbitrary universes see `IsBStable.norm_sub_le`. -/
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

/-- For a B-stable tableau and a dissipative field on a real inner product space in any
universe, two updates with the same step `h ≥ 0` from stage vectors `k`, `k'` for `y`, `y'`
differ by at most `‖y - y'‖`. -/
theorem IsBStable.norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hT : T.IsBStable) {f : ℝ → E → E} {t h : ℝ} {y y' : E} {k k' : Fin s → E}
    (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) (hh : 0 ≤ h)
    (hk : T.IsStage f t y h k) (hk' : T.IsStage f t y' h k') :
    ‖(y + h • ∑ i, T.b i • k i) - (y' + h • ∑ i, T.b i • k' i)‖ ≤ ‖y - y'‖ := by
  -- Transport the finite-dimensional span of all stage data to a space in Type.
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
    (fun i ↦ e (kV i)) (fun i ↦ e (kV' i)) (fun r u v ↦ by
      rw [Submodule.inner_sub_orthogonalProjectionOnto_conj e (f r)]
      exact hf _ _ _) hh
    (isStage_proj_conj V e hk) (isStage_proj_conj V e hk')
  have hL : (e yV + h • ∑ i, T.b i • e (kV i)) - (e yV' + h • ∑ i, T.b i • e (kV' i)) =
      e ((yV + h • ∑ i, T.b i • kV i) - (yV' + h • ∑ i, T.b i • kV' i)) := by
    simp only [map_sub, map_add, map_smul, map_sum]
  rw [hL, ← map_sub, e.norm_map, e.norm_map] at hstep
  simpa [yV, yV', kV, kV'] using hstep

end TauCeti.ButcherTableau
