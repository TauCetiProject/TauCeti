/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.BorsukUlam

/-!
# Examples for the Borsuk–Ulam theorem

`TauCeti.borsuk_ulam` says that a continuous map from a sphere of a real normed space `E` to a
finite-dimensional space `F` of smaller dimension takes equal values at two antipodal points.

* An injective linear map separates every antipodal pair of a sphere of nonzero radius. So the
  dimension condition is needed, and for finite-dimensional `E` it is exact: every continuous map
  from a sphere of positive radius of `E` to `F` identifies an antipodal pair if and only if
  `rank F < rank E` (`TauCeti.forall_continuous_exists_neg_eq_iff_rank_lt`).
* The space `F` has to be finite-dimensional: Mathlib's `finrank` of `ℓ²` is `0`, which is less
  than the dimension of the plane, but the circle embeds linearly in `ℓ²`.
* The space `E` may be infinite-dimensional, as the unit sphere of `ℓ²` shows.
* On the round circle and on the boundary of the square, the first coordinate takes equal values at
  an antipodal pair exactly when that pair is `(0, ±1)`.
* In dimension one the form on the cross-polytope is the intermediate value theorem for functions
  on `[-1, 1]` with `f (-1) = -f 1`.

## References

* J. Matoušek, *Using the Borsuk–Ulam theorem*, Universitext, Springer, 2003, Chapter 2.
-/

public section

open Metric Module

universe u v

namespace TauCeti

/-! ### The dimension condition -/

/-- **The Borsuk–Ulam theorem characterizes the dimension.** Let `E` be a finite-dimensional real
normed space and `r > 0`. Every continuous map from the sphere of radius `r` of `E` to a real
normed space `F` takes equal values at some antipodal pair if and only if `F` has smaller dimension
than `E`. Here `F` may be infinite-dimensional, and the dimensions are cardinals. -/
theorem forall_continuous_exists_neg_eq_iff_rank_lt {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r) :
    (∀ f : sphere (0 : E) r → F, Continuous f → ∃ x, f (-x) = f x) ↔
      Cardinal.lift.{u} (Module.rank ℝ F) < Cardinal.lift.{v} (Module.rank ℝ E) := by
  refine ⟨fun h ↦ ?_, fun h f hf ↦ ?_⟩
  · by_contra! hle
    obtain ⟨L, hL⟩ : ∃ L : E →ₗ[ℝ] F, Function.Injective L :=
      Module.Free.exists_linearMap_injective_of_linearIndependent_of_lift_rank_le
        (Basis.ofVectorSpace ℝ F).linearIndependent
        (by simpa [(Basis.ofVectorSpace ℝ F).mk_eq_rank''] using hle)
    obtain ⟨x, hx⟩ := h (fun x ↦ L x)
      ((LinearMap.continuous_of_finiteDimensional L).comp continuous_subtypeVal)
    exact ne_neg_of_mem_sphere ℝ hr.ne' x (Subtype.ext (hL hx)).symm
  · have : FiniteDimensional ℝ F := rank_lt_aleph0_iff.1 <| Cardinal.lift_lt_aleph0.1 <|
      h.trans (Cardinal.lift_lt_aleph0.2 (rank_lt_aleph0 ℝ E))
    refine borsuk_ulam (fun _ ↦ ?_) hr.le hf
    simpa [← finrank_eq_rank] using h

/-- In equal dimensions the theorem fails: the inclusion of the unit circle in the plane takes
different values at any two antipodal points. -/
example (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : (-x).val ≠ x.val :=
  Subtype.val_injective.ne (ne_neg_of_mem_sphere ℝ one_ne_zero x).symm

/-- The space `ℓ²` of square-summable real sequences is infinite-dimensional. -/
private theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro h
  have hb := (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).orthonormal
  exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ)) hb.linearIndependent.finite

/-- The target has to be finite-dimensional. Mathlib's `finrank` of the infinite-dimensional space
`ℓ²` is `0`, so the inequality of dimensions in `TauCeti.borsuk_ulam` holds for the plane and `ℓ²`,
but some continuous map from the unit circle to `ℓ²` separates every antipodal pair. -/
example : finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) < finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → lp (fun _ : ℕ ↦ ℝ) 2,
      Continuous f ∧ ∀ x, f (-x) ≠ f x := by
  refine ⟨by simp [finrank_of_not_finite not_finiteDimensional_lp_two], ?_⟩
  have h := (forall_continuous_exists_neg_eq_iff_rank_lt (E := EuclideanSpace ℝ (Fin 2))
    (F := lp (fun _ : ℕ ↦ ℝ) 2) one_pos).not.2 fun h ↦ not_finiteDimensional_lp_two <|
      rank_lt_aleph0_iff.1 <| by
        simpa using h.trans (Cardinal.lift_lt_aleph0.2 (rank_lt_aleph0 ℝ _))
  push Not at h
  exact h

/-- The source may be infinite-dimensional: a continuous map from the unit sphere of `ℓ²` to a
finite-dimensional space takes equal values at two antipodal points. -/
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 → F} (hf : Continuous f) : ∃ x, f (-x) = f x :=
  borsuk_ulam (fun h ↦ absurd h not_finiteDimensional_lp_two) zero_le_one hf

/-- A sphere of negative radius is empty, so it has no antipodal pair. -/
example {E F : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : r < 0) (f : sphere (0 : E) r → F) :
    ¬ ∃ x, f (-x) = f x := by
  rintro ⟨x, -⟩
  exact hr.not_ge (norm_eq_of_mem_sphere x ▸ norm_nonneg x.val)

/-! ### Antipodal pairs on the sphere, the circle and the square -/

/-- At every moment some two antipodal points on the surface of the Earth have the same temperature
`T` and the same pressure `p`, if these vary continuously over the surface. -/
example {T p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hT : Continuous T)
    (hp : Continuous p) : ∃ x, T (-x) = T x ∧ p (-x) = p x := by
  obtain ⟨x, hx⟩ := borsuk_ulam (F := ℝ × ℝ) (fun _ ↦ by simp) zero_le_one (hT.prodMk hp)
  exact ⟨x, Prod.ext_iff.1 hx⟩

/-- On the unit circle the first coordinate takes equal values at `x` and `-x` exactly for
`x = (0, 1)` and `x = (0, -1)`. -/
example (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (-x).val 0 = x.val 0 ↔ x.val = !₂[0, 1] ∨ x.val = !₂[0, -1] := by
  have hx : x.val 0 ^ 2 + x.val 1 ^ 2 = 1 := by
    have := mem_sphere_zero_iff_norm.1 x.property
    rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs] at this
  rw [coe_neg_sphere, PiLp.neg_apply, neg_eq_self]
  refine ⟨fun h ↦ ?_, by rintro (h | h) <;> simp [h]⟩
  have h1 : x.val 1 ^ 2 = 1 := by simpa [h] using hx
  refine (sq_eq_one_iff.1 h1).imp ?_ ?_ <;>
    exact fun h1 ↦ PiLp.ext <| Fin.forall_fin_two.2 ⟨h, h1⟩

/-- On the boundary of the square `[-1, 1]²`, the unit sphere of the plane for the sup norm, the
first coordinate takes equal values at `x` and `-x` exactly for `x = (0, 1)` and `x = (0, -1)`. -/
example (x : sphere (0 : Fin 2 → ℝ) 1) :
    (-x).val 0 = x.val 0 ↔ x.val = ![0, 1] ∨ x.val = ![0, -1] := by
  have hx : max |x.val 0| |x.val 1| = 1 := by
    have := mem_sphere_zero_iff_norm.1 x.property
    rw [Pi.norm_def, Fin.univ_succ] at this
    simpa using this
  rw [coe_neg_sphere, Pi.neg_apply, neg_eq_self]
  refine ⟨fun h ↦ ?_, by rintro (h | h) <;> simp [h]⟩
  have h1 : |x.val 1| = 1 := by simpa [h] using hx
  refine (eq_or_eq_neg_of_abs_eq h1).imp ?_ ?_ <;>
    exact fun h1 ↦ funext <| Fin.forall_fin_two.2 ⟨h, h1⟩

/-! ### Dimension one -/

/-- In dimension one the Borsuk–Ulam theorem on the cross-polytope is a case of the intermediate
value theorem: a continuous function on `[-1, 1]` with `f (-1) = -f 1` has a zero. -/
example {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) (h : f (-1) = -f 1) :
    ∃ x ∈ Set.Icc (-1) 1, f x = 0 := by
  obtain ⟨x, hx, h0⟩ := borsuk_ulam_crosspolytope (n := 1) (f := fun x _ ↦ f (x 0))
    (continuousOn_pi.2 fun _ ↦ hf.comp (continuous_apply 0).continuousOn
      fun x hx ↦ abs_le.1 (by simpa using hx))
    fun x hx ↦ by
      ext i
      rcases eq_or_eq_neg_of_abs_eq (show |x 0| = 1 by simpa using hx) with hx | hx <;>
        simp [hx, h]
  exact ⟨x 0, abs_le.1 (by simpa using hx), congrFun h0 0⟩

end TauCeti
