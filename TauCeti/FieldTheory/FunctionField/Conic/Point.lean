/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ConicPoint
public import TauCeti.FieldTheory.FunctionField.Place.Basic

/-!
# Points of a conic over a function field and its places

Let `K / k` be a field extension. A point of the conic `x² = a y² + b z²` with coordinates in `K`
reduces at every place `P` of `K / k` to a point with coordinates in the residue field of `P`, and
the linear form on the quaternion algebra `ℍ[k,a,b]` that belongs to the point reduces accordingly.

## Main results

* `TauCeti.QuaternionAlgebra.ConicPoint.exists_reduction`: reduction of a point at a place.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §45.
-/

public section

open _root_.QuaternionAlgebra

open scoped Quaternion

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {a b : k}

namespace QuaternionAlgebra.ConicPoint

/-- **Reduction of a point of a conic at a place.** After division by a coordinate `c` of least
order, the coordinates of a point over `K` are regular at `P` and reduce to those of a point over
the residue field, and the values of the linear form reduce accordingly. -/
theorem exists_reduction (p : ConicPoint a b K) (P : Place k K) :
    ∃ (c : Kˣ) (r : ConicPoint a b P.ResidueField),
      ((c : K) = p.x ∨ (c : K) = p.y ∨ (c : K) = p.z) ∧
      (∃ h : p.x / c ∈ P.integers, IsLocalRing.residue P.integers ⟨_, h⟩ = r.x) ∧
      (∃ h : p.y / c ∈ P.integers, IsLocalRing.residue P.integers ⟨_, h⟩ = r.y) ∧
      (∃ h : p.z / c ∈ P.integers, IsLocalRing.residue P.integers ⟨_, h⟩ = r.z) ∧
      ∀ q, ∃ h : p.form q / c ∈ P.integers,
        IsLocalRing.residue P.integers ⟨_, h⟩ = r.form q := by
  let v : Fin 3 → K := ![p.x, p.y, p.z]
  obtain ⟨i₁, hi₁⟩ : ∃ i, v i ≠ 0 := by
    rcases p.ne_zero with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  obtain ⟨i₀, hi₀, hv⟩ := P.exists_ne_zero_forall_div_mem_integers v hi₁
  let w (i : Fin 3) : P.integers := ⟨v i / v i₀, hv i⟩
  have hne : P.eval (w 0) ≠ 0 ∨ P.eval (w 1) ≠ 0 ∨ P.eval (w 2) ≠ 0 := by
    have hw : P.eval (w i₀) = 1 := by
      rw [show w i₀ = 1 from Subtype.ext (div_self hi₀), map_one]
    by_contra! h
    fin_cases i₀ <;> simp_all
  -- the point with coordinates in the valuation ring
  let r : ConicPoint a b P.integers := ⟨w 0, w 1, w 2, by
      refine Subtype.ext ?_
      push_cast [P.coe_algebraMap_constants]
      simp only [w, v, Matrix.cons_val]
      rw [div_pow, p.sq_eq]
      ring,
    hne.imp ne_zero_of_map (.imp ne_zero_of_map ne_zero_of_map)⟩
  have hr (q : ℍ[k,a,b]) : p.form q / v i₀ = (r.form q : K) := by
    simp only [form_apply, Algebra.smul_def, AddSubgroupClass.coe_sub, AddMemClass.coe_add,
      MulMemClass.coe_mul, P.coe_algebraMap_constants]
    simp only [r, w, v, Matrix.cons_val]
    ring
  refine ⟨.mk0 _ hi₀, r.map P.eval hne, ?_, ⟨hv 0, ?_⟩, ⟨hv 1, ?_⟩, ⟨hv 2, ?_⟩, fun q ↦ ⟨?_, ?_⟩⟩
  · fin_cases i₀ <;> simp [v]
  · rw [map_x, P.eval_apply]; rfl
  · rw [map_y, P.eval_apply]; rfl
  · rw [map_z, P.eval_apply]; rfl
  · rw [Units.val_mk0, hr]
    exact Subtype.coe_prop _
  · rw [form_map, ← P.eval_apply]
    exact congrArg P.eval (Subtype.ext (hr q))

end QuaternionAlgebra.ConicPoint

end TauCeti
