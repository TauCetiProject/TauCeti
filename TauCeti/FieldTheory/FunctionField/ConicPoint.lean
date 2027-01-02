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
For the generic point `(x : y : 1)` of the conic, whose coordinates generate the function field of
the conic, the linear form vanishes only on the scalars.

## Main results

* `TauCeti.QuaternionAlgebra.ConicPoint.exists_reduction`: reduction of a point at a place.
* `TauCeti.QuaternionAlgebra.ConicPoint.form_eq_zero_iff_mem_range`: the form of the generic point
  vanishes only on the scalars.
* `TauCeti.isEmpty_place_of_sq_eq_of_isAlgebraic`: if the coordinates generate `K` and are algebraic
  over `k`, then `K / k` has no places.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §45.
-/

public section

open _root_.QuaternionAlgebra

open scoped Quaternion IntermediateField

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {a b : k}

namespace QuaternionAlgebra.ConicPoint

/-- **Reduction of a point of a conic at a place.** After division by a coordinate `c` of least
order, the coordinates of a point over `K` reduce to those of a point over the residue field, and
the values of the linear form reduce accordingly. -/
theorem exists_reduction (p : ConicPoint a b K) (P : Place k K) :
    ∃ (c : Kˣ) (r : ConicPoint a b P.ResidueField),
      ((c : K) = p.x ∨ (c : K) = p.y ∨ (c : K) = p.z) ∧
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
  refine ⟨.mk0 _ hi₀, r.map P.eval hne, ?_, fun q ↦ ⟨?_, ?_⟩⟩
  · fin_cases i₀ <;> simp [v]
  · rw [Units.val_mk0, hr]
    exact Subtype.coe_prop _
  · rw [form_map, ← P.eval_apply]
    exact congrArg P.eval (Subtype.ext (hr q))

/-- **The form of the generic point of a conic vanishes only on the scalars**: if `y` is
transcendental over `k` and `x` does not lie in `k(y)`, then the functions `1`, `y` and `x` are
linearly independent over `k`. -/
theorem form_eq_zero_iff_mem_range {p : ConicPoint a b K} (hz : p.z = 1)
    (hy : Transcendental k p.y) (hx : p.x ∉ k⟮p.y⟯) {q : ℍ[k,a,b]} :
    p.form q = 0 ↔ q ∈ (algebraMap k ℍ[k,a,b]).range := by
  refine ⟨fun hq ↦ ?_, by rintro ⟨c, rfl⟩; exact p.form_coe c⟩
  rw [form_apply, hz] at hq
  have hK : q.imK = 0 := by
    by_contra h0
    have : p.x = q.imK⁻¹ • (q.imI • (1 : K) + q.imJ • p.y) := by
      rw [eq_inv_smul_iff₀ h0, ← sub_eq_zero.1 hq]
    exact hx (this ▸ IntermediateField.smul_mem _ (add_mem
      (IntermediateField.smul_mem _ (one_mem _))
      (IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self k p.y))))
  rw [hK, zero_smul, sub_zero] at hq
  have hJ : q.imJ = 0 := by
    by_contra h0
    have : p.y = algebraMap k K (q.imJ⁻¹ * -q.imI) := by
      rw [← inv_smul_smul₀ h0 p.y, ← neg_eq_of_add_eq_zero_right hq, ← neg_smul, smul_smul,
        Algebra.smul_def, mul_one]
    exact hy (this ▸ isAlgebraic_algebraMap _)
  have hI : q.imI = 0 := by simpa [hJ] using hq
  exact ⟨q.re, by ext <;> simp [hI, hJ, hK]⟩

end QuaternionAlgebra.ConicPoint

/-- If `K = k(x, y)` with `x² = a y² + b` and `y` algebraic over `k`, then `K / k` has no places. -/
theorem isEmpty_place_of_sq_eq_of_isAlgebraic {x y : K} (hy : IsAlgebraic k y)
    (hgen : k⟮x, y⟯ = ⊤) (hxy : x ^ 2 = algebraMap k K a * y ^ 2 + algebraMap k K b) :
    IsEmpty (Place k K) := by
  have hx : IsAlgebraic k x := by
    refine .of_pow two_pos ?_
    rw [hxy]
    exact ((isAlgebraic_algebraMap a).mul (hy.pow 2)).add (isAlgebraic_algebraMap b)
  have halg := IntermediateField.isAlgebraic_adjoin_pair hx.isIntegral hy.isIntegral
  refine ⟨fun P ↦ ?_⟩
  obtain ⟨t, ht⟩ := P.ord_surjective 1
  have := halg.isAlgebraic ⟨t, hgen ▸ IntermediateField.mem_top⟩
  exact one_ne_zero (ht.symm.trans (P.ord_eq_zero_of_isAlgebraic (this.algebraMap (A := K))))

end TauCeti
