/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.CrossRatio
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The six-point function on the projective line

The six-point function of Goncharov and Rudenko is a product of two cross-ratios.
Rotating six distinct points inverts the value. Over an infinite field every nonzero
scalar occurs as such a value. These facts give inversion for single symbols in the
weight-three presentation by comparing the six-point relation with its rotation.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, (19), (25) and (28).
-/

public section

noncomputable section

open Function
open scoped LinearAlgebra.Projectivization OnePoint

namespace TauCeti

variable {F : Type*} [Field F]

/-- The six-point function `Z` on the projective line, written as the product
`s₀₁₂₃ s₀₃₄₅` with `s(a,b,c,d) = crossRatio c a b d`. -/
def sixPointRatio (x : Fin 6 → ℙ F (Fin 2 → F)) : F :=
  Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
    Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5)

theorem sixPointRatio_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    sixPointRatio x = Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
      Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5) :=
  (rfl)

/-- The six-point function commutes with extension of the ground field. -/
@[simp]
theorem sixPointRatio_mapProjective {K : Type*} [Field K] (f : F →+* K)
    (x : Fin 6 → ℙ F (Fin 2 → F)) :
    sixPointRatio (f.mapProjective ∘ x) = f (sixPointRatio x) := by
  simp [sixPointRatio_def]

/-- On six distinct points the argument of the single symbol is a unit. -/
theorem sixPointRatio_ne_zero {x : Fin 6 → ℙ F (Fin 2 → F)} (hx : Injective x) :
    sixPointRatio x ≠ 0 := by
  rw [sixPointRatio_def]
  exact mul_ne_zero
    (Projectivization.crossRatio_ne_zero_of_injective
      (s := x ∘ ![2, 0, 1, 3]) (hx.comp (by decide)))
    (Projectivization.crossRatio_ne_zero_of_injective
      (s := x ∘ ![4, 0, 3, 5]) (hx.comp (by decide)))

open _root_.Projectivization Matrix in
/-- In homogeneous coordinates `Z` is minus the ratio of the two alternating products
of consecutive determinants. -/
theorem sixPointRatio_mk {v : Fin 6 → Fin 2 → F} (hv : ∀ i, v i ≠ 0)
    (hx : Injective fun i ↦ mk F (v i) (hv i)) :
    sixPointRatio (fun i ↦ mk F (v i) (hv i)) =
      -(of ![v 0, v 1]).det * (of ![v 2, v 3]).det * (of ![v 4, v 5]).det /
        ((of ![v 1, v 2]).det * (of ![v 3, v 4]).det * (of ![v 5, v 0]).det) := by
  have swap (i j : Fin 6) : (of ![v i, v j]).det = -(of ![v j, v i]).det :=
    detRowAlternating.map_vecCons_swap (v i) (v j)
  have h (i j : Fin 6) (hij : i ≠ j) : (of ![v i, v j]).det ≠ 0 :=
    (mk_eq_mk_iff_det_eq_zero (hv i) (hv j)).not.mp (hx.ne hij)
  rw [sixPointRatio_def, crossRatio_mk _ _ _ _ (hx.ne (by decide)) (hx.ne (by decide)),
    crossRatio_mk _ _ _ _ (hx.ne (by decide)) (hx.ne (by decide)),
    swap 3 2, swap 1 0, swap 5 4]
  field_simp [h 3 0 (by decide), h 1 2 (by decide), h 3 4 (by decide), h 5 0 (by decide)]

/-- Cyclic rotation by one step inverts the six-point function. -/
theorem sixPointRatio_rotate {x : Fin 6 → ℙ F (Fin 2 → F)} (hx : Injective x) :
    sixPointRatio (fun i ↦ x (i + 1)) = (sixPointRatio x)⁻¹ := by
  have h (y : Fin 6 → ℙ F (Fin 2 → F)) (hy : Injective y) :=
    sixPointRatio_mk (v := fun i ↦ (y i).rep) (fun i ↦ (y i).rep_ne_zero)
      (by simpa only [Projectivization.mk_rep] using hy)
  simp only [Projectivization.mk_rep] at h
  rw [h (fun i ↦ x (i + 1)) (hx.comp (Equiv.addRight 1).injective), h x hx, inv_div]
  simp only [neg_mul, neg_div, div_neg, Fin.reduceAdd]
  ac_rfl

/-- At any cyclic offset, advancing one step inverts the six-point function. -/
theorem sixPointRatio_shift {x : Fin 6 → ℙ F (Fin 2 → F)} (hx : Injective x)
    (k : Fin 6) :
    sixPointRatio (fun i ↦ x (i + (1 + k))) = (sixPointRatio fun i ↦ x (i + k))⁻¹ := by
  rw [← sixPointRatio_rotate (x := fun i ↦ x (i + k)) (hx.comp (Equiv.addRight k).injective)]
  simp only [add_assoc]

/-- Every nonzero scalar over an infinite field occurs as the six-point function of
a configuration of distinct points. -/
theorem exists_sixPointRatio_eq [Infinite F] {z : F} (hz : z ≠ 0) :
    ∃ x : Fin 6 → ℙ F (Fin 2 → F), Injective x ∧ sixPointRatio x = z := by
  classical
  -- On (∞, 1, 0, a, b, c) the equation is a(b-c) = z(b-a).
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, z} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha₀, ha₁, haz⟩ := ha
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
    ({0, 1, a, -(z * a) / (a - z), (a - z * a) / (a - z)} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  obtain ⟨hb₀, hb₁, hba, hb₀', hb₁'⟩ := hb
  let c := b - z * (b - a) / a
  have hc : a * (b - c) = z * (b - a) := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ ha₀]
  -- The two extra exclusions on b rule out c = 0 and c = 1 respectively.
  have solve : b = (a * c - z * a) / (a - z) := by
    rw [eq_div_iff (sub_ne_zero.mpr haz)]
    linear_combination hc
  have hc₀ : c ≠ 0 := fun e ↦ hb₀' (by simpa only [e, mul_zero, zero_sub] using solve)
  have hc₁ : c ≠ 1 := fun e ↦ hb₁' (by simpa only [e, mul_one] using solve)
  have hca : c ≠ a := by
    intro e
    apply mul_ne_zero (sub_ne_zero.mpr haz) (sub_ne_zero.mpr hba)
    rw [e] at hc
    linear_combination hc
  have hcb : c ≠ b := by simp [c, hz, ha₀, sub_ne_zero.mpr hba]
  let p : Fin 6 → OnePoint F := ![∞, ↑(1 : F), ↑(0 : F), ↑a, ↑b, ↑c]
  refine ⟨OnePoint.equivProjectivization F ∘ p, (Equiv.injective _).comp ?_, ?_⟩
  · simp only [p, Matrix.vecCons, Fin.cons_injective_iff, Fin.range_cons]
    simp [injective_of_subsingleton, Ne.symm ha₀, Ne.symm ha₁, Ne.symm hb₀, Ne.symm hb₁,
      Ne.symm hba, hc₀.symm, hc₁.symm, hca.symm, hcb.symm]
  · simp only [sixPointRatio_def, comp_apply, p, Matrix.cons_val,
      Projectivization.crossRatio_equivProjectivization,
      OnePoint.crossRatioSphere_coe_infty_coe_coe, inv_div, zero_sub, neg_div_neg_eq, div_one]
    rw [← mul_div_assoc, hc, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hba)]

end TauCeti
