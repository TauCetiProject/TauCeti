/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Arf
public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Formation

/-!
# Examples of Wall forms and formations

The diagonal condition and the refinement of a Wall form carry information which the pairing does
not, and two Lagrangians may have a common complement without being complementary.

## Main results

* `TauCeti.WallQuadraticForm.not_exists_pairing_eq_mul`: the pairing `x y` on `ℤ` has no
  refinement with `ε = 1`.
* `TauCeti.WallQuadraticForm.not_isLagrangian_arfPlane`: the plane with both values of the
  refinement one has no Lagrangian.
* `TauCeti.WallQuadraticForm.eq_fst_or_snd_of_isLagrangian`: every Lagrangian of the
  hyperbolic plane with `ε = 1` is one of the two coordinate Lagrangians.
* `TauCeti.WallQuadraticForm.not_exists_pairing_eq_zmod_four` and
  `TauCeti.WallQuadraticForm.skew_perfect_exists_polar_zmod_four`: over `ℤ/4` the diagonal
  condition is not implied by the polar condition and the other axioms.
* `TauCeti.WallFormation.isElementary_skewExample`: the example formation is elementary.
* `TauCeti.WallFormation.not_isCompl_skewExample`: its Lagrangians are not complementary.

## References

* A. Ranicki, *Foundations of algebraic surgery*, §2.
-/

public section

open Module Matrix

namespace TauCeti
namespace WallQuadraticForm

/-- The pairing `x y` on `ℤ` is not even, so it underlies no Wall form with `ε = 1`. -/
theorem not_exists_pairing_eq_mul :
    ¬∃ Q : WallQuadraticForm ℤ 1 ℤ, ∀ x y, Q.pairing x y = x * y := by
  rintro ⟨Q, h⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement 1)
  have h' := Q.pairing_self 1 a ha
  rw [h] at h'
  omega

/-- The plane with both values of the refinement one has no Lagrangian, although its pairing is
that of the hyperbolic plane. -/
theorem not_isLagrangian_arfPlane (L : Submodule ℤ (Fin 1 ⊕ Fin 1 → ℤ)) :
    ¬arfPlane.IsLagrangian L := fun hL ↦ by
  have h := Equivalent.arf_eq (hL.equivalent_hyperbolicFin (ε := -1))
  rw [arf_arfPlane, arf_hyperbolic] at h
  exact one_ne_zero h

/-- Two copies of the plane with both values of the refinement one have Arf invariant zero. -/
theorem arf_prod_arfPlane : (arfPlane.prod arfPlane).arf = 0 := by
  rw [arf_prod, arf_arfPlane]
  decide

/-- Every Lagrangian of the hyperbolic plane with `ε = 1` is a coordinate Lagrangian. -/
theorem eq_fst_or_snd_of_isLagrangian {L : Submodule ℤ (ℤ × Dual ℤ ℤ)}
    (hL : (hyperbolic ℤ ℤ (one_pow 2)).IsLagrangian L) :
    L = Submodule.fst ℤ ℤ (Dual ℤ ℤ) ∨ L = Submodule.snd ℤ ℤ (Dual ℤ ℤ) := by
  have hself (x : ℤ × Dual ℤ ℤ) (hx : x ∈ L) : x.1 = 0 ∨ x.2 = 0 := by
    have h := hL.refinement_eq_zero x hx
    rw [hyperbolic_refinement, Ideal.Quotient.eq_zero_iff_mem, sub_self,
      Ideal.span_singleton_zero, Ideal.mem_bot] at h
    have h' : x.1 * x.2 1 = 0 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, h]
    refine (mul_eq_zero.1 h').imp id fun h0 ↦ LinearMap.ext_ring ?_
    rw [h0, LinearMap.zero_apply]
  have hpair (x y : ℤ × Dual ℤ ℤ) (hx : x ∈ L) (hy : y ∈ L) (hx1 : x.1 ≠ 0) : y.2 = 0 := by
    have h := hL.apply_eq_zero hx hy
    have hx2 : x.2 = 0 := (hself x hx).resolve_left hx1
    rw [hyperbolic_pairing, hx2, LinearMap.zero_apply, zero_add, one_mul] at h
    have h' : x.1 * y.2 1 = 0 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, h]
    refine LinearMap.ext_ring ?_
    rw [(mul_eq_zero.1 h').resolve_left hx1, LinearMap.zero_apply]
  by_cases h : ∃ x ∈ L, x.1 ≠ 0
  · obtain ⟨x, hx, hx1⟩ := h
    have hle : L ≤ Submodule.fst ℤ ℤ (Dual ℤ ℤ) := fun y hy ↦
      Submodule.mem_fst.2 (hpair x y hx hy hx1)
    refine .inl (le_antisymm hle fun z hz ↦ hL.mem_iff.2 fun y hy ↦ ?_)
    simp [Submodule.mem_fst.1 hz, Submodule.mem_fst.1 (hle hy)]
  · push Not at h
    have hle : L ≤ Submodule.snd ℤ ℤ (Dual ℤ ℤ) := fun y hy ↦ Submodule.mem_snd.2 (h y hy)
    refine .inr (le_antisymm hle fun z hz ↦ hL.mem_iff.2 fun y hy ↦ ?_)
    simp [Submodule.mem_snd.1 hz, Submodule.mem_snd.1 (hle hy)]

/-- Over `ℤ/4` with `ε = -1` the pairing `(2 1; -1 2)` underlies no Wall form: the diagonal
condition excludes it. -/
theorem not_exists_pairing_eq_zmod_four : ¬∃ Q : WallQuadraticForm (ZMod 4) (-1) (Fin 2 → ZMod 4),
      ∀ x y, Q.pairing x y = x ⬝ᵥ !![2, 1; -1, 2] *ᵥ y := by
  rintro ⟨Q, h⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement (Pi.single 0 1))
  have h' := Q.pairing_self _ a ha
  rw [h, mulVec_single_one, single_one_dotProduct, add_neg_cancel, zero_mul] at h'
  exact absurd h' (by decide)

/-- Over `ℤ/4` with `ε = -1` the pairing `(2 1; -1 2)` is skew-symmetric and perfect, and its
class modulo two is the polar of the refinement given by the class of `x 0 * x 1`, so that only
the diagonal condition of a Wall form fails. -/
theorem skew_perfect_exists_polar_zmod_four : (∀ x y : Fin 2 → ZMod 4,
      y ⬝ᵥ !![2, 1; -1, 2] *ᵥ x = -1 * (x ⬝ᵥ !![2, 1; -1, 2] *ᵥ y)) ∧
      Function.Bijective (toBilin' (!![2, 1; -1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∧
      ∃ μ : QuadraticMap (ZMod 4) (Fin 2 → ZMod 4) (ZMod 4 ⧸ Ideal.span {1 - (-1 : ZMod 4)}),
        (∀ x, μ x = Ideal.Quotient.mk (Ideal.span {1 - (-1 : ZMod 4)}) (x 0 * x 1)) ∧
          ∀ x y, QuadraticMap.polar μ x y =
            Ideal.Quotient.mk (Ideal.span {1 - (-1 : ZMod 4)}) (x ⬝ᵥ !![2, 1; -1, 2] *ᵥ y) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  refine ⟨fun x y ↦ ?_, ?_, (Ideal.Quotient.mkₐ (ZMod 4)
    (Ideal.span {1 - (-1 : ZMod 4)})).toLinearMap.compQuadraticMap (QuadraticMap.proj 0 1),
    fun x ↦ rfl, fun x y ↦ ?_⟩
  · simp [dotProduct, mulVec, Fin.sum_univ_two]
    linear_combination (x 0 * y 0 + x 1 * y 1) * h4
  · have h : (!![2, 1; -1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 4)) * !![2, -1; 1, 2] = 1 := by decide
    exact (Matrix.isPerfPair_toBilin'_iff.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h))).bijective_left
  · have h : QuadraticMap.polar (QuadraticMap.proj 0 1 : QuadraticForm (ZMod 4) (Fin 2 → ZMod 4))
        x y = x 0 * y 1 + y 0 * x 1 := by
      simp [QuadraticMap.polar]
      ring
    have hc : QuadraticMap.polar ((Ideal.Quotient.mkₐ (ZMod 4)
        (Ideal.span {1 - (-1 : ZMod 4)})).toLinearMap.compQuadraticMap
          (QuadraticMap.proj 0 1)) x y = Ideal.Quotient.mk _ (QuadraticMap.polar
            (QuadraticMap.proj 0 1 : QuadraticForm (ZMod 4) (Fin 2 → ZMod 4)) x y) := by
      simp [QuadraticMap.polar]
    rw [hc, h, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨x 1 * y 0 - x 0 * y 0 - x 1 * y 1, ?_⟩
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring

end WallQuadraticForm

namespace WallFormation
open WallQuadraticForm

/-- The vector `e + 2 f` of the skew-symmetric hyperbolic plane. -/
private def skewVector : ℤ × Dual ℤ ℤ := (1, (2 : ℤ) • LinearMap.id)

private theorem isCompl_span_skewVector :
    IsCompl (Submodule.span ℤ {skewVector}) (Submodule.snd ℤ ℤ (Dual ℤ ℤ)) := by
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' ↦ ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h : a = 0 := by simpa [skewVector] using Submodule.mem_snd.1 hx'
    rw [h, zero_smul]
  · refine Submodule.mem_sup.2 ⟨x.1 • skewVector, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), x - x.1 • skewVector, Submodule.mem_snd.2 ?_,
      add_sub_cancel _ _⟩
    simp [skewVector]

private theorem isLagrangian_span_skewVector :
    (hyperbolic ℤ ℤ (neg_one_sq : (-1 : ℤ) ^ 2 = 1)).IsLagrangian
      (Submodule.span ℤ {skewVector}) where
  isComplemented := ⟨_, isCompl_span_skewVector⟩
  orthogonal_eq := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      have h' := h skewVector (Submodule.mem_span_singleton_self _)
      have h1 : x.2 1 = 2 * x.1 := by
        simp [hyperbolic_pairing, skewVector] at h'
        omega
      refine Submodule.mem_span_singleton.2 ⟨x.1, Prod.ext (by simp [skewVector])
        (LinearMap.ext_ring ?_)⟩
      simp [skewVector, h1, mul_comm]
    · intro hx y hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
      simp [hyperbolic_pairing, skewVector]
      ring
  refinement_eq_zero x hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [hyperbolic_refinement, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    exact ⟨a * a, by simp [skewVector]; ring⟩

/-- The formation `(H_(-1)(ℤ); ℤ e, ℤ (e + 2 f))`. -/
def skewExample : WallFormation ℤ (-1) (ℤ × Dual ℤ ℤ) where
  form := hyperbolic ℤ ℤ (neg_one_sq : (-1 : ℤ) ^ 2 = 1)
  fst := Submodule.fst ℤ ℤ (Dual ℤ ℤ)
  snd := Submodule.span ℤ {skewVector}
  isLagrangian_fst := isLagrangian_fst_hyperbolic _
  isLagrangian_snd := isLagrangian_span_skewVector

@[simp] theorem skewExample_form :
    skewExample.form = hyperbolic ℤ ℤ (neg_one_sq : (-1 : ℤ) ^ 2 = 1) := (rfl)

@[simp] theorem skewExample_fst : skewExample.fst = Submodule.fst ℤ ℤ (Dual ℤ ℤ) := (rfl)

@[simp] theorem skewExample_snd :
    skewExample.snd = Submodule.span ℤ {((1, (2 : ℤ) • LinearMap.id) : ℤ × Dual ℤ ℤ)} := (rfl)

/-- The example formation is elementary. -/
theorem isElementary_skewExample : skewExample.IsElementary := by
  apply Or.inr
  rw [skewExample_fst, skewExample_form, skewExample_snd]
  exact ⟨_, isLagrangian_snd_hyperbolic (neg_one_sq : (-1 : ℤ) ^ 2 = 1),
    Submodule.isCompl_fst_snd _ _ _, isCompl_span_skewVector⟩

/-- The two Lagrangians of the example are not complementary. -/
theorem not_isCompl_skewExample : ¬IsCompl skewExample.fst skewExample.snd := fun h ↦ by
  rw [skewExample_fst, skewExample_snd] at h
  have hmem : ((0, LinearMap.id) : ℤ × Dual ℤ ℤ) ∈
      Submodule.fst ℤ ℤ (Dual ℤ ℤ) ⊔ Submodule.span ℤ {skewVector} := by
    rw [skewVector, h.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have h2 := LinearMap.congr_fun (congr_arg Prod.snd hyz) 1
  simp [skewVector, Submodule.mem_fst.1 hy] at h2
  omega

end WallFormation

end TauCeti
