/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Hermitian.Genus

/-!
# Riemann–Roch spaces at infinity of the Hermitian curve `y ^ 3 + y = x ^ 4`

Let `F = K(x, y)` with `y ^ 3 + y = x ^ 4` over a field `K` of characteristic `3`, of genus `3`,
and let `P_∞` be the pole of `x`. The functions `1, x, y` have pole orders `0, 3, 4` at `P_∞`
and no other poles, so `L(4 P_∞)` is spanned by them. The divisor `4 P_∞` has degree
`4 = 2g - 2` and dimension `3 = g`, so it is canonical.

## Main results

* `TauCeti.IsHermitianCoordinates.divisorClass_four_zsmul_ofPoint_eq_canonicalClass`: `4 P_∞` is
  a canonical divisor.
* `TauCeti.IsHermitianCoordinates.riemannRochSpace_four_zsmul_ofPoint_eq_span`,
  `TauCeti.IsHermitianCoordinates.mem_riemannRochSpace_four_zsmul_ofPoint_iff` and
  `TauCeti.IsHermitianCoordinates.mem_riemannRochSpace_three_zsmul_ofPoint_iff`:
  `L(4 P_∞) = K + K x + K y` and `L(3 P_∞) = K + K x`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4 (Hermitian function fields) and Proposition 1.6.2 (canonical divisors).
-/

public section

namespace TauCeti.IsHermitianCoordinates

open AlgebraicGeometry

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {x y : F} (h : IsHermitianCoordinates K 3 x y)
include h

section Infinity

variable {P : Place K F} (hP : P.ord x < 0)
include hP

private theorem ord_x : P.ord x = -3 := by
  simpa using h.ord_x_eq_of_ord_x_neg (by norm_num) hP

private theorem ord_y : P.ord y = -4 := by
  have := h.ord_y_eq_of_ord_x_neg (by norm_num) hP
  push_cast at this
  linarith

private theorem ord_x_nonneg {Q : Place K F} (hQ : Q ≠ P) : 0 ≤ Q.ord x :=
  not_lt.mp fun hlt ↦ hQ ((h.existsUnique_ord_x_neg (by norm_num)).unique hlt hP)

private theorem ord_y_nonneg {Q : Place K F} (hQ : Q ≠ P) : 0 ≤ Q.ord y :=
  h.ord_y_nonneg_of_ord_x_nonneg (by norm_num) (h.ord_x_nonneg hP hQ)

omit h hP in
private theorem one_mem {n : ℤ} (hn : 0 ≤ n) :
    (1 : F) ∈ riemannRochSpace (n • WeilDivisor.ofPoint P) :=
  (mem_riemannRochSpace_zsmul_ofPoint_iff one_ne_zero).mpr ⟨by simpa using hn, fun _ _ ↦ by simp⟩

private theorem x_mem : x ∈ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) :=
  (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_x.ne_zero).mpr
    ⟨by rw [h.ord_x hP], fun _ hQ ↦ h.ord_x_nonneg hP hQ⟩

private theorem y_mem : y ∈ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) :=
  (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_y.ne_zero).mpr
    ⟨by rw [h.ord_y hP], fun _ hQ ↦ h.ord_y_nonneg hP hQ⟩

private theorem y_notMem : y ∉ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) := by
  rw [mem_riemannRochSpace_iff_neg_le_ord h.transcendental_y.ne_zero]
  intro hy
  have := hy P
  simp [h.ord_y hP] at this

/-- The functions `1, x, y` are linearly independent over `K`: their orders at `P_∞` are
`0, -3, -4`. -/
private theorem linearIndependent_one_x_y : LinearIndependent K ![(1 : F), x, y] := by
  refine P.linearIndependent_of_injective_ord (fun i ↦ ?_) fun i j hij ↦ ?_
  · fin_cases i
    · exact one_ne_zero
    · exact h.transcendental_x.ne_zero
    · exact h.transcendental_y.ne_zero
  · fin_cases i <;> fin_cases j <;> simp_all [h.ord_x hP, h.ord_y hP]

private theorem span_le :
    Submodule.span K {1, x, y} ≤ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) := by
  have h34 : riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) ≤
      riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) :=
    riemannRochSpace_mono (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) (by norm_num))
  rw [Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨one_mem (by norm_num), h34 (h.x_mem hP), h.y_mem hP⟩

private theorem finrank_span : Module.finrank K (Submodule.span K {(1 : F), x, y}) = 3 := by
  have := finrank_span_eq_card (h.linearIndependent_one_x_y hP)
  rw [show Set.range ![(1 : F), x, y] = {1, x, y} by
    ext; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]] at this
  simpa using this

variable (hchar : (3 : K) = 0)
include hchar

/-- **`4 P_∞` is a canonical divisor**: it has degree `4 = 2g - 2`, and its Riemann–Roch space
contains the three independent functions `1, x, y`, while `g = 3`. -/
theorem divisorClass_four_zsmul_ofPoint_eq_canonicalClass :
    (Place.orderSystem h.isFunctionField).divisorClass ((4 : ℤ) • WeilDivisor.ofPoint P) =
      canonicalClass h.isFunctionField (h.isIntegrallyClosedIn (by norm_num)) := by
  have := finiteDimensional_riemannRochSpace h.isFunctionField
    ((4 : ℤ) • WeilDivisor.ofPoint P)
  rw [divisorClass_eq_canonicalClass_iff, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    h.degree_eq_one_of_ord_x_neg (by norm_num) hP, h.genus_eq_three hchar, Divisor.dim_def]
  refine ⟨by norm_num, ?_⟩
  rw [← h.finrank_span hP]
  exact Submodule.finrank_mono (h.span_le hP)

/-- **`L(4 P_∞)` is spanned by `1`, `x` and `y`.** -/
theorem riemannRochSpace_four_zsmul_ofPoint_eq_span :
    riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) = Submodule.span K {1, x, y} := by
  have := finiteDimensional_riemannRochSpace h.isFunctionField
    ((4 : ℤ) • WeilDivisor.ofPoint P)
  have hdim := (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass _ _
    (h.divisorClass_four_zsmul_ofPoint_eq_canonicalClass hP hchar)).dim_eq h.isFunctionField
    (h.isIntegrallyClosedIn (by norm_num))
  rw [h.genus_eq_three hchar, Divisor.dim_def] at hdim
  exact (Submodule.eq_of_le_of_finrank_eq (h.span_le hP) (by rw [h.finrank_span hP, hdim])).symm

/-- **Membership in `L(4 P_∞)`**: the functions with poles bounded by `4 P_∞` are the
`a + b x + c y` with `a, b, c ∈ K`. -/
theorem mem_riemannRochSpace_four_zsmul_ofPoint_iff {f : F} :
    f ∈ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) ↔
      ∃ a b c : K, algebraMap K F a + algebraMap K F b * x + algebraMap K F c * y = f := by
  rw [h.riemannRochSpace_four_zsmul_ofPoint_eq_span hP hchar, Submodule.mem_span_triple]
  simp only [Algebra.smul_def, mul_one]

/-- **Membership in `L(3 P_∞)`**: the functions with poles bounded by `3 P_∞` are the `a + b x`
with `a, b ∈ K`. -/
theorem mem_riemannRochSpace_three_zsmul_ofPoint_iff {f : F} :
    f ∈ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) ↔
      ∃ a b : K, algebraMap K F a + algebraMap K F b * x = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hf4 := riemannRochSpace_mono
      (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) (by norm_num : (3 : ℤ) ≤ 4)) hf
    obtain ⟨a, b, c, rfl⟩ := (h.mem_riemannRochSpace_four_zsmul_ofPoint_iff hP hchar).mp hf4
    obtain rfl | hc := eq_or_ne c 0
    · exact ⟨a, b, by simp⟩
    refine absurd ?_ (h.y_notMem hP)
    have hy : y = c⁻¹ • ((algebraMap K F a + algebraMap K F b * x + algebraMap K F c * y) -
        (a • 1 + b • x)) := by
      have : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
      simp only [Algebra.smul_def, map_inv₀, mul_one]
      field_simp
      ring
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hf (Submodule.add_mem _
      (Submodule.smul_mem _ _ (one_mem (by norm_num))) (Submodule.smul_mem _ _ (h.x_mem hP))))
  · rintro ⟨a, b, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem (by norm_num)))
      (Submodule.smul_mem _ _ (h.x_mem hP))

end Infinity

end TauCeti.IsHermitianCoordinates
