/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Complements on the cross product

Complements to `Mathlib.LinearAlgebra.CrossProduct`. Over a field, two nonzero vectors of `K³`
have vanishing cross product exactly when they are proportional
(`Projectivization.mk_eq_mk_iff_crossProduct_eq_zero`). Over a commutative ring `R`, the
coordinates of `v ⨯₃ w` are the `2 × 2` minors of the matrix with rows `v` and `w`, and when they
vanish and both vectors have a unit coordinate, `v` is a unit multiple of `w`.

Two vectors `u ⨯₃ w` and `v ⨯₃ w` are both orthogonal to `w`, so their cross product is a
multiple of `w`; the coefficient is the triple product of `u`, `v` and `w`. Over a field, the
triple product `x ⬝ᵥ u ⨯₃ v` is the determinant of the matrix with rows `x`, `u` and `v`, so for
linearly independent `u` and `v` it vanishes exactly when `x` lies in the plane they span. Again
over a field, a subspace of `K³` on which the cross product vanishes identically is at most a line,
and every vector of `K³` is a cross product. The cross products `u ⨯₃ w` with a fixed `w ≠ 0` are
the vectors orthogonal to `w`, and a basis of this plane is given by `eⱼ ⨯₃ w` for the two standard
basis vectors `eⱼ` with `j ≠ i`, whenever `w i ≠ 0`.

Over a linearly ordered commutative ring, Lagrange's identity
`(u ⨯₃ w) ⬝ᵥ (u ⨯₃ w) = (u ⬝ᵥ u) (w ⬝ᵥ w) - (u ⬝ᵥ w) ^ 2` shows that two vectors of equal squared
length whose cross product has zero square are equal or opposite.

## Main results

* `Pi.single_cross_single_self`: vectors supported on the same coordinate have cross product zero.
* `TauCeti.exists_eq_units_smul_of_crossProduct_eq_zero`: if `v ⨯₃ w = 0` and `v` and `w` each
  have a unit coordinate, then `v = u • w` for a unit `u`.
* `RingHom.map_cross`: ring homomorphisms commute with the cross product.
* `RingHom.map_single_cross`: they fix the standard basis vector in `eⱼ ⨯₃ w`.
* `TauCeti.cross_cross_cross_eq_smul`: `(u ⨯₃ w) ⨯₃ (v ⨯₃ w) = (u ⬝ᵥ v ⨯₃ w) • w`.
* `TauCeti.cross_cross_cross_left_eq_neg_smul`: `u ⨯₃ (u ⨯₃ (u ⨯₃ x)) = -((u ⬝ᵥ u) • u ⨯₃ x)`.
* `TauCeti.dotProduct_cross_eq_neg`: `x ⬝ᵥ (u ⨯₃ y) = -(u ⬝ᵥ (x ⨯₃ y))`.
* `TauCeti.dotProduct_cross_eq_zero_of_cross_eq_zero`: if `u ⨯₃ v = 0`, then `u ⬝ᵥ (v ⨯₃ x) = 0`.
* `TauCeti.smul_sub_smul_eq_zero_of_cross_eq_zero`: if `u ⨯₃ v = 0`, then
  `(u ⬝ᵥ y) • v - (v ⬝ᵥ y) • u = 0`.
* `TauCeti.triple_product_eq_zero_iff_mem_span_pair`: for linearly independent `u` and `v`,
  `x ⬝ᵥ u ⨯₃ v = 0` exactly when `x` lies in the span of `u` and `v`.
* `TauCeti.finrank_le_one_of_crossProduct_eq_zero`: over a field, a subspace of `K³` on which the
  cross product vanishes has dimension at most one.
* `TauCeti.exists_cross_eq`: over a field, every vector of `K³` is a cross product.
* `TauCeti.cross_eq_zero_iff_forall_dotProduct_cross_eq_zero`: `u ⨯₃ w = 0` exactly when `u` is
  orthogonal to every `x ⨯₃ w`.
* `TauCeti.exists_cross_eq_iff_dotProduct_eq_zero`: over a field, for `w ≠ 0`, a vector `v` is of
  the form `u ⨯₃ w` exactly when `w ⬝ᵥ v = 0`.
* `TauCeti.linearIndependent_single_cross_pair`: over a field, if `w i ≠ 0` and `i, j, k` are
  distinct, then `eⱼ ⨯₃ w` and `eₖ ⨯₃ w` are linearly independent.
* `TauCeti.eq_or_eq_neg_of_cross_dotProduct_eq_zero`: over a linearly ordered commutative ring, two
  vectors of equal squared length whose cross product has zero square are equal or opposite.
* `TauCeti.cross_eq_zero_iff_eq_or_eq_neg`: two vectors of equal squared length have vanishing cross
  product exactly when they are equal or opposite.

## Provenance

Adapted from AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit
`c3415f32a313e19ace43e05479aeaa0d56ca287a`, file
`projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartGlue.lean`: `ratio_eq_of_minor`
and `isUnit_of_minor`, combined as `exists_eq_units_smul_of_crossProduct_eq_zero`. Here the
vanishing of the `2 × 2` minors is stated as the vanishing of the cross product.
-/

public section

open Matrix

/-- Two vectors supported on the same coordinate have zero cross product. -/
@[simp] theorem Pi.single_cross_single_self {R : Type*} [CommRing R]
    (i : Fin 3) (a b : R) :
    (Pi.single i a : Fin 3 → R) ⨯₃ Pi.single i b = 0 := by
  let e : Fin 3 → R := Pi.single i 1
  simpa [e, ← Pi.single_smul'] using
    (show (a • e) ⨯₃ (b • e) = 0 by simp)

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- Let `v` and `w` be vectors of `R³`, over a commutative ring `R`, each with a unit coordinate.
If `v ⨯₃ w = 0`, then `v` is a unit multiple of `w`. -/
theorem exists_eq_units_smul_of_crossProduct_eq_zero {v w : Fin 3 → R} (h : v ⨯₃ w = 0)
    {k l : Fin 3} (hv : IsUnit (v k)) (hw : IsUnit (w l)) : ∃ u : Rˣ, v = u • w := by
  -- the coordinates of `v ⨯₃ w` are the `2 × 2` minors of the matrix with rows `v` and `w`
  have hvw (a : Fin 3) : v a * w l = v l * w a := by
    simp only [cross_apply, cons_eq_zero_iff] at h
    fin_cases a <;> fin_cases l <;> grind
  -- hence `v = (v l / w l) • w`
  have hu : v = (v l * ↑hw.unit⁻¹) • w := funext fun a ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, ← hvw a, mul_assoc, hw.mul_val_inv, mul_one]
  -- and `v l / w l` is a unit since `v k = (v l / w l) * w k` is
  exact ⟨(isUnit_of_mul_isUnit_left (congrFun hu k ▸ hv)).unit, hu⟩

/-- Ring homomorphisms, applied coordinatewise, commute with the cross product. -/
theorem _root_.RingHom.map_cross {S : Type*} [CommRing S] (f : R →+* S) (v w : Fin 3 → R) :
    f ∘ (v ⨯₃ w) = (f ∘ v) ⨯₃ (f ∘ w) := by
  ext i
  fin_cases i <;> simp [cross_apply]

/-- A ring homomorphism, applied coordinatewise to the cross product `eⱼ ⨯₃ w` with a standard basis
vector, acts on `w` only. -/
theorem _root_.RingHom.map_single_cross {S : Type*} [CommRing S] (f : R →+* S) (j : Fin 3)
    (w : Fin 3 → R) : f ∘ (Pi.single j 1 ⨯₃ w) = Pi.single j 1 ⨯₃ (f ∘ w) := by
  rw [f.map_cross]
  congr 2
  exact funext fun k ↦ by simpa using Pi.apply_single (fun _ ↦ f) (fun _ ↦ f.map_zero) j 1 k

/-- The cross product of `u ⨯₃ w` and `v ⨯₃ w` is the multiple of `w` by the triple product of
`u`, `v` and `w`. -/
theorem cross_cross_cross_eq_smul (u v w : Fin 3 → R) :
    (u ⨯₃ w) ⨯₃ (v ⨯₃ w) = (u ⬝ᵥ v ⨯₃ w) • w := by
  ext i
  fin_cases i <;> simp [cross_apply, vecHead, vecTail] <;> ring

/-- Crossing `x` three times with `u` is crossing it once with `-(u ⬝ᵥ u) • u`. -/
theorem cross_cross_cross_left_eq_neg_smul (u x : Fin 3 → R) :
    u ⨯₃ (u ⨯₃ (u ⨯₃ x)) = -((u ⬝ᵥ u) • (u ⨯₃ x)) := by
  rw [cross_cross_eq_smul_sub_smul', dot_self_cross, zero_smul, zero_sub]

/-- Rotating the triple product `x ⬝ᵥ (u ⨯₃ y)` to put `u` first changes its sign. -/
theorem dotProduct_cross_eq_neg (x u y : Fin 3 → R) :
    x ⬝ᵥ (u ⨯₃ y) = -(u ⬝ᵥ (x ⨯₃ y)) := by
  rw [triple_product_permutation, ← cross_anticomm, dotProduct_neg]

/-- If `u ⨯₃ v = 0`, then `u` is orthogonal to every `v ⨯₃ x`. -/
theorem dotProduct_cross_eq_zero_of_cross_eq_zero {u v : Fin 3 → R} (h : u ⨯₃ v = 0)
    (x : Fin 3 → R) : u ⬝ᵥ (v ⨯₃ x) = 0 := by
  rw [← triple_product_permutation, h, dotProduct_zero]

/-- If `u ⨯₃ v = 0`, the vector triple product expansion vanishes for every `y`. -/
theorem smul_sub_smul_eq_zero_of_cross_eq_zero {u v : Fin 3 → R} (h : u ⨯₃ v = 0)
    (y : Fin 3 → R) : (u ⬝ᵥ y) • v - (v ⬝ᵥ y) • u = 0 := by
  rw [← cross_cross_eq_smul_sub_smul, h, map_zero, LinearMap.zero_apply]

/-- For linearly independent vectors `u` and `v` of `K³`, the triple product `x ⬝ᵥ u ⨯₃ v`
vanishes exactly when `x` lies in the plane spanned by `u` and `v`. -/
theorem triple_product_eq_zero_iff_mem_span_pair {K : Type*} [Field K] {u v x : Fin 3 → K}
    (huv : LinearIndependent K ![u, v]) :
    x ⬝ᵥ u ⨯₃ v = 0 ↔ x ∈ Submodule.span K {u, v} := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · rw [← range_cons_cons_empty u v ![]]
    by_contra hx
    have hdet := (isUnit_iff_isUnit_det _).1
      ((linearIndependent_row_iff_isUnit (A := of ![x, u, v])).1
        (linearIndependent_finCons.2 ⟨huv, hx⟩))
    have h0 : (of ![x, u, v]).det = 0 := (triple_product_eq_det x u v).symm.trans h
    rw [h0] at hdet
    exact not_isUnit_zero hdet
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
    simp [add_dotProduct, dot_self_cross, dot_cross_self]

/-- Over a field, a subspace `S` of `K³` on which the cross product vanishes identically has
dimension at most one: any two of its vectors are proportional. -/
theorem finrank_le_one_of_crossProduct_eq_zero {K : Type*} [Field K]
    {S : Submodule K (Fin 3 → K)} (h : ∀ u ∈ S, ∀ v ∈ S, u ⨯₃ v = 0) :
    Module.finrank K S ≤ 1 := by
  by_contra! hS
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hS)
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hS hx
  refine crossProduct_ne_zero_iff_linearIndependent.2 ?_ (h x x.property y y.property)
  convert hxy.map' S.subtype S.ker_subtype using 1
  ext i : 1
  fin_cases i <;> simp

/-- **Every vector of `K³` is a cross product**, over a field `K`: the cross product
`K³ × K³ → K³` is onto. -/
theorem exists_cross_eq {K : Type*} [Field K] (m : Fin 3 → K) : ∃ q p : Fin 3 → K, q ⨯₃ p = m := by
  by_cases h₂ : m 2 = 0
  · by_cases h₁ : m 1 = 0
    · refine ⟨![0, 1, 0], ![0, 0, m 0], funext fun i ↦ ?_⟩
      fin_cases i <;> simp [cross_apply, h₁, h₂]
    · refine ⟨![0, m 2, -m 1], ![-1, m 0 / m 1, 0], funext fun i ↦ ?_⟩
      fin_cases i <;> simp [cross_apply, h₂, mul_div_cancel₀ _ h₁]
  · refine ⟨![0, m 2, -m 1], ![-1, 0, m 0 / m 2], funext fun i ↦ ?_⟩
    fin_cases i <;> simp [cross_apply, mul_div_cancel₀ _ h₂]

/-- The cross product `u ⨯₃ w` vanishes exactly when `u` is orthogonal to every cross product
`x ⨯₃ w`. -/
theorem cross_eq_zero_iff_forall_dotProduct_cross_eq_zero {u w : Fin 3 → R} :
    u ⨯₃ w = 0 ↔ ∀ x, u ⬝ᵥ x ⨯₃ w = 0 := by
  simp_rw [dotProduct_cross_eq_neg u, neg_eq_zero, dotProduct_comm _ (u ⨯₃ w)]
  exact dotProduct_eq_zero_iff.symm

/-- Over a field, the cross products with a nonzero vector `w` of `K³` are exactly the vectors
orthogonal to `w`. -/
theorem exists_cross_eq_iff_dotProduct_eq_zero {K : Type*} [Field K] {v w : Fin 3 → K}
    (hw : w ≠ 0) : (∃ u, u ⨯₃ w = v) ↔ w ⬝ᵥ v = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact dot_cross_self u w
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    refine ⟨(w i)⁻¹ • (Pi.single i 1 ⨯₃ v), ?_⟩
    rw [map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul, dotProduct_comm v w, h,
      zero_smul, sub_zero, single_one_dotProduct, inv_smul_smul₀ hi]

/-- Over a field, if `w i ≠ 0` and `i, j, k` are distinct, then the cross products of `w` with the
standard basis vectors `eⱼ` and `eₖ` are linearly independent; they form a basis of the plane
orthogonal to `w`. -/
theorem linearIndependent_single_cross_pair {K : Type*} [Field K] {w : Fin 3 → K} {i j k : Fin 3}
    (hw : w i ≠ 0) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    LinearIndependent K ![Pi.single j 1 ⨯₃ w, Pi.single k 1 ⨯₃ w] := by
  rw [← crossProduct_ne_zero_iff_linearIndependent, cross_cross_cross_eq_smul]
  refine smul_ne_zero ?_ fun h ↦ hw (by simp [h])
  rw [single_one_dotProduct, cross_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Two vectors of `R³` of equal squared length, over a linearly ordered commutative ring `R`
such as `ℝ`, whose cross product has zero square are equal or opposite. -/
theorem eq_or_eq_neg_of_cross_dotProduct_eq_zero [LinearOrder R] [IsStrictOrderedRing R]
    {u w : Fin 3 → R} (h : u ⬝ᵥ u = w ⬝ᵥ w) (huw : (u ⨯₃ w) ⬝ᵥ (u ⨯₃ w) = 0) :
    w = u ∨ w = -u := by
  rw [cross_dot_cross, dotProduct_comm w u] at huw
  -- By Lagrange's identity, the product of the squares of `w - u` and `w + u` is
  -- `4 ((u ⬝ᵥ u) (w ⬝ᵥ w) - (u ⬝ᵥ w) ^ 2) + (u ⬝ᵥ u - w ⬝ᵥ w) ^ 2 = 0`.
  have hprod : ((w - u) ⬝ᵥ (w - u)) * ((w + u) ⬝ᵥ (w + u)) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, dotProduct_comm w u]
    linear_combination 4 * huw + (u ⬝ᵥ u - w ⬝ᵥ w) * h
  rcases mul_eq_zero.mp hprod with h | h
  · exact .inl (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h))
  · exact .inr (eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.mp h))

/-- Two vectors of `R³` of equal squared length, over a linearly ordered commutative ring `R` such
as `ℝ`, have vanishing cross product exactly when they are equal or opposite. -/
theorem cross_eq_zero_iff_eq_or_eq_neg [LinearOrder R] [IsStrictOrderedRing R] {u w : Fin 3 → R}
    (h : u ⬝ᵥ u = w ⬝ᵥ w) : u ⨯₃ w = 0 ↔ w = u ∨ w = -u := by
  refine ⟨fun huw ↦ eq_or_eq_neg_of_cross_dotProduct_eq_zero h (by rw [huw, zero_dotProduct]), ?_⟩
  rintro (rfl | rfl) <;> simp [cross_self]

end TauCeti
