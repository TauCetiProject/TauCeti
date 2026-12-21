/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Hom
public import Mathlib.RingTheory.Binomial
import TauCeti.RingTheory.Binomial

/-!
# Zhu's binomial residues of fields

For a field `Y(z) = ∑ₙ Y₍ₙ₎ z^{-n-1}` on `V`, an integer `w` and a natural number `k`, Zhu's
residue of `Y` at a vector `v` is
`Res_z ((1 + z)^w Y(z) v / z^k) = ∑_{i ∈ ℕ} (w choose i) Y₍ᵢ₋ₖ₎ v`.
Here `(1 + z)^w` is expanded in nonnegative powers of `z`, with the generalized binomial
coefficients `Ring.choose w i`. For negative `w` this binomial series is infinite, but lower
truncation of `Y(z) v` leaves only finitely many nonzero terms, so the residue is a finite sum
(`VertexOperator.zhuResidue_eq_sum_range`). For `w = n ≥ 0` it is the sum over `i ≤ n`
(`VertexOperator.zhuResidue_natCast`).

For a homogeneous state `a` of weight `w` in a vertex operator algebra, the residues with `k = 1`
and `k = 2` of `Y(a,z) b` are Zhu's products `a * b` and `a ∘ b`, which define Zhu's algebra
`A(V) = V / O(V)`. The identities proved here are the field-level input for that construction.

## Main definitions

* `VertexOperator.zhuResidue`: the residue `Res_z ((1 + z)^w Y(z) v / z^k)`, bilinear in the field
  and the vector.

## Main results

* `VertexOperator.zhuResidue_derivative`: integration by parts against `(1 + z)^{w+1} / z`,
  `Res((1+z)^{w+1} ∂Y(z) v / z) + w Res((1+z)^w Y(z) v / z) = Res((1+z)^w Y(z) v / z²)`.
* `VertexOperator.zhuResidue_idField_succ`: the residues of the identity field.
* `TauCeti.FormalVertexAxioms.zhuResidue_one_field_apply_vacuum` and
  `TauCeti.FormalVertexAxioms.zhuResidue_two_field_apply_vacuum`: on the vacuum, creation gives
  `Res((1+z)^w Y(a,z)|0⟩ / z) = a` and `Res((1+z)^w Y(a,z)|0⟩ / z²) = T a + w a`.
* `TauCeti.FormalVertexAxioms.Hom.map_zhuResidue_field`: morphisms of formal vertex algebras
  preserve the residues.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, §2.1.
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), 67–96, §2.
-/

public section

noncomputable section

open scoped VertexOperator

namespace VertexOperator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- The binomial residue sum is a finite sum below any cutoff of the field on the vector. -/
private theorem finsum_choose_smul_eq_sum_range (w : ℤ) (k : ℕ) {Y : VertexOperator R V} {v : V}
    {N M : ℕ} (hN : ∀ n : ℤ, (N : ℤ) ≤ n → (Y[[n]]) v = 0) (hM : N + k ≤ M) :
    ∑ᶠ i : ℕ, Ring.choose w i • (Y[[(i : ℤ) - k]]) v =
      ∑ i ∈ Finset.range M, Ring.choose w i • (Y[[(i : ℤ) - k]]) v := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (by simp only [hN _ (by omega : (N : ℤ) ≤ (i : ℤ) - k), smul_zero])

/-- The terms of the binomial residue sum have finite support, by lower truncation. -/
private theorem hasFiniteSupport_choose_smul (w : ℤ) (k : ℕ) (Y : VertexOperator R V) (v : V) :
    (fun i : ℕ ↦ Ring.choose w i • (Y[[(i : ℤ) - k]]) v).HasFiniteSupport := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  refine (Finset.range (N + k)).finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (by simp only [hN _ (by omega : (N : ℤ) ≤ (i : ℤ) - k), smul_zero])

/-- Zhu's residue `Res_z ((1 + z)^w Y(z) v / z^k) = ∑_{i ∈ ℕ} (w choose i) Y₍ᵢ₋ₖ₎ v`, bilinear in
the field `Y` and the vector `v`. The sum is finite by lower truncation of `Y(z) v`. -/
def zhuResidue (w : ℤ) (k : ℕ) : VertexOperator R V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun Y v ↦ ∑ᶠ i : ℕ, Ring.choose w i • (Y[[(i : ℤ) - k]]) v)
    (fun Y₁ Y₂ v ↦ by
      rw [← finsum_add_distrib (hasFiniteSupport_choose_smul w k Y₁ v)
        (hasFiniteSupport_choose_smul w k Y₂ v)]
      simp [smul_add])
    (fun c Y v ↦ by
      rw [smul_finsum' c (hasFiniteSupport_choose_smul w k Y v)]
      simp [smul_comm c])
    (fun Y v₁ v₂ ↦ by
      rw [← finsum_add_distrib (hasFiniteSupport_choose_smul w k Y v₁)
        (hasFiniteSupport_choose_smul w k Y v₂)]
      simp [smul_add])
    (fun c Y v ↦ by
      rw [smul_finsum' c (hasFiniteSupport_choose_smul w k Y v)]
      simp [smul_comm c])

/-- Zhu's residue is the sum `∑_{i ∈ ℕ} (w choose i) Y₍ᵢ₋ₖ₎ v`. -/
theorem zhuResidue_apply (w : ℤ) (k : ℕ) (Y : VertexOperator R V) (v : V) :
    zhuResidue w k Y v = ∑ᶠ i : ℕ, Ring.choose w i • (Y[[(i : ℤ) - k]]) v := (rfl)

/-- If `Y₍ₙ₎ v = 0` for all `n ≥ N`, Zhu's residue is the finite sum over `i < M` for any
`M ≥ N + k`. -/
theorem zhuResidue_eq_sum_range {w : ℤ} {k : ℕ} {Y : VertexOperator R V} {v : V} {N M : ℕ}
    (hN : ∀ n : ℤ, (N : ℤ) ≤ n → (Y[[n]]) v = 0) (hM : N + k ≤ M) :
    zhuResidue w k Y v = ∑ i ∈ Finset.range M, Ring.choose w i • (Y[[(i : ℤ) - k]]) v :=
  finsum_choose_smul_eq_sum_range w k hN hM

/-- For a natural exponent `n`, Zhu's residue is the finite binomial sum over `i ≤ n`. -/
theorem zhuResidue_natCast (n k : ℕ) (Y : VertexOperator R V) (v : V) :
    zhuResidue n k Y v = ∑ i ∈ Finset.range (n + 1), n.choose i • (Y[[(i : ℤ) - k]]) v := by
  rw [zhuResidue_apply, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Ring.choose_natCast, natCast_zsmul]
  · intro i hi
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by simp only [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : n < i),
      Nat.cast_zero, zero_smul])

/-- The residues of the identity field: `Res_z ((1 + z)^w v / z^{k+1}) = (w choose k) v`. -/
theorem zhuResidue_idField_succ (w : ℤ) (k : ℕ) (v : V) :
    zhuResidue w (k + 1) (idField : VertexOperator R V) v = Ring.choose w k • v := by
  have hN : ∀ n : ℤ, ((0 : ℕ) : ℤ) ≤ n → ((idField : VertexOperator R V)[[n]]) v = 0 :=
    fun n hn ↦ by simp [ncoeff_idField, show n ≠ -1 by omega]
  rw [zhuResidue_eq_sum_range hN (M := k + 1) (by omega),
    Finset.sum_eq_single_of_mem k (Finset.self_mem_range_succ k)]
  · simp [ncoeff_idField]
  · intro i _ hik
    have : (i : ℤ) - (k + 1) ≠ -1 := by omega
    simp [ncoeff_idField, this]

/-- Integration by parts for Zhu's residues:
`Res((1+z)^{w+1} ∂Y(z) v / z) + w Res((1+z)^w Y(z) v / z) = Res((1+z)^w Y(z) v / z²)`. -/
theorem zhuResidue_derivative (w : ℤ) (Y : VertexOperator R V) (v : V) :
    zhuResidue (w + 1) 1 (derivative Y) v + w • zhuResidue w 1 Y v = zhuResidue w 2 Y v := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  have hd : ∀ n : ℤ, ((N + 1 : ℕ) : ℤ) ≤ n → ((derivative Y)[[n]]) v = 0 := fun n hn ↦ by
    rw [ncoeff_derivative, LinearMap.smul_apply, hN _ (by omega), smul_zero]
  -- Split off the `i = 0` terms; the remaining terms are indexed by `i + 1` for `i ≤ N`.
  have h₁ : zhuResidue (w + 1) 1 (derivative Y) v =
      ∑ i ∈ Finset.range (N + 1),
        (Ring.choose (w + 1) (i + 1) * -(i : ℤ)) • (Y[[(i : ℤ) - 1]]) v + (Y[[-2]]) v := by
    rw [zhuResidue_eq_sum_range hd (M := N + 2) (by omega), Finset.sum_range_succ']
    simp [ncoeff_derivative, mul_smul]
  have h₂ : zhuResidue w 1 Y v =
      ∑ i ∈ Finset.range (N + 1), Ring.choose w i • (Y[[(i : ℤ) - 1]]) v :=
    zhuResidue_eq_sum_range hN (by omega)
  have h₃ : zhuResidue w 2 Y v =
      ∑ i ∈ Finset.range (N + 1), Ring.choose w (i + 1) • (Y[[(i : ℤ) - 1]]) v + (Y[[-2]]) v := by
    rw [zhuResidue_eq_sum_range hN (M := N + 2) (by omega), Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((i + 1 : ℕ) : ℤ) - (2 : ℕ) = (i : ℤ) - 1 by omega]
    · simp
  rw [h₁, h₂, h₃, add_right_comm, Finset.smul_sum, ← Finset.sum_add_distrib]
  -- Compare coefficients using `(w + 1 choose i + 1) (-i) + w (w choose i) = (w choose i + 1)`.
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_smul, ← add_smul, TauCeti.Ring.choose_succ_mul_neg_add_mul_choose]

/-- Zhu's residues are natural in linear maps intertwining every mode on the given vector. -/
theorem map_zhuResidue (f : V →ₗ[R] W) {Y : VertexOperator R V} {Y' : VertexOperator R W}
    {v : V} (h : ∀ n : ℤ, f ((Y[[n]]) v) = (Y'[[n]]) (f v)) (w : ℤ) (k : ℕ) :
    f (zhuResidue w k Y v) = zhuResidue w k Y' (f v) := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  have hN' : ∀ n : ℤ, (N : ℤ) ≤ n → (Y'[[n]]) (f v) = 0 := fun n hn ↦ by
    rw [← h, hN n hn, map_zero]
  rw [zhuResidue_eq_sum_range hN le_rfl, zhuResidue_eq_sum_range hN' le_rfl, map_sum]
  simp only [map_zsmul, h]

end VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] (A : FormalVertexAxioms R V)

open VertexOperator

/-- The vacuum cutoff: `a₍ₙ₎|0⟩ = 0` for all `n ≥ 0`. -/
private theorem ncoeff_field_apply_vacuum_cutoff (a : V) :
    ∀ n : ℤ, ((0 : ℕ) : ℤ) ≤ n → ((A.field a)[[n]]) A.vacuum = 0 :=
  fun n hn ↦ A.ncoeff_field_apply_vacuum_of_nonneg a n (by exact_mod_cast hn)

/-- Creation: `Res_z ((1 + z)^w Y(a,z)|0⟩ / z) = a`. -/
@[simp]
theorem zhuResidue_one_field_apply_vacuum (w : ℤ) (a : V) :
    zhuResidue w 1 (A.field a) A.vacuum = a := by
  rw [zhuResidue_eq_sum_range (A.ncoeff_field_apply_vacuum_cutoff a) (M := 1) le_rfl]
  simp

/-- Creation: `Res_z ((1 + z)^w Y(a,z)|0⟩ / z²) = T a + w a`. -/
@[simp]
theorem zhuResidue_two_field_apply_vacuum (w : ℤ) (a : V) :
    zhuResidue w 2 (A.field a) A.vacuum = A.translation a + w • a := by
  rw [zhuResidue_eq_sum_range (A.ncoeff_field_apply_vacuum_cutoff a) (M := 2) le_rfl]
  simp [Finset.sum_range_succ, A.translation_apply]

/-- Morphisms of formal vertex algebras preserve Zhu's residues. -/
theorem Hom.map_zhuResidue_field {B : FormalVertexAxioms R W} (f : A.Hom B) (w : ℤ) (k : ℕ)
    (a b : V) : f (zhuResidue w k (A.field a) b) = zhuResidue w k (B.field (f a)) (f b) :=
  VertexOperator.map_zhuResidue (f : V →ₗ[R] W) (f.map_ncoeff_field_apply a b) w k

end TauCeti.FormalVertexAxioms
