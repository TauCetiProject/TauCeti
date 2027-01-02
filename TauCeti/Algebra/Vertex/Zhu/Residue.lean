/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Hom
public import TauCeti.Algebra.Vertex.Smear
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Binomial.PascalSum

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

* `VertexOperator.zhuResidue_eq_smear`: Zhu's residue is the field smeared by `(1 + z)^w / z^k`.
* `VertexOperator.zhuResidue_derivative`: integration by parts against `(1 + z)^{w+1} / z^k`,
  `Res((1+z)^{w+1} ∂Y(z) v / z^k) + (w + 1 - k) Res((1+z)^w Y(z) v / z^k) =
  k Res((1+z)^w Y(z) v / z^{k+1})`.
* `VertexOperator.zhuResidue_add_one_succ`: Pascal's rule
  `Res((1+z)^{w+1} Y(z) v / z^{k+1}) = Res((1+z)^w Y(z) v / z^{k+1}) + Res((1+z)^w Y(z) v / z^k)`.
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

open scoped LaurentSeries VertexOperator

namespace VertexOperator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- The terms of the binomial residue sum have finite support, by lower truncation. -/
private theorem hasFiniteSupport_choose_smul (w : ℤ) (k : ℕ) (Y : VertexOperator R V) (v : V) :
    (fun i : ℕ ↦ Ring.choose w i • (Y[[(i : ℤ) - k]]) v).HasFiniteSupport :=
  have ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  TauCeti.hasFiniteSupport_of_forall_eq_zero (N + k) fun i hi ↦ by
    simp [hN ((i : ℤ) - k) (by omega)]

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
  TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by simp [hN ((i : ℤ) - k) (by omega)]

/-- **Zhu's residue as a smeared field:** it is `Y{f} v = Res_z f(z) Y(z) v` for the Laurent series
`f = z^{-k} (1 + z)^w`. -/
theorem zhuResidue_eq_smear (w : ℤ) (k : ℕ) (Y : VertexOperator R V) (v : V) :
    zhuResidue w k Y v =
      smear (HahnSeries.single (-(k : ℤ)) 1 * (PowerSeries.binomialSeries R w : R⸨X⸩)) Y v := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  have hmode (n : ℤ) : ((HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) • Y)[[n]] = Y[[n - k]] := by
    rw [ncoeff_single_smul, one_smul, sub_eq_add_neg]
  rw [mul_comm, ← smear_smul, smear_coe_apply_eq_sum_range _ (N := N + k) fun n hn ↦ (by
    rw [hmode, hN _ (by push_cast at hn; omega)]), zhuResidue_eq_sum_range hN le_rfl]
  simp [hmode, PowerSeries.binomialSeries_coeff, Int.cast_smul_eq_zsmul]

/-- For a natural exponent `n`, Zhu's residue is the finite binomial sum over `i ≤ n`. -/
theorem zhuResidue_natCast (n k : ℕ) (Y : VertexOperator R V) (v : V) :
    zhuResidue n k Y v = ∑ i ∈ Finset.range (n + 1), n.choose i • (Y[[(i : ℤ) - k]]) v := by
  rw [zhuResidue_apply, TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := n + 1) (fun i hi ↦ by
    simp [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : n < i)])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Ring.choose_natCast, natCast_zsmul]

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

/-- Integration by parts for Zhu's residues against `(1 + z)^{w+1} / z^k`:
`Res((1+z)^{w+1} ∂Y(z) v / z^k) + (w + 1 - k) Res((1+z)^w Y(z) v / z^k) =
k Res((1+z)^w Y(z) v / z^{k+1})`. -/
theorem zhuResidue_derivative (w : ℤ) (k : ℕ) (Y : VertexOperator R V) (v : V) :
    zhuResidue (w + 1) k (derivative Y) v + (w + 1 - k) • zhuResidue w k Y v =
      (k : ℤ) • zhuResidue w (k + 1) Y v := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  have hd : ∀ n : ℤ, ((N + 1 : ℕ) : ℤ) ≤ n → ((derivative Y)[[n]]) v = 0 := fun n hn ↦ by
    rw [ncoeff_derivative, LinearMap.smul_apply, hN _ (by omega), smul_zero]
  -- Split off the `i = 0` terms; the remaining terms are indexed by `i + 1` for `i < N + k`.
  have h₁ : zhuResidue (w + 1) k (derivative Y) v =
      ∑ i ∈ Finset.range (N + k),
        (Ring.choose (w + 1) (i + 1) * ((k : ℤ) - 1 - i)) • (Y[[(i : ℤ) - k]]) v +
        (k : ℤ) • (Y[[-(k : ℤ) - 1]]) v := by
    rw [zhuResidue_eq_sum_range hd (M := N + k + 1) (by omega), Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ncoeff_derivative, LinearMap.smul_apply, smul_smul,
        show ((i + 1 : ℕ) : ℤ) - k - 1 = i - k by omega,
        show -(((i + 1 : ℕ) : ℤ) - k) = k - 1 - i by omega]
    · rw [ncoeff_derivative, LinearMap.smul_apply, Ring.choose_zero_right, one_smul,
        show ((0 : ℕ) : ℤ) - k - 1 = -k - 1 by simp, show -(((0 : ℕ) : ℤ) - k) = k by simp]
  have h₂ : zhuResidue w k Y v =
      ∑ i ∈ Finset.range (N + k), Ring.choose w i • (Y[[(i : ℤ) - k]]) v :=
    zhuResidue_eq_sum_range hN le_rfl
  have h₃ : zhuResidue w (k + 1) Y v =
      ∑ i ∈ Finset.range (N + k), Ring.choose w (i + 1) • (Y[[(i : ℤ) - k]]) v +
        (Y[[-(k : ℤ) - 1]]) v := by
    rw [zhuResidue_eq_sum_range hN (M := N + k + 1) (by omega), Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((i + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = i - k by omega]
    · rw [Ring.choose_zero_right, one_smul,
        show ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = -k - 1 by omega]
  rw [h₁, h₂, h₃, smul_add, Finset.smul_sum, Finset.smul_sum, add_right_comm,
    ← Finset.sum_add_distrib]
  -- Compare coefficients using the weighted Pascal identity at `w + 1` with weight `-k`.
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  have h := TauCeti.Ring.mul_weighted_choose_add_mul_choose (w + 1) (-(k : ℤ)) i
  rw [add_sub_cancel_right, nsmul_eq_mul] at h
  push_cast at h
  linear_combination h

/-- Pascal's rule for Zhu's residues, from `(1 + z)^{w+1} / z^{k+1} = (1 + z)^w / z^{k+1} +
(1 + z)^w / z^k`: `Res((1+z)^{w+1} Y(z) v / z^{k+1}) = Res((1+z)^w Y(z) v / z^{k+1}) +
Res((1+z)^w Y(z) v / z^k)`. -/
theorem zhuResidue_add_one_succ (w : ℤ) (k : ℕ) (Y : VertexOperator R V) (v : V) :
    zhuResidue (w + 1) (k + 1) Y v = zhuResidue w (k + 1) Y v + zhuResidue w k Y v := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero v
  rw [zhuResidue_eq_sum_range hN (M := N + k + 1) (by omega),
    zhuResidue_eq_sum_range hN (M := N + k + 1) (by omega),
    zhuResidue_eq_sum_range hN (M := N + k) le_rfl, Nat.sum_range_ringChoose_add_one_smul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show ((i + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = i - k by omega]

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
