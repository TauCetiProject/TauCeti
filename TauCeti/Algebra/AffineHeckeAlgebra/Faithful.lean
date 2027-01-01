/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AffineHeckeAlgebra.Laurent

import TauCeti.Algebra.AffineHeckeAlgebra.Finite

/-!
# Faithfulness of the affine Hecke Laurent representation

For a commutative ring and a unit `v`, the Laurent representation of the affine Hecke algebra
at parameter `v ^ 2` is injective. The cross relations put any element in the span of Laurent
multiples of the finite Hecke basis. This uses Laurent coefficients on the left, while
`TauCeti.TypeAHeckeAlgebra.bernsteinBasis` is the right-coefficient basis of the operator algebra.
Faithfulness follows from `TauCeti.TypeAHeckeAlgebra.linearIndependent_laurentRepresentation_Tw`
for the finite basis operators.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, 2003, §4.3, for the polynomial action and the use of permutation operators
  to prove faithfulness of the basic representation.
-/

public section

namespace TauCeti.AffineHeckeAlgebra

open BraidGroup TypeAHeckeAlgebra

variable {k : Type*} [CommRing k] {n : ℕ}

local notation "L" => LaurentRing k (Fin n)

section CrossRelations

variable {q : kˣ}

private theorem exists_T_mul_X_eq (i : Fin (n - 1)) (r : Fin n) :
    ∃ b : L, T (q := q) i * X r =
      X (Equiv.swap (strand i) (strandSucc i) r) * T i + laurentMap k q n b := by
  by_cases hr : r = strand i
  · subst r
    refine ⟨-(((q : k) - 1) • LaurentRing.X (strandSucc i)), ?_⟩
    simpa only [Equiv.swap_apply_left, map_neg, map_smul, laurentMap_X, sub_eq_add_neg]
      using T_mul_X_strand (q := q) i
  by_cases hs : r = strandSucc i
  · subst r
    refine ⟨((q : k) - 1) • LaurentRing.X (strandSucc i), ?_⟩
    simpa only [Equiv.swap_apply_right, map_smul, laurentMap_X] using T_mul_X_strandSucc
      (q := q) i
  exact ⟨0, by simpa only [Equiv.swap_apply_of_ne_of_ne hr hs, map_zero, add_zero]
    using (commute_T_X (q := q) hr hs).eq⟩

private theorem exists_T_mul_Xinv_eq (i : Fin (n - 1)) (r : Fin n) :
    ∃ a b : L, T (q := q) i * Xinv r =
      laurentMap k q n a * T i + laurentMap k q n b := by
  let s := Equiv.swap (strand i) (strandSucc i) r
  obtain ⟨b, hb⟩ : ∃ b : L, T (q := q) i * X r = X s * T i + laurentMap k q n b :=
    exists_T_mul_X_eq (q := q) i r
  let invX (j : Fin n) : L := ↑((LaurentRing.unitX (R := k) j)⁻¹)
  refine ⟨invX s, -(invX s * b * invX r), ?_⟩
  calc
    T i * Xinv r = Xinv s * (X s * (T i * Xinv r)) := by
      rw [← mul_assoc (Xinv s), Xinv_mul_X, one_mul]
    _ = Xinv s * ((T i * X r - laurentMap k q n b) * Xinv r) := by
      rw [← mul_assoc (X s), hb, add_sub_cancel_right]
    _ = _ := by
      rw [sub_mul, mul_sub]
      simp only [mul_assoc, X_mul_Xinv, mul_one, map_neg, map_mul,
        laurentMap_inv_unitX, sub_eq_add_neg, invX]

/-- A simple affine Hecke generator moves past a Laurent coefficient, up to another
Laurent coefficient. -/
private theorem exists_T_mul_laurentMap_eq (i : Fin (n - 1)) (p : L) :
    ∃ a b : L, T (q := q) i * laurentMap k q n p =
      laurentMap k q n a * T i + laurentMap k q n b := by
  let l := laurentMap k q n
  have hp : l p ∈ Algebra.adjoin k (Set.range X ∪ Set.range Xinv) :=
    range_laurentMap (k := k) (q := q) (n := n) ▸ (show l p ∈ l.range from ⟨p, rfl⟩)
  generalize l p = x at hp ⊢
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · obtain ⟨b, hb⟩ := exists_T_mul_X_eq (q := q) i r
      exact ⟨LaurentRing.X _, b, by simpa only [laurentMap_X] using hb⟩
    · exact exists_T_mul_Xinv_eq i r
  | algebraMap c =>
    exact ⟨algebraMap k L c, 0, by
      rw [map_zero, add_zero, AlgHom.commutes]
      exact (Algebra.commutes c (T i)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, ha⟩ := hx
    obtain ⟨c, d, hc⟩ := hy
    refine ⟨a + c, b + d, ?_⟩
    rw [mul_add, ha, hc, map_add, map_add, add_mul]
    abel
  | mul x y _ hy hx hy' =>
    have hyL : y ∈ l.range := (range_laurentMap (k := k) (q := q) (n := n)).symm ▸ hy
    obtain ⟨z, rfl⟩ := hyL
    obtain ⟨a, b, ha⟩ := hx
    obtain ⟨c, d, hc⟩ := hy'
    refine ⟨a * c, a * d + b * z, ?_⟩
    rw [← mul_assoc, ha, add_mul, mul_assoc (l a), hc]
    simp only [mul_add, map_add, map_mul, mul_assoc, add_assoc, l, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]

end CrossRelations

section LaurentRepresentation

variable {v : kˣ}

local notation "A" => AffineHeckeAlgebra k (v ^ 2) n
local notation "P" => Equiv.Perm (Fin n)
local notation "ℓ" => laurentMap k (v ^ 2) n
local notation "φ" => toAffineHeckeAlgebra v n

private noncomputable def sumLaurentMulTw (v : kˣ) (n : ℕ) :
    (Equiv.Perm (Fin n) → LaurentRing k (Fin n)) →ₗ[k] AffineHeckeAlgebra k (v ^ 2) n :=
  ∑ w, LinearMap.mulRight k (toAffineHeckeAlgebra v n (Tw v (permCoxeterSystem n) w)) ∘ₗ
    (laurentMap k (v ^ 2) n).toLinearMap ∘ₗ LinearMap.proj w

private theorem sumLaurentMulTw_apply (c : P → L) :
    sumLaurentMulTw v n c = ∑ w, ℓ (c w) * φ (Tw v (permCoxeterSystem n) w) := by
  simp [sumLaurentMulTw]

private theorem laurentMap_mul_toAffineHeckeAlgebra_mem_range_sumLaurentMulTw
    (p : L) (a : TypeAHeckeAlgebra k v n) :
    ℓ p * φ a ∈ LinearMap.range (sumLaurentMulTw v n) := by
  have ha : a ∈ Submodule.span k (Set.range (Tw v (permCoxeterSystem n))) := by
    rw [span_range_Tw]
    trivial
  refine (Submodule.map_span_le (LinearMap.mulLeft k (ℓ p) ∘ₗ (φ).toLinearMap) _ _).2
    ?_ (Submodule.mem_map_of_mem ha)
  rintro _ ⟨w, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  classical
  exact ⟨Pi.single w p, by
    rw [sumLaurentMulTw_apply, Finset.sum_eq_single w]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp⟩

private theorem sumLaurentMulTw_surjective :
    Function.Surjective (sumLaurentMulTw (k := k) v n) := by
  let S := LinearMap.range (sumLaurentMulTw (k := k) v n)
  have hlaurent (p : L) {x : A} (hx : x ∈ S) : ℓ p * x ∈ S := by
    obtain ⟨c, rfl⟩ := hx
    exact ⟨fun w ↦ p * c w, by
      simp only [sumLaurentMulTw_apply, Finset.mul_sum, map_mul, mul_assoc]⟩
  have hstable (a : A) : ∀ x ∈ S, a * x ∈ S := by
    induction a using AffineHeckeAlgebra.induction_on with
    | algebraMap c =>
      intro x hx
      simpa only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using
        Submodule.smul_mem _ c hx
    | T i =>
      rintro _ ⟨c, rfl⟩
      have hTi : T i = φ ((v : k) • TypeAHeckeAlgebra.T v i) := by
        simp [smul_smul]
      rw [sumLaurentMulTw_apply, Finset.mul_sum]
      refine Submodule.sum_mem S fun w _ ↦ ?_
      obtain ⟨p, b, hp⟩ := exists_T_mul_laurentMap_eq i (c w)
      rw [← mul_assoc, hp, add_mul, mul_assoc (ℓ p), hTi, ← map_mul]
      exact add_mem (laurentMap_mul_toAffineHeckeAlgebra_mem_range_sumLaurentMulTw _ _)
        (laurentMap_mul_toAffineHeckeAlgebra_mem_range_sumLaurentMulTw _ _)
    | X r =>
      intro x hx
      rw [← laurentMap_X (q := v ^ 2)]
      exact hlaurent _ hx
    | Xinv r =>
      intro x hx
      rw [← laurentMap_inv_unitX (q := v ^ 2)]
      exact hlaurent _ hx
    | add a b ha hb => intro x hx; rw [add_mul]; exact add_mem (ha x hx) (hb x hx)
    | mul a b ha hb => intro x hx; rw [mul_assoc]; exact ha _ (hb x hx)
  intro a
  have hOne : (1 : A) ∈ LinearMap.range (sumLaurentMulTw v n) := by
    simpa using
      laurentMap_mul_toAffineHeckeAlgebra_mem_range_sumLaurentMulTw (v := v) (1 : L) 1
  exact LinearMap.mem_range.mp (by simpa only [mul_one] using hstable a 1 hOne)

/-- Over any commutative coefficient ring, the affine Hecke Laurent representation with
parameter the square of a unit `v` is faithful in every rank `n`. -/
theorem laurentRepresentation_injective (v : kˣ) (n : ℕ) :
    Function.Injective (laurentRepresentation k (v ^ 2) n) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨c, rfl⟩ := sumLaurentMulTw_surjective a
  have hsum : ∑ w, c w • TypeAHeckeAlgebra.laurentRepresentation k v n
      (Tw v (permCoxeterSystem n) w) = 0 := by
    refine LinearMap.ext fun f ↦ ?_
    have hf := LinearMap.congr_fun ha f
    simp only [sumLaurentMulTw_apply, map_sum, map_mul, laurentRepresentation_laurentMap,
      LinearMap.sum_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply] at hf
    simpa only [← AlgHom.comp_apply, laurentRepresentation_comp_toAffineHeckeAlgebra,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hf
  have hc := (Fintype.linearIndependent_iff.mp
    (linearIndependent_laurentRepresentation_Tw v n)) c hsum
  rw [show c = 0 from funext hc, map_zero]

end LaurentRepresentation

end TauCeti.AffineHeckeAlgebra
