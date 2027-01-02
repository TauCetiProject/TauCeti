/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AffineHeckeAlgebra.Laurent
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.Algebra.Subalgebra.MulAdjoin
import TauCeti.Algebra.MvPolynomial.Laurent.IndependentRenaming
import TauCeti.LinearAlgebra.LinearIndependent.RegularSpan
import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Permutations
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Faithfulness of the affine Hecke Laurent representation

Over a commutative ring, the Laurent representation of the affine Hecke algebra is injective
at every unit parameter. The cross and braid relations yield a spanning family consisting of
Laurent multiples of reduced-word products of the `T i`. The images are independent because
their Laurent span contains a regular multiple of every permutation operator.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, 2003, §4.2, (4.2.7)–(4.2.8), for the Bernstein decomposition and relation,
  and §4.3 for the polynomial action and faithfulness via permutation operators.
* The spanning argument adapts the right-coefficient proof in
  `TauCeti.Algebra.TypeAHeckeAlgebra.Bernstein` to left coefficients.
* The permutation-operator argument is shared with
  `TauCeti.TypeAHeckeAlgebra.linearIndependent_laurentRepresentation_Tw`.
-/

public section

namespace TauCeti.AffineHeckeAlgebra

open BraidGroup CoxeterSystem

variable {k : Type*} [CommRing k] {n : ℕ}

local notation "L" => LaurentRing k (Fin n)

variable {q : kˣ}

local notation "A" => AffineHeckeAlgebra k q n
local notation "ℓ" => laurentMap k q n
local notation "N" => Subalgebra.toSubmodule (AlgHom.range (laurentMap k q n))
local notation "U[" i "]" => Submodule.span k ({1, T (q := q) i} : Set A)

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

private theorem span_one_T_mul_range_laurentMap_le (i : Fin (n - 1)) :
    U[i] * N ≤ N * U[i] := by
  rw [range_laurentMap]
  apply Submodule.mul_toSubmodule_adjoin_le
  rw [← range_laurentMap (k := k) (q := q) (n := n)]
  intro g hg u hu
  have hgN : g ∈ N := by
    rw [Subalgebra.mem_toSubmodule, range_laurentMap]
    exact Algebra.subset_adjoin hg
  have hOne : (1 : A) ∈ U[i] := Submodule.subset_span (by simp)
  have hT : (T i : A) ∈ U[i] := Submodule.subset_span (by simp)
  have hTg : T i * g ∈ N * U[i] := by
    have exchange (a b : L) (h : T i * g = ℓ a * T i + ℓ b) : T i * g ∈ N * U[i] := by
      rw [h, ← mul_one (ℓ b)]
      have hmem (p : L) : ℓ p ∈ N := by
        rw [Subalgebra.mem_toSubmodule]
        exact (laurentMap k q n).mem_range_self p
      exact add_mem (Submodule.mul_mem_mul (hmem a) hT) (Submodule.mul_mem_mul (hmem b) hOne)
    rcases hg with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · obtain ⟨b, hb⟩ := exists_T_mul_X_eq (q := q) i r
      exact exchange (LaurentRing.X _) b (by simpa only [laurentMap_X] using hb)
    · obtain ⟨a, b, hab⟩ := exists_T_mul_Xinv_eq (q := q) i r
      exact exchange a b hab
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  exact add_mem (Submodule.smul_mem _ _ (by simpa using Submodule.mul_mem_mul hgN hOne))
    (Submodule.smul_mem _ _ hTg)

private theorem existsUnique_reducedWordLift_T (q : kˣ) (n : ℕ) :
    ∃! f : Equiv.Perm (Fin n) → AffineHeckeAlgebra k q n,
      ∀ ω, (permCoxeterSystem n).IsReduced ω →
        f ((permCoxeterSystem n).wordProd ω) = (ω.map (T (q := q))).prod :=
  existsUnique_reducedWordLift (permCoxeterSystem n) (T (q := q))
    (prod_map_braidWord_coxeterMatrixA (T (q := q))
      (fun h ↦ (commute_T h).eq) T_braid)

/-- Over a commutative ring `k` with unit parameter `q`, the reduced-word element of the
rank-`n` affine Hecke algebra attached to a permutation of `Fin n`. -/
noncomputable def Tw (q : kˣ) (n : ℕ) :
    Equiv.Perm (Fin n) → AffineHeckeAlgebra k q n :=
  (existsUnique_reducedWordLift_T q n).exists.choose

/-- For a reduced word in rank `n`, the associated element of the affine Hecke algebra over
the commutative ring `k` at unit parameter `q` is the corresponding product of generators. -/
theorem Tw_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    Tw q n ((permCoxeterSystem n).wordProd ω) = (ω.map (T (q := q))).prod :=
  (existsUnique_reducedWordLift_T q n).exists.choose_spec ω hω

/-- For unit parameter `q` over the commutative ring `k`, the identity permutation gives the
unit of the rank-`n` affine Hecke algebra. -/
@[simp] theorem Tw_one : Tw q n 1 = 1 := by
  simpa using Tw_wordProd (q := q) (ω := []) (by simp [CoxeterSystem.IsReduced])

/-- In the rank-`n` affine Hecke algebra over the commutative ring `k` at unit parameter `q`,
the element attached to a simple transposition is the corresponding generator. -/
@[simp↓] theorem Tw_simple (i : Fin (n - 1)) :
    Tw q n ((permCoxeterSystem n).simple i) = T i := by
  simpa using Tw_wordProd (q := q) (ω := [i]) (by
    rw [CoxeterSystem.IsReduced, wordProd_cons, wordProd_nil, mul_one,
      (permCoxeterSystem n).length_simple]
    simp)

/-- In the rank-`n` affine Hecke algebra over the commutative ring `k` at unit parameter `q`,
left multiplication by a generator that is not a left descent gives the element attached
to the left product. -/
theorem T_mul_Tw_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsLeftDescent w i) :
    T i * Tw q n w = Tw q n ((permCoxeterSystem n).simple i * w) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  simpa only [wordProd_cons, List.map_cons, List.prod_cons, Tw_wordProd hω] using
    (Tw_wordProd (q := q)
      ((permCoxeterSystem n).isReduced_cons_of_not_isLeftDescent h hω rfl)).symm

/-- In the rank-`n` affine Hecke algebra over the commutative ring `k` at unit parameter `q`,
left multiplication at a left descent gives the quadratic-relation combination of the
original element and the element attached to the shorter permutation. -/
theorem T_mul_Tw_of_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent w i) :
    T i * Tw q n w =
      ((q : k) - 1) • Tw q n w + (q : k) • Tw q n ((permCoxeterSystem n).simple i * w) := by
  have hw : T i * Tw q n ((permCoxeterSystem n).simple i * w) = Tw q n w := by
    rw [T_mul_Tw_of_not_isLeftDescent
      ((permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp h),
      (permCoxeterSystem n).simple_mul_simple_cancel_left]
  calc
    _ = T i * (T i * Tw q n ((permCoxeterSystem n).simple i * w)) :=
      congrArg (T i * ·) hw.symm
    _ = _ := by
      rw [← mul_assoc, T_mul_self, add_mul, smul_mul_assoc, hw, ← Algebra.smul_def]

local notation "H" => Submodule.span k (Set.range (Tw q n))

private theorem T_mul_Tw_mem_span_range_Tw (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    T i * Tw q n w ∈ H := by
  by_cases hd : (permCoxeterSystem n).IsLeftDescent w i
  · rw [T_mul_Tw_of_isLeftDescent hd]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self w)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
  · rw [T_mul_Tw_of_not_isLeftDescent hd]
    exact Submodule.subset_span (Set.mem_range_self _)

/-- Over the commutative ring `k` with unit parameter `q`, left Laurent multiples of the
reduced-word elements span the rank-`n` affine Hecke algebra. -/
theorem range_laurentMap_mul_span_range_Tw_eq_top :
    (laurentMap k q n).range.toSubmodule * Submodule.span k (Set.range (Tw q n)) = ⊤ := by
  have hOne : (1 : A) ∈ H := by
    rw [← Tw_one (q := q) (n := n)]
    exact Submodule.subset_span (Set.mem_range_self 1)
  have hN : N * (N * H) ≤ N * H := by
    simpa only [mul_one] using
      Subalgebra.toSubmodule_mul_mul_mul_le (laurentMap k q n).range H 1
  have hStable (a : A) : ∀ x ∈ N * H, a * x ∈ N * H := by
    induction a using AffineHeckeAlgebra.induction_on with
    | algebraMap c =>
      intro x hx
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ c hx
    | T i =>
      intro x hx
      have hUH : U[i] * H ≤ H := by
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨u, hu, _, ⟨w, rfl⟩, rfl⟩
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · simpa only [one_mul] using Submodule.subset_span (Set.mem_range_self w)
        · obtain rfl := Set.mem_singleton_iff.mp hu
          exact T_mul_Tw_mem_span_range_Tw i w
      have hUN : U[i] * N ≤ N * U[i] :=
        span_one_T_mul_range_laurentMap_le (k := k) (q := q) i
      have h : U[i] * (N * H) ≤ N * H := calc
        _ = (U[i] * N) * H := (mul_assoc ..).symm
        _ ≤ (N * U[i]) * H := by
          gcongr
        _ = N * (U[i] * H) := mul_assoc ..
        _ ≤ N * H := by
          gcongr
      exact h (Submodule.mul_mem_mul (Submodule.subset_span (by simp)) hx)
    | X r =>
      intro x hx
      have hr : (X r : A) ∈ N := by
        rw [← laurentMap_X, Subalgebra.mem_toSubmodule]
        exact (laurentMap k q n).mem_range_self _
      exact hN (Submodule.mul_mem_mul hr hx)
    | Xinv r =>
      intro x hx
      have hr : (Xinv r : A) ∈ N := by
        rw [← laurentMap_inv_unitX, Subalgebra.mem_toSubmodule]
        exact (laurentMap k q n).mem_range_self _
      exact hN (Submodule.mul_mem_mul hr hx)
    | add a b ha hb => intro x hx; rw [add_mul]; exact add_mem (ha x hx) (hb x hx)
    | mul a b ha hb => intro x hx; rw [mul_assoc]; exact ha _ (hb x hx)
  have hOneN : (1 : A) ∈ N := by
    simpa only [Subalgebra.mem_toSubmodule] using (one_mem (laurentMap k q n).range)
  have hOneNH : (1 : A) ∈ N * H := by
    simpa only [one_mul] using Submodule.mul_mem_mul hOneN hOne
  exact eq_top_iff.2 fun a _ ↦ by simpa only [mul_one] using hStable a 1 hOneNH

private noncomputable def sumLaurentMulTw (q : kˣ) (n : ℕ) :
    (Equiv.Perm (Fin n) → LaurentRing k (Fin n)) →ₗ[k] AffineHeckeAlgebra k q n :=
  LinearMap.lsum k (fun _ : Equiv.Perm (Fin n) ↦ LaurentRing k (Fin n)) k (fun w ↦
    LinearMap.mulRight k (Tw q n w) ∘ₗ (laurentMap k q n).toLinearMap)

private theorem sumLaurentMulTw_apply (c : Equiv.Perm (Fin n) → L) :
    sumLaurentMulTw q n c = ∑ w, ℓ (c w) * Tw q n w := by
  simp [sumLaurentMulTw, LinearMap.lsum_apply]

private theorem sumLaurentMulTw_surjective : Function.Surjective (sumLaurentMulTw q n) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← range_laurentMap_mul_span_range_Tw_eq_top]
  have hN : N = Submodule.span k (Set.range ℓ) := by
    rw [← Submodule.span_eq N, Subalgebra.coe_toSubmodule, AlgHom.coe_range]
  rw [hN, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  refine LinearMap.mem_range.mpr ⟨Pi.single w p, ?_⟩
  simp only [sumLaurentMulTw, LinearMap.lsum_piSingle, LinearMap.comp_apply,
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]

local notation "ρ" => laurentRepresentation k q n

private theorem laurentRepresentation_laurentMap_mul (p : L) (a : A) :
    ρ (ℓ p * a) = p • ρ a := by
  rw [map_mul, laurentRepresentation_laurentMap]
  exact LinearMap.ext fun f ↦ by
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem laurentRepresentation_comp_sumLaurentMulTw :
    ρ ∘ sumLaurentMulTw q n = Fintype.linearCombination L (ρ ∘ Tw q n) := by
  funext c
  simp only [Function.comp_apply, sumLaurentMulTw_apply, map_sum,
    laurentRepresentation_laurentMap_mul, Fintype.linearCombination_apply]

/-- For unit parameter `q` over the commutative ring `k`, the images of the rank-`n` reduced-word
elements under the Laurent representation are independent over the Laurent polynomial ring.
The Laurent scalars act by multiplication on the output of the operators. -/
theorem linearIndependent_laurentRepresentation_Tw :
    LinearIndependent (LaurentRing k (Fin n)) (laurentRepresentation k q n ∘ Tw q n) := by
  refine LinearIndependent.of_exists_isRightRegular_smul_mem_span_range
    ((LaurentRing.linearIndependent_rename_toLinearMap k (Fin n) (Fin n)).comp
      (fun w : Equiv.Perm (Fin n) ↦ (w : Fin n → Fin n)) Equiv.coe_fn_injective) ?_
  intro w
  have hRange : Set.range (laurentRepresentation k q n).toMonoidHom = Set.range ρ :=
    congrArg Set.range (AlgHom.coe_toMonoidHom (laurentRepresentation k q n))
  have hT (i : Fin (n - 1)) :
      LaurentRing.demazureLusztig (q : k) (strand_ne_strandSucc i) ∈
        Set.range (laurentRepresentation k q n).toMonoidHom := by
    rw [hRange]
    exact ⟨T i, by simp [LaurentRing.adjDemazureLusztig_eq_demazureLusztig_strand]⟩
  obtain ⟨d, hd, hmem⟩ :=
    LaurentRing.exists_isRegular_and_smul_rename_mem_span_range (q : k)
      (laurentRepresentation k q n).toMonoidHom hT w
  rw [hRange] at hmem
  refine ⟨d, hd.right, (Submodule.span_le.mpr ?_) hmem⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, rfl⟩ := sumLaurentMulTw_surjective (q := q) a
  rw [← Fintype.range_linearCombination]
  exact ⟨c, congrFun (laurentRepresentation_comp_sumLaurentMulTw (q := q) (n := n)).symm c⟩

/-- Over any commutative coefficient ring, the Laurent representation of the affine Hecke
algebra with unit parameter `q` is faithful in every rank `n`. -/
theorem laurentRepresentation_injective (k : Type*) [CommRing k] (q : kˣ) (n : ℕ) :
    Function.Injective (laurentRepresentation k q n) := by
  have h : Function.Injective (laurentRepresentation k q n ∘ sumLaurentMulTw q n) := by
    rw [laurentRepresentation_comp_sumLaurentMulTw]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp
      (linearIndependent_laurentRepresentation_Tw (q := q) (n := n))
  exact h.of_comp_right (sumLaurentMulTw_surjective (q := q))

end TauCeti.AffineHeckeAlgebra
