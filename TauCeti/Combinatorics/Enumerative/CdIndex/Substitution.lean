/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.Grading
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Data.List.Finite

/-!
# The substitution defining the cd-index

The ab-index of a bounded graded poset is a noncommutative polynomial in two letters `a` and `b`.
For an Eulerian poset it can be written as a noncommutative polynomial in `c = a + b` and
`d = ab + ba`, the cd-index of the poset. This file studies the substitution `c ↦ a + b`,
`d ↦ ab + ba`, as an algebra endomorphism `TauCeti.cdSubst` of the free algebra on two letters. The
letters `a` and `c` are `ι 0`, and the letters `b` and `d` are `ι 1`.

Over a commutative ring the substitution is injective, so a polynomial in `a` and `b` has at most
one expression in `c` and `d`; this makes the cd-index well defined. Over a commutative ring it is
also graded, when `c` has weight `1` and `d` has weight `2`: the image of `f` is homogeneous of
degree `n` in `a` and `b` exactly when `f` is homogeneous of weight `n`. There are `Nat.fib (n + 1)`
words of weight `n` in `c` and `d`, so over a nontrivial commutative ring the polynomials in `c` and
`d` that are homogeneous of degree `n` in `a` and `b` form a module of that rank.

## Main declarations

* `TauCeti.cdSubst`: the substitution `c ↦ a + b`, `d ↦ ab + ba`.
* `TauCeti.basisFreeMonoid_repr_mem_of_cdSubst`: an additive subgroup containing the coefficients
  of the image of `f` on the words of length `n` contains the coefficients of `f` on the words of
  weight `n`.
* `TauCeti.cdSubst_injective`: over a commutative ring, the substitution is injective.
* `TauCeti.cdSubst_mem_wordSpan_iff`: over a commutative ring, the substitution preserves and
  reflects homogeneity.
* `TauCeti.natCard_cdWord`: the number of words of weight `n` in `c` and `d` is a Fibonacci number.
* `TauCeti.finrank_range_cdSubst_inf_wordSpan`: the rank of the degree-`n` part of the image, over
  a nontrivial commutative ring.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press
  (2012), Section 3.17.
* The proofs are adapted from
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0, by Colin Defant), files
  `EnumerativeCombinatorics/Permutation/CDIndex/BetaDescent.lean` and
  `EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean`.
-/

public section

namespace TauCeti

open FreeAlgebra
open TauCeti.GradedAlgebra (finrank_wordSpan_ι map_mem_of_mem_wordSpan mem_wordSpan_self
  mem_wordSpan_ι_iff wordSpan)

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The substitution `c ↦ a + b`, `d ↦ ab + ba` from noncommutative polynomials in `c = ι 0` and
`d = ι 1` to noncommutative polynomials in `a = ι 0` and `b = ι 1`. -/
noncomputable def cdSubst : FreeAlgebra R (Fin 2) →ₐ[R] FreeAlgebra R (Fin 2) :=
  lift R ![ι R 0 + ι R 1, ι R 0 * ι R 1 + ι R 1 * ι R 0]

/-- The defining algebra map of cd-substitution. -/
theorem cdSubst_def : cdSubst R =
    lift R ![ι R 0 + ι R 1, ι R 0 * ι R 1 + ι R 1 * ι R 0] :=
  (rfl)

/-- The substitution sends `c` to `a + b`. -/
@[simp]
theorem cdSubst_ι_zero : cdSubst R (ι R 0) = ι R 0 + ι R 1 := by
  simp [cdSubst]

/-- The substitution sends `d` to `ab + ba`. -/
@[simp]
theorem cdSubst_ι_one : cdSubst R (ι R 1) = ι R 0 * ι R 1 + ι R 1 * ι R 0 := by
  simp [cdSubst]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Split off the constant term and the first letters of a polynomial in `c` and `d`, and record
the image of each part, grouped by its first letter in `a` and `b`. -/
private theorem exists_eq_and_cdSubst_eq (f : FreeAlgebra R (Fin 2)) :
    ∃ (r : R) (p q : FreeAlgebra R (Fin 2)),
      f = algebraMap R _ r + ι R 0 * p + ι R 1 * q ∧
      cdSubst R f = algebraMap R _ r + ι R 0 * (cdSubst R p + ι R 1 * cdSubst R q) +
        ι R 1 * (cdSubst R p + ι R 0 * cdSubst R q) := by
  obtain ⟨g, hg⟩ := exists_eq_algebraMap_add_sum_ι_mul f
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, ← add_assoc] at hg
  refine ⟨_, g 0, g 1, hg, ?_⟩
  conv_lhs => rw [hg]
  simp only [map_add, map_mul, AlgHom.commutes, cdSubst_ι_zero, cdSubst_ι_one]
  noncomm_ring

/-- If an additive subgroup of the coefficient ring contains the coefficients of the image of `f` on
all words in `a` and `b` of length `n`, then it contains the coefficients of `f` on all words in `c`
and `d` of weight `n`, where `c` has weight `1` and `d` has weight `2`. -/
theorem basisFreeMonoid_repr_mem_of_cdSubst {S : AddSubgroup R} {f : FreeAlgebra R (Fin 2)}
    {w : FreeMonoid (Fin 2)}
    (h : ∀ v : FreeMonoid (Fin 2), v.toList.length = (w.toList.map ![1, 2]).sum →
      (basisFreeMonoid R (Fin 2)).repr (cdSubst R f) v ∈ S) :
    (basisFreeMonoid R (Fin 2)).repr f w ∈ S := by
  induction w using FreeMonoid.inductionOn' generalizing f with
  | one =>
    obtain ⟨r, p, q, hf, hσ⟩ := exists_eq_and_cdSubst_eq f
    rw [hσ] at h
    simpa [hf] using h 1 (by simp)
  | of_mul x w ih =>
    obtain ⟨r, p, q, hf, hσ⟩ := exists_eq_and_cdSubst_eq f
    rw [hσ] at h
    -- The coefficient of `v` in the image of `q` is that of `abv` minus that of `bbv` in the
    -- image of `f`.
    have hq (v : FreeMonoid (Fin 2))
        (hv : v.toList.length + 2 = ((FreeMonoid.of x * w).toList.map ![1, 2]).sum) :
        (basisFreeMonoid R (Fin 2)).repr (cdSubst R q) v ∈ S := by
      have h₀ := h (FreeMonoid.of 0 * (FreeMonoid.of 1 * v)) (by rw [← hv]; simp)
      have h₁ := h (FreeMonoid.of 1 * (FreeMonoid.of 1 * v)) (by rw [← hv]; simp)
      simpa using S.sub_mem h₀ h₁
    fin_cases x
    · -- The coefficient of `v` in the image of `p` is that of `av` in the image of `f`, up to a
      -- coefficient of the image of `q`.
      suffices (basisFreeMonoid R (Fin 2)).repr p w ∈ S by simpa [hf] using this
      refine ih fun v hv => ?_
      have h₀ := h (FreeMonoid.of 0 * v) (by simp [hv, add_comm])
      suffices hb : (basisFreeMonoid R (Fin 2)).repr (ι R 1 * cdSubst R q) v ∈ S by
        simpa using S.sub_mem h₀ hb
      cases v with
      | one => simp
      | of_mul y v =>
        rw [basisFreeMonoid_repr_ι_mul_of_mul]
        split_ifs
        · exact hq v (by simp at hv ⊢; omega)
        · exact S.zero_mem
    · suffices (basisFreeMonoid R (Fin 2)).repr q w ∈ S by simpa [hf] using this
      exact ih fun v hv => hq v (by simp [hv, add_comm])

variable (R) in
/-- The substitution `c ↦ a + b`, `d ↦ ab + ba` is injective: a noncommutative polynomial in `a`
and `b` has at most one expression as a noncommutative polynomial in `a + b` and `ab + ba`. -/
theorem cdSubst_injective : Function.Injective (cdSubst R) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf =>
    (basisFreeMonoid R (Fin 2)).ext_elem fun w => ?_
  simpa using basisFreeMonoid_repr_mem_of_cdSubst (S := ⊥) (f := f) (w := w) (by simp [hf])

/-- The image of `f` under `c ↦ a + b`, `d ↦ ab + ba` is homogeneous of degree `n` in `a` and `b`
exactly when `f` is homogeneous of weight `n`, where `c` has weight `1` and `d` has weight `2`. -/
@[simp]
theorem cdSubst_mem_wordSpan_iff {f : FreeAlgebra R (Fin 2)} {n : ℕ} :
    cdSubst R f ∈ wordSpan R (ι R) (fun _ => 1) n ↔ f ∈ wordSpan R (ι R) ![1, 2] n := by
  refine ⟨fun h => mem_wordSpan_ι_iff.2 fun w hw => ?_, fun h => ?_⟩
  · refine AddSubgroup.mem_bot.1 (basisFreeMonoid_repr_mem_of_cdSubst fun v hv => ?_)
    refine AddSubgroup.mem_bot.2 (mem_wordSpan_ι_iff.1 h v ?_)
    simpa [← hv] using hw
  · refine map_mem_of_mem_wordSpan (cdSubst R) (.id ℕ) (fun i => ?_) h
    have hι (j : Fin 2) : ι R j ∈ wordSpan R (ι R) (fun _ => 1) 1 :=
      mem_wordSpan_self (ι R) (fun _ => 1) j
    fin_cases i
    · simpa using add_mem (hι 0) (hι 1)
    · simpa using add_mem (SetLike.mul_mem_graded (hι 0) (hι 1))
        (SetLike.mul_mem_graded (hι 1) (hι 0))

end CommRing

section Rank

/-- There are `Nat.fib (n + 1)` words of weight `n` in the letters `c` of weight `1` and `d` of
weight `2`. -/
theorem natCard_cdWord (n : ℕ) :
    Nat.card {l : List (Fin 2) // (l.map ![1, 2]).sum = n} = Nat.fib (n + 1) := by
  have hfin (k : ℕ) : {l : List (Fin 2) | (l.map ![1, 2]).sum = k}.Finite :=
    (finite_setOf_sum_map_le_nat (s := Set.univ) ![1, 2] k (by simp [Fin.forall_fin_two])
      (Set.toFinite _)).subset fun _ hl => ⟨fun _ _ => Set.mem_univ _, hl.le⟩
  rw [← Set.ncard_ofPred]
  induction n using Nat.twoStepInduction with
  | zero =>
    have h : {l : List (Fin 2) | (l.map ![1, 2]).sum = 0} = {[]} := by
      ext (_ | ⟨x, l⟩)
      · simp
      · fin_cases x <;> simp
    simp [h]
  | one =>
    have h : {l : List (Fin 2) | (l.map ![1, 2]).sum = 1} = {[0]} := by
      ext (_ | ⟨x, _ | ⟨y, l⟩⟩)
      · simp
      · fin_cases x <;> simp
      · fin_cases x <;> fin_cases y <;> simp <;> omega
    simp [h]
  | more n ih₀ ih₁ =>
    -- A word of weight `n + 2` is `c` followed by a word of weight `n + 1`, or `d` followed by a
    -- word of weight `n`.
    have h : {l : List (Fin 2) | (l.map ![1, 2]).sum = n + 2} =
        List.cons 0 '' {l | (l.map ![1, 2]).sum = n + 1} ∪
          List.cons 1 '' {l | (l.map ![1, 2]).sum = n} := by
      ext (_ | ⟨x, l⟩)
      · simp
      · fin_cases x <;> simp <;> omega
    have hdisj : Disjoint (List.cons (0 : Fin 2) '' {l | (l.map ![1, 2]).sum = n + 1})
        (List.cons 1 '' {l | (l.map ![1, 2]).sum = n}) :=
      Set.disjoint_image_image fun _ _ _ _ => by simp
    rw [h, Set.ncard_union_eq hdisj ((hfin _).image _) ((hfin _).image _),
      Set.ncard_image_of_injective _ List.cons_injective,
      Set.ncard_image_of_injective _ List.cons_injective, ih₀, ih₁,
      Nat.fib_add_two (n := n + 1), add_comm]

variable (R : Type*) [CommRing R]

/-- The polynomials in `a + b` and `ab + ba` that are homogeneous of degree `n` in `a` and `b` are
the images of the polynomials in `c` and `d` that are homogeneous of weight `n`. -/
theorem map_cdSubst_wordSpan (n : ℕ) :
    (wordSpan R (ι R) ![1, 2] n).map (cdSubst R).toLinearMap =
      (cdSubst R).toLinearMap.range ⊓ wordSpan R (ι R) (fun _ => 1) n := by
  have h : wordSpan R (ι R) ![1, 2] n =
      (wordSpan R (ι R) (fun _ => 1) n).comap (cdSubst R).toLinearMap := by
    ext f
    simp
  rw [h, Submodule.map_comap_eq]

/-- Over a nontrivial commutative ring, the polynomials in `a + b` and `ab + ba` that are
homogeneous of degree `n` in `a` and `b` form a module of rank `Nat.fib (n + 1)`. -/
theorem finrank_range_cdSubst_inf_wordSpan [Nontrivial R] (n : ℕ) :
    Module.finrank R
        ↥((cdSubst R).toLinearMap.range ⊓ wordSpan R (ι R) (fun _ => 1) n) =
      Nat.fib (n + 1) := by
  rw [← map_cdSubst_wordSpan,
    ← (Submodule.equivMapOfInjective _ (cdSubst_injective R) _).finrank_eq,
    finrank_wordSpan_ι, natCard_cdWord]

end Rank

end TauCeti
