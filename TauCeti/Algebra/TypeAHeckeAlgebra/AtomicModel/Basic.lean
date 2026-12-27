/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.SignedCheckedR
public import TauCeti.LinearAlgebra.Finsupp.ProductDensity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.LinearAlgebra.End.Adjoin

/-!
# Atomic tensor models of Markov traces on the type-A Hecke algebra

Let `ι` be a finite linearly ordered alphabet whose letters are designated positive or negative
by a predicate `pos`, and let `q : Rˣ`. Rescaling the signed checked R-matrix
`TauCeti.signedCheckedR pos q` by `q⁻¹` gives operators on the word space `(Fin n → ι) →₀ R`
satisfying the relations of the type-A Hecke algebra on `n` strands, in the convention
`T * T = (q - q⁻¹) • T + 1`. This is the representation
`TauCeti.TypeAHeckeAlgebra.signedChecked pos q`; in the generators `gᵢ = q • T i` it is
`gᵢ ↦ signedCheckedR pos q i (i + 1)`.

Given weights `p : ι → R`, the product density `TauCeti.productDensity p` multiplies a basis word
by the product of the weights of its letters. It commutes with the representation, because the
signed checked R-matrix only permutes the letters of a word. The *atomic trace*
`TauCeti.TypeAHeckeAlgebra.atomicTrace pos q p n` is `x ↦ tr (ρ(x) * D)`, the trace of the action
of `x` weighted by the density `D`. It is tracial, and adding an uncrossed last strand multiplies
it by the total weight `∑ a, p a`.

The Markov rule is a condition on the weights. In the diagonal coefficient of `ρ(x * T n)` at a
word ending in the letters `b, c`, only the colour-preserving part of the last crossing survives,
so the last letter `c` is summed against the *right slice* of the R-matrix at `b`,

`(if pos b then q ^ 2 else -1) * p b + (q ^ 2 - 1) * ∑ (c > b), p c`.

When the weights sum to `1` and this slice equals `q * z` for every letter `b`, the atomic traces
on all the finite Hecke algebras are the restrictions of the Ocneanu trace with parameter `z`
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_eq_ocneanuTrace`). For instance, `r + 1` positive letters
with weights proportional to `1, Q, …, Q ^ r`, `Q = q ^ 2`, realize the parameter
`z = q ^ (2 * r + 1) / [r + 1]_Q` (`TauCeti.TypeAHeckeAlgebra.atomicTrace_geometric_eq`); for a
single letter this is the index character `z = q`. Dually, `r + 1` negative letters with weights
proportional to `Q ^ r, …, Q, 1`, decreasing along the order of the alphabet, realize the parameter
`z = -q⁻¹ / [r + 1]_Q` (`TauCeti.TypeAHeckeAlgebra.atomicTrace_negGeometric_eq`); for a single
letter this is the sign character `z = -q⁻¹`.

Positivity is not considered: everything here is algebraic, over any commutative ring.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.signedChecked`: the representation of the type-A Hecke algebra
  on the word space by the rescaled signed checked R-matrices.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace`: the weighted trace `x ↦ tr (ρ(x) * D)`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.signedCheckedRep_eq_smul_signedChecked_braidHom`: the comparison with
  the signed checked representation of the braid group.
* `TauCeti.TypeAHeckeAlgebra.commute_productDensity_signedChecked`: the density commutes with
  the representation.
* `TauCeti.TypeAHeckeAlgebra.signedChecked_single_apply_eq_zero`: the representation preserves
  the content of words.
* `TauCeti.TypeAHeckeAlgebra.smul_signedChecked_single_eq_zero_of_apply_eq` and
  `TauCeti.TypeAHeckeAlgebra.signedChecked_eq_zero_of_card_le`: an element absorbing the
  generators into a scalar kills the words with a repeated letter, hence acts by zero on short
  alphabets.
* `TauCeti.TypeAHeckeAlgebra.signedChecked_comp_eq_of_forall_T`: a map of Hecke algebras and a
  linear map of word spaces intertwining the representations on generators intertwine them
  everywhere.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_mul_comm`, `TauCeti.TypeAHeckeAlgebra.atomicTrace_one`
  and `TauCeti.TypeAHeckeAlgebra.atomicTrace_strandIncl`: the atomic trace is tracial, its value
  at `1`, and its behaviour under adding a strand.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_strandIncl_mul_T_last`: the Markov rule.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_eq_ocneanuTrace`: **the atomic trace is the Ocneanu
  trace.**
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_geometric_eq` and
  `TauCeti.TypeAHeckeAlgebra.atomicTrace_negGeometric_eq`: the geometric models on positive and on
  negative letters.

## References

* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7 and §3.1, for the signed product model.
* V. G. Turaev, *The Yang-Baxter equation and invariants of links*, Invent. Math. 92 (1988),
  527–553, for weighted traces of enhanced Yang-Baxter operators.

The strand-inclusion and Markov computations follow the corresponding ones for the Jimbo
representation in `TauCeti.KnotTheory.Jimbo.StrandInclusion` and
`TauCeti.KnotTheory.Jimbo.Stabilization`.
-/

public section

open Function Finsupp

namespace TauCeti

variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ}

namespace TypeAHeckeAlgebra

variable [LinearOrder ι] (pos : ι → Prop) [DecidablePred pos] (q : Rˣ)

/-- The representation of the type-A Hecke algebra on `n` strands on the word space
`(Fin n → ι) →₀ R` in which the generator `T i` acts by `q⁻¹` times the signed checked R-matrix on
the strands `i` and `i + 1`. -/
noncomputable def signedChecked : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R ((Fin n → ι) →₀ R) :=
  lift (fun i ↦ ((q⁻¹ : Rˣ) : R) •
      signedCheckedR pos (q : R) (BraidGroup.strand i) (BraidGroup.strandSucc i))
    (fun _ ↦ inv_smul_signedCheckedR_mul_self pos q _ _)
    (fun {i j} h ↦ by
      have hij : i ≠ j := by
        rintro rfl
        omega
      simp only [smul_mul_smul_comm]
      rw [BraidGroup.strand_eq_strandSucc_of_succ h,
        signedCheckedR_braid pos (q : R) (BraidGroup.strand_ne_strandSucc i)
          (BraidGroup.strandSucc_ne_strandSucc hij) (BraidGroup.strand_ne_strandSucc_of_succ h)])
    (fun h ↦ by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, signedCheckedR_mul_comm pos (q : R)
        (BraidGroup.nodup_strand_strandSucc_strand_strandSucc (.inl h))])

/-- In the signed checked representation, the generator `T i` acts by `q⁻¹` times the signed
checked R-matrix on the strands `i` and `i + 1`. -/
@[simp]
theorem signedChecked_T (i : Fin (n - 1)) :
    signedChecked pos q (T q i) =
      ((q⁻¹ : Rˣ) : R) • signedCheckedR pos (q : R) (BraidGroup.strand i)
        (BraidGroup.strandSucc i) := by
  rw [signedChecked, lift_T]

/-- **Comparison with the braid representation.** The signed checked representation of the braid
group sends a braid `b` with exponent sum `e` to `q ^ e` times the action of its image in the type-A
Hecke algebra: the elementary braid `σ i` acts by the R-matrix `q • T i`. -/
theorem signedCheckedRep_eq_smul_signedChecked_braidHom (b : BraidGroup n) :
    ((signedCheckedRep pos q b : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
        Module.End R ((Fin n → ι) →₀ R)) =
      ((q ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ b) : Rˣ) : R) •
        signedChecked pos q (braidHom R q n b) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp [smul_smul]
  | one => simp
  | mul b b' hb hb' =>
    simp only [map_mul, Units.val_mul, hb, hb', smul_mul_smul_comm, toAdd_mul, zpow_add]
  | inv b hb =>
    rw [map_inv, map_inv (ArtinGroup.exponentSum _), map_inv (braidHom R q n), toAdd_inv, zpow_neg]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hb, smul_mul_smul_comm, ← map_mul, Units.mul_inv, Units.mul_inv, map_one, one_smul]

section

variable {q : Rˣ}

/-- In the signed checked representation, a generator acts on a word with equal letters at its
two strands by `q` if the letter is positive and by `-q⁻¹` if it is negative. -/
theorem signedChecked_T_single_of_eq {i : Fin (n - 1)} {w : Fin n → ι}
    (h : w (BraidGroup.strand i) = w (BraidGroup.strandSucc i)) :
    signedChecked pos q (T q i) (single w 1) =
      (if pos (w (BraidGroup.strand i)) then (q : R) else -↑q⁻¹) • single w 1 := by
  rw [signedChecked_T, LinearMap.smul_apply, signedCheckedR_single_one, ite_eq_left h, smul_smul]
  congr 1
  split_ifs
  · rw [sq, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [mul_neg_one]

/-- In the signed checked representation, a generator acts on a word with distinct letters at its
two strands by exchanging them, with a sign, up to a diagonal term `q - q⁻¹` present when the
letters increase. -/
theorem signedChecked_T_single_of_ne {i : Fin (n - 1)} {w : Fin n → ι}
    (h : w (BraidGroup.strand i) ≠ w (BraidGroup.strandSucc i)) :
    signedChecked pos q (T q i) (single w 1) =
      (if w (BraidGroup.strand i) < w (BraidGroup.strandSucc i) then (q : R) - ↑q⁻¹ else 0) •
          single w 1 -
        single (w ∘ Equiv.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)) 1 := by
  have hq : ((q⁻¹ : Rˣ) : R) * q = 1 := Units.inv_mul q
  rw [signedChecked_T, LinearMap.smul_apply, signedCheckedR_single_one, ite_eq_right h]
  split_ifs
  · rw [smul_sub, smul_smul, smul_smul, hq, one_smul]
    congr 2
    linear_combination (q : R) * hq
  · rw [smul_neg, smul_smul, hq, one_smul, zero_smul, zero_sub]

/-- **The signed checked representation preserves contents**: the coefficient of a word `u` in the
image of a word `w` vanishes unless `u` and `w` have the same letters with the same
multiplicities. -/
theorem signedChecked_single_apply_eq_zero (x : TypeAHeckeAlgebra R q n) {u w : Fin n → ι}
    (h : Finset.univ.val.map u ≠ Finset.univ.val.map w) :
    signedChecked pos q x (single w 1) u = 0 := by
  -- The words with the content of `w` span an invariant submodule.
  let S : Set (Fin n → ι) := {v | Finset.univ.val.map v = Finset.univ.val.map w}
  have hx : signedChecked pos q x ∈
      Algebra.adjoin R (Set.range (signedChecked pos q ∘ T (n := n) q)) := by
    rw [Set.range_comp, Algebra.adjoin_image_eq_range _ adjoin_range_T]
    exact AlgHom.mem_range_self _ x
  have hN : Finsupp.supported R R S ∈ (signedChecked pos q x).invtSubmodule := by
    refine mem_invtSubmodule_of_mem_adjoin ?_ hx
    rintro _ ⟨i, rfl⟩
    rw [Module.End.mem_invtSubmodule, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have hswap : v ∘ Equiv.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) ∈ S := by
      rw [Set.mem_ofPred_eq, ← Multiset.map_map, Multiset.map_univ_val_equiv]
      exact hv.out
    have h₁ := Submodule.subset_span (R := R) (Set.mem_image_of_mem (fun v ↦ single v (1 : R)) hv)
    have h₂ := Submodule.subset_span (R := R)
      (Set.mem_image_of_mem (fun v ↦ single v (1 : R)) hswap)
    simp only [SetLike.mem_coe, Submodule.mem_comap, Function.comp_apply]
    by_cases hv' : v (BraidGroup.strand i) = v (BraidGroup.strandSucc i)
    · rw [signedChecked_T_single_of_eq pos hv']
      exact Submodule.smul_mem _ _ h₁
    · rw [signedChecked_T_single_of_ne pos hv']
      exact sub_mem (Submodule.smul_mem _ _ h₁) h₂
  have hwS : w ∈ S := by rw [Set.mem_ofPred_eq]
  have hw : single w (1 : R) ∈ Finsupp.supported R R S := Finsupp.single_mem_supported R 1 hwS
  exact (Finsupp.mem_supported' R _).1 (Module.End.mem_invtSubmodule _ |>.1 hN hw) u h

/-- An element absorbing a generator into the scalar `a` acts on a word with equal letters `b`
at the two strands of the generator by a multiple killed by `a - q` or `a + q⁻¹`. -/
private theorem smul_signedChecked_single_eq_zero_of_eq {x : TypeAHeckeAlgebra R q n} {a : R}
    {i : Fin (n - 1)} (hx : x * T q i = a • x) {w : Fin n → ι}
    (h : w (BraidGroup.strand i) = w (BraidGroup.strandSucc i)) :
    (a - if pos (w (BraidGroup.strand i)) then (q : R) else -↑q⁻¹) •
      signedChecked pos q x (single w 1) = 0 := by
  have e := congrArg (fun y ↦ signedChecked pos q y (single w 1)) hx
  simp only [map_mul, mul_apply_eq_comp, signedChecked_T_single_of_eq pos h, map_smul,
    LinearMap.smul_apply] at e
  rw [sub_smul, ← e, sub_self]

/-- If an element absorbs a generator into the scalar `a`, then on a word with distinct letters
at the two strands of the generator its action is a multiple of its action on the exchanged
word. -/
private theorem exists_signedChecked_single_eq_smul {x : TypeAHeckeAlgebra R q n} {a : R}
    {i : Fin (n - 1)} (hx : x * T q i = a • x) {w : Fin n → ι}
    (h : w (BraidGroup.strand i) ≠ w (BraidGroup.strandSucc i)) :
    ∃ c : R, signedChecked pos q x
        (single (w ∘ Equiv.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)) 1) =
      c • signedChecked pos q x (single w 1) := by
  have e := congrArg (fun y ↦ signedChecked pos q y (single w 1)) hx
  simp only [map_mul, mul_apply_eq_comp, signedChecked_T_single_of_ne pos h, map_sub,
    map_smul, LinearMap.smul_apply] at e
  refine ⟨(if w (BraidGroup.strand i) < w (BraidGroup.strandSucc i) then (q : R) - ↑q⁻¹
    else 0) - a, ?_⟩
  rw [sub_smul, ← e, sub_sub_cancel]

/-- **Repeated letters are killed by an absorbing element.** If `x * T_l = a • x` for every
generator `T_l` between the strands `i < j`, then `x` sends a word with the same letter `b` at
`i` and at `j` to a vector killed by `a - q` if `b` is positive and by `a + q⁻¹` if `b` is
negative. -/
theorem smul_signedChecked_single_eq_zero_of_apply_eq {x : TypeAHeckeAlgebra R q n} {a : R}
    {i j : Fin n} (hij : i < j)
    (hx : ∀ l : Fin (n - 1), i ≤ BraidGroup.strand l → BraidGroup.strandSucc l ≤ j →
      x * T q l = a • x)
    {w : Fin n → ι} (hw : w i = w j) :
    (a - if pos (w i) then (q : R) else -↑q⁻¹) • signedChecked pos q x (single w 1) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = i + d + 1 := ⟨j - i - 1, by rw [Fin.lt_def] at hij; omega⟩
  clear hij
  induction d generalizing i w with
  | zero =>
    let l : Fin (n - 1) := ⟨i, by omega⟩
    have hl : BraidGroup.strand l = i := Fin.ext (BraidGroup.val_strand l)
    have hl' : BraidGroup.strandSucc l = j := Fin.ext (by simp [l]; omega)
    have h := smul_signedChecked_single_eq_zero_of_eq pos (hx l hl.ge hl'.le) (w := w)
      (by rw [hl, hl', hw])
    rwa [hl] at h
  | succ d ih =>
    let l : Fin (n - 1) := ⟨i, by omega⟩
    have hl : BraidGroup.strand l = i := Fin.ext (BraidGroup.val_strand l)
    have hl' : ((BraidGroup.strandSucc l : Fin n) : ℕ) = i + 1 := BraidGroup.val_strandSucc l
    have hxl := hx l hl.ge (by rw [Fin.le_def]; omega)
    by_cases hw' : w (BraidGroup.strand l) = w (BraidGroup.strandSucc l)
    · have h := smul_signedChecked_single_eq_zero_of_eq pos hxl hw'
      rwa [hl] at h
    · -- Exchange the letters at `i` and `i + 1`; the repeated letter moves to `i + 1`.
      set w' := w ∘ Equiv.swap (BraidGroup.strand l) (BraidGroup.strandSucc l)
      have h1 : w' (BraidGroup.strandSucc l) = w i := by
        simp [w', hl]
      have hne : w' (BraidGroup.strand l) ≠ w' (BraidGroup.strandSucc l) := by
        simpa [w'] using Ne.symm hw'
      have key := ih (i := BraidGroup.strandSucc l) (w := w')
        (fun l' h₁ h₂ ↦ hx l' (le_trans (by rw [Fin.le_def]; omega) h₁) h₂)
        (by
          rw [h1, hw]
          simp only [w', Function.comp_apply]
          have hjl : j ≠ BraidGroup.strand l := Fin.ne_of_val_ne (by
            rw [hl]
            omega)
          have hjl' : j ≠ BraidGroup.strandSucc l := Fin.ne_of_val_ne (by omega)
          rw [Equiv.swap_apply_of_ne_of_ne hjl hjl'])
        (by omega)
      rw [h1] at key
      obtain ⟨c, hc⟩ := exists_signedChecked_single_eq_smul pos hxl hne
      have hww : w' ∘ Equiv.swap (BraidGroup.strand l) (BraidGroup.strandSucc l) = w := by
        funext p
        simp [w']
      rw [hww] at hc
      rw [hc, smul_comm, key, smul_zero]

/-- **Absorbing elements vanish on short alphabets.** If `x * T_l = a • x` for the first `m`
generators, `m < n`, and `a` differs from the eigenvalue `q` or `-q⁻¹` of every letter by a
nonzerodivisor, then `x` acts by zero on the words in at most `m` letters: every word has a
repeated letter among its first `m + 1` positions. -/
theorem signedChecked_eq_zero_of_card_le [Fintype ι] {x : TypeAHeckeAlgebra R q n} {a : R}
    {m : ℕ} (hm : m < n) (hι : Fintype.card ι ≤ m)
    (hx : ∀ l : Fin (n - 1), (l : ℕ) < m → x * T q l = a • x)
    (ha : ∀ b, a - (if pos b then (q : R) else -↑q⁻¹) ∈ nonZeroDivisors R) :
    signedChecked pos q x = 0 := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  rw [← smul_single_one, map_smul, LinearMap.zero_apply]
  obtain ⟨r₁, r₂, hne, hr⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (m + 1) ↦ w (Fin.castLE hm r)) (by rw [Fintype.card_fin]; omega)
  -- Order the two positions of the repeated letter.
  have key : ∀ {r₁ r₂ : Fin (m + 1)}, r₁ < r₂ → w (Fin.castLE hm r₁) = w (Fin.castLE hm r₂) →
      signedChecked pos q x (single w 1) = 0 := by
    intro r₁ r₂ hlt heq
    have h := smul_signedChecked_single_eq_zero_of_apply_eq pos (x := x) (a := a)
      (i := Fin.castLE hm r₁) (j := Fin.castLE hm r₂) hlt
      (fun l _ h₂ ↦ hx l (by
        rw [Fin.le_def, Fin.val_castLE, BraidGroup.val_strandSucc] at h₂
        omega)) heq
    ext u
    have hu := congrArg (· u) h
    simp only [smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at hu
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (ha _)).mp hu
  rcases lt_or_gt_of_ne hne with h | h
  · rw [key h hr, smul_zero]
  · rw [key h hr.symm, smul_zero]

end

/-- The product density commutes with every element in the signed checked representation. -/
theorem commute_productDensity_signedChecked (p : ι → R) (x : TypeAHeckeAlgebra R q n) :
    Commute (productDensity p) (signedChecked pos q x) := by
  have hx : signedChecked pos q x ∈
      Algebra.adjoin R (Set.range (signedChecked pos q ∘ T (n := n) q)) := by
    rw [Set.range_comp, Algebra.adjoin_image_eq_range _ adjoin_range_T]
    exact AlgHom.mem_range_self _ x
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_
  rintro _ ⟨i, rfl⟩
  simpa using (commute_productDensity_signedCheckedR pos p (q : R) _ _).smul_right _

/-- A map of Hecke algebras and a linear map of word spaces which intertwine the signed checked
representations on every generator intertwine them on every element. -/
theorem signedChecked_comp_eq_of_forall_T {m : ℕ}
    (f : TypeAHeckeAlgebra R q n →ₐ[R] TypeAHeckeAlgebra R q m)
    (L : ((Fin n → ι) →₀ R) →ₗ[R] (Fin m → ι) →₀ R)
    (h : ∀ i, (signedChecked pos q (f (T q i))).comp L = L.comp (signedChecked pos q (T q i)))
    (x : TypeAHeckeAlgebra R q n) :
    (signedChecked pos q (f x)).comp L = L.comp (signedChecked pos q x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun v ↦ by simp [Module.algebraMap_end_apply]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]

/-- The action of an element after adding an uncrossed last strand is its original action with
the last letter held fixed. -/
@[simp]
theorem signedChecked_strandIncl_mapDomain_snoc (x : TypeAHeckeAlgebra R q n) (a : ι)
    (v : (Fin n → ι) →₀ R) :
    signedChecked pos q (strandIncl R q n x) (mapDomain (fun w ↦ Fin.snoc w a) v) =
      mapDomain (fun w ↦ Fin.snoc w a) (signedChecked pos q x v) := by
  set L := lmapDomain R R (fun w : Fin n → ι ↦ (Fin.snoc w a : Fin (n + 1) → ι))
  suffices h : (signedChecked pos q (strandIncl R q n x)).comp L = L.comp (signedChecked pos q x)
    by simpa [L] using LinearMap.congr_fun h v
  refine signedChecked_comp_eq_of_forall_T pos q _ L (fun i ↦ ?_) x
  have hj : BraidGroup.strand (Fin.castLE (by omega) i : Fin (n + 1 - 1)) =
      (BraidGroup.strand i).castSucc := Fin.ext (by simp)
  have hk : BraidGroup.strandSucc (Fin.castLE (by omega) i : Fin (n + 1 - 1)) =
      (BraidGroup.strandSucc i).castSucc := Fin.ext (by simp)
  rw [strandIncl_T, signedChecked_T, signedChecked_T, LinearMap.smul_comp, LinearMap.comp_smul,
    hj, hk, signedCheckedR_comp_lmapDomain_snoc]

/-- Adding an uncrossed last strand preserves the coefficients within each block of words with a
fixed last letter, and has zero coefficients between blocks with different last letters. -/
theorem signedChecked_strandIncl_single_snoc_apply_snoc (x : TypeAHeckeAlgebra R q n)
    (w u : Fin n → ι) (a d : ι) :
    signedChecked pos q (strandIncl R q n x) (single (Fin.snoc w a) 1) (Fin.snoc u d) =
      if a = d then signedChecked pos q x (single w 1) u else 0 := by
  have h := signedChecked_strandIncl_mapDomain_snoc pos q x a (single w 1)
  rw [mapDomain_single] at h
  rw [h]
  by_cases had : a = d
  · subst d
    simp only [↓reduceIte]
    exact mapDomain_apply_of_injective (@Fin.snoc_left_injective _ (fun _ ↦ ι) a) _ _
  · simp only [had, ↓reduceIte]
    apply mapDomain_of_notMem_range
    rintro ⟨v, hv⟩
    apply had
    simpa using congrArg (fun z : Fin (n + 1) → ι ↦ z (Fin.last n)) hv

/-- In the diagonal coefficient of `x * T n`, at a word ending in the letters `w (Fin.last n)` and
`c`, only the colour-preserving part of the last crossing survives. -/
theorem signedChecked_strandIncl_mul_T_last_single_snoc_apply
    (x : TypeAHeckeAlgebra R q (n + 1)) (w : Fin (n + 1) → ι) (c : ι) :
    signedChecked pos q (strandIncl R q (n + 1) x * T q (Fin.last n))
        (single (Fin.snoc w c) 1) (Fin.snoc w c) =
      ((q⁻¹ : Rˣ) : R) * signedChecked pos q x (single w 1) w *
        (if w (Fin.last n) = c then (if pos c then (q : R) ^ 2 else -1)
          else if w (Fin.last n) < c then (q : R) ^ 2 - 1 else 0) := by
  have hj : BraidGroup.strand (Fin.last n : Fin (n + 2 - 1)) = (Fin.last n).castSucc :=
    Fin.ext (by simp)
  have hk : BraidGroup.strandSucc (Fin.last n : Fin (n + 2 - 1)) = Fin.last (n + 1) :=
    Fin.ext (by simp)
  have hswap : Fin.snoc w c ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) =
      Fin.snoc (update w (Fin.last n) c) (w (Fin.last n)) := by
    rw [Equiv.comp_swap_eq_update]
    simp [← Fin.snoc_update, Fin.update_snoc_last]
  simp only [map_mul, mul_apply_eq_comp, signedChecked_T, hj, hk, LinearMap.smul_apply,
    signedCheckedR_single_one, Fin.snoc_castSucc, Fin.snoc_last, hswap]
  rcases lt_trichotomy (w (Fin.last n)) c with h | h | h
  · simp only [h.ne, h, ↓reduceIte, map_sub, map_smul, smul_apply, sub_apply,
      smul_eq_mul, signedChecked_strandIncl_single_snoc_apply_snoc]
    ring
  · subst h
    simp only [↓reduceIte, map_smul, smul_apply, smul_eq_mul,
      signedChecked_strandIncl_single_snoc_apply_snoc]
    ring
  · simp only [h.ne.symm, h.not_gt, ↓reduceIte, map_neg, map_smul, smul_apply,
      neg_apply, smul_eq_mul, signedChecked_strandIncl_single_snoc_apply_snoc]
    ring

section Trace

variable (p : ι → R)

/-- The atomic trace `x ↦ tr (ρ(x) * D)` on the Hecke algebra on `n` strands, where `ρ` is the
signed checked representation and `D` is the product density of the weights `p`. -/
noncomputable def atomicTrace (n : ℕ) : TypeAHeckeAlgebra R q n →ₗ[R] R :=
  LinearMap.trace R ((Fin n → ι) →₀ R) ∘ₗ LinearMap.mulRight R (productDensity p) ∘ₗ
    (signedChecked pos q).toLinearMap

/-- The atomic trace is the trace of the action weighted by the product density. -/
theorem atomicTrace_apply (x : TypeAHeckeAlgebra R q n) :
    atomicTrace pos q p n x =
      LinearMap.trace R ((Fin n → ι) →₀ R) (signedChecked pos q x * productDensity p) :=
  (rfl)

/-- The atomic trace is tracial. -/
theorem atomicTrace_mul_comm (x y : TypeAHeckeAlgebra R q n) :
    atomicTrace pos q p n (x * y) = atomicTrace pos q p n (y * x) := by
  rw [atomicTrace_apply, atomicTrace_apply, map_mul (signedChecked pos q) x y,
    map_mul (signedChecked pos q) y x, mul_assoc,
    ← (commute_productDensity_signedChecked pos q p y).eq, ← mul_assoc,
    LinearMap.trace_mul_comm, mul_assoc]

variable [Fintype ι]

/-- The atomic trace is the sum of the diagonal coefficients times the weights of the words. -/
theorem atomicTrace_eq_sum (x : TypeAHeckeAlgebra R q n) :
    atomicTrace pos q p n x =
      ∑ w : Fin n → ι, signedChecked pos q x (single w 1) w * ∏ i, p (w i) := by
  classical
  rw [atomicTrace_apply, LinearMap.trace_eq_matrix_trace R Finsupp.basisSingleOne]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp,
    Finsupp.coe_basisSingleOne, productDensity_single_one, map_smul]
  simp [mul_comm]

/-- The atomic trace of `1` is the `n`-th power of the total weight. -/
@[simp]
theorem atomicTrace_one : atomicTrace pos q p n 1 = (∑ a, p a) ^ n := by
  classical
  rw [atomicTrace_eq_sum]
  simp only [map_one, one_apply_eq_self, single_eq_same, one_mul]
  rw [← Fintype.prod_sum]
  simp

/-- Adding an uncrossed last strand multiplies the atomic trace by the total weight. -/
@[simp]
theorem atomicTrace_strandIncl (x : TypeAHeckeAlgebra R q n) :
    atomicTrace pos q p (n + 1) (strandIncl R q n x) = atomicTrace pos q p n x * ∑ a, p a := by
  rw [atomicTrace_eq_sum, ← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ι)).sum_comp]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type,
    signedChecked_strandIncl_single_snoc_apply_snoc, ite_true, Fin.prod_univ_castSucc (n := n),
    Fin.snoc_castSucc, Fin.snoc_last]
  rw [atomicTrace_eq_sum, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The right slice of the R-matrix: summing the diagonal coefficient of the last crossing against
the weight of the last letter. -/
private theorem sum_slice (b : ι) :
    (∑ c, (if b = c then (if pos c then (q : R) ^ 2 else -1)
      else if b < c then (q : R) ^ 2 - 1 else 0) * p c) =
      (if pos b then (q : R) ^ 2 else -1) * p b + ((q : R) ^ 2 - 1) * ∑ c with b < c, p c := by
  classical
  have h (c : ι) : (if b = c then (if pos c then (q : R) ^ 2 else -1)
      else if b < c then (q : R) ^ 2 - 1 else 0) * p c =
      (if b = c then (if pos b then (q : R) ^ 2 else -1) * p b else 0) +
        (if b < c then ((q : R) ^ 2 - 1) * p c else 0) := by
    rcases lt_trichotomy b c with hbc | rfl | hbc
    · simp [hbc.ne, hbc]
    · simp
    · simp [hbc.ne', hbc.not_gt]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]

/-- **The Markov rule for the atomic trace.** If the right slice
`(if pos b then q ^ 2 else -1) * p b + (q ^ 2 - 1) * ∑ (c > b), p c` equals `q * z` for every
letter `b`, then multiplying by the generator `T n` that adds the new last strand multiplies the
atomic trace by `z`. -/
theorem atomicTrace_strandIncl_mul_T_last {z : R}
    (hz : ∀ b, (if pos b then (q : R) ^ 2 else -1) * p b +
      ((q : R) ^ 2 - 1) * ∑ c with b < c, p c = q * z) (x : TypeAHeckeAlgebra R q (n + 1)) :
    atomicTrace pos q p (n + 2) (strandIncl R q (n + 1) x * T q (Fin.last n)) =
      z * atomicTrace pos q p (n + 1) x := by
  rw [atomicTrace_eq_sum, ← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι)).sum_comp]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type,
    signedChecked_strandIncl_mul_T_last_single_snoc_apply,
    Fin.prod_univ_castSucc (n := n + 1), Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.sum_comm, atomicTrace_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hs := (sum_slice pos q p (w (Fin.last n))).trans (hz _)
  have hq : ((q⁻¹ : Rˣ) : R) * q = 1 := Units.inv_mul q
  calc _ = ((q⁻¹ : Rˣ) : R) * signedChecked pos q x (single w 1) w * (∏ i, p (w i)) *
        ∑ c, (if w (Fin.last n) = c then (if pos c then (q : R) ^ 2 else -1)
          else if w (Fin.last n) < c then (q : R) ^ 2 - 1 else 0) * p c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
    _ = _ := by
        rw [hs]
        linear_combination (z * signedChecked pos q x (single w 1) w * ∏ i, p (w i)) * hq

/-- **The atomic trace is the Ocneanu trace.** If the weights sum to `1` and the right slice
`(if pos b then q ^ 2 else -1) * p b + (q ^ 2 - 1) * ∑ (c > b), p c` equals `q * z` for every
letter `b`, then on the Hecke algebra on any number of strands the atomic trace is the Ocneanu
trace with parameter `z`, along the embedding into the infinite type-A Hecke algebra. -/
theorem atomicTrace_eq_ocneanuTrace {z : R} (hp : ∑ a, p a = 1)
    (hz : ∀ b, (if pos b then (q : R) ^ 2 else -1) * p b +
      ((q : R) ^ 2 - 1) * ∑ c with b < c, p c = q * z) (x : TypeAHeckeAlgebra R q n) :
    atomicTrace pos q p n x =
      InfiniteTypeAHeckeAlgebra.ocneanuTrace R q z (toInfinite R q n x) :=
  eq_ocneanuTrace_toInfinite (atomicTrace pos q p) (by simp)
    (fun _ _ ↦ by rw [atomicTrace_strandIncl, hp, mul_one]) (fun _ ↦ atomicTrace_mul_comm pos q p)
    (fun _ ↦ atomicTrace_strandIncl_mul_T_last pos q p hz) n x

end Trace

/-- **A geometric atomic model.** On `r + 1` positive letters with weights `c * Q ^ a`,
`Q = q ^ 2`, normalized by `c * [r + 1]_Q = 1`, the atomic trace is the Ocneanu trace with
parameter `z = c * q ^ (2 * r + 1)`. -/
theorem atomicTrace_geometric_eq {r : ℕ} {c : R}
    (hc : c * ∑ a ∈ Finset.range (r + 1), ((q : R) ^ 2) ^ a = 1)
    (x : TypeAHeckeAlgebra R q n) :
    atomicTrace (fun _ : Fin (r + 1) ↦ True) q (fun a ↦ c * ((q : R) ^ 2) ^ (a : ℕ)) n x =
      InfiniteTypeAHeckeAlgebra.ocneanuTrace R q (c * (q : R) ^ (2 * r + 1))
        (toInfinite R q n x) := by
  refine atomicTrace_eq_ocneanuTrace _ q _ ?_ (fun b ↦ ?_) x
  · rw [← Finset.mul_sum, ← hc, Fin.sum_univ_eq_sum_range (fun a ↦ ((q : R) ^ 2) ^ a)]
  · -- The letters after `b` carry the geometric weights `Q ^ a`, `b < a ≤ r`.
    have hI : ∑ a : Fin (r + 1) with b < a, c * ((q : R) ^ 2) ^ (a : ℕ) =
        c * ∑ a ∈ Finset.Ico ((b : ℕ) + 1) (r + 1), ((q : R) ^ 2) ^ a := by
      rw [← Finset.mul_sum, Finset.sum_filter]
      congr 1
      simp only [Fin.lt_def]
      refine (Fin.sum_univ_eq_sum_range
        (fun a ↦ if (b : ℕ) < a then ((q : R) ^ 2) ^ a else 0) (r + 1)).trans ?_
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hg := geom_sum_Ico_mul ((q : R) ^ 2) (show (b : ℕ) + 1 ≤ r + 1 by omega)
    simp only [↓reduceIte, hI]
    linear_combination c * hg

/-- **A negative geometric atomic model.** On `r + 1` negative letters with weights
`c * Q ^ (r - a)`, `Q = q ^ 2`, normalized by `c * [r + 1]_Q = 1`, the atomic trace is the
Ocneanu trace with parameter `z = -(c * q⁻¹)`. For a single letter this is the sign character
`z = -q⁻¹`. -/
theorem atomicTrace_negGeometric_eq {r : ℕ} {c : R}
    (hc : c * ∑ a ∈ Finset.range (r + 1), ((q : R) ^ 2) ^ a = 1)
    (x : TypeAHeckeAlgebra R q n) :
    atomicTrace (fun _ : Fin (r + 1) ↦ False) q (fun a ↦ c * ((q : R) ^ 2) ^ (a.rev : ℕ)) n x =
      InfiniteTypeAHeckeAlgebra.ocneanuTrace R q (-(c * ↑q⁻¹)) (toInfinite R q n x) := by
  refine atomicTrace_eq_ocneanuTrace _ q _ ?_ (fun b ↦ ?_) x
  · -- Reindexing by `Fin.rev` turns the weights into the increasing geometric weights `Q ^ a`.
    rw [← Finset.mul_sum, ← hc, ← Fin.sum_univ_eq_sum_range (fun a ↦ ((q : R) ^ 2) ^ a)]
    exact congrArg (c * ·) (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl)
  · -- The letters after `b` carry the geometric weights `Q ^ j`, `j < r - b`.
    have hI : ∑ a : Fin (r + 1) with b < a, c * ((q : R) ^ 2) ^ (a.rev : ℕ) =
        c * ∑ j ∈ Finset.range (b.rev : ℕ), ((q : R) ^ 2) ^ j := by
      rw [← Finset.mul_sum]
      congr 1
      have h : ∑ a : Fin (r + 1) with b < a, ((q : R) ^ 2) ^ (a.rev : ℕ) =
          ∑ a : Fin (r + 1) with a < b.rev, ((q : R) ^ 2) ^ (a : ℕ) :=
        Finset.sum_nbij' Fin.rev Fin.rev (by simp [Fin.lt_rev_iff]) (by simp [Fin.lt_rev_iff])
          (by simp) (by simp) (by simp)
      rw [h, Finset.sum_filter]
      refine (Fin.sum_univ_eq_sum_range
        (fun a ↦ if a < (b.rev : ℕ) then ((q : R) ^ 2) ^ a else 0) (r + 1)).trans ?_
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hg := geom_sum_mul ((q : R) ^ 2) (b.rev : ℕ)
    have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
    simp only [↓reduceIte, hI]
    linear_combination c * hg + c * hq

end TypeAHeckeAlgebra

end TauCeti
