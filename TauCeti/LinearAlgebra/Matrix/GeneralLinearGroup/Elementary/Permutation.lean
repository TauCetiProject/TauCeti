/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.Data.Fin.Basic

/-!
# Permutation matrices in the elementary subgroup

Over a possibly noncommutative ring `A`, the signed Weyl word
`nᵢⱼ = eᵢⱼ(1) eⱼᵢ(-1) eᵢⱼ(1)` is a product of three elementary matrices. It is the permutation
matrix of the transposition of `i` and `j` with one row negated
(`TauCeti.transvectionWeylElement_eq_diagGL_mul_permutationGL`), and the product of two such words
can cancel the signs: the permutation matrix of the three-cycle `(i j) (i k)` is `nᵢⱼ nₖᵢ`
(`TauCeti.permutationGL_swap_mul_swap_same_eq_transvectionWeylElement_mul`). Since the
three-cycles generate the alternating group, **every even permutation matrix is elementary**, over
every ring.

The parity condition cannot be dropped in general: over a commutative ring the determinant of the
permutation matrix of `σ` is the sign of `σ`, and elementary matrices have determinant one, so
when `-1 ≠ 1` the permutation matrix of `σ` is elementary exactly when `σ` is even. When
`-1 = 1`, as over `𝔽₂`, the signed Weyl word is itself the permutation matrix of a
transposition, and every permutation matrix is elementary.

Even permutation matrices let one move elementary matrices and blocks between coordinates by
conjugation inside the elementary subgroup, without leaving it. For a cycle of even length a sign
is needed: the **signed cyclic permutation matrix** of size `m + 1` sends the first standard basis
vector to the last one and the `(k + 1)`-st to minus the `k`-th. It is elementary by induction on
`m`: multiplied on the right by `n₀₁`, the one of size `m + 2` becomes the one of size `m + 1`
placed on the last `m + 1` coordinates. Conjugation by it moves the upper left `m × m` block of a
matrix to the lower right.

All permutation matrices together conjugate the root subgroups `{1 + a Eᵢⱼ}` to each other, so a
normal subgroup of `GLₙ` that contains one of them contains the elementary subgroup.

## Main definitions

* `TauCeti.signedCycleGL m`: the signed cyclic permutation matrix of size `m + 1`.

## Main results

* `TauCeti.transvectionWeylElement_mem_elementarySubgroup`: the signed Weyl word is elementary.
* `TauCeti.permutationGL_mem_elementarySubgroup`: the permutation matrix of an even permutation
  is elementary.
* `TauCeti.permutationGL_mem_elementarySubgroup_of_neg_one_eq_one`: if `-1 = 1` in `A`, every
  permutation matrix is elementary.
* `TauCeti.permutationGL_mem_elementarySubgroup_iff`: over a commutative ring in which
  `-1 ≠ 1`, a permutation matrix is elementary exactly when the permutation is even.
* `TauCeti.elementarySubgroup_le_of_normal_of_transvectionUnit_mem`: a normal subgroup containing
  one root subgroup contains the elementary matrices.
* `TauCeti.coe_signedCycleGL_apply`, `TauCeti.coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply`:
  the entries of the signed cyclic permutation matrix and of its conjugates.
* `TauCeti.signedCycleGL_inv_mul_transvectionUnit_mul_signedCycleGL`: conjugation by the signed
  cyclic permutation matrix moves the lower left elementary matrix `e_{m,0}(t)` to `e_{0,1}(-t)`.
* `TauCeti.signedCycleGL_zero`, `TauCeti.signedCycleGL_succ_mul_transvectionWeylElement`,
  `TauCeti.signedCycleGL_mem_elementarySubgroup`: the recursion for the signed cyclic permutation
  matrix, and hence that it is elementary.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, 1.2.1, where the signed Weyl word and the elementary
  even permutation matrices appear.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §9,
  where `wᵢⱼ(u) = xᵢⱼ(u) xⱼᵢ(-u⁻¹) xᵢⱼ(u)` is the Steinberg-group lift of the signed Weyl word.
-/

public section

open Matrix Equiv

namespace TauCeti

variable {n : Type*} [DecidableEq n] [Fintype n]

section Ring

variable {A : Type*} [Ring A]

/-- The signed Weyl word `eᵢⱼ(1) eⱼᵢ(-1) eᵢⱼ(1)` is elementary. -/
theorem transvectionWeylElement_mem_elementarySubgroup {i j : n} (hij : i ≠ j) :
    transvectionWeylElement (A := A) hij ∈ elementarySubgroup n A := by
  rw [transvectionWeylElement_def]
  exact mul_mem (mul_mem (transvectionUnit_mem_elementarySubgroup hij 1)
    (transvectionUnit_mem_elementarySubgroup hij.symm (-1)))
    (transvectionUnit_mem_elementarySubgroup hij 1)

/-- **Even permutation matrices are elementary.** Over every ring, the permutation matrix of an
even permutation is a product of elementary matrices. -/
theorem permutationGL_mem_elementarySubgroup {σ : Perm n} (hσ : σ ∈ alternatingGroup n) :
    permutationGL σ ∈ elementarySubgroup n A := by
  rw [← Perm.closure_three_cycles_eq_alternating] at hσ
  refine (Subgroup.closure_le ((elementarySubgroup n A).comap permutationGL)).2 ?_ hσ
  intro g hg
  -- A three-cycle `g` moving `a` is `(g a, a) (g a, g (g a))`.
  obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 (mt Perm.supportFinset_eq_empty_iff.1 hg.ne_one)
  have hga : g a ≠ a := Perm.mem_supportFinset_iff.1 ha
  have hgga : g a ≠ g (g a) := fun h ↦ hga (g.injective h).symm
  rw [SetLike.mem_coe, Subgroup.mem_comap, hg.eq_swap_mul_swap_iff_mem_supportFinset.2 ha,
    Equiv.swap_comm a, permutationGL_swap_mul_swap_same_eq_transvectionWeylElement_mul hga hgga]
  exact mul_mem (transvectionWeylElement_mem_elementarySubgroup hga)
    (transvectionWeylElement_mem_elementarySubgroup hgga.symm)

/-- If `-1 = 1` in `A`, as over `𝔽₂`, every permutation matrix is elementary: the signed Weyl word
is then the permutation matrix of a transposition. -/
theorem permutationGL_mem_elementarySubgroup_of_neg_one_eq_one (h : (-1 : A) = 1)
    (σ : Perm n) : permutationGL σ ∈ elementarySubgroup n A := by
  have hu : (-1 : Aˣ) = 1 := Units.ext h
  refine (Subgroup.closure_le ((elementarySubgroup n A).comap permutationGL)).2 ?_
    (Perm.closure_isSwap (α := n) ▸ Subgroup.mem_top σ)
  rintro _ ⟨i, j, hij, rfl⟩
  have hw := transvectionWeylElement_eq_diagGL_mul_permutationGL (A := A) hij
  rw [hu, Pi.mulSingle_one, map_one, one_mul] at hw
  rw [SetLike.mem_coe, Subgroup.mem_comap, ← hw]
  exact transvectionWeylElement_mem_elementarySubgroup hij

/-- A normal subgroup of `GLₙ` over a ring that contains the elementary matrices `1 + a Eᵢⱼ` for one
pair of indices `i ≠ j` contains the elementary subgroup. -/
theorem elementarySubgroup_le_of_normal_of_transvectionUnit_mem {N : Subgroup (GL n A)}
    [N.Normal] {i j : n} (hij : i ≠ j) (hN : ∀ a : A, transvectionUnit hij a ∈ N) :
    elementarySubgroup n A ≤ N := by
  refine elementarySubgroup_le_iff.2 fun k l hkl a ↦ ?_
  -- The permutation matrices permute the pairs of distinct indices transitively.
  obtain ⟨σ, hi, hj⟩ := MulAction.is_two_pretransitive_iff.1
    (Equiv.Perm.isMultiplyPretransitive n 2) hkl hij
  obtain rfl : σ.symm i = k := by simp [← hi]
  obtain rfl : σ.symm j = l := by simp [← hj]
  rw [← permutationGL_inv_mul_transvectionUnit_mul_permutationGL σ hij]
  simpa using ‹N.Normal›.conj_mem _ (hN a) (permutationGL σ)⁻¹

end Ring

/-! ## The signed cyclic permutation matrix -/

section SignedCycle

variable {A : Type*} [Ring A]

/-- The **signed cyclic permutation matrix** of size `m + 1`: it sends the first standard basis
vector to the last one and, for `k < m`, the `(k + 1)`-st to minus the `k`-th. It is the
permutation matrix of `(finRotate (m + 1)).symm`, which sends `c` to `c - 1`, with every row but
the last negated. Conjugation by it moves the upper left `m × m` block of a matrix to the lower
right (`TauCeti.coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply`), and it is elementary
(`TauCeti.signedCycleGL_mem_elementarySubgroup`). -/
def signedCycleGL (m : ℕ) : GL (Fin (m + 1)) A :=
  GeneralLinearGroup.diagonal (fun c ↦ if c = Fin.last m then 1 else -1) *
      permutationGL (finRotate (m + 1)).symm

/-- The entries of the signed cyclic permutation matrix: the only nonzero entry of the `c`-th
column lies in the row `c - 1`; it is `1` in the first column and `-1` in the others. -/
theorem coe_signedCycleGL_apply (m : ℕ) (a c : Fin (m + 1)) :
    (signedCycleGL (A := A) m : Matrix (Fin (m + 1)) (Fin (m + 1)) A) a c =
      if a = c - 1 then (if c = 0 then 1 else -1) else 0 := by
  rw [signedCycleGL, coe_mul_permutationGL_apply, GeneralLinearGroup.coe_diagonal_apply_apply,
      finRotate_symm_apply]
  by_cases h : a = c - 1
  · subst h
    simp only [↓reduceIte, sub_eq_iff_eq_add, Fin.last_add_one]
    split_ifs <;> simp
  · simp only [h, ↓reduceIte]

/-- Conjugation by the signed cyclic permutation matrix shifts both indices down by one, up to
sign: the `(i, j)` entry of `(signedCycleGL m)⁻¹ * g * signedCycleGL m` is `g (i - 1) (j - 1)`,
negated when exactly one of `i` and `j` is `0`. Since `(k + 1) - 1 = k` for `k < m`, the lower
right `m × m` block of the conjugate is the upper left block of `g`. -/
theorem coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply (m : ℕ) (g : GL (Fin (m + 1)) A)
    (i j : Fin (m + 1)) :
    (((signedCycleGL m)⁻¹ * g * signedCycleGL m : GL (Fin (m + 1)) A) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) A) i j =
      (if i = 0 then 1 else -1) * (g : Matrix (Fin (m + 1)) (Fin (m + 1)) A) (i - 1) (j - 1) *
        (if j = 0 then 1 else -1) := by
  have h : (signedCycleGL m)⁻¹ * g * signedCycleGL m =
      (permutationGL (finRotate (m + 1)).symm)⁻¹ *
        ((GeneralLinearGroup.diagonal fun c ↦ if c = Fin.last m then 1 else -1)⁻¹ * g *
          GeneralLinearGroup.diagonal fun c ↦ if c = Fin.last m then 1 else -1) *
        permutationGL (k := A) (finRotate (m + 1)).symm := by
    simp only [signedCycleGL, _root_.mul_inv_rev, mul_assoc]
  rw [h, coe_permutationGL_inv_mul_mul_permutationGL_apply, diagGL_inv_mul_mul_apply]
  simp only [finRotate_symm_apply, sub_eq_iff_eq_add, Fin.last_add_one]
  split_ifs <;> simp

/-- The conjugation `x ↦ σ⁻¹ x σ` by the signed cyclic permutation matrix `σ` moves the lower left
elementary matrix `e_{m,0}(t)` to `e_{0,1}(-t)`: the diagonal factor of `σ` rescales `t` by
`1⁻¹ · t · (-1)`, and its permutation factor moves the indices `(m, 0)` to `(0, 1)`. -/
theorem signedCycleGL_inv_mul_transvectionUnit_mul_signedCycleGL (m : ℕ) [NeZero m] (t : A) :
    (signedCycleGL m)⁻¹ * transvectionUnit Fin.last_pos'.ne' t * signedCycleGL m =
      transvectionUnit (Fin.succ_ne_zero (0 : Fin m)).symm (-t) := by
  rw [signedCycleGL, diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul,
    transvectionUnit_congr _ (Fin.succ_ne_zero (0 : Fin m)).symm (by simp) (by simp)]
  simp [(Fin.last_pos' (n := m)).ne]

/-- The recursion for the signed cyclic permutation matrix: multiplied on the right by the signed
Weyl word `n₀₁`, the one of size `m + 2` becomes `diag(1, signedCycleGL m)`, the one of size
`m + 1` placed on the last `m + 1` coordinates. -/
theorem signedCycleGL_succ_mul_transvectionWeylElement (m : ℕ) :
    signedCycleGL (m + 1) * transvectionWeylElement (A := A) (Fin.zero_ne_one (n := m)) =
      (Fin.succEmb (m + 1)).extendGL A (signedCycleGL m) := by
  rw [transvectionWeylElement_eq_diagGL_mul_permutationGL, ← mul_assoc]
  have h0 : (0 : Fin (m + 2)) ∉ Set.range (Fin.succEmb (m + 1)) := by
    rintro ⟨i, hi⟩
    rw [Fin.coe_succEmb] at hi
    exact Fin.succ_ne_zero i hi
  have hE (i j : Fin (m + 1)) : ((Fin.succEmb (m + 1)).extendGL A (signedCycleGL m) :
      Matrix (Fin (m + 2)) (Fin (m + 2)) A) i.succ j.succ =
        (signedCycleGL (A := A) m : Matrix (Fin (m + 1)) (Fin (m + 1)) A) i j := by
    simpa only [Fin.coe_succEmb] using
      Function.Embedding.coe_extendGL_apply_apply (e := Fin.succEmb (m + 1)) _ i j
  ext a b
  rw [coe_mul_permutationGL_apply, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
      mul_diagonal, coe_signedCycleGL_apply]
  induction b using Fin.cases with
  | zero =>
    rw [Function.Embedding.coe_extendGL_apply_of_notMem_right _ _ h0]
    induction a using Fin.cases <;> simp
  | succ b =>
    induction b using Fin.cases with
    | zero =>
      induction a using Fin.cases with
      | zero =>
        rw [Function.Embedding.coe_extendGL_apply_of_notMem_left _ h0,
          Matrix.one_apply_ne (Fin.succ_ne_zero (0 : Fin (m + 1))).symm]
        simp
      | succ a =>
        rw [hE, coe_signedCycleGL_apply]
        simp [Fin.neg_one_eq_last]
    | succ j =>
      have h0' : (j.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h1 : (j.succ.succ : Fin (m + 2)) ≠ 1 :=
        fun h ↦ Fin.succ_ne_zero j (Fin.succ_injective _ h)
      induction a using Fin.cases with
      | zero =>
        rw [Function.Embedding.coe_extendGL_apply_of_notMem_left _ h0]
        simp [Equiv.swap_apply_of_ne_of_ne h0' h1, h1,
          (Fin.succ_ne_zero _).symm]
      | succ a =>
        rw [hE, coe_signedCycleGL_apply]
        simp [Equiv.swap_apply_of_ne_of_ne h0' h1, h1]

/-- The signed cyclic permutation matrix of size one is the identity. -/
@[simp]
theorem signedCycleGL_zero : signedCycleGL (A := A) 0 = 1 := by
  ext a b
  obtain rfl : a = 0 := Fin.fin_one_eq_zero a
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  rw [coe_signedCycleGL_apply]
  simp

/-- **The signed cyclic permutation matrix is elementary.** -/
theorem signedCycleGL_mem_elementarySubgroup (m : ℕ) :
    signedCycleGL m ∈ elementarySubgroup (Fin (m + 1)) A := by
  induction m with
  | zero =>
    rw [signedCycleGL_zero]
    exact one_mem _
  | succ m ih =>
    rw [eq_mul_inv_of_mul_eq (signedCycleGL_succ_mul_transvectionWeylElement m)]
    exact mul_mem (Function.Embedding.map_extendGL_elementarySubgroup_le _ A ⟨_, ih, rfl⟩)
      (inv_mem (transvectionWeylElement_mem_elementarySubgroup _))

end SignedCycle

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring in which `-1 ≠ 1`, the permutation matrix of `σ` is elementary
exactly when `σ` is even: elementary matrices have determinant one, and the determinant of a
permutation matrix is the sign of the permutation. -/
theorem permutationGL_mem_elementarySubgroup_iff (h : (-1 : R) ≠ 1) {σ : Perm n} :
    permutationGL σ ∈ elementarySubgroup n R ↔ σ ∈ alternatingGroup n := by
  refine ⟨fun hσ ↦ ?_, permutationGL_mem_elementarySubgroup⟩
  have hdet : GeneralLinearGroup.det (permutationGL (k := R) σ) = 1 :=
    elementarySubgroup_le_ker_det hσ
  rw [det_permutationGL] at hdet
  rw [Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
  · exact hs
  · rw [hs] at hdet
    exact absurd (congrArg Units.val hdet) (by simpa using h)

end CommRing

end TauCeti
