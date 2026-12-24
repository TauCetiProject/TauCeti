/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.OrientedRel
public import TauCeti.RingTheory.StableRange.Relative
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Standard forms of matrices congruent to the identity

Let `A` be a commutative ring, `I` an ideal of `A` and `n ≥ 1`. Following Bass, Milnor and
Serre, a **standard form** at level `I` of `g ∈ GL (n + 1) A` is a factorization
`g = L(a, y) e_{n,0}(t) R(b, p)` into a left corner matrix `L(a, y) = [[a, y], [0, 1]]`, the lower
left elementary matrix `e_{n,0}(t)` and a right corner matrix `R(b, p) = [[1, p], [0, b]]`, with
`a, b ∈ GL n A` congruent to the identity modulo `I` and the entries of `y`, `t` and `p` in `I`.
The parameter `t` is the lower left entry of `g`; the other data are not determined by `g`.

The value of a standard form under a monoid homomorphism `κ : GL_n(A, I) → C` is `κ(a) κ(b)`,
in this order. Two standard forms of the same matrix have the same value as soon as `κ` takes
equal values at matrices in oriented relation `Rel I t` at the first index with `t ∈ I` and is
invariant under conjugation by elementary matrices. Indeed, comparing two forms gives an identity
`L(α, z) e_{n,0}(t) = e_{n,0}(t) R(β, q)`, which puts `α` in oriented relation with the conjugate
of `β` by the elementary signed cyclic permutation matrix `TauCeti.signedCycleGL`; this
conjugation shifts the indices of `β` cyclically by one.

Every matrix congruent to the identity modulo `I` has a standard form when `A` has stable range
at most `n` and every unimodular column of length `n` congruent to the first standard column is
the first column of a matrix of `GL_n(A, I)`: shorten the first column of the matrix with
coefficients in `I`, then complete the shortened column. For `n = 2` the completion exists over
every commutative ring, so stable range at most two suffices.

Choosing a standard form gives the value function `Ideal.standardFormValue`, defined on all of
`GL (n + 1) A`, with value `1` at the matrices without a standard form.

## Main definitions

* `Ideal.StandardForm I g`: the standard forms of `g` at level `I`.
* `Ideal.StandardForm.map f h s`: the image of a standard form under a ring homomorphism.
* `Ideal.StandardForm.value κ s`: the value `κ(a) κ(b)` of a standard form `s`.
* `Ideal.standardFormValue I κ g`: the value of a chosen standard form of `g`.

## Main results

* `Ideal.StandardForm.apply_last_zero`: the parameter `t` is the lower left entry, and
  `Ideal.StandardForm.apply_castSucc_zero`: the rest of the first column is `a e₀ + y t`.
* `Ideal.StandardForm.value_eq_value`: any two standard forms of a matrix have the same value.
* `Ideal.map_eq_one_of_coe_eq_leftCornerGL_one`, `Ideal.map_eq_one_of_coe_eq_rightCornerGL_one`: a
  homomorphism that kills the elementary matrices at level `I` kills the corner matrices `L(1, y)`
  and `R(1, p)` at level `I`.
* `TauCeti.HasStableRangeLE.exists_mem_ker_mulVec_single_eq`: under stable range at most `n`, the
  completion hypothesis in rank `n` implies the completion hypothesis in rank `n + 1`.
* `TauCeti.HasStableRangeLE.nonempty_standardForm`: existence of standard forms under the stable
  range and completion hypotheses, `TauCeti.HasStableRangeLE.nonempty_standardForm_succ`: the same
  one rank higher, and `TauCeti.HasStableRangeLE.nonempty_standardForm_fin_three`: existence in
  `GL 3` over a ring of stable range at most two.
* `Ideal.standardFormValue_eq_value`, `Ideal.standardFormValue_one`,
  `Ideal.standardFormValue_leftCornerGL`, `Ideal.standardFormValue_rightCornerGL`: under the
  hypotheses of `Ideal.StandardForm.value_eq_value`, the value function is computed by any
  standard form, is `1` at the identity and restricts to `κ` on both corners.
* `Ideal.standardFormValue_leftCornerGL_mul`, `Ideal.standardFormValue_mul_rightCornerGL`: under
  the hypotheses of `Ideal.StandardForm.value_eq_value`, covariance under left corner matrices on
  the left and right corner matrices on the right.
* `Ideal.standardFormValue_comp`, `Ideal.standardFormValue_ofLE`, `Ideal.standardFormValue_map`:
  naturality under postcomposition and, under the hypotheses of
  `Ideal.StandardForm.value_eq_value` at the target, under enlarging the ideal and under base
  change.
* `Ideal.standardFormValue_mem_mrange`, `Ideal.standardFormValue_mem_range`: the value function
  lands in the image of `κ`.
* `Ideal.nonempty_standardForm_leftCornerGL_mul_iff`,
  `Ideal.nonempty_standardForm_mul_rightCornerGL_iff`: multiplying by a corner matrix at level `I`
  preserves and reflects the existence of a standard form.

## Implementation notes

The lemmas on `Ideal.standardFormValue` that assume the hypotheses of
`Ideal.StandardForm.value_eq_value` are not simp lemmas: these hypotheses quantify over
`GL_n(A, I)` and are not in simp normal form, so the default discharger of `simp` cannot prove
them, even when they are passed to `simp` as facts. Rewrite with these lemmas instead.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §8.
-/
public section

open Matrix

variable {A : Type*} [CommRing A]

namespace TauCeti

/-! ## Comparing two standard forms -/

section Compare

variable {m : ℕ} {α β : GL (Fin (m + 1)) A} {z q : Fin (m + 1) → A} {t : A}

/-- The entries of an identity `L(α, z) e_{m+1,0}(t) = e_{m+1,0}(t) R(β, q)`: the row `0`, the
rows `1, …, m` and the last row. -/
private theorem entries_of_leftCornerGL_mul_eq
    (h : leftCornerGL α z * transvectionUnit Fin.last_pos'.ne' t =
      transvectionUnit Fin.last_pos'.ne' t * rightCornerGL β q) :
    (α 0 0 + z 0 * t = 1 ∧ z 0 = q (Fin.last m) ∧ ∀ l : Fin m, α 0 l.succ = q l.castSucc) ∧
      (∀ k : Fin m, α k.succ 0 + z k.succ * t = 0 ∧ z k.succ = β k.castSucc (Fin.last m) ∧
        ∀ l : Fin m, α k.succ l.succ = β k.castSucc l.castSucc) ∧
      1 = β (Fin.last m) (Fin.last m) + t * q (Fin.last m) ∧
      ∀ l : Fin m, 0 = β (Fin.last m) l.castSucc + t * q l.castSucc := by
  -- The left corner is indexed through `castSucc` and the right corner through `succ`, while the
  -- simp normal form of the rows `1, …, m` is `k.castSucc.succ` and that of the last index is
  -- `Fin.last (m + 1)`. So read off the entries of `L(α, z)` in the rows `i.castSucc` for a
  -- variable `i` first, and normalize those of `R(β, q)` at the last index once.
  have e (r c : Fin (m + 2)) :=
    congr((($h : GL (Fin (m + 2)) A) : Matrix (Fin (m + 2)) (Fin (m + 2)) A) r c)
  simp only [coe_mul_transvectionUnit_apply] at e
  have eL (i j : Fin (m + 1)) := e i.castSucc j.castSucc
  have eC (i : Fin (m + 1)) := e i.castSucc (Fin.last _)
  have eR (j : Fin (m + 1)) := e (Fin.last _) j.castSucc
  have eLR := e (Fin.last _) (Fin.last _)
  simp [fun i : Fin (m + 1) ↦ (Fin.castSucc_lt_last i).ne] at eL eC eR eLR
  have hR₁ (i : Fin (m + 1)) := coe_rightCornerGL_succ_succ β q i (Fin.last m)
  have hR₂ (j : Fin (m + 1)) := coe_rightCornerGL_succ_succ β q (Fin.last m) j
  have hR₃ := coe_rightCornerGL_succ_succ β q (Fin.last m) (Fin.last m)
  have hR₄ := coe_rightCornerGL_zero_succ β q (Fin.last m)
  simp only [Fin.succ_last] at hR₁ hR₂ hR₃ hR₄
  refine ⟨⟨?_, ?_, fun l ↦ ?_⟩, fun k ↦ ⟨?_, ?_, fun l ↦ ?_⟩, ?_, fun l ↦ ?_⟩
  · simpa using eL 0 0
  · simpa [hR₄] using eC 0
  · simpa using eL 0 l.succ
  · simpa using eL k.succ 0
  · simpa [hR₁] using eC k.succ
  · simpa using eL k.succ l.succ
  · simpa [hR₃, hR₄] using eLR
  · simpa [hR₂] using eR l.succ

/-- Comparing two standard forms: if `L(α, z) e_{m+1,0}(t) = e_{m+1,0}(t) R(β, q)` and `z 0 ∈ I`,
then `α` is in oriented relation `Rel I t` at the first index with the conjugate of `β` by
`signedCycleGL m`. -/
private theorem orientedRel_signedCycleGL {I : Ideal A}
    (h : leftCornerGL α z * transvectionUnit Fin.last_pos'.ne' t =
      transvectionUnit Fin.last_pos'.ne' t * rightCornerGL β q) (hz : z 0 ∈ I) :
    I.OrientedRel 0 t (α : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
      (((signedCycleGL m)⁻¹ * β * signedCycleGL m : GL (Fin (m + 1)) A) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) A) := by
  obtain ⟨⟨ef, eh, ed⟩, es, eg, ee⟩ := entries_of_leftCornerGL_mul_eq h
  rw [Ideal.orientedRel_iff]
  refine ⟨⟨-z 0, I.neg_mem hz, by linear_combination ef, ?_⟩, fun i hi ↦ ?_, fun j hj ↦ ?_,
    fun i j hi hj ↦ ?_⟩
  · simp only [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply, ↓reduceIte, zero_sub,
      Fin.neg_one_eq_last, one_mul, mul_one, mul_neg]
    linear_combination -eg + t * eh
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    obtain ⟨ec, eb, -⟩ := es k
    simp only [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply, Fin.succ_ne_zero, ↓reduceIte,
      Fin.succ_sub_one_eq_castSucc, zero_sub, Fin.neg_one_eq_last, neg_mul, one_mul, mul_one,
      mul_neg]
    linear_combination ec - t * eb
  · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply, ↓reduceIte, zero_sub,
      Fin.neg_one_eq_last, Fin.succ_sub_one_eq_castSucc, one_mul, Fin.succ_ne_zero, mul_neg,
      mul_one]
    linear_combination ee l - t * ed l
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply, Fin.succ_ne_zero, ↓reduceIte,
      Fin.succ_sub_one_eq_castSucc, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
    linear_combination (es k).2.2 l

end Compare

end TauCeti

/-! ## Killing the corner matrices `L(1, y)` and `R(1, p)` -/

namespace Ideal

open TauCeti

section Corner

variable {C : Type*} [MulOneClass C] {n : ℕ} {I : Ideal A}
  {κ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
  (hkill : ∀ {i j : Fin (n + 1)} (hij : i ≠ j) {c : A}
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker),
      (x : GL (Fin (n + 1)) A) = transvectionUnit hij c → κ x = 1)

include hkill in
/-- If `κ` kills the elementary matrices at level `I`, it kills the values at vectors with entries
in `I` of a homomorphism `U` from the additive group of vectors to `GL_{n+1}(A)` that carries the
vectors with one nonzero entry to elementary matrices. -/
private theorem map_eq_one_of_forall_single
    (U : Multiplicative (Fin n → A) →* GL (Fin (n + 1)) A)
    (hU : ∀ i t, ∃ (k l : Fin (n + 1)) (hkl : k ≠ l),
      U (.ofAdd (Pi.single i t)) = transvectionUnit hkl t)
    {y : Fin n → A} (hy : ∀ i, y i ∈ I)
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = U (.ofAdd y)) : κ x = 1 := by
  suffices h : ∃ x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin (n + 1)) A) = U (.ofAdd y) ∧ κ x' = 1 by
    obtain ⟨x', hx', h⟩ := h
    rwa [Subtype.ext (hx.trans hx'.symm)]
  rw [← Finset.univ_sum_single y]
  refine Finset.sum_induction _ (fun z ↦ ∃ x' : (GeneralLinearGroup.map (n := Fin (n + 1))
    (Ideal.Quotient.mk I)).ker, (x' : GL (Fin (n + 1)) A) = U (.ofAdd z) ∧ κ x' = 1) ?_
    ⟨1, by simp⟩ fun i _ ↦ ?_
  · rintro z z' ⟨x₁, h₁, h₁'⟩ ⟨x₂, h₂, h₂'⟩
    exact ⟨x₁ * x₂, by simp [h₁, h₂], by simp [h₁', h₂']⟩
  · obtain ⟨k, l, hkl, h⟩ := hU i (y i)
    exact ⟨⟨_, transvectionUnit_mem_ker_map_quotientMk hkl (hy i)⟩, h.symm, hkill hkl _ rfl⟩

include hkill in
/-- If `κ` kills the elementary matrices at level `I`, it kills the left corner matrices
`L(1, y) = [[1, y], [0, 1]]` at level `I`: such a matrix is the product of the last-column
elementary matrices `e_{i,n}(yᵢ)`. -/
theorem map_eq_one_of_coe_eq_leftCornerGL_one {y : Fin n → A}
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = leftCornerGL 1 y) : κ x = 1 :=
  map_eq_one_of_forall_single hkill
    { toFun := fun y ↦ leftCornerGL 1 y.toAdd
      map_one' := leftCornerGL_one_zero
      map_mul' := fun y z ↦ by simp [leftCornerGL_mul_leftCornerGL, add_comm] }
    (fun i t ↦ ⟨_, _, Fin.castSucc_ne_last i,
      (transvectionUnit_castSucc_last_eq_leftCornerGL i t).symm⟩)
    ((leftCornerGL_mem_ker_map_quotientMk_iff I 1 y).1 (hx ▸ x.property)).2 x hx

include hkill in
/-- If `κ` kills the elementary matrices at level `I`, it kills the right corner matrices
`R(1, p) = [[1, p], [0, 1]]` at level `I`: such a matrix is the product of the first-row elementary
matrices `e_{0,j+1}(pⱼ)`. -/
theorem map_eq_one_of_coe_eq_rightCornerGL_one {p : Fin n → A}
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = rightCornerGL 1 p) : κ x = 1 :=
  map_eq_one_of_forall_single hkill
    { toFun := fun p ↦ rightCornerGL 1 p.toAdd
      map_one' := rightCornerGL_one_zero
      map_mul' := fun p q ↦ by simp [rightCornerGL_mul_rightCornerGL, add_comm] }
    (fun j t ↦ ⟨_, _, (Fin.succ_ne_zero j).symm,
      (transvectionUnit_zero_succ_eq_rightCornerGL j t).symm⟩)
    ((rightCornerGL_mem_ker_map_quotientMk_iff I 1 p).1 (hx ▸ x.property)).2 x hx

end Corner

end Ideal

/-! ## Standard forms -/

namespace Ideal

open TauCeti

variable {n : ℕ} [NeZero n] (I : Ideal A)

/-- A **standard form** at level `I` of a matrix `g ∈ GL (n + 1) A`: a factorization
`g = L(a, y) e_{n,0}(t) R(b, p)` into the left corner matrix `L(a, y) = [[a, y], [0, 1]]`, the
lower left elementary matrix `e_{n,0}(t)` and the right corner matrix `R(b, p) = [[1, p], [0, b]]`,
where `a, b ∈ GL n A` are congruent to the identity modulo `I` and the entries of `y`, `t` and `p`
lie in `I`. Only `t` is determined by `g`. -/
structure StandardForm (g : GL (Fin (n + 1)) A) where
  /-- The upper left block of the left corner matrix. -/
  a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker
  /-- The last column of the left corner matrix above its last entry. -/
  y : Fin n → A
  /-- The parameter of the lower left elementary matrix. -/
  t : A
  /-- The lower right block of the right corner matrix. -/
  b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker
  /-- The first row of the right corner matrix after its first entry. -/
  p : Fin n → A
  /-- The entries of `y` lie in `I`. -/
  y_mem (i : Fin n) : y i ∈ I
  /-- The parameter `t` lies in `I`. -/
  t_mem : t ∈ I
  /-- The entries of `p` lie in `I`. -/
  p_mem (j : Fin n) : p j ∈ I
  /-- The factorization `g = L(a, y) e_{n,0}(t) R(b, p)`. -/
  mul_eq : leftCornerGL (a : GL (Fin n) A) y * transvectionUnit Fin.last_pos'.ne' t *
    rightCornerGL (b : GL (Fin n) A) p = g

namespace StandardForm

variable {I} {g : GL (Fin (n + 1)) A}

/-- The parameter `t` of a standard form is the lower left entry of the matrix. -/
theorem apply_last_zero (s : I.StandardForm g) :
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) 0 = s.t := by
  have h := coe_leftCornerGL_mul_transvectionUnit_mul_rightCornerGL_last_zero (s.a : GL (Fin n) A)
    s.y Fin.last_pos'.ne' s.t s.b s.p
  rwa [s.mul_eq] at h

/-- Above its last entry, the first column of a matrix with a standard form is `a e₀ + y t`. -/
theorem apply_castSucc_zero (s : I.StandardForm g) (i : Fin n) :
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i.castSucc 0 =
      ((s.a : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) i 0 + s.y i * s.t := by
  have h := coe_mul_rightCornerGL_apply_zero
    ((leftCornerGL (s.a : GL (Fin n) A) s.y * transvectionUnit Fin.last_pos'.ne' s.t :
      GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (s.b : GL (Fin n) A) s.p
    i.castSucc
  rwa [← Units.val_mul, s.mul_eq, coe_leftCornerGL_mul_transvectionUnit_castSucc_zero] at h

/-- Two standard forms of a matrix are equal as soon as their left corner matrices `L(a, y)`
agree: the parameter `t` of both is the lower left entry of the matrix, and then
`R(b, p) = (L(a, y) e_{n,0}(t))⁻¹ g`. -/
@[ext]
theorem ext {s s' : I.StandardForm g} (ha : s.a = s'.a) (hy : s.y = s'.y) : s = s' := by
  have ht : s.t = s'.t := s.apply_last_zero.symm.trans s'.apply_last_zero
  have hR := s.mul_eq.trans s'.mul_eq.symm
  rw [ha, hy, ht, mul_right_inj, rightCornerGL_inj] at hR
  obtain ⟨hb, hp⟩ := hR
  replace hb : s.b = s'.b := Subtype.ext hb
  cases s
  cases s'
  simp only at ha hy ht hb hp
  rw [mk.injEq]
  exact ⟨ha, hy, ht, hb, hp⟩

/-- A matrix with a standard form at level `I` is congruent to the identity modulo `I`. -/
theorem mem_ker (s : I.StandardForm g) :
    g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker := by
  rw [← s.mul_eq]
  exact mul_mem
    ((leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ _ _ _).2
      ⟨s.a.property, s.y_mem, s.t_mem⟩)
    ((rightCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨s.b.property, s.p_mem⟩)

variable (I) in
/-- The standard form `1 = L(1, 0) e_{n,0}(0) R(1, 0)` of the identity matrix. -/
def one : I.StandardForm (1 : GL (Fin (n + 1)) A) where
  a := 1
  y := 0
  t := 0
  b := 1
  p := 0
  y_mem _ := I.zero_mem
  t_mem := I.zero_mem
  p_mem _ := I.zero_mem
  mul_eq := by simp

/-- The standard form `L(a, y) = L(a, y) e_{n,0}(0) R(1, 0)` of a left corner matrix. -/
def leftCorner (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {y : Fin n → A} (hy : ∀ i, y i ∈ I) : I.StandardForm (leftCornerGL (a : GL (Fin n) A) y) where
  a := a
  y := y
  t := 0
  b := 1
  p := 0
  y_mem := hy
  t_mem := I.zero_mem
  p_mem _ := I.zero_mem
  mul_eq := by simp

/-- The standard form `R(b, p) = L(1, 0) e_{n,0}(0) R(b, p)` of a right corner matrix. -/
def rightCorner (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {p : Fin n → A} (hp : ∀ j, p j ∈ I) : I.StandardForm (rightCornerGL (b : GL (Fin n) A) p) where
  a := 1
  y := 0
  t := 0
  b := b
  p := p
  y_mem _ := I.zero_mem
  t_mem := I.zero_mem
  p_mem := hp
  mul_eq := by simp

/-- Multiplying a standard form on the left by a left corner matrix at level `I`:
`L(a', y') L(a, y) e_{n,0}(t) R(b, p) = L(a' a, a' y + y') e_{n,0}(t) R(b, p)`. -/
def leftCornerGLMul (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {y' : Fin n → A} (hy' : ∀ i, y' i ∈ I) (s : I.StandardForm g) :
    I.StandardForm (leftCornerGL (a' : GL (Fin n) A) y' * g) where
  a := a' * s.a
  y := ((a' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ s.y + y'
  t := s.t
  b := s.b
  p := s.p
  y_mem i := by
    rw [Pi.add_apply]
    exact I.add_mem (Matrix.mulVec_apply_mem_left _ s.y_mem i) (hy' i)
  t_mem := s.t_mem
  p_mem := s.p_mem
  mul_eq := by
    conv_rhs => rw [← s.mul_eq]
    simp only [← mul_assoc, leftCornerGL_mul_leftCornerGL, Subgroup.coe_mul]

/-- Multiplying a standard form on the right by a right corner matrix at level `I`:
`L(a, y) e_{n,0}(t) R(b, p) R(b', p') = L(a, y) e_{n,0}(t) R(b b', p' + p b')`. -/
def mulRightCornerGL (s : I.StandardForm g)
    (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {p' : Fin n → A} (hp' : ∀ j, p' j ∈ I) :
    I.StandardForm (g * rightCornerGL (b' : GL (Fin n) A) p') where
  a := s.a
  y := s.y
  t := s.t
  b := s.b * b'
  p := p' + s.p ᵥ* ((b' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
  y_mem := s.y_mem
  t_mem := s.t_mem
  p_mem j := by
    rw [Pi.add_apply]
    exact I.add_mem (hp' j) (Matrix.vecMul_apply_mem_right _ s.p_mem j)
  mul_eq := by
    conv_rhs => rw [← s.mul_eq]
    simp only [mul_assoc, rightCornerGL_mul_rightCornerGL, Subgroup.coe_mul]

/-- A standard form at level `I` is a standard form at every level `J ≥ I`. -/
def ofLE {J : Ideal A} (hIJ : I ≤ J) (s : I.StandardForm g) : J.StandardForm g where
  a := Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ) s.a
  y := s.y
  t := s.t
  b := Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ) s.b
  p := s.p
  y_mem i := hIJ (s.y_mem i)
  t_mem := hIJ s.t_mem
  p_mem j := hIJ (s.p_mem j)
  mul_eq := by simpa only [Subgroup.coe_inclusion] using s.mul_eq

/-- For a ring homomorphism `f : B → A` carrying `J` into `I`, applying `f` to the entries of a
standard form of `g` at level `J` gives a standard form of `f g` at level `I`. -/
def map {B : Type*} [CommRing B] {J : Ideal B} (f : B →+* A) (h : J ≤ I.comap f)
    {g : GL (Fin (n + 1)) B} (s : J.StandardForm g) :
    I.StandardForm (GeneralLinearGroup.map f g) :=
  have hmem (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker) :
      GeneralLinearGroup.map f x ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker :=
    (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).2 fun i j ↦ by
      simpa [Matrix.one_apply, apply_ite f] using
        h ((GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 x.property i j)
  { a := ⟨_, hmem s.a⟩
    y := f ∘ s.y
    t := f s.t
    b := ⟨_, hmem s.b⟩
    p := f ∘ s.p
    y_mem i := h (s.y_mem i)
    t_mem := h s.t_mem
    p_mem j := h (s.p_mem j)
    mul_eq := by
      conv_rhs => rw [← s.mul_eq, map_mul, map_mul, map_transvectionUnit]
      simp only [GeneralLinearGroup.map_eq_unitsMap, ← RingHom.toMonoidHom_eq_coe,
        leftCornerGL_map, rightCornerGL_map] }

/-! ### Fields of the standard forms constructed above -/

/-- The `a`-field of the standard form `one I` of the identity is `1`. -/
@[simp]
theorem one_a : (one (n := n) I).a = 1 := (rfl)

/-- The `y`-field of the standard form `one I` of the identity is `0`. -/
@[simp]
theorem one_y : (one (n := n) I).y = 0 := (rfl)

/-- The `t`-field of the standard form `one I` of the identity is `0`. -/
@[simp]
theorem one_t : (one (n := n) I).t = 0 := (rfl)

/-- The `b`-field of the standard form `one I` of the identity is `1`. -/
@[simp]
theorem one_b : (one (n := n) I).b = 1 := (rfl)

/-- The `p`-field of the standard form `one I` of the identity is `0`. -/
@[simp]
theorem one_p : (one (n := n) I).p = 0 := (rfl)

section LeftCorner

variable (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
  {y : Fin n → A} (hy : ∀ i, y i ∈ I)

/-- The `a`-field of the standard form `leftCorner a hy` of `L(a, y)` is `a`. -/
@[simp]
theorem leftCorner_a : (leftCorner a hy).a = a := (rfl)

/-- The `y`-field of the standard form `leftCorner a hy` of `L(a, y)` is `y`. -/
@[simp]
theorem leftCorner_y : (leftCorner a hy).y = y := (rfl)

/-- The `t`-field of the standard form `leftCorner a hy` of `L(a, y)` is `0`. -/
@[simp]
theorem leftCorner_t : (leftCorner a hy).t = 0 := (rfl)

/-- The `b`-field of the standard form `leftCorner a hy` of `L(a, y)` is `1`. -/
@[simp]
theorem leftCorner_b : (leftCorner a hy).b = 1 := (rfl)

/-- The `p`-field of the standard form `leftCorner a hy` of `L(a, y)` is `0`. -/
@[simp]
theorem leftCorner_p : (leftCorner a hy).p = 0 := (rfl)

end LeftCorner

section RightCorner

variable (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
  {p : Fin n → A} (hp : ∀ j, p j ∈ I)

/-- The `a`-field of the standard form `rightCorner b hp` of `R(b, p)` is `1`. -/
@[simp]
theorem rightCorner_a : (rightCorner b hp).a = 1 := (rfl)

/-- The `y`-field of the standard form `rightCorner b hp` of `R(b, p)` is `0`. -/
@[simp]
theorem rightCorner_y : (rightCorner b hp).y = 0 := (rfl)

/-- The `t`-field of the standard form `rightCorner b hp` of `R(b, p)` is `0`. -/
@[simp]
theorem rightCorner_t : (rightCorner b hp).t = 0 := (rfl)

/-- The `b`-field of the standard form `rightCorner b hp` of `R(b, p)` is `b`. -/
@[simp]
theorem rightCorner_b : (rightCorner b hp).b = b := (rfl)

/-- The `p`-field of the standard form `rightCorner b hp` of `R(b, p)` is `p`. -/
@[simp]
theorem rightCorner_p : (rightCorner b hp).p = p := (rfl)

end RightCorner

section LeftCornerGLMul

variable (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
  {y' : Fin n → A} (hy' : ∀ i, y' i ∈ I) (s : I.StandardForm g)

/-- The `a`-field of `s.leftCornerGLMul a' hy'` is `a' s.a`. -/
@[simp]
theorem leftCornerGLMul_a : (s.leftCornerGLMul a' hy').a = a' * s.a := (rfl)

/-- The `y`-field of `s.leftCornerGLMul a' hy'` is `a' s.y + y'`. -/
@[simp]
theorem leftCornerGLMul_y :
    (s.leftCornerGLMul a' hy').y = ((a' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ s.y + y' :=
  (rfl)

/-- The `t`-field of `s.leftCornerGLMul a' hy'` is `s.t`. -/
@[simp]
theorem leftCornerGLMul_t : (s.leftCornerGLMul a' hy').t = s.t := (rfl)

/-- The `b`-field of `s.leftCornerGLMul a' hy'` is `s.b`. -/
@[simp]
theorem leftCornerGLMul_b : (s.leftCornerGLMul a' hy').b = s.b := (rfl)

/-- The `p`-field of `s.leftCornerGLMul a' hy'` is `s.p`. -/
@[simp]
theorem leftCornerGLMul_p : (s.leftCornerGLMul a' hy').p = s.p := (rfl)

end LeftCornerGLMul

section MulRightCornerGL

variable (s : I.StandardForm g)
  (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
  {p' : Fin n → A} (hp' : ∀ j, p' j ∈ I)

/-- The `a`-field of `s.mulRightCornerGL b' hp'` is `s.a`. -/
@[simp]
theorem mulRightCornerGL_a : (s.mulRightCornerGL b' hp').a = s.a := (rfl)

/-- The `y`-field of `s.mulRightCornerGL b' hp'` is `s.y`. -/
@[simp]
theorem mulRightCornerGL_y : (s.mulRightCornerGL b' hp').y = s.y := (rfl)

/-- The `t`-field of `s.mulRightCornerGL b' hp'` is `s.t`. -/
@[simp]
theorem mulRightCornerGL_t : (s.mulRightCornerGL b' hp').t = s.t := (rfl)

/-- The `b`-field of `s.mulRightCornerGL b' hp'` is `s.b b'`. -/
@[simp]
theorem mulRightCornerGL_b : (s.mulRightCornerGL b' hp').b = s.b * b' := (rfl)

/-- The `p`-field of `s.mulRightCornerGL b' hp'` is `p' + s.p b'`. -/
@[simp]
theorem mulRightCornerGL_p :
    (s.mulRightCornerGL b' hp').p = p' + s.p ᵥ* ((b' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) :=
  (rfl)

end MulRightCornerGL

section OfLE

variable {J : Ideal A} (hIJ : I ≤ J) (s : I.StandardForm g)

/-- The `a`-field of `s.ofLE hIJ` is the image of `s.a` in `GL_n(A, J)`. -/
@[simp]
theorem ofLE_a :
    (s.ofLE hIJ).a = Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ) s.a :=
  (rfl)

/-- The `y`-field of `s.ofLE hIJ` is `s.y`. -/
@[simp]
theorem ofLE_y : (s.ofLE hIJ).y = s.y := (rfl)

/-- The `t`-field of `s.ofLE hIJ` is `s.t`. -/
@[simp]
theorem ofLE_t : (s.ofLE hIJ).t = s.t := (rfl)

/-- The `b`-field of `s.ofLE hIJ` is the image of `s.b` in `GL_n(A, J)`. -/
@[simp]
theorem ofLE_b :
    (s.ofLE hIJ).b = Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ) s.b :=
  (rfl)

/-- The `p`-field of `s.ofLE hIJ` is `s.p`. -/
@[simp]
theorem ofLE_p : (s.ofLE hIJ).p = s.p := (rfl)

end OfLE

section Map

variable {B : Type*} [CommRing B] {J : Ideal B} (f : B →+* A) (h : J ≤ I.comap f)
  {g : GL (Fin (n + 1)) B} (s : J.StandardForm g)

/-- The `a`-field of `s.map f h` is the image of `s.a` under `f`. -/
@[simp]
theorem coe_map_a : ((s.map f h).a : GL (Fin n) A) = GeneralLinearGroup.map f s.a := (rfl)

/-- The `y`-field of `s.map f h` is the image of `s.y` under `f`. -/
@[simp]
theorem map_y : (s.map f h).y = f ∘ s.y := (rfl)

/-- The `t`-field of `s.map f h` is the image of `s.t` under `f`. -/
@[simp]
theorem map_t : (s.map f h).t = f s.t := (rfl)

/-- The `b`-field of `s.map f h` is the image of `s.b` under `f`. -/
@[simp]
theorem coe_map_b : ((s.map f h).b : GL (Fin n) A) = GeneralLinearGroup.map f s.b := (rfl)

/-- The `p`-field of `s.map f h` is the image of `s.p` under `f`. -/
@[simp]
theorem map_p : (s.map f h).p = f ∘ s.p := (rfl)

end Map

/-! ### Values -/

variable {C : Type*} [MulOneClass C]

/-- The value `κ(a) κ(b)` of a standard form `g = L(a, y) e_{n,0}(t) R(b, p)` under
`κ : GL_n(A, I) → C`. -/
def value (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)
    (s : I.StandardForm g) : C :=
  κ s.a * κ s.b

variable (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)

/-- The value of a standard form `g = L(a, y) e_{n,0}(t) R(b, p)` is `κ(a) κ(b)`. -/
theorem value_def (s : I.StandardForm g) : s.value κ = κ s.a * κ s.b := (rfl)

/-- The value of a standard form lies in the image of `κ`. -/
theorem value_mem_mrange (s : I.StandardForm g) : s.value κ ∈ MonoidHom.mrange κ := by
  rw [value_def, ← map_mul]
  exact MonoidHom.mem_mrange.2 ⟨_, rfl⟩

/-- The value of the standard form `L(1, 0) e_{n,0}(0) R(1, 0)` of the identity is `1`. -/
@[simp]
theorem value_one : (one I).value κ = 1 := by
  simp [value_def]

/-- The value of the standard form `L(a, y) e_{n,0}(0) R(1, 0)` of `L(a, y)` is `κ(a)`. -/
@[simp]
theorem value_leftCorner (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {y : Fin n → A} (hy : ∀ i, y i ∈ I) : (leftCorner a hy).value κ = κ a := by
  simp [value_def]

/-- The value of the standard form `L(1, 0) e_{n,0}(0) R(b, p)` of `R(b, p)` is `κ(b)`. -/
@[simp]
theorem value_rightCorner (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {p : Fin n → A} (hp : ∀ j, p j ∈ I) : (rightCorner b hp).value κ = κ b := by
  simp [value_def]

/-- Multiplying a standard form on the left by `L(a', y')` multiplies its value on the left by
`κ(a')`. -/
@[simp]
theorem value_leftCornerGLMul
    (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y' : Fin n → A}
    (hy' : ∀ i, y' i ∈ I) (s : I.StandardForm g) :
    (s.leftCornerGLMul a' hy').value κ = κ a' * s.value κ := by
  simp only [value_def, leftCornerGLMul_a, leftCornerGLMul_b, ← map_mul, mul_assoc]

/-- Multiplying a standard form on the right by `R(b', p')` multiplies its value on the right by
`κ(b')`. -/
@[simp]
theorem value_mulRightCornerGL (s : I.StandardForm g)
    (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p' : Fin n → A}
    (hp' : ∀ j, p' j ∈ I) : (s.mulRightCornerGL b' hp').value κ = s.value κ * κ b' := by
  simp only [value_def, mulRightCornerGL_a, mulRightCornerGL_b, ← map_mul, mul_assoc]

/-- Values are natural under postcomposition with a monoid homomorphism. -/
@[simp]
theorem value_comp {D : Type*} [MulOneClass D] (φ : C →* D) (s : I.StandardForm g) :
    s.value (φ.comp κ) = φ (s.value κ) := by
  simp [value_def]

/-- The value of a standard form does not change when the level is enlarged. -/
@[simp]
theorem value_ofLE {J : Ideal A} (hIJ : I ≤ J)
    (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker →* C)
    (s : I.StandardForm g) :
    (s.ofLE hIJ).value κ =
      s.value (κ.comp (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ))) := by
  simp only [value_def, ofLE_a, ofLE_b, MonoidHom.coe_comp, Function.comp_apply]

/-- Values are natural under base change: if `κ` at the image under `f : B → A` of a matrix of
`GL_n(B, J)` agrees with `κ'` at that matrix, then the image of a standard form has the same value
under `κ` as the standard form has under `κ'`. -/
theorem value_map {B : Type*} [CommRing B] {J : Ideal B} (f : B →+* A) (h : J ≤ I.comap f)
    {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
    {κ' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker →* C}
    (hκ : ∀ (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker)
      (y : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker),
        (y : GL (Fin n) A) = GeneralLinearGroup.map f x → κ y = κ' x)
    {g : GL (Fin (n + 1)) B} (s : J.StandardForm g) : (s.map f h).value κ = s.value κ' := by
  rw [value_def, value_def, hκ _ _ (s.coe_map_a f h), hκ _ _ (s.coe_map_b f h)]

/-- **Independence of the standard form** (Bass–Milnor–Serre, §8): if `κ` takes equal values at
matrices in oriented relation `Rel I t` at the first index with `t ∈ I`, and is invariant under
conjugation by elementary matrices, then any two standard forms of a matrix have the same value. -/
theorem value_eq_value
    (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
    (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
    (s s' : I.StandardForm g) : s.value κ = s'.value κ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have h₁ := s.mul_eq.trans s'.mul_eq.symm
  rw [← s.apply_last_zero.symm.trans s'.apply_last_zero] at h₁
  -- comparing the two forms: `L(a', y')⁻¹ L(a, y) e(t) = e(t) R(b', p') R(b, p)⁻¹`
  have h : (leftCornerGL (s'.a : GL (Fin (m + 1)) A) s'.y)⁻¹ * leftCornerGL s.a s.y *
      transvectionUnit Fin.last_pos'.ne' s.t = transvectionUnit Fin.last_pos'.ne' s.t *
        (rightCornerGL (s'.b : GL (Fin (m + 1)) A) s'.p * (rightCornerGL s.b s.p)⁻¹) := by
    calc _ = (leftCornerGL (s'.a : GL (Fin (m + 1)) A) s'.y)⁻¹ *
          (leftCornerGL s.a s.y * transvectionUnit Fin.last_pos'.ne' s.t * rightCornerGL s.b s.p) *
            (rightCornerGL s.b s.p)⁻¹ := by group
      _ = _ := by rw [h₁]; group
  rw [leftCornerGL_inv, leftCornerGL_mul_leftCornerGL, rightCornerGL_inv,
    rightCornerGL_mul_rightCornerGL] at h
  have hβ : (signedCycleGL m)⁻¹ * ((s'.b * s.b⁻¹ : _) : GL (Fin (m + 1)) A) * signedCycleGL m ∈
      (GeneralLinearGroup.map (n := Fin (m + 1)) (Ideal.Quotient.mk I)).ker :=
    (MonoidHom.normal_ker _).conj_mem' _ (s'.b * s.b⁻¹).property _
  -- `a'⁻¹ a` is in oriented relation with the conjugate `⟨_, hβ⟩` of `b' b⁻¹`, in `GL_n(A, I)`
  have hor : I.OrientedRel 0 s.t
      (((s'.a⁻¹ * s.a : _) : GL (Fin (m + 1)) A) : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
      (((⟨_, hβ⟩ : (GeneralLinearGroup.map (n := Fin (m + 1)) (Ideal.Quotient.mk I)).ker) :
        GL (Fin (m + 1)) A) : Matrix (Fin (m + 1)) (Fin (m + 1)) A) := by
    simpa only [Subgroup.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv] using
      orientedRel_signedCycleGL h (by
        rw [Pi.add_apply, Pi.neg_apply]
        exact I.add_mem (Matrix.mulVec_apply_mem_left _ s.y_mem 0)
          (I.neg_mem (Matrix.mulVec_apply_mem_left _ s'.y_mem 0)))
  have hκ : κ (s'.a⁻¹ * s.a) = κ (s'.b * s.b⁻¹) :=
    (hrel s.t s.t_mem _ _ hor).trans (hconj _ (inv_mem (signedCycleGL_mem_elementarySubgroup m)) _ _
      (by rw [Subgroup.coe_mk, inv_inv]))
  rw [value_def, value_def]
  calc κ s.a * κ s.b = κ s'.a * (κ (s'.a⁻¹ * s.a) * κ s.b) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
    _ = κ s'.a * κ s'.b := by rw [hκ, ← map_mul, inv_mul_cancel_right]

end StandardForm

/-! ## Multiplying by corner matrices -/

section CornerMul

variable {I} {g : GL (Fin (n + 1)) A}

/-- Multiplying on the left by a left corner matrix `L(a', y')` at level `I` preserves and reflects
the existence of a standard form at level `I`. -/
theorem nonempty_standardForm_leftCornerGL_mul_iff
    (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y' : Fin n → A}
    (hy' : ∀ i, y' i ∈ I) :
    Nonempty (I.StandardForm (leftCornerGL (a' : GL (Fin n) A) y' * g)) ↔
      Nonempty (I.StandardForm g) := by
  refine ⟨fun ⟨s⟩ ↦ ?_, fun ⟨s⟩ ↦ ⟨s.leftCornerGLMul a' hy'⟩⟩
  -- multiply on the left by the inverse `L(a'⁻¹, -(a'⁻¹ y'))`, also at level `I`
  have hy'' (i : Fin n) :
      (-((((a'⁻¹ : _) : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ y')) i ∈ I := by
    rw [Pi.neg_apply]
    exact I.neg_mem (Matrix.mulVec_apply_mem_left _ hy' i)
  have hg : g = leftCornerGL ((a'⁻¹ : _) : GL (Fin n) A)
      (-((((a'⁻¹ : _) : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ y')) *
        (leftCornerGL (a' : GL (Fin n) A) y' * g) := by
    rw [Subgroup.coe_inv, ← leftCornerGL_inv, inv_mul_cancel_left]
  rw [hg]
  exact ⟨s.leftCornerGLMul a'⁻¹ hy''⟩

/-- Multiplying on the right by a right corner matrix `R(b', p')` at level `I` preserves and
reflects the existence of a standard form at level `I`. -/
theorem nonempty_standardForm_mul_rightCornerGL_iff
    (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p' : Fin n → A}
    (hp' : ∀ j, p' j ∈ I) :
    Nonempty (I.StandardForm (g * rightCornerGL (b' : GL (Fin n) A) p')) ↔
      Nonempty (I.StandardForm g) := by
  refine ⟨fun ⟨s⟩ ↦ ?_, fun ⟨s⟩ ↦ ⟨s.mulRightCornerGL b' hp'⟩⟩
  -- multiply on the right by the inverse `R(b'⁻¹, -(p' b'⁻¹))`, also at level `I`
  have hp'' (j : Fin n) :
      (-(p' ᵥ* (((b'⁻¹ : _) : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))) j ∈ I := by
    rw [Pi.neg_apply]
    exact I.neg_mem (Matrix.vecMul_apply_mem_right _ hp' j)
  have hg : g = g * rightCornerGL (b' : GL (Fin n) A) p' *
      rightCornerGL ((b'⁻¹ : _) : GL (Fin n) A)
        (-(p' ᵥ* (((b'⁻¹ : _) : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))) := by
    rw [Subgroup.coe_inv, ← rightCornerGL_inv, mul_inv_cancel_right]
  rw [hg]
  exact ⟨s.mulRightCornerGL b'⁻¹ hp''⟩

end CornerMul

/-! ## The value function -/

section ValueFunction

variable {C : Type*} [MulOneClass C]
  (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)

open Classical in
/-- The value under `κ : GL_n(A, I) → C` of a chosen standard form of `g` at level `I`, and `1`
when `g` has no standard form. -/
noncomputable def standardFormValue (g : GL (Fin (n + 1)) A) : C :=
  if h : Nonempty (I.StandardForm g) then h.some.value κ else 1

variable {I} {g : GL (Fin (n + 1)) A}

/-- The value function is `1` at the matrices without a standard form. -/
@[simp]
theorem standardFormValue_of_isEmpty (h : IsEmpty (I.StandardForm g)) :
    I.standardFormValue κ g = 1 := by
  rw [standardFormValue]
  exact dite_eq_right (not_nonempty_iff.2 h)

/-- The value function is natural under postcomposition with a monoid homomorphism. -/
@[simp]
theorem standardFormValue_comp {D : Type*} [MulOneClass D] (φ : C →* D) (g : GL (Fin (n + 1)) A) :
    I.standardFormValue (φ.comp κ) g = φ (I.standardFormValue κ g) := by
  unfold standardFormValue
  split_ifs
  exacts [StandardForm.value_comp κ φ _, (map_one φ).symm]

/-- The value function lands in the image of `κ`. -/
theorem standardFormValue_mem_mrange (g : GL (Fin (n + 1)) A) :
    I.standardFormValue κ g ∈ MonoidHom.mrange κ := by
  rw [standardFormValue]
  split_ifs with h
  exacts [h.some.value_mem_mrange κ, one_mem _]

/-- The value function of a homomorphism to a group lands in its range. -/
theorem standardFormValue_mem_range {G : Type*} [Group G]
    (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* G)
    (g : GL (Fin (n + 1)) A) : I.standardFormValue κ g ∈ κ.range :=
  κ.mem_range.2 (MonoidHom.mem_mrange.1 (I.standardFormValue_mem_mrange κ g))

/-- Under the hypotheses of `Ideal.StandardForm.value_eq_value` at a larger level `J ≥ I`, the
value function at level `J` agrees with the value function at level `I` for the restriction of
`κ`, at the matrices with a standard form at level `I`. -/
theorem standardFormValue_ofLE {J : Ideal A} (hIJ : I ≤ J)
    {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker →* C}
    (hrel : ∀ t ∈ J, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker,
      J.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
    (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker,
        (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
    (hg : Nonempty (I.StandardForm g)) :
    J.standardFormValue κ g = I.standardFormValue
      (κ.comp (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ))) g := by
  rw [standardFormValue, dite_eq_left ⟨hg.some.ofLE hIJ⟩, standardFormValue, dite_eq_left hg,
    ← StandardForm.value_ofLE hIJ]
  exact StandardForm.value_eq_value κ hrel hconj _ _

/-- **The value function is natural under base change**: let `κ` satisfy the hypotheses of
`Ideal.StandardForm.value_eq_value` at level `I`. If `κ` at the image under `f : B → A` of a matrix
of `GL_n(B, J)` agrees with `κ'` at that matrix, then the value function of `κ` at the image of a
matrix with a standard form is the value function of `κ'` at that matrix. -/
theorem standardFormValue_map {B : Type*} [CommRing B] {J : Ideal B} (f : B →+* A)
    (h : J ≤ I.comap f)
    {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
    {κ' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker →* C}
    (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
    (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
    (hκ : ∀ (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker)
      (y : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker),
        (y : GL (Fin n) A) = GeneralLinearGroup.map f x → κ y = κ' x)
    {g : GL (Fin (n + 1)) B} (hg : Nonempty (J.StandardForm g)) :
    I.standardFormValue κ (GeneralLinearGroup.map f g) = J.standardFormValue κ' g := by
  rw [standardFormValue, dite_eq_left ⟨hg.some.map f h⟩, standardFormValue, dite_eq_left hg,
    ← StandardForm.value_map f h hκ]
  exact StandardForm.value_eq_value κ hrel hconj _ _

variable
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
include hrel hconj

/-- Under the hypotheses of `Ideal.StandardForm.value_eq_value`, the value function is computed by
any standard form. -/
theorem standardFormValue_eq_value (s : I.StandardForm g) :
    I.standardFormValue κ g = s.value κ := by
  rw [standardFormValue, dite_eq_left ⟨s⟩]
  exact StandardForm.value_eq_value κ hrel hconj _ _

/-- Under the hypotheses of `Ideal.StandardForm.value_eq_value`, the value function is `1` at the
identity matrix. -/
theorem standardFormValue_one : I.standardFormValue κ (1 : GL (Fin (n + 1)) A) = 1 := by
  rw [standardFormValue_eq_value κ hrel hconj (StandardForm.one I), StandardForm.value_one]

/-- Under the hypotheses of `Ideal.StandardForm.value_eq_value`, the value function restricts to
`κ` on the left corner matrices at level `I`. -/
theorem standardFormValue_leftCornerGL
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y : Fin n → A}
    (hy : ∀ i, y i ∈ I) : I.standardFormValue κ (leftCornerGL (a : GL (Fin n) A) y) = κ a := by
  rw [standardFormValue_eq_value κ hrel hconj (StandardForm.leftCorner a hy),
    StandardForm.value_leftCorner]

/-- Under the hypotheses of `Ideal.StandardForm.value_eq_value`, the value function restricts to
`κ` on the right corner matrices at level `I`. -/
theorem standardFormValue_rightCornerGL
    (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p : Fin n → A}
    (hp : ∀ j, p j ∈ I) : I.standardFormValue κ (rightCornerGL (b : GL (Fin n) A) p) = κ b := by
  rw [standardFormValue_eq_value κ hrel hconj (StandardForm.rightCorner b hp),
    StandardForm.value_rightCorner]

/-- **Left covariance.** Under the hypotheses of `Ideal.StandardForm.value_eq_value`, at a matrix
`g` with a standard form, multiplying on the left by a left corner matrix `L(a', y')` at level `I`
multiplies the value on the left by `κ(a')`. -/
theorem standardFormValue_leftCornerGL_mul
    (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y' : Fin n → A}
    (hy' : ∀ i, y' i ∈ I) (hg : Nonempty (I.StandardForm g)) :
    I.standardFormValue κ (leftCornerGL (a' : GL (Fin n) A) y' * g) =
      κ a' * I.standardFormValue κ g := by
  obtain ⟨s⟩ := hg
  rw [standardFormValue_eq_value κ hrel hconj (s.leftCornerGLMul a' hy'),
    StandardForm.value_leftCornerGLMul, standardFormValue_eq_value κ hrel hconj s]

/-- **Right covariance.** Under the hypotheses of `Ideal.StandardForm.value_eq_value`, at a matrix
`g` with a standard form, multiplying on the right by a right corner matrix `R(b', p')` at level
`I` multiplies the value on the right by `κ(b')`. -/
theorem standardFormValue_mul_rightCornerGL
    (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p' : Fin n → A}
    (hp' : ∀ j, p' j ∈ I) (hg : Nonempty (I.StandardForm g)) :
    I.standardFormValue κ (g * rightCornerGL (b' : GL (Fin n) A) p') =
      I.standardFormValue κ g * κ b' := by
  obtain ⟨s⟩ := hg
  rw [standardFormValue_eq_value κ hrel hconj (s.mulRightCornerGL b' hp'),
    StandardForm.value_mulRightCornerGL, standardFormValue_eq_value κ hrel hconj s]

end ValueFunction

end Ideal

/-! ## Existence of standard forms -/

namespace TauCeti

variable {n : ℕ} [NeZero n] {I : Ideal A}

/-- **First column of a unimodular vector under stable range**, the first step of
Bass–Milnor–Serre Lemma 8.9: if `A` has stable range at most `n` and every vector of `Um(A, I)` of
length `n` is the first column of a matrix of `GL_n(A, I)`, then every vector `v` of `Um(A, I)` of
length `n + 1` is the first column of `L(a, y) e_{n,0}(vₙ)` for some `a ∈ GL_n(A, I)` and some `y`
with entries in `I`; moreover `vₙ` lies in `I`. -/
theorem HasStableRangeLE.exists_leftCornerGL_mul_transvectionUnit_apply_zero_eq
    (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v)
    {v : Fin (n + 1) → A} (hv : v ∈ I.relUnimodular 0) :
    ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      ∃ y : Fin n → A, (∀ i, y i ∈ I) ∧ v (Fin.last n) ∈ I ∧ ∀ i,
        ((leftCornerGL a y * transvectionUnit Fin.last_pos'.ne' (v (Fin.last n)) :
          GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i 0 = v i := by
  -- shorten `v` to `w`, then carry `e₀` to `w` by `a`
  obtain ⟨c, hcI, hc⟩ := hA.exists_add_mul_mem_relUnimodular le_rfl hv
  obtain ⟨a, ha, hac⟩ := htrans _ hc
  refine ⟨a, ha, -c, fun i ↦ I.neg_mem (hcI i), ?_, fun i ↦ ?_⟩
  · simpa [Pi.single_apply, Fin.last_eq_zero_iff, NeZero.ne n] using
      (Ideal.mem_relUnimodular_iff.1 hv).2 (Fin.last n)
  induction i using Fin.lastCases with
  | last =>
    rw [Units.val_mul, coe_leftCornerGL_mul_apply_last]
    simp
  | cast k =>
    have hk := congrFun hac k
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hk
    rw [coe_leftCornerGL_mul_transvectionUnit_castSucc_zero, hk, Pi.neg_apply]
    ring

/-- **Relative transitivity lifts by one rank** under stable range: if `A` has stable range at
most `n` and every vector of `Um(A, I)` of length `n` is the first column of a matrix of
`GL_n(A, I)`, then so is every vector of `Um(A, I)` of length `n + 1`, for `GL_{n+1}(A, I)`. -/
theorem HasStableRangeLE.exists_mem_ker_mulVec_single_eq (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v)
    {v : Fin (n + 1) → A} (hv : v ∈ I.relUnimodular 0) :
    ∃ a ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      (a : Matrix (Fin (n + 1)) (Fin (n + 1)) A) *ᵥ Pi.single 0 1 = v := by
  obtain ⟨a, ha, y, hy, hlast, hcol⟩ :=
    hA.exists_leftCornerGL_mul_transvectionUnit_apply_zero_eq htrans hv
  refine ⟨leftCornerGL a y * transvectionUnit Fin.last_pos'.ne' (v (Fin.last n)),
    (leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ _ _ _).2 ⟨ha, hy, hlast⟩,
    funext fun i ↦ ?_⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, hcol]

/-- **Existence of standard forms** (Bass–Milnor–Serre Lemma 8.9): if `A` has stable range at most
`n` and every vector of `Um(A, I)` of length `n` is the first column of a matrix of `GL_n(A, I)`,
then every matrix of `GL_{n+1}(A, I)` has a standard form at level `I`. -/
theorem HasStableRangeLE.nonempty_standardForm (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v)
    {g : GL (Fin (n + 1)) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) :
    Nonempty (I.StandardForm g) := by
  -- the first column of `g` is the first column of some `M = L(a, y) e_{n,0}(t)`
  have hv : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) *ᵥ Pi.single 0 1 ∈ I.relUnimodular 0 := by
    simpa only [Units.smul_def, smul_eq_mulVec] using Ideal.smul_mem_relUnimodular
      (MonoidHom.mem_ker.1 hg) (Ideal.single_mem_relUnimodular (i₀ := (0 : Fin (n + 1))))
  obtain ⟨a, ha, y, hy, htI, hcol⟩ :=
    hA.exists_leftCornerGL_mul_transvectionUnit_apply_zero_eq htrans hv
  -- so `g = M R(b, p)` with `R(b, p)` congruent to the identity
  obtain ⟨b, hb, p, hp, hgeq⟩ := exists_eq_mul_rightCornerGL_of_apply_zero_eq I
    ((leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ _ _ _).2 ⟨ha, hy, htI⟩) hg
    fun i ↦ by rw [hcol, Matrix.mulVec_single_one, Matrix.col_apply]
  exact ⟨⟨⟨a, ha⟩, y, _, ⟨b, hb⟩, p, hy, htI, hp, hgeq.symm⟩⟩

/-- **Existence of standard forms one rank higher**: if `A` has stable range at most `n` and every
vector of `Um(A, I)` of length `n` is the first column of a matrix of `GL_n(A, I)`, then every
matrix of `GL_{n+2}(A, I)` has a standard form at level `I`. The transitivity hypothesis of
`TauCeti.HasStableRangeLE.nonempty_standardForm` in rank `n + 1` is
`TauCeti.HasStableRangeLE.exists_mem_ker_mulVec_single_eq`. -/
theorem HasStableRangeLE.nonempty_standardForm_succ (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v)
    {g : GL (Fin (n + 1 + 1)) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1)) (Ideal.Quotient.mk I)).ker) :
    Nonempty (I.StandardForm g) :=
  (hA.mono n.le_succ).nonempty_standardForm
    (fun _ hv ↦ hA.exists_mem_ker_mulVec_single_eq htrans hv) hg

/-- **Existence of standard forms in rank three**: over a commutative ring of stable range at most
two, every matrix of `GL_3(A, I)` has a standard form at level `I`. The transitivity hypothesis of
`TauCeti.HasStableRangeLE.nonempty_standardForm` holds in rank two by Bézout completion. -/
theorem HasStableRangeLE.nonempty_standardForm_fin_three (hA : HasStableRangeLE A 2)
    {g : GL (Fin 3) A} (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) :
    Nonempty (I.StandardForm g) := by
  refine hA.nonempty_standardForm (fun v hv ↦ ?_) hg
  obtain ⟨γ, hγ, hγv⟩ := Ideal.exists_specialLinearGroup_mulVec_single_eq hv
  -- the matrix of `γ` as an element of `GL_2(A)` is its matrix as an element of `SL_2(A)`
  refine ⟨γ, (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).2 ?_, ?_⟩ <;>
    rw [SpecialLinearGroup.coe_GL_coe_matrix]
  · exact SpecialLinearGroup.mem_ker_map_quotientMk_iff.1 (MonoidHom.mem_ker.2 hγ)
  · exact hγv

end TauCeti
