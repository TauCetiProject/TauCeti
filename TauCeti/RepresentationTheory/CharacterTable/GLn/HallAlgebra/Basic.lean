/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.SimilarityClass
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# The ring of class functions on all square matrices over a finite field

For a field `k`, the *Hall algebra* `TauCeti.HallAlgebra k` is the space of complex functions on
the similarity classes of square matrices over `k` of all sizes, invertible or not
(`TauCeti.SimilarityClass k`). For finite `k` its product is
`(A ∗ A′)(g) = Σ_W A(g|_W) · A′(g|_{V/W})`, the sum over the `g`-invariant subspaces `W` of the
space `V` on which `g` acts. This is Green's form of parabolic (Harish-Chandra) induction of class
functions of the groups `GL_n(k)`; the identification with induction from block upper triangular
subgroups is not proved here.

## Main definitions

* `TauCeti.HallAlgebra k`: the complex functions on similarity classes over `k`.
* `TauCeti.HallAlgebra.constOne`: the constant function `𝟙` with value `1`.
* `TauCeti.HallAlgebra.rankPart n A`: the function `A|_n`, equal to `A` on classes of size `n` and
  to `0` elsewhere.
* `TauCeti.HallAlgebra.toClassFunction A n`: the class function `g ↦ A(g)` on `GL_n(k)`.
* `TauCeti.HallAlgebra.extendByZero n Y` and `TauCeti.HallAlgebra.ofClassFunction f`: extension by
  zero of a class function on `GL n k` (or a sequence on all `GL (Fin n) k`) to `HallAlgebra k`.
* `TauCeti.HallAlgebra.forall_toClassFunction_eq_zero_iff`: `F` vanishes on every `GL (Fin n) k` iff
  it vanishes on every invertible similarity class.
* `TauCeti.HallAlgebra.moebius`: the inverse `μ` of `𝟙` for the product.
* `TauCeti.HallAlgebra.eigenvalueSum K η`: the class function `β_η`, the sum of `η : K → ℂ` over
  the roots in a field `K ⊇ k` of the characteristic polynomial.
* `TauCeti.HallAlgebra.greenCuspidal K η`: Green's cuspidal function `C_η = (β_η · μ) ∗ 𝟙`.

## Main results

* `TauCeti.HallAlgebra.mul_ofEnd`: the product at the class of any endomorphism `g` is the sum
  over the `g`-invariant subspaces, whatever the space on which `g` acts.
* `TauCeti.HallAlgebra.mul_ofEnd_invtRestrict`: the product at the class of `g` on a `g`-invariant
  subspace `W` is the sum over the `g`-invariant subspaces `U ≤ W`.
* `TauCeti.HallAlgebra.instCommRing`, `TauCeti.HallAlgebra.instAlgebra`: for finite `k`, the
  product makes `HallAlgebra k` a commutative `ℂ`-algebra, with unit the indicator of the
  classes of size `0`. Associativity compares two sums over chains `U ≤ W` of invariant subspaces;
  commutativity holds because `g` is similar to its transpose (`ofEnd_dualMap`), for which the
  annihilators exchange the roles of `W` and `V ⧸ W`.
* `TauCeti.HallAlgebra.isUnit_constOne`: `𝟙` is invertible, since `(1 - 𝟙)^m` vanishes on the
  classes of size less than `m`, so the geometric series in `1 - 𝟙` is finite on each class.
* `Module.End.sum_moebius_ofEnd_invtRestrict`: `μ ∗ 𝟙 = 1` at the class of `g` on a
  `g`-invariant subspace `W`, as `∑_{U ≤ W} μ(g|_U) = [W = 0]` over the `g`-invariant `U`.
* `TauCeti.HallAlgebra.exists_mem_add_apply_eq_zero_of_dim_lt`,
  `TauCeti.HallAlgebra.toClassFunction_eq_neg_of_add_apply_eq_zero`: in a Möbius-closed subring
  containing `𝟙`, some `J` makes `F + J` vanish below any given dimension, so `F` agrees with `-J`
  on each `GL_m(k)`.
* `TauCeti.HallAlgebra.greenCuspidal_ofEnd`: `C_η` at the class of `g` is the sum of `β_η · μ` at
  the classes of `g` on the `g`-invariant subspaces.
* `TauCeti.HallAlgebra.eigenvalueSum_ofEnd_eq_add`,
  `TauCeti.HallAlgebra.eigenvalueSum_ofEnd_prodMap`,
  `TauCeti.HallAlgebra.eigenvalueSum_ofEnd_congr_of_isUnit`,
  `TauCeti.HallAlgebra.toClassFunction_eigenvalueSum_congr`: `β_η` is additive along an invariant
  subspace and its quotient, additive on block diagonal maps, and on invertible endomorphisms (and
  `GL n k`) depends only on the values of `η` on nonzero elements of `K`.
* `TauCeti.HallAlgebra.eigenvalueSum_comp_algHom`, `TauCeti.HallAlgebra.greenCuspidal_comp_algHom`,
  `TauCeti.HallAlgebra.eigenvalueSum_comp_pow_card_pow`,
  `TauCeti.HallAlgebra.greenCuspidal_comp_pow_card_pow`: precomposing `η` with any `k`-algebra
  endomorphism of `K` (in particular a power of the `|k|`-Frobenius map) leaves `β_η` and `C_η`
  unchanged.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), Chapters II
  and IV.
* Z. Chen, arXiv:2408.06191, Proposition 3.2 (the ring on all square matrices).
* Adapted from `src/Lib/LocalGL/Green/HallAlgebra.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.Hall`, `New.Hall.constOne`, `New.Hall.rankPart`, `New.Hall.evalGL`, `New.Hall.moebius`,
  `New.Hall.mulMoebius`, `New.Hall.brauerLift`, `New.Hall.greenCuspidal`, `New.Hall.mul_apply`,
  `New.Hall.mul_simClassOf`, `New.Hall.mul_apply_eq_zero_of_dim_lt`, the `CommRing` and
  `Algebra ℂ` instances, `New.Hall.one_sub_constOne_pow_apply_eq_zero` and
  `New.Hall.isUnit_constOne`. The inverse of `𝟙` is built here from truncated geometric series
  rather than from a topology.
* `Module.End.sum_moebius_invtRestrict_eq_one_apply` and `moebius_eq_one_of_dim_eq_zero` are
  adapted from
  `src/Lib/LocalGL/Green/CuspidalFunctions.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.Hall.sum_moebius_simClassOf_endOnSub` and `New.Hall.moebius_eq_one_of_dim_eq_zero`.
* `TauCeti.HallAlgebra.exists_mem_add_apply_eq_zero_of_dim_lt` is adapted from
  `New.exists_lift_greenCuspidal_add_eq_zero` in `src/Lib/LocalGL/Shintani/CosetDescent.lean` of
  grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Module TauCeti.SimilarityClass

namespace TauCeti

/-- The *Hall algebra* `𝓗(k)`: the complex functions on the similarity classes of square
matrices over `k` of all sizes. For finite `k` its product is the induction product over
invariant subspaces (`TauCeti.HallAlgebra.mul_ofEnd`).

The definition is reducible at implicit transparency, so that `A c` is type-correct when
rewriting, while instance search does not see the pointwise product of functions. -/
@[expose, implicit_reducible]
def HallAlgebra (k : Type*) [Field k] : Type _ :=
  SimilarityClass k → ℂ

namespace HallAlgebra

variable {k : Type*} [Field k]

/-- Class functions are added pointwise. -/
instance : AddCommGroup (HallAlgebra k) :=
  inferInstanceAs (AddCommGroup (SimilarityClass k → ℂ))

/-- Complex scalars act pointwise on class functions. -/
instance : Module ℂ (HallAlgebra k) :=
  inferInstanceAs (Module ℂ (SimilarityClass k → ℂ))

/-- Two functions on similarity classes are equal if they agree at every class. -/
@[ext]
theorem ext {F H : HallAlgebra k} (h : ∀ c, F c = H c) : F = H :=
  funext h

/-- Two functions on similarity classes are equal if they agree at the class of every
endomorphism of every `Fin n → k`. -/
theorem ext_ofEnd {F H : HallAlgebra k}
    (h : ∀ (n : ℕ) (g : Module.End k (Fin n → k)), F (ofEnd g) = H (ofEnd g)) : F = H :=
  ext fun c ↦ by rw [← ofEnd_rep c, h]

/-- The zero class function vanishes at every class. -/
@[simp]
theorem zero_apply (c : SimilarityClass k) : (0 : HallAlgebra k) c = 0 :=
  (rfl)

/-- Class functions are added pointwise. -/
@[simp]
theorem add_apply (F H : HallAlgebra k) (c : SimilarityClass k) : (F + H) c = F c + H c :=
  (rfl)

/-- Class functions are negated pointwise. -/
@[simp]
theorem neg_apply (F : HallAlgebra k) (c : SimilarityClass k) : (-F) c = -F c :=
  (rfl)

/-- Class functions are subtracted pointwise. -/
@[simp]
theorem sub_apply (F H : HallAlgebra k) (c : SimilarityClass k) : (F - H) c = F c - H c :=
  (rfl)

/-- Complex scalars act pointwise. -/
@[simp]
theorem smul_apply (a : ℂ) (F : HallAlgebra k) (c : SimilarityClass k) : (a • F) c = a * F c :=
  (rfl)

/-- Values of a finite sum of class functions. -/
@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (F : ι → HallAlgebra k)
    (c : SimilarityClass k) : (∑ i ∈ s, F i) c = ∑ i ∈ s, F i c :=
  Finset.sum_apply c s F

/-- The constant function `𝟙` with value `1` on every class, of every size. -/
def constOne : HallAlgebra k :=
  fun _ ↦ 1

/-- The value of `𝟙` at every class is `1`. -/
@[simp]
theorem constOne_apply (c : SimilarityClass k) : (constOne : HallAlgebra k) c = 1 :=
  (rfl)

/-- The constant function `𝟙` is nonzero. -/
@[simp]
theorem constOne_ne_zero : (constOne : HallAlgebra k) ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun F : HallAlgebra k ↦ F (ofEnd (0 : Module.End k (Fin 0 → k)))) h
  simp [constOne_apply, zero_apply] at h0

/-- The rank-`n` part `A|_n` of `A` as a `ℂ`-linear projection: equal to `A` on the classes of
size `n` and to `0` on the others. -/
def rankPart (n : ℕ) : HallAlgebra k →ₗ[ℂ] HallAlgebra k where
  toFun F c := if c.dim = n then F c else 0
  map_add' F H := by ext c; by_cases h : c.dim = n <;> simp [h]
  map_smul' a F := by ext c; by_cases h : c.dim = n <;> simp [h]

/-- The value of `A|_n` at a class. -/
@[simp]
theorem rankPart_apply (n : ℕ) (F : HallAlgebra k) (c : SimilarityClass k) :
    rankPart n F c = if c.dim = n then F c else 0 :=
  (rfl)

/-- `rankPart n F` is the indicator of `F` on the fiber `SimilarityClass.dim ⁻¹' {n}`. -/
theorem rankPart_eq_indicator (n : ℕ) (F : HallAlgebra k) :
    rankPart n F = (SimilarityClass.dim ⁻¹' {n}).indicator F :=
  ext fun c ↦ by simp [rankPart_apply, Set.indicator]

/-- Composing two rank projections gives the same projection when the ranks coincide and `0`
otherwise. -/
theorem rankPart_rankPart (m n : ℕ) (F : HallAlgebra k) :
    rankPart m (rankPart n F) = if m = n then rankPart n F else 0 := by
  rw [rankPart_eq_indicator m, rankPart_eq_indicator n, Set.indicator_indicator]
  split_ifs with h
  · subst h
    rw [Set.inter_self, ← rankPart_eq_indicator]
  · rw [((Set.disjoint_singleton.mpr h).preimage SimilarityClass.dim).inter_eq,
      Set.indicator_empty]
    ext c
    simp

/-- Applying `rankPart n` twice is the same as applying it once. -/
@[simp]
theorem rankPart_rankPart_self (n : ℕ) (F : HallAlgebra k) :
    rankPart n (rankPart n F) = rankPart n F := by
  simp [rankPart_rankPart]

/-- Applying `rankPart m` after `rankPart n` for `m ≠ n` gives `0`. -/
@[simp]
theorem rankPart_rankPart_of_ne {m n : ℕ} (h : m ≠ n) (F : HallAlgebra k) :
    rankPart m (rankPart n F) = 0 := by
  simp [rankPart_rankPart, h]

/-- An element is fixed by `rankPart n` if and only if it vanishes off the classes of size `n`. -/
theorem rankPart_eq_self_iff (n : ℕ) (F : HallAlgebra k) :
    rankPart n F = F ↔ ∀ c : SimilarityClass k, c.dim ≠ n → F c = 0 := by
  rw [rankPart_eq_indicator, Set.indicator_eq_self, Function.support_subset_iff']
  simp

/-- The unit of the Hall algebra: the indicator of the classes of size `0`. -/
instance : One (HallAlgebra k) :=
  ⟨rankPart 0 constOne⟩

/-- The unit of the Hall algebra is the rank-`0` part of `𝟙`. -/
theorem one_eq_rankPart : (1 : HallAlgebra k) = rankPart 0 constOne :=
  (rfl)

/-- The unit `1` is the indicator of the classes of size `0`. -/
@[simp]
theorem one_apply (c : SimilarityClass k) : (1 : HallAlgebra k) c = if c.dim = 0 then 1 else 0 := by
  rw [one_eq_rankPart, rankPart_apply, constOne_apply]

/-- The value of `A` at the class of `g`, as a class function on `GL_n(k)`. -/
noncomputable def toClassFunction (F : HallAlgebra k) (n : Type*) [Fintype n] [DecidableEq n] :
    ClassFunction ℂ (GL n k) where
  val g := F (ofEnd (Matrix.toLin' (g : Matrix n n k)))
  property := ClassFunction.mem_iff.2 fun g h ↦ by
    -- Conjugating by `h` is conjugating the endomorphism `toLin' g` by `toLin' h`.
    refine congrArg F (ofEnd_eq_of_apply_eq (Matrix.GeneralLinearGroup.toLin h).toLinearEquiv
      fun x ↦ ?_).symm
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The class function `g ↦ A(g)` on `GL_n(k)` takes the value of `A` at the class of `g`. -/
@[simp]
theorem toClassFunction_apply (F : HallAlgebra k) {n : Type*} [Fintype n] [DecidableEq n]
    (g : GL n k) : (F.toClassFunction n).val g = F (ofEnd (Matrix.toLin' (g : Matrix n n k))) :=
  (rfl)

/-- Restricting `A|_{|ι|}` to `GL ι k` agrees with restricting `A` to `GL ι k`. -/
@[simp]
theorem toClassFunction_rankPart (F : HallAlgebra k) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (rankPart (Fintype.card ι) F).toClassFunction ι = F.toClassFunction ι := by
  ext g
  simp [toClassFunction_apply, rankPart_apply, dim_ofEnd, Module.finrank_fintype_fun_eq_card]

/-- Restricting `A|_d` to `GL ι k` vanishes whenever `d ≠ |ι|`. -/
theorem toClassFunction_rankPart_of_ne {d : ℕ} (F : HallAlgebra k) (ι : Type*)
    [Fintype ι] [DecidableEq ι] (hd : d ≠ Fintype.card ι) :
    (rankPart d F).toClassFunction ι = 0 := by
  ext g
  simp [toClassFunction_apply, rankPart_apply, dim_ofEnd, Module.finrank_fintype_fun_eq_card,
    hd.symm]

/-- The zero Hall-algebra element restricts to the zero class function on `GL n k`. -/
@[simp]
theorem toClassFunction_zero (n : Type*) [Fintype n] [DecidableEq n] :
    (0 : HallAlgebra k).toClassFunction n = 0 := by
  ext g
  simp [toClassFunction_apply]

/-- `toClassFunction` is additive. -/
@[simp]
theorem toClassFunction_add (F H : HallAlgebra k) (n : Type*) [Fintype n] [DecidableEq n] :
    (F + H).toClassFunction n = F.toClassFunction n + H.toClassFunction n := by
  ext g
  simp [toClassFunction_apply]

/-- `toClassFunction` respects negation. -/
@[simp]
theorem toClassFunction_neg (F : HallAlgebra k) (n : Type*) [Fintype n] [DecidableEq n] :
    (-F).toClassFunction n = -(F.toClassFunction n) := by
  ext g
  simp [toClassFunction_apply]

/-- If `F + J` vanishes on all similarity classes of dimension `< m + 1`, then `F` and `-J`
induce the same class function on `GL (Fin m) k`. -/
theorem toClassFunction_eq_neg_of_add_apply_eq_zero {F J : HallAlgebra k} {m : ℕ}
    (h : ∀ c : SimilarityClass k, c.dim < m + 1 → (F + J : HallAlgebra k) c = 0) :
    F.toClassFunction (Fin m) = (-J).toClassFunction (Fin m) := by
  refine Subtype.ext (funext fun g ↦ ?_)
  have h0 := h (ofEnd (Matrix.toLin' (g : Matrix (Fin m) (Fin m) k))) (by simp)
  simp only [toClassFunction_apply, HallAlgebra.add_apply, HallAlgebra.neg_apply] at h0 ⊢
  linear_combination h0

/-- `toClassFunction` distributes over finite sums. -/
@[simp]
theorem toClassFunction_sum {ι : Type*} (s : Finset ι) (f : ι → HallAlgebra k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    (∑ i ∈ s, f i).toClassFunction n = ∑ i ∈ s, (f i).toClassFunction n := by
  ext g
  simp [toClassFunction_apply]

/-- The constant function `constOne` restricts to the constant-`1` function on `GL n k`. -/
@[simp]
theorem toClassFunction_constOne (n : Type*) [Fintype n] [DecidableEq n] :
    ((constOne : HallAlgebra k).toClassFunction n).val = 1 := by
  funext g
  simp [toClassFunction_apply, constOne_apply]

/-- Reindexing along `e : n ≃ m` identifies the class functions of `F` on `GL n k` and
`GL m k`. -/
theorem toClassFunction_reindexGL (F : HallAlgebra k) {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) (g : GL n k) :
    (F.toClassFunction n).val g = (F.toClassFunction m).val (e.reindexGL k g) := by
  rw [toClassFunction_apply, toClassFunction_apply, Equiv.coe_reindexGL,
    ofEnd_toLin'_submatrix e.symm (g : Matrix n n k)]

/-- Extend a class function `Y` on `GL n k` by zero to a function on all similarity classes over
`k`. -/
noncomputable def extendByZero (n : Type*) [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) : HallAlgebra k :=
  fun c ↦
    open scoped Classical in
    if h : ∃ g : GL n k, ofEnd (Matrix.toLin' (g : Matrix n n k)) = c then Y.val h.choose else 0

/-- `extendByZero n` maps `0` to `0`. -/
@[simp]
theorem extendByZero_zero (n : Type*) [Fintype n] [DecidableEq n] :
    extendByZero (k := k) n 0 = 0 := by
  classical
  refine ext fun c ↦ ?_
  simp only [extendByZero, zero_apply]
  split_ifs <;> simp

/-- `extendByZero n` is additive. -/
@[simp]
theorem extendByZero_add {n : Type*} [Fintype n] [DecidableEq n]
    (Y₁ Y₂ : ClassFunction ℂ (GL n k)) :
    extendByZero n (Y₁ + Y₂) = extendByZero n Y₁ + extendByZero n Y₂ := by
  classical
  refine ext fun c ↦ ?_
  simp only [extendByZero, add_apply]
  split_ifs <;> simp

/-- `extendByZero n` commutes with complex scalar multiplication. -/
@[simp]
theorem extendByZero_smul {n : Type*} [Fintype n] [DecidableEq n] (a : ℂ)
    (Y : ClassFunction ℂ (GL n k)) :
    extendByZero n (a • Y) = a • extendByZero n Y := by
  classical
  refine ext fun c ↦ ?_
  simp only [extendByZero, smul_apply]
  split_ifs <;> simp

/-- Restricting `extendByZero n Y` back to `GL n k` recovers `Y`. -/
@[simp]
theorem toClassFunction_extendByZero {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) : (extendByZero n Y).toClassFunction n = Y := by
  classical
  refine Subtype.ext (funext fun g ↦ ?_)
  have h : ∃ g' : GL n k, ofEnd (Matrix.toLin' (g' : Matrix n n k)) =
      ofEnd (Matrix.toLin' (g : Matrix n n k)) := ⟨g, rfl⟩
  simp only [toClassFunction_apply, extendByZero, h, ↓reduceDIte]
  exact ClassFunction.eq_of_isConj Y (isConj_of_ofEnd_toLin'_eq h.choose_spec)

/-- Evaluating `extendByZero n Y` on the similarity class of `g : GL n k` gives `Y g`. -/
@[simp]
theorem extendByZero_ofEnd_mulVecLin {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) (g : GL n k) :
    extendByZero n Y (ofEnd (g : Matrix n n k).mulVecLin) = Y.val g := by
  rw [← Matrix.toLin'_apply', ← toClassFunction_apply (extendByZero n Y) g,
    toClassFunction_extendByZero]

/-- Evaluating `extendByZero (Fin n) Y` on the similarity class `⟨n, ConjClasses.mk g⟩` of
`g : GL (Fin n) k` gives `Y g`. -/
@[simp]
theorem extendByZero_mk {n : ℕ} (Y : ClassFunction ℂ (GL (Fin n) k)) (g : GL (Fin n) k) :
    extendByZero (Fin n) Y ⟨n, ConjClasses.mk (g : Matrix (Fin n) (Fin n) k)⟩ = Y.val g := by
  rw [← ofEnd_mulVecLin, extendByZero_ofEnd_mulVecLin]

/-- `extendByZero n Y` is supported in rank `Fintype.card n`. -/
@[simp]
theorem rankPart_extendByZero {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) :
    rankPart (Fintype.card n) (extendByZero n Y) = extendByZero n Y := by
  classical
  refine ext fun c ↦ ?_
  rw [rankPart_apply]
  split_ifs with hdim
  · rfl
  · rw [extendByZero, dite_eq_right_iff.mpr]
    rintro ⟨g, rfl⟩
    exact absurd (dim_ofEnd_toLin' (g : Matrix n n k)) hdim

/-- `extendByZero n Y` vanishes on every similarity class whose dimension differs from `#n`. -/
theorem extendByZero_eq_zero_of_dim_ne {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) {c : SimilarityClass k} (hc : c.dim ≠ Fintype.card n) :
    extendByZero n Y c = 0 := by
  rw [← rankPart_extendByZero Y, rankPart_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hc h).elim

/-- `extendByZero n Y` vanishes on every similarity class whose representative is not invertible. -/
theorem extendByZero_eq_zero_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) {c : SimilarityClass k} (hc : ¬ IsUnit c.rep) :
    extendByZero n Y c = 0 := by
  classical
  rw [extendByZero, dite_eq_right_iff.mpr]
  rintro ⟨g, rfl⟩
  exact absurd (isUnit_rep_ofEnd_toLin' g) hc

/-- Extend a sequence of class functions on `GL (Fin n) k` (for all `n : ℕ`) by zero on
non-invertible similarity classes. -/
noncomputable def ofClassFunction (f : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) :
    HallAlgebra k :=
  fun c ↦ extendByZero (Fin c.dim) (f c.dim) c

/-- `ofClassFunction` maps `0` to `0`. -/
@[simp]
theorem ofClassFunction_zero :
    ofClassFunction (k := k) (0 : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) = 0 := by
  refine ext fun c ↦ ?_
  simp [ofClassFunction]

/-- `ofClassFunction` is additive. -/
@[simp]
theorem ofClassFunction_add (f₁ f₂ : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) :
    ofClassFunction (f₁ + f₂) = ofClassFunction f₁ + ofClassFunction f₂ := by
  refine ext fun c ↦ ?_
  simp [ofClassFunction]

/-- `ofClassFunction` commutes with complex scalar multiplication. -/
@[simp]
theorem ofClassFunction_smul (a : ℂ) (f : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) :
    ofClassFunction (a • f) = a • ofClassFunction f := by
  refine ext fun c ↦ ?_
  simp [ofClassFunction]

/-- `ofClassFunction f` vanishes on every similarity class whose representative is not
invertible. -/
theorem ofClassFunction_eq_zero_of_not_isUnit (f : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k))
    {c : SimilarityClass k} (hc : ¬ IsUnit c.rep) : ofClassFunction f c = 0 :=
  extendByZero_eq_zero_of_not_isUnit (f c.dim) hc

/-- Restricting `ofClassFunction f` to `GL (Fin n) k` recovers `f n`, so the restriction map from
`HallAlgebra k` to `∀ n, ClassFunction ℂ (GL (Fin n) k)` is surjective. -/
@[simp]
theorem toClassFunction_ofClassFunction (f : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) (n : ℕ) :
    (ofClassFunction f).toClassFunction (Fin n) = f n := by
  refine Subtype.ext (funext fun g ↦ ?_)
  have hdim : (ofEnd (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k))).dim = n := by
    rw [dim_ofEnd_toLin', Fintype.card_fin]
  rw [toClassFunction_apply, ofClassFunction]
  have h : ∀ (m : ℕ) (_ : m = n) (c : SimilarityClass k),
      c = ofEnd (Matrix.toLin' (g : Matrix (Fin n) (Fin n) k)) →
      extendByZero (Fin m) (f m) c = (f n).val g := by
    rintro m rfl _ rfl
    rw [Matrix.toLin'_apply', extendByZero_ofEnd_mulVecLin]
  exact h _ hdim _ rfl

/-- Evaluating `ofClassFunction f` on the similarity class of `g : GL (Fin n) k` gives `f n g`. -/
@[simp]
theorem ofClassFunction_mk (f : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) {n : ℕ}
    (g : GL (Fin n) k) :
    ofClassFunction f ⟨n, ConjClasses.mk (g : Matrix (Fin n) (Fin n) k)⟩ = (f n).val g := by
  rw [← ofEnd_mulVecLin, ← Matrix.toLin'_apply', ← toClassFunction_apply (ofClassFunction f) g,
    toClassFunction_ofClassFunction]

/-- A function `F : HallAlgebra k` vanishes on `GL (Fin n) k` for every `n` if and only if it
vanishes on every invertible similarity class. -/
theorem forall_toClassFunction_eq_zero_iff (F : HallAlgebra k) :
    (∀ n : ℕ, F.toClassFunction (Fin n) = 0) ↔ ∀ c : SimilarityClass k, IsUnit c.rep → F c = 0 := by
  refine ⟨fun h c hc ↦ ?_, fun h n ↦ Subtype.ext (funext fun g ↦ ?_)⟩
  · obtain ⟨g, hg⟩ := (isUnit_rep_iff c).mp hc
    rw [← hg, ← toClassFunction_apply F g, h c.dim]
    simp
  · rw [toClassFunction_apply]
    exact h _ (isUnit_rep_ofEnd_toLin' g)

/-! ### The product -/

section Mul

/-- The *induction product*: `(A ∗ A′)(c)` is the sum, over the subspaces `W` invariant under the
chosen representative `g` of `c`, of `A` at the class of `g` on `W` times `A′` at the class of
`g` on the quotient by `W`. By `mul_ofEnd` any representative gives the same sum. The sum is a
`finsum`; it is meant for finite `k`, where there are finitely many invariant subspaces. For
infinite `k` the `finsum` may be a junk `0`. The lemmas of this section hold for any field, while
the ring laws (`instCommRing`, `instAlgebra`) and `isUnit_constOne` assume `Finite k`. -/
noncomputable instance : Mul (HallAlgebra k) where
  mul F H c := ∑ᶠ W : c.rep.invtSubmodule,
    F (ofEnd (c.rep.invtRestrict W.prop)) * H (ofEnd (c.rep.invtQuot W.prop))

variable {V V' : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V'] {g : Module.End k V}
  {g' : Module.End k V'}

/-- The sum defining the product is the same for endomorphisms intertwined by a linear
isomorphism. -/
private theorem finsum_invtSubmodule_congr (F H : HallAlgebra k) (e : V ≃ₗ[k] V')
    (he : ∀ x, e (g x) = g' (e x)) :
    ∑ᶠ W : g.invtSubmodule, F (ofEnd (g.invtRestrict W.prop)) * H (ofEnd (g.invtQuot W.prop)) =
      ∑ᶠ U : g'.invtSubmodule,
        F (ofEnd (g'.invtRestrict U.prop)) * H (ofEnd (g'.invtQuot U.prop)) := by
  have he' (x : V') : e.symm (g' x) = g (e.symm x) := by
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  -- Preimage under `e` and under `e⁻¹` are inverse bijections of the invariant subspaces.
  let E : g'.invtSubmodule ≃ g.invtSubmodule :=
    { toFun U := ⟨_, Submodule.comap_mem_invtSubmodule e.toLinearMap he U.prop⟩
      invFun W := ⟨_, Submodule.comap_mem_invtSubmodule e.symm.toLinearMap he' W.prop⟩
      left_inv U := by ext; simp
      right_inv W := by ext; simp }
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun U ↦ ?_
  simp only [E, Equiv.coe_fn_mk]
  rw [ofEnd_invtRestrict_comap e.toLinearMap he e.injective U.prop (by simp),
    ofEnd_invtQuot_comap e.toLinearMap he e.surjective U.prop]

/-- The product at the class of an endomorphism `g` of any finite-dimensional space `V` is the sum,
over the `g`-invariant subspaces `W`, of `A` at the class of `g` on `W` times `A′` at the class of
`g` on `V ⧸ W`. -/
theorem mul_ofEnd (F H : HallAlgebra k) (g : Module.End k V) :
    (F * H) (ofEnd g) =
      ∑ᶠ W : g.invtSubmodule,
        F (ofEnd (g.invtRestrict W.prop)) * H (ofEnd (g.invtQuot W.prop)) := by
  obtain ⟨e, he⟩ := ofEnd_eq_iff.1 (ofEnd_rep (ofEnd g))
  exact finsum_invtSubmodule_congr F H e he

/-- `mul_ofEnd` as a sum over a finite type. -/
theorem mul_ofEnd_eq_sum [Fintype g.invtSubmodule] (F H : HallAlgebra k) :
    (F * H) (ofEnd g) =
      ∑ W : g.invtSubmodule, F (ofEnd (g.invtRestrict W.prop)) * H (ofEnd (g.invtQuot W.prop)) := by
  rw [mul_ofEnd, finsum_eq_sum_of_fintype]

/-- If `A` vanishes on classes of size less than `m` and `A′` on classes of size less than `n`,
then `A ∗ A′` vanishes on classes of size less than `m + n`. -/
theorem mul_apply_eq_zero_of_dim_lt {F H : HallAlgebra k} {m n : ℕ}
    (hF : ∀ c : SimilarityClass k, c.dim < m → F c = 0)
    (hH : ∀ c : SimilarityClass k, c.dim < n → H c = 0) (c : SimilarityClass k)
    (hc : c.dim < m + n) : (F * H) c = 0 := by
  -- The sizes of `W` and of the quotient add up to `c.dim < m + n`, so one factor vanishes.
  rw [← ofEnd_rep c, mul_ofEnd]
  refine finsum_eq_zero_of_forall_eq_zero fun W ↦ ?_
  have h_dims := (W : Submodule k (Fin c.dim → k)).finrank_quotient_add_finrank
  rw [finrank_fin_fun] at h_dims
  rcases lt_or_ge (finrank k W) m with h_lt | h_ge
  · rw [hF _ (by simpa using h_lt), zero_mul]
  · rw [hH _ (by simp; omega), mul_zero]

/-- If `A` vanishes on classes of size greater than `m` and `A′` on classes of size greater than
`n`, then `A ∗ A′` vanishes on classes of size greater than `m + n`. -/
theorem mul_apply_eq_zero_of_lt_dim {F H : HallAlgebra k} {m n : ℕ}
    (hF : ∀ c : SimilarityClass k, m < c.dim → F c = 0)
    (hH : ∀ c : SimilarityClass k, n < c.dim → H c = 0) (c : SimilarityClass k)
    (hc : m + n < c.dim) : (F * H) c = 0 := by
  -- The sizes of `W` and of the quotient add up to `c.dim > m + n`, so one factor vanishes.
  rw [← ofEnd_rep c, mul_ofEnd]
  refine finsum_eq_zero_of_forall_eq_zero fun W ↦ ?_
  have h_dims := (W : Submodule k (Fin c.dim → k)).finrank_quotient_add_finrank
  rw [finrank_fin_fun] at h_dims
  rcases lt_or_ge m (finrank k W) with h_gt | h_le
  · rw [hF _ (by simpa using h_gt), zero_mul]
  · rw [hH _ (by simp; omega), mul_zero]

/-- The induction product of a rank-`m` element and a rank-`n` element is supported in rank
`m + n`. -/
@[simp]
theorem rankPart_mul_rankPart (m n : ℕ) (F H : HallAlgebra k) :
    rankPart (m + n) (rankPart m F * rankPart n H) = rankPart m F * rankPart n H := by
  rw [rankPart_eq_self_iff]
  intro c hc
  rcases lt_or_gt_of_ne hc with h_lt | h_gt
  · exact mul_apply_eq_zero_of_dim_lt
      (fun d hd ↦ by simp [hd.ne]) (fun d hd ↦ by simp [hd.ne]) c h_lt
  · exact mul_apply_eq_zero_of_lt_dim
      (fun d hd ↦ by simp [hd.ne']) (fun d hd ↦ by simp [hd.ne']) c h_gt

/-- The rank-`m` part of a Hall-algebra product decomposes over complementary rank parts. -/
theorem rankPart_mul [Finite k] (m : ℕ) (F H : HallAlgebra k) :
    rankPart m (F * H) = ∑ r ∈ Finset.range (m + 1), rankPart r F * rankPart (m - r) H := by
  classical
  let _ := Fintype.ofFinite k
  refine ext_ofEnd fun n g ↦ ?_
  rw [rankPart_apply, dim_ofEnd, Module.finrank_fin_fun, finset_sum_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte, mul_ofEnd_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    have hadd := Submodule.finrank_quotient_add_finrank (W : Submodule k (Fin n → k))
    rw [Module.finrank_fin_fun] at hadd
    have hquot : Module.finrank k ((Fin n → k) ⧸ (W : Submodule k (Fin n → k))) =
        n - Module.finrank k W := by omega
    rw [Finset.sum_eq_single (Module.finrank k (W : Submodule k (Fin n → k)))]
    · simp only [rankPart_apply, dim_ofEnd, ↓reduceIte, hquot]
    · intro r _ hr; simp [rankPart_apply, dim_ofEnd, Ne.symm hr]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hnm, ↓reduceIte]
    refine (Finset.sum_eq_zero fun r hr ↦ ?_).symm
    have hsupp := rankPart_mul_rankPart r (m - r) F H
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))] at hsupp
    rw [← hsupp, rankPart_apply, dim_ofEnd, Module.finrank_fin_fun]; simp [hnm]

/-- The value of `A ∗ A′` at a class `c` only depends on the values of `A′` at classes of size at
most `c.dim`. -/
theorem mul_apply_congr_right (F : HallAlgebra k) {H H' : HallAlgebra k} (c : SimilarityClass k)
    (h : ∀ c' : SimilarityClass k, c'.dim ≤ c.dim → H c' = H' c') : (F * H) c = (F * H') c := by
  rw [← ofEnd_rep c, mul_ofEnd, mul_ofEnd]
  refine finsum_congr fun W ↦ ?_
  rw [h]
  simpa using (W : Submodule k (Fin c.dim → k)).finrank_quotient_le

end Mul

/-! ### The ring laws -/

section Ring

attribute [local instance low] Fintype.ofFinite

variable {V : Type*} [AddCommGroup V] [Module k V]

variable [Finite k] [Module.Finite k V]

omit [Finite k] in
/-- The induction product with `0` on the left vanishes. -/
protected theorem zero_mul (F : HallAlgebra k) : 0 * F = 0 :=
  ext_ofEnd fun _ g ↦ by simp [mul_ofEnd]

omit [Finite k] in
/-- The induction product with `0` on the right vanishes. -/
protected theorem mul_zero (F : HallAlgebra k) : F * 0 = 0 :=
  ext_ofEnd fun _ g ↦ by simp [mul_ofEnd]

/-- The induction product distributes over sums on the right. -/
protected theorem left_distrib (F G H : HallAlgebra k) : F * (G + H) = F * G + F * H := by
  refine ext_ofEnd fun _ g ↦ ?_
  simp [mul_ofEnd_eq_sum, mul_add, Finset.sum_add_distrib]

/-- The induction product distributes over sums on the left. -/
protected theorem right_distrib (F G H : HallAlgebra k) : (F + G) * H = F * H + G * H := by
  refine ext_ofEnd fun _ g ↦ ?_
  simp [mul_ofEnd_eq_sum, add_mul, Finset.sum_add_distrib]

/-- The indicator of the classes of size `0` is a left unit for the induction product. -/
protected theorem one_mul (F : HallAlgebra k) : 1 * F = F := by
  refine ext_ofEnd fun _ g ↦ ?_
  -- Only `W = ⊥` contributes, and there the quotient map is the identity.
  rw [mul_ofEnd_eq_sum, Finset.sum_eq_single ⟨⊥, Module.End.invtSubmodule.bot_mem g⟩
    (fun W _ hW ↦ ?_) (by simp)]
  · rw [one_apply, ite_eq_left (by simp), one_mul, ofEnd_invtQuot_eq_of_surjective (g' := g)
      LinearMap.id (fun _ ↦ rfl) _ Function.surjective_id (by simp)]
  · have : W.val ≠ ⊥ := fun h ↦ hW (Subtype.ext h)
    simp [one_apply, Submodule.finrank_eq_zero, this]

/-- The indicator of the classes of size `0` is a right unit for the induction product. -/
protected theorem mul_one (F : HallAlgebra k) : F * 1 = F := by
  refine ext_ofEnd fun _ g ↦ ?_
  -- Only `W = ⊤` contributes, and there the restriction is `g` itself.
  rw [mul_ofEnd_eq_sum, Finset.sum_eq_single ⟨⊤, Module.End.invtSubmodule.top_mem g⟩
    (fun W _ hW ↦ ?_) (by simp)]
  · rw [one_apply, ite_eq_left (by simp [finrank_zero_of_subsingleton]), mul_one,
      ofEnd_invtRestrict_eq_of_injective (g := g) LinearMap.id (fun _ ↦ rfl) _
        Function.injective_id (by simp)]
  · have : W.val ≠ ⊤ := fun h ↦ hW (Subtype.ext h)
    have h_add := W.val.finrank_quotient_add_finrank
    have h_lt := Submodule.finrank_lt this
    rw [one_apply, ite_eq_right (by simp; omega), mul_zero]

open scoped Classical in
/-- The product at the class of `g` on a `g`-invariant subspace `W` is the sum, over the
`g`-invariant subspaces `U ≤ W`, of `A` at the class of `g` on `U` times `A′` at the class of `g`
on `W ⧸ U`: the invariant subspaces of `g` on `W` are the invariant subspaces of `g` inside `W`. -/
theorem mul_ofEnd_invtRestrict (F G : HallAlgebra k) (g : Module.End k V)
    [Fintype g.invtSubmodule] (W : g.invtSubmodule) :
    (F * G) (ofEnd (g.invtRestrict W.prop)) =
      ∑ U ∈ Finset.univ.filter (fun U : g.invtSubmodule ↦ U.val ≤ W.val),
        F (ofEnd (g.invtRestrict U.prop)) * G (ofEnd ((g.invtRestrict W.prop).invtQuot
          (Submodule.comap_mem_invtSubmodule W.val.subtype (g.coe_invtRestrict_apply W.prop)
            U.prop))) := by
  rw [mul_ofEnd_eq_sum,
    ← Finset.filter_true_of_mem (s := Finset.univ)
      (p := fun U' ↦ LinearMap.ker W.val.subtype ≤ U'.val)
      (by simp),
    LinearMap.sum_invtSubmodule_comap W.val.subtype (g.coe_invtRestrict_apply W.prop)]
  simp only [Submodule.range_subtype]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [ofEnd_invtRestrict_comap _ (g.coe_invtRestrict_apply W.prop)
    W.val.injective_subtype U.prop (by simpa using (Finset.mem_filter.1 hU).2)]

/-- The term of a chain `U ≤ W` of invariant subspaces in the two iterated products. -/
private noncomputable def chainTerm (F G H : HallAlgebra k) (g : Module.End k V)
    (U W : g.invtSubmodule) : ℂ :=
  F (ofEnd (g.invtRestrict U.prop)) * G (ofEnd ((g.invtRestrict W.prop).invtQuot
    (Submodule.comap_mem_invtSubmodule W.val.subtype (g.coe_invtRestrict_apply W.prop) U.prop))) *
    H (ofEnd (g.invtQuot W.prop))

open scoped Classical in
/-- `((A ∗ B) ∗ C)(g)` is the sum of `chainTerm` over the chains `U ≤ W`, grouped by `W`. -/
private theorem mul_mul_ofEnd_term (F G H : HallAlgebra k) (g : Module.End k V)
    (W : g.invtSubmodule) [Fintype g.invtSubmodule] :
    (F * G) (ofEnd (g.invtRestrict W.prop)) * H (ofEnd (g.invtQuot W.prop)) =
      ∑ U ∈ Finset.univ.filter (fun U : g.invtSubmodule ↦ U.val ≤ W.val),
        chainTerm F G H g U W := by
  rw [mul_ofEnd_invtRestrict, Finset.sum_mul]
  simp only [chainTerm]

open scoped Classical in
/-- `(A ∗ (B ∗ C))(g)` is the sum of `chainTerm` over the chains `U ≤ W`, grouped by `U`. -/
private theorem mul_ofEnd_mul_term (F G H : HallAlgebra k) (g : Module.End k V)
    (U : g.invtSubmodule) [Fintype g.invtSubmodule] :
    F (ofEnd (g.invtRestrict U.prop)) * (G * H) (ofEnd (g.invtQuot U.prop)) =
      ∑ W ∈ Finset.univ.filter (fun W : g.invtSubmodule ↦ U.val ≤ W.val),
        chainTerm F G H g U W := by
  -- The invariant subspaces of `g` on `V ⧸ U` are the images of those containing `U`.
  have key := LinearMap.sum_invtSubmodule_comap U.val.mkQ
    (fun x ↦ (g.invtQuot_mk U.prop x).symm) (chainTerm F G H g U)
  rw [U.val.ker_mkQ, Finset.filter_true_of_mem (s := Finset.univ)
    (p := fun W' : (g.invtQuot U.prop).invtSubmodule ↦ W'.val ≤ LinearMap.range U.val.mkQ)
    (by simp)] at key
  rw [mul_ofEnd_eq_sum, Finset.mul_sum, key]
  refine Finset.sum_congr rfl fun W' _ ↦ ?_
  rw [chainTerm, ofEnd_invtQuot_invtRestrict_comap_mkQ U.prop W'.prop,
    ofEnd_invtQuot_comap _ (fun x ↦ (g.invtQuot_mk U.prop x).symm) U.val.mkQ_surjective W'.prop,
    mul_assoc]

/-- The induction product is associative. -/
protected theorem mul_assoc (F G H : HallAlgebra k) : F * G * H = F * (G * H) := by
  classical
  refine ext_ofEnd fun _ g ↦ ?_
  -- Both sides are sums over the chains `U ≤ W` of invariant subspaces.
  rw [mul_ofEnd_eq_sum, mul_ofEnd_eq_sum]
  simp only [mul_mul_ofEnd_term, mul_ofEnd_mul_term]
  exact Finset.sum_comm' (by simp)

/-- The induction product is commutative. -/
protected theorem mul_comm (F H : HallAlgebra k) : F * H = H * F := by
  refine ext_ofEnd fun _ g ↦ ?_
  -- Replace `g` by its transpose on the left; annihilators match the invariant subspaces of `g`
  -- and of its transpose, exchanging subspaces and quotients.
  conv_lhs => rw [← ofEnd_dualMap g]
  rw [mul_ofEnd_eq_sum, mul_ofEnd_eq_sum]
  let E : g.invtSubmodule ≃ Module.End.invtSubmodule g.dualMap :=
    { toFun W := ⟨_, Submodule.dualAnnihilator_mem_invtSubmodule W.prop⟩
      invFun W := ⟨_, Submodule.dualCoannihilator_mem_invtSubmodule W.prop⟩
      left_inv W := Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
      right_inv W := Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq }
  refine (Fintype.sum_equiv E _ _ fun W ↦ ?_).symm
  simp only [E, Equiv.coe_fn_mk, ofEnd_invtRestrict_dualAnnihilator W.prop,
    ofEnd_invtQuot_dualAnnihilator W.prop, mul_comm]

/-- For finite `k`, the induction product makes the class functions on all square matrices a
commutative ring, with unit the indicator of the classes of size `0`. -/
noncomputable instance instCommRing : CommRing (HallAlgebra k) where
  __ := (inferInstance : AddCommGroup (HallAlgebra k))
  mul_assoc := HallAlgebra.mul_assoc
  one_mul := HallAlgebra.one_mul
  mul_one := HallAlgebra.mul_one
  zero_mul := HallAlgebra.zero_mul
  mul_zero := HallAlgebra.mul_zero
  left_distrib := HallAlgebra.left_distrib
  right_distrib := HallAlgebra.right_distrib
  mul_comm := HallAlgebra.mul_comm

/-- For finite `k`, the class functions on all square matrices form a `ℂ`-algebra under the
induction product, with `ℂ` acting pointwise. -/
noncomputable instance instAlgebra : Algebra ℂ (HallAlgebra k) :=
  Algebra.ofModule
    (fun a F H ↦ ext_ofEnd fun _ g ↦ by
      -- Scalars come out of every term of the sum defining the product.
      simp [mul_ofEnd_eq_sum, Finset.mul_sum, mul_assoc])
    (fun a F H ↦ ext_ofEnd fun _ g ↦ by
      simp [mul_ofEnd_eq_sum, Finset.mul_sum, mul_left_comm])

/-! ### The constant function `𝟙` is a unit -/

/-- `(1 - 𝟙)^m` vanishes on the classes of size less than `m`. -/
theorem one_sub_constOne_pow_apply_eq_zero (m : ℕ) (c : SimilarityClass k) (hc : c.dim < m) :
    ((1 - constOne : HallAlgebra k) ^ m) c = 0 := by
  induction m generalizing c with
  | zero => exact absurd hc (Nat.not_lt_zero _)
  | succ m ih =>
    -- `1 - 𝟙` vanishes in size `0`, and such bounds add under products.
    rw [pow_succ]
    refine mul_apply_eq_zero_of_dim_lt ih (fun c hc ↦ ?_) c hc
    simp [one_apply, show c.dim = 0 by omega]

/-- The truncated geometric series `c ↦ ∑ i ≤ c.dim, (1 - 𝟙)^i c` inverting `constOne` in
`HallAlgebra k`. -/
noncomputable def moebiusSeries : HallAlgebra k :=
  fun c ↦ ∑ i ∈ Finset.range (c.dim + 1), ((1 - constOne : HallAlgebra k) ^ i) c

/-- Evaluation of `moebiusSeries` at a similarity class `c`. -/
@[simp]
theorem moebiusSeries_apply (c : SimilarityClass k) :
    moebiusSeries c = ∑ i ∈ Finset.range (c.dim + 1), ((1 - constOne : HallAlgebra k) ^ i) c := by
  rfl

/-- `𝟙` multiplies `moebiusSeries` to `1`. -/
theorem constOne_mul_moebiusSeries : (constOne : HallAlgebra k) * moebiusSeries = 1 := by
  -- The geometric series in `E = 1 - 𝟙` is finite at each class, since `E ^ i` vanishes on the
  -- classes of size less than `i`; its sum inverts `𝟙 = 1 - E`.
  let E : HallAlgebra k := 1 - constOne
  refine ext fun c ↦ ?_
  have h_trunc : ((constOne : HallAlgebra k) * moebiusSeries : HallAlgebra k) c =
      ((constOne : HallAlgebra k) * ∑ i ∈ Finset.range (c.dim + 1), E ^ i) c := by
    refine mul_apply_congr_right _ c fun c' hc' ↦ ?_
    rw [moebiusSeries_apply, finset_sum_apply]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i hi hi' ↦ ?_
    exact one_sub_constOne_pow_apply_eq_zero i c' (by simp at hi hi'; omega)
  have h_one : (constOne : HallAlgebra k) = 1 - E := by simp [E]
  rw [h_trunc, h_one, mul_neg_geom_sum, sub_apply,
    one_sub_constOne_pow_apply_eq_zero _ c (by omega), sub_zero]

/-- The constant function `𝟙` is invertible for the induction product. -/
theorem isUnit_constOne : IsUnit (constOne : HallAlgebra k) :=
  IsUnit.of_mul_eq_one _ constOne_mul_moebiusSeries

/-- The inverse `μ = 𝟙⁻¹` of the constant function `𝟙` for the induction product. -/
noncomputable def moebius : HallAlgebra k :=
  Ring.inverse constOne

/-- `μ` is a right inverse of `𝟙`. -/
@[simp]
theorem constOne_mul_moebius : (constOne : HallAlgebra k) * moebius = 1 :=
  Ring.mul_inverse_cancel _ isUnit_constOne

/-- `μ` is a left inverse of `𝟙`. -/
@[simp]
theorem moebius_mul_constOne : (moebius : HallAlgebra k) * constOne = 1 :=
  Ring.inverse_mul_cancel _ isUnit_constOne

/-- The Möbius function `moebius = constOne⁻¹` equals the truncated geometric series
`moebiusSeries`. -/
theorem moebius_eq_moebiusSeries : (moebius : HallAlgebra k) = moebiusSeries := by
  calc (moebius : HallAlgebra k) = moebius * (constOne * moebiusSeries) := by
        rw [constOne_mul_moebiusSeries, mul_one]
    _ = moebiusSeries := by rw [← mul_assoc, moebius_mul_constOne, one_mul]

/-- Finite geometric-series formula for `moebius = constOne⁻¹` at a similarity class `c`. -/
theorem moebius_apply_eq_sum (c : SimilarityClass k) :
    moebius c = ∑ i ∈ Finset.range (c.dim + 1), ((1 - constOne : HallAlgebra k) ^ i) c := by
  rw [moebius_eq_moebiusSeries, moebiusSeries_apply]

open scoped Classical in
/-- For a `g`-invariant subspace `W`, the values of `μ` at the restrictions of `g` to the
`g`-invariant subspaces `U ≤ W` sum to `1` if `W = 0` and to `0` otherwise. This is `μ ∗ 𝟙 = 1`
at the class of `g` on `W`. -/
theorem _root_.Module.End.sum_moebius_ofEnd_invtRestrict (g : Module.End k V)
    [Fintype g.invtSubmodule] (W : g.invtSubmodule) :
    ∑ U ∈ Finset.univ.filter (fun U : g.invtSubmodule ↦ U ≤ W),
      moebius (ofEnd (g.invtRestrict U.prop)) = if W = ⊥ then 1 else 0 := by
  have h := congrArg (· (ofEnd (g.invtRestrict W.prop))) (moebius_mul_constOne (k := k))
  simp only [mul_ofEnd_invtRestrict, constOne_apply, mul_one, one_apply, dim_ofEnd,
    Submodule.finrank_eq_zero, Subtype.coe_le_coe] at h
  have hW : W = ⊥ ↔ (W : Submodule k V) = ⊥ := Module.End.invtSubmodule.mk_eq_bot_iff g W.prop
  simp only [hW, ← h]

/-- At the class of `g`, the sum of `μ` at the classes of `g` on the `g`-invariant subspaces is the
value of the unit `1`. -/
theorem _root_.Module.End.sum_moebius_invtRestrict_eq_one_apply {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] (g : Module.End k V) [Fintype g.invtSubmodule] :
    ∑ U : g.invtSubmodule, moebius (ofEnd (g.invtRestrict U.prop)) =
      (1 : HallAlgebra k) (ofEnd g) := by
  rw [← moebius_mul_constOne, mul_ofEnd_eq_sum]
  simp

/-- `μ` is `1` on the class of size `0`. -/
@[simp]
theorem moebius_eq_one_of_dim_eq_zero {o : SimilarityClass k} (h : o.dim = 0) : moebius o = 1 := by
  have := Fintype.ofFinite o.rep.invtSubmodule
  have : Subsingleton (Fin o.dim → k) := by rw [h]; infer_instance
  have key := o.rep.sum_moebius_invtRestrict_eq_one_apply
  simp only [ofEnd_rep, one_apply, h, ↓reduceIte] at key
  -- The only invariant subspace of the zero space is `⊥`, and its class is `o`.
  rwa [Fintype.sum_subsingleton _ ⊥,
    eq_of_dim_eq_zero (c := ofEnd (o.rep.invtRestrict (⊥ : o.rep.invtSubmodule).prop)) (by simp)
      h] at key

/-- The rank-`0` component of `moebius` is `1`. -/
@[simp]
theorem rankPart_zero_moebius : rankPart 0 (moebius : HallAlgebra k) = 1 := by
  ext c
  simp only [rankPart_apply, one_apply]
  split_ifs with hc
  · exact moebius_eq_one_of_dim_eq_zero hc
  · rfl

/-- **Rank-induction approximation in a Möbius-closed subring of `HallAlgebra k`.** Given a subring
`S ≤ HallAlgebra k` containing `constOne` and closed under pointwise multiplication by `moebius`,
and elements `F, B, E : HallAlgebra k` satisfying `F * constOne = -B`, `E c = B c * moebius c`,
`F = E * constOne`, and `(c ↦ F c * moebius c) ∈ S`, for every `N : ℕ` there exists `J ∈ S`
such that `F + J` vanishes on all similarity classes of dimension `< N`. -/
theorem exists_mem_add_apply_eq_zero_of_dim_lt (S : Subring (HallAlgebra k))
    (h1 : constOne ∈ S)
    (hμ : ∀ G ∈ S, (fun c ↦ G c * moebius c : HallAlgebra k) ∈ S)
    {F B E : HallAlgebra k} (hFB : F * constOne = -B) (hE : ∀ c, E c = B c * moebius c)
    (hF : F = E * constOne) (hI : (fun c ↦ F c * moebius c : HallAlgebra k) ∈ S) (N : ℕ) :
    ∃ J ∈ S, ∀ c : SimilarityClass k, c.dim < N → (F + J : HallAlgebra k) c = 0 := by
  induction N with
  | zero => exact ⟨constOne, h1, nofun⟩
  | succ N ih =>
    obtain ⟨J, hJ, hJ_vanish⟩ := ih
    let A : HallAlgebra k := fun c ↦ F c * moebius c
    let D : HallAlgebra k := fun c ↦ (J * constOne - J : HallAlgebra k) c * moebius c
    refine ⟨(A - D) * constOne,
      mul_mem (sub_mem hI (hμ _ (sub_mem (mul_mem hJ h1) hJ))) h1, fun c hc ↦ ?_⟩
    have h_add : F + (A - D) * constOne = (E + (A - D)) * constOne := by rw [add_mul, ← hF]
    rw [h_add]
    refine mul_apply_eq_zero_of_dim_lt (m := N + 1) (n := 0) (fun a ha ↦ ?_)
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) c hc
    have h0 : ((F + J) * (1 - constOne) ^ 1 : HallAlgebra k) a = 0 :=
      mul_apply_eq_zero_of_dim_lt hJ_vanish (one_sub_constOne_pow_apply_eq_zero 1) a ha
    rw [pow_one, mul_sub, mul_one, add_mul, hFB] at h0
    simp only [sub_eq_add_neg, HallAlgebra.add_apply, HallAlgebra.neg_apply, hE, A, D] at h0 ⊢
    linear_combination moebius a * h0

end Ring

/-! ### Green's cuspidal functions -/

section Green

variable (K : Type*) [Field K] [Algebra k K]

/-- The eigenvalue sum `β_η` of a function `η : K → ℂ` on a field `K ⊇ k`: the class function
sending a class to the sum of `η` over the roots in `K` of its characteristic polynomial, counted
with multiplicity. -/
noncomputable def eigenvalueSum (η : K → ℂ) : HallAlgebra k :=
  fun c ↦ ((c.charpoly.aroots K).map η).sum

/-- The eigenvalue sum at a class is the sum of `η` over the roots in `K` of its characteristic
polynomial. -/
theorem eigenvalueSum_apply (η : K → ℂ) (c : SimilarityClass k) :
    eigenvalueSum K η c = ((c.charpoly.aroots K).map η).sum :=
  (rfl)

/-- The eigenvalue sum at the class of `g` is the sum of `η` over the roots of the
characteristic polynomial of `g`. -/
@[simp]
theorem eigenvalueSum_ofEnd (η : K → ℂ) {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (g : Module.End k V) :
    eigenvalueSum K η (ofEnd g) = ((g.charpoly.aroots K).map η).sum := by
  rw [eigenvalueSum, charpoly_ofEnd]

/-- The eigenvalue sum of the zero function is `0`. -/
@[simp]
theorem eigenvalueSum_zero : (eigenvalueSum K (0 : K → ℂ) : HallAlgebra k) = 0 :=
  ext_ofEnd fun _ g ↦ by simp [eigenvalueSum_ofEnd]

/-- The eigenvalue sum is additive in `η : K → ℂ`. -/
@[simp]
theorem eigenvalueSum_add (η₁ η₂ : K → ℂ) :
    (eigenvalueSum K (η₁ + η₂) : HallAlgebra k) = eigenvalueSum K η₁ + eigenvalueSum K η₂ :=
  ext_ofEnd fun _ g ↦ by simp [eigenvalueSum_ofEnd]

/-- The eigenvalue sum commutes with complex scalar multiplication in `η : K → ℂ`. -/
@[simp]
theorem eigenvalueSum_smul (c : ℂ) (η : K → ℂ) :
    (eigenvalueSum K (c • η) : HallAlgebra k) = c • eigenvalueSum K η :=
  ext_ofEnd fun _ g ↦ by
    simp only [eigenvalueSum_ofEnd, smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Multiset.sum_map_mul_left]

/-- The eigenvalue sum commutes with negation in `η : K → ℂ`. -/
@[simp]
theorem eigenvalueSum_neg (η : K → ℂ) :
    (eigenvalueSum K (-η) : HallAlgebra k) = -eigenvalueSum K η := by
  have h : (-η : K → ℂ) = (-1 : ℂ) • η := by ext x; simp
  rw [h, eigenvalueSum_smul, neg_one_smul]

/-- The eigenvalue sum commutes with subtraction in `η : K → ℂ`. -/
@[simp]
theorem eigenvalueSum_sub (η₁ η₂ : K → ℂ) :
    (eigenvalueSum K (η₁ - η₂) : HallAlgebra k) = eigenvalueSum K η₁ - eigenvalueSum K η₂ := by
  rw [sub_eq_add_neg, eigenvalueSum_add, eigenvalueSum_neg, sub_eq_add_neg]

/-- If `η₁` and `η₂` agree on every root of `g.charpoly` in `K`, then they have the same
eigenvalue sum at `g`. -/
theorem eigenvalueSum_ofEnd_congr {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {g : Module.End k V} {η₁ η₂ : K → ℂ}
    (h : ∀ x ∈ g.charpoly.aroots K, η₁ x = η₂ x) :
    (eigenvalueSum K η₁ : HallAlgebra k) (ofEnd g) = eigenvalueSum K η₂ (ofEnd g) := by
  rw [eigenvalueSum_ofEnd, eigenvalueSum_ofEnd]
  exact congrArg Multiset.sum (Multiset.map_congr rfl h)

/-- On an invertible endomorphism `g`, the eigenvalue sum `eigenvalueSum K η (ofEnd g)` depends
only on the values of `η` on nonzero elements of `K`. -/
theorem eigenvalueSum_ofEnd_congr_of_isUnit {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {g : Module.End k V} (hg : IsUnit g) {η₁ η₂ : K → ℂ}
    (hη : ∀ x : K, x ≠ 0 → η₁ x = η₂ x) :
    (eigenvalueSum K η₁ : HallAlgebra k) (ofEnd g) = eigenvalueSum K η₂ (ofEnd g) := by
  have h0 := LinearMap.zero_notMem_aroots_charpoly hg K
  exact eigenvalueSum_ofEnd_congr K fun α hα ↦ hη α fun h ↦ h0 (h ▸ hα)

/-- On invertible matrices `GL n k`, the eigenvalue sum `eigenvalueSum K η` depends only on the
values of `η` on nonzero elements of `K`. -/
theorem toClassFunction_eigenvalueSum_congr {η₁ η₂ : K → ℂ} (hη : ∀ x : K, x ≠ 0 → η₁ x = η₂ x)
    (n : Type*) [Fintype n] [DecidableEq n] :
    (eigenvalueSum (k := k) K η₁).toClassFunction n =
      (eigenvalueSum (k := k) K η₂).toClassFunction n := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [toClassFunction_apply, toClassFunction_apply]
  exact eigenvalueSum_ofEnd_congr_of_isUnit K (Matrix.isUnit_mulVecLin_iff.mpr g.isUnit) hη

variable {V V' W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup V']
  [Module k V'] [Module.Finite k V'] [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- If the characteristic polynomial of `g` is the product of those of `a` and `b`, the eigenvalue
sum at `g` is the sum of those at `a` and at `b`. -/
theorem eigenvalueSum_ofEnd_eq_add_of_charpoly_eq_mul (η : K → ℂ) {g : Module.End k V}
    {a : Module.End k V'} {b : Module.End k W} (h : g.charpoly = a.charpoly * b.charpoly) :
    eigenvalueSum K η (ofEnd g) = eigenvalueSum K η (ofEnd a) + eigenvalueSum K η (ofEnd b) := by
  rw [eigenvalueSum_ofEnd, eigenvalueSum_ofEnd, eigenvalueSum_ofEnd, h,
    Polynomial.aroots_mul (mul_ne_zero a.charpoly_monic.ne_zero b.charpoly_monic.ne_zero),
    Multiset.map_add, Multiset.sum_add]

/-- The eigenvalue sum is additive along an invariant subspace and its quotient. -/
theorem eigenvalueSum_ofEnd_eq_add (η : K → ℂ) {g : Module.End k V} {U : Submodule k V}
    (hU : U ∈ g.invtSubmodule) :
    eigenvalueSum K η (ofEnd g) = eigenvalueSum K η (ofEnd (g.invtRestrict hU)) +
      eigenvalueSum K η (ofEnd (g.invtQuot hU)) :=
  eigenvalueSum_ofEnd_eq_add_of_charpoly_eq_mul K η
    (Module.End.charpoly_invtRestrict_mul_charpoly_invtQuot hU).symm

/-- The eigenvalue sum of a block diagonal map is the sum of those of the blocks. -/
theorem eigenvalueSum_ofEnd_prodMap (η : K → ℂ) (a : Module.End k V) (b : Module.End k W) :
    eigenvalueSum K η (ofEnd (a.prodMap b)) =
      eigenvalueSum K η (ofEnd a) + eigenvalueSum K η (ofEnd b) :=
  eigenvalueSum_ofEnd_eq_add_of_charpoly_eq_mul K η (LinearMap.charpoly_prodMap a b)

/-- The eigenvalue sum vanishes on the class of size `0`. -/
theorem eigenvalueSum_eq_zero_of_dim_eq_zero (η : K → ℂ) {o : SimilarityClass k} (h : o.dim = 0) :
    eigenvalueSum K η o = 0 := by
  have : Subsingleton (Fin o.dim → k) := by rw [h]; infer_instance
  rw [← ofEnd_rep o, eigenvalueSum_ofEnd, LinearMap.charpoly_eq_one_of_subsingleton]
  simp

/-- *Green's cuspidal function* `C_η = (β_η · μ) ∗ 𝟙`, where `β_η · μ` is the pointwise product of
the eigenvalue sum with the inverse `μ` of `𝟙`, and `∗` the induction product. -/
noncomputable def greenCuspidal [Finite k] (η : K → ℂ) : HallAlgebra k :=
  -- `HallAlgebra k` is by definition `SimilarityClass k → ℂ`, so the pointwise product is a
  -- function into `ℂ`; the `show` makes `*` the induction product rather than the pointwise one.
  (show HallAlgebra k from fun c ↦ eigenvalueSum K η c * moebius c) * constOne

/-- Green's cuspidal function is `F ∗ 𝟙` for the pointwise product `F = β_η · μ`. -/
theorem greenCuspidal_eq_mul_constOne [Finite k] (η : K → ℂ) {F : HallAlgebra k}
    (hF : ∀ c, F c = eigenvalueSum K η c * moebius c) : greenCuspidal K η = F * constOne := by
  rw [ext hF, greenCuspidal]

/-- Green's cuspidal function at the class of `g` is the sum, over the `g`-invariant subspaces `W`,
of `β_η · μ` at the class of `g` on `W`. -/
theorem greenCuspidal_ofEnd [Finite k] (η : K → ℂ) {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (g : Module.End k V) :
    greenCuspidal K η (ofEnd g) =
      ∑ᶠ W : g.invtSubmodule, eigenvalueSum K η (ofEnd (g.invtRestrict W.prop)) *
        moebius (ofEnd (g.invtRestrict W.prop)) := by
  simp [greenCuspidal_eq_mul_constOne K η (F := fun c ↦ eigenvalueSum K η c * moebius c)
    fun _ ↦ rfl, mul_ofEnd, constOne_apply]

/-- Precomposing `η : K → ℂ` with any `k`-algebra endomorphism `σ : K →ₐ[k] K` leaves
`eigenvalueSum K η` unchanged. -/
theorem eigenvalueSum_comp_algHom (σ : K →ₐ[k] K) (η : K → ℂ) :
    eigenvalueSum (k := k) K (η ∘ σ) = eigenvalueSum K η := by
  ext c
  have h_map : (c.charpoly.map (algebraMap k K)).map σ.toRingHom =
      c.charpoly.map (algebraMap k K) := by
    rw [Polynomial.map_map, AlgHom.toRingHom_eq_coe, σ.comp_algebraMap]
  -- The injective `σ` maps the roots of the charpoly into themselves, with multiplicity.
  have h_le := Polynomial.map_roots_le_of_injective (c.charpoly.map (algebraMap k K))
    σ.toRingHom.injective
  rw [h_map] at h_le
  have h_roots : (c.charpoly.aroots K).map σ = c.charpoly.aroots K :=
    Multiset.eq_of_le_of_card_le h_le (Multiset.card_map _ _).ge
  simpa [eigenvalueSum, Multiset.map_map] using congrArg (fun s ↦ (s.map η).sum) h_roots

/-- Precomposing `η : K → ℂ` with any `k`-algebra endomorphism `σ : K →ₐ[k] K` leaves
`greenCuspidal K η` unchanged. -/
theorem greenCuspidal_comp_algHom [Finite k] (σ : K →ₐ[k] K) (η : K → ℂ) :
    greenCuspidal (k := k) K (η ∘ σ) = greenCuspidal K η := by
  have h_eig (c : SimilarityClass k) : eigenvalueSum K (η ∘ σ) c = eigenvalueSum K η c :=
    congrFun (eigenvalueSum_comp_algHom K σ η) c
  simp_rw [greenCuspidal, h_eig]

/-- For a finite field `k`, precomposing `η : K → ℂ` with the `i`-th power of the `|k|`-Frobenius
map leaves `eigenvalueSum K η` unchanged. -/
theorem eigenvalueSum_comp_pow_card_pow [Finite k] (η : K → ℂ) (i : ℕ) :
    eigenvalueSum (k := k) K (fun z : K ↦ η (z ^ Nat.card k ^ i)) = eigenvalueSum K η := by
  have := Fintype.ofFinite k
  simpa [Function.comp_def, _root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
    using eigenvalueSum_comp_algHom K (_root_.FiniteField.frobeniusAlgHom k K ^ i) η

/-- For a finite field `k`, precomposing `η : K → ℂ` with the `i`-th power of the `|k|`-Frobenius
map leaves `greenCuspidal K η` unchanged. -/
theorem greenCuspidal_comp_pow_card_pow [Finite k] (η : K → ℂ) (i : ℕ) :
    greenCuspidal (k := k) K (fun z : K ↦ η (z ^ Nat.card k ^ i)) = greenCuspidal K η := by
  have := Fintype.ofFinite k
  simpa [Function.comp_def, _root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
    using greenCuspidal_comp_algHom K (_root_.FiniteField.frobeniusAlgHom k K ^ i) η

end Green

end HallAlgebra

end TauCeti
