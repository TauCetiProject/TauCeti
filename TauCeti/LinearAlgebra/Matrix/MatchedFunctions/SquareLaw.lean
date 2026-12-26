/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.LinearAlgebra.Matrix.Trace.Fourier
public import TauCeti.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Determinant.GaussSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Block

/-!
# The finite square law

Let `R` be a finite commutative ring and `χ` a multiplicative character of `R`. Functions `L` of
`a × (b ⊕ a)` matrices and `L'` of `(b ⊕ a) × b` matrices satisfy the *square law* with constant
`c` (`MulChar.SquareLaw`) if `L (h x) = χ (det h) * L x` for `h ∈ GL_a(R)`,
`L' (y h) = χ (det h) * L' y` for `h ∈ GL_b(R)`, and `∑ y, Ψ y * L' y = c * ∑ x, Φ x * L x` for
all pairs `(Φ, Ψ)` of partners for `χ` over `R` itself (`Subring.AreMatrixPartners` for the
subring `⊤`). The two routes around a commuting square of theta lifts, paired with a form and a
functional, satisfy such a law, with the matrices recording the finite data of the lifts at the
ramified places.

Testing the law against the block functions `(⊤ : Subring R).blockRowDatum (χ.domRestrict ⊤) f` and
`(⊤ : Subring R).blockColDatum (χ.domRestrict ⊤) f` of an indicator `f`, which are partners
(`Subring.areMatrixPartners_blockData`), gives its value at the block points:
`#GL_b(R) * L' (1; -z) = c * #GL_a(R) * L (z 1)` for every `a × b` matrix `z`
(`MulChar.SquareLaw.card_mul_apply_eq`), where `(1; -z)` has the identity on the rows `b` and the
block `-z` on the rows `a`, and `(z 1)` has the block `z` on the columns `b` and the identity on
the columns `a`. Indeed, paired with `L'` and `L`, the two block functions of any `f` give
`#GL_b(R) * ∑ z, f z * L' (1; -z)` and `#GL_a(R) * ∑ z, f z * L (z 1)`
(`Subring.sum_blockColDatum_mul`, `Subring.sum_blockRowDatum_mul`).
For the splitting `a ⊕ (n ⊕ b) ≃ n ⊕ (a ⊕ b)`
(`Equiv.sumLeftComm`), along which the arguments of `L` and `L'` are reindexed, this becomes a
relation between data on `n × a` matrices and data on `(n ⊕ b) × (a ⊕ b)` matrices: summed
against a function `p` of `n × a` matrices,
`#GL_a(R) * ∑ y, p y * L' (y; 1; 0) = c * #GL_{n ⊕ b}(R) * ∑ x, next(p) x * L (1 x)`
(`MulChar.SquareLaw.card_mul_sum_eq_mul_card_mul_sum_nextDatum`), where the next datum
`next(p)` (`TauCeti.nextDatum`) is `p (-η) / #M_{n×b}(R)` at the block matrix `(η s; 0 1)` and
`0` elsewhere, `(y; 1; 0)` stacks `y` over the inclusion of `a` in `a ⊕ b`, and `(1 x)` places
the inclusion of `n` in `n ⊕ b` left of `x`. Iterating `next` builds the finite data of the
descents along a chain of lifts. To bring a law into this shape, it can be reindexed along
equivalences of the two index types (`MulChar.SquareLaw.reindex`).

For complex values, a primitive additive character `ψ` and a primitive `χ`, the same relation
holds between Fourier transforms for the trace pairing (`AddChar.traceFourier`): for a function
`p` of `a × n` matrices, `#GL_a(R) * ∑ y, F(conj p) y * L' (y; 1; 0)` is
`γ * c * #GL_{n ⊕ b}(R) * ∑ x, F(conj next(p)) x * L (1 x)`, with the next datum formed with `n`
and `a` exchanged and a constant `γ` with `‖γ‖ ^ 2 * #R ^ (#b * (#b + 2 #n)) = 1`
(`AddChar.IsPrimitive.exists_sum_traceFourier_mul_eq_of_squareLaw`). For the shapes `n = u`,
`a = u ⊕ v` and `b = v` the two cardinalities `#GL_a(R)` and `#GL_{n ⊕ b}(R)` are the same nonzero
number and cancel. Here `1 / γ` is `#M_{n×b}(R)` times the determinant Gauss sum
`∑ t, χ (det t) * ψ (Tr t)` over `b × b` matrices: averaging over the block `s` of the next datum
kills, by orthogonality, the matrices `x` with a nonzero block below `a`, and the sum over the last
diagonal block of `x` is the Gauss sum, by `AddChar.IsPrimitive.exists_traceFourier_eq_mul_inv_det`.

## Main definitions

* `MulChar.SquareLaw χ c L L'`: `L` and `L'` satisfy the square law with constant `c`.
* `TauCeti.nextDatum b p`: the next datum of a function `p` of `n × a` matrices.

## Main results

* `MulChar.SquareLaw.card_mul_apply_eq`: the square law at the block points.
* `TauCeti.nextDatum_apply`, `TauCeti.nextDatum_eq_zero`: the next datum on and off the matrices
  with lower blocks `0` and `1`; `TauCeti.nextDatum_zero`, `TauCeti.nextDatum_add`,
  `TauCeti.nextDatum_smul`: it is linear in the datum.
* `TauCeti.sum_nextDatum_mul`: pairing a next datum with a function.
* `MulChar.SquareLaw.card_mul_sum_eq_mul_card_mul_sum_nextDatum`: the square law, with the
  arguments reindexed along the splitting `a ⊕ (n ⊕ b) ≃ n ⊕ (a ⊕ b)`, against a datum and its
  next datum.
* `AddChar.IsPrimitive.exists_sum_traceFourier_mul_eq_of_squareLaw`: its Fourier form, for
  primitive characters.

## References

* [`grh-lean`, `grh/src/New/Determinant/Chain/SquareLaw.lean` at revision `72fead1`][short-proof]
  (declarations `New.Exchange.SquareLaw`, `New.Exchange.SquareLaw.sum_eq_nextDatum`,
  `New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`); Apache 2.0, Copyright 2026
  Anthropic, PBC. The statements follow these declarations.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean
-/

public section

open Matrix

namespace MulChar

variable {R Λ a b : Type*} [CommRing R] [Fintype R] [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]

/-- Functions `L` of `a × (b ⊕ a)` matrices and `L'` of `(b ⊕ a) × b` matrices satisfy the
*square law* for the character `χ`, with constant `c`, if `L` transforms by `χ ∘ det` under
`GL_a(R)` acting on the left, `L'` transforms by `χ ∘ det` under `GL_b(R)` acting on the right,
and `∑ y, Ψ y * L' y = c * ∑ x, Φ x * L x` for every pair `(Φ, Ψ)` of partners for `χ` over `R`
itself. -/
structure SquareLaw [CommSemiring Λ] (χ : MulChar R Λ) (c : Λ) (L : Matrix a (b ⊕ a) R → Λ)
    (L' : Matrix (b ⊕ a) b R → Λ) : Prop where
  /-- `L` transforms by `χ ∘ det` under `GL_a(R)` acting on the left. -/
  apply_mul_left (h : GL a R) (x : Matrix a (b ⊕ a) R) :
    L ((h : Matrix a a R) * x) = χ (h : Matrix a a R).det * L x
  /-- `L'` transforms by `χ ∘ det` under `GL_b(R)` acting on the right. -/
  apply_mul_right (h : GL b R) (y : Matrix (b ⊕ a) b R) :
    L' (y * (h : Matrix b b R)) = χ (h : Matrix b b R).det * L' y
  /-- The pairings of partners with `L'` and `L` differ by the factor `c`. -/
  sum_mul_eq (Φ : Matrix a (b ⊕ a) R → Λ) (Ψ : Matrix (b ⊕ a) b R → Λ)
    (h : (⊤ : Subring R).AreMatrixPartners (χ.domRestrict ⊤) Φ Ψ) :
    ∑ y, Ψ y * L' y = c * ∑ x, Φ x * L x

/-- **The square law at the block points.** If `L` and `L'` satisfy the square law with constant
`c`, then `#GL_b(R) * L' (1; -z) = c * #GL_a(R) * L (z 1)` for every `a × b` matrix `z`, where
`(1; -z)` has the identity on the rows `b` and `-z` on the rows `a`, and `(z 1)` has `z` on the
columns `b` and the identity on the columns `a`. -/
theorem SquareLaw.card_mul_apply_eq [CommSemiring Λ] {χ : MulChar R Λ} {c : Λ}
    {L : Matrix a (b ⊕ a) R → Λ} {L' : Matrix (b ⊕ a) b R → Λ} (hL : χ.SquareLaw c L L')
    (z : Matrix a b R) :
    Nat.card (GL b R) * L' (fromRows 1 (-z)) = c * Nat.card (GL a R) * L (fromCols z 1) := by
  classical
  let z' : Matrix a b (⊤ : Subring R) := z.map (⟨·, Subring.mem_top _⟩)
  let f : Matrix a b (⊤ : Subring R) → Λ := fun w ↦ if w = z' then 1 else 0
  have h := hL.sum_mul_eq _ _ (Subring.areMatrixPartners_blockData ⊤ (χ.domRestrict ⊤) f)
  have hrow : ∀ (h : GL a (⊤ : Subring R)) (x : Matrix a (b ⊕ a) (⊤ : Subring R)),
      L (((h : Matrix a a (⊤ : Subring R)) * x).map Subtype.val) =
        (χ.domRestrict ⊤) (h : Matrix a a (⊤ : Subring R)).det * L (x.map Subtype.val) := by
    intro h x
    simpa [← Subring.coe_subtype, ← Subring.subtype_apply, Matrix.map_mul, RingHom.map_det,
      RingHom.mapMatrix_apply] using
      hL.apply_mul_left (GeneralLinearGroup.map (⊤ : Subring R).subtype h) (x.map Subtype.val)
  have hcol : ∀ (h : GL b (⊤ : Subring R)) (y : Matrix (b ⊕ a) b (⊤ : Subring R)),
      L' ((y * (h : Matrix b b (⊤ : Subring R))).map Subtype.val) =
        (χ.domRestrict ⊤) (h : Matrix b b (⊤ : Subring R)).det * L' (y.map Subtype.val) := by
    intro h y
    simpa [← Subring.coe_subtype, ← Subring.subtype_apply, Matrix.map_mul, RingHom.map_det,
      RingHom.mapMatrix_apply] using
      hL.apply_mul_right (GeneralLinearGroup.map (⊤ : Subring R).subtype h) (y.map Subtype.val)
  rw [Subring.sum_blockColDatum_mul ⊤ (χ.domRestrict ⊤) f hcol,
    Subring.sum_blockRowDatum_mul ⊤ (χ.domRestrict ⊤) f hrow] at h
  have hz₁ : (fromRows (1 : Matrix b b (⊤ : Subring R)) (-z')).map Subtype.val =
      fromRows 1 (-z) := by
    ext (i | i) j <;> simp [z', Matrix.one_apply, apply_ite Subtype.val]
  have hz₂ : (fromCols z' (1 : Matrix a a (⊤ : Subring R))).map Subtype.val =
      fromCols z 1 := by
    ext i (j | j) <;> simp [z', Matrix.one_apply, apply_ite Subtype.val]
  rw [Nat.card_congr
      (Units.mapEquiv ((Subring.topEquiv (R := R)).mapMatrix (m := b)).toMulEquiv).toEquiv,
    Nat.card_congr
      (Units.mapEquiv ((Subring.topEquiv (R := R)).mapMatrix (m := a)).toMulEquiv).toEquiv] at h
  simpa [f, hz₁, hz₂, mul_assoc] using h

/-- **Reindexing the square law** along equivalences `a ≃ a'` and `b ≃ b'` of the two index
types. -/
theorem SquareLaw.reindex {a' b' : Type*} [Fintype a'] [Fintype b'] [DecidableEq a']
    [DecidableEq b'] [CommSemiring Λ] {χ : MulChar R Λ} {c : Λ}
    {L : Matrix a (b ⊕ a) R → Λ} {L' : Matrix (b ⊕ a) b R → Λ} (hL : χ.SquareLaw c L L')
    (ea : a ≃ a') (eb : b ≃ b') :
    χ.SquareLaw c (fun x ↦ L (Matrix.reindex ea.symm (eb.sumCongr ea).symm x))
      (fun y ↦ L' (Matrix.reindex (eb.sumCongr ea).symm eb.symm y)) where
  apply_mul_left h x := by
    have h_det :
        (GeneralLinearGroup.reindex _ ea.symm h).val.det = (h : Matrix a' a' R).det := by
      simp
    have := hL.apply_mul_left (GeneralLinearGroup.reindex _ ea.symm h)
      (Matrix.reindex ea.symm (eb.sumCongr ea).symm x)
    rw [h_det] at this
    rw [← this]
    congr 1
    exact (submatrix_mul_equiv (h : Matrix a' a' R) x ea ea (eb.sumCongr ea)).symm
  apply_mul_right h y := by
    have h_det :
        (GeneralLinearGroup.reindex _ eb.symm h).val.det = (h : Matrix b' b' R).det := by
      simp
    have := hL.apply_mul_right (GeneralLinearGroup.reindex _ eb.symm h)
      (Matrix.reindex (eb.sumCongr ea).symm eb.symm y)
    rw [h_det] at this
    rw [← this]
    congr 1
    exact (submatrix_mul_equiv y (h : Matrix b' b' R) (eb.sumCongr ea) eb eb).symm
  sum_mul_eq Φ Ψ h := by
    have := hL.sum_mul_eq _ _ (h.reindex ea.symm eb.symm)
    rw [← (Matrix.reindex (eb.sumCongr ea) eb).sum_comp,
      ← (Matrix.reindex ea (eb.sumCongr ea)).sum_comp]
    have h_id : ⇑(eb.symm.sumCongr ea.symm) ∘ ⇑(eb.sumCongr ea) = id :=
      (eb.sumCongr ea).symm_comp_self
    simpa [h_id] using this

end MulChar

namespace TauCeti

section NextDatum

variable {R Λ a n : Type*} [CommRing R] [Semifield Λ] (b : Type*) [DecidableEq b]

open scoped Classical in
/-- The next datum of a function `p` of `n × a` matrices: the function of `(n ⊕ b) × (a ⊕ b)`
matrices that is `p (-η) / #M_{n×b}(R)` at the block matrix `(η s; 0 1)`, for all `η` and `s`, and
`0` elsewhere. -/
noncomputable def nextDatum (p : Matrix n a R → Λ) (x : Matrix (n ⊕ b) (a ⊕ b) R) : Λ :=
  if x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1 then p (-x.toBlocks₁₁) / Nat.card (Matrix n b R) else 0

variable {b}

/-- The next datum at a matrix `x` with lower blocks `0` and `1` is `p (-x₁₁) / #M_{n×b}(R)`, where
`x₁₁` is the upper left block of `x`. -/
theorem nextDatum_apply (p : Matrix n a R → Λ) {x : Matrix (n ⊕ b) (a ⊕ b) R}
    (h₂₁ : x.toBlocks₂₁ = 0) (h₂₂ : x.toBlocks₂₂ = 1) :
    nextDatum b p x = p (-x.toBlocks₁₁) / Nat.card (Matrix n b R) := by
  simp [nextDatum, h₂₁, h₂₂]

/-- The next datum at a block matrix `(η s; 0 1)` is `p (-η) / #M_{n×b}(R)`. -/
@[simp]
theorem nextDatum_fromBlocks (p : Matrix n a R → Λ) (η : Matrix n a R) (s : Matrix n b R) :
    nextDatum b p (fromBlocks η s 0 1) = p (-η) / Nat.card (Matrix n b R) := by
  rw [nextDatum_apply] <;> simp

/-- The next datum vanishes off the block matrices `(η s; 0 1)`. -/
@[simp]
theorem nextDatum_eq_zero (p : Matrix n a R → Λ) {x : Matrix (n ⊕ b) (a ⊕ b) R}
    (hx : ¬(x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1)) : nextDatum b p x = 0 := by
  rw [nextDatum, ite_eq_right hx]

/-- The next datum of the zero function is zero. -/
@[simp]
theorem nextDatum_zero : nextDatum b (0 : Matrix n a R → Λ) = 0 := by
  funext x
  by_cases hx : x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1
  · simp [nextDatum_apply _ hx.1 hx.2]
  · simp [nextDatum_eq_zero _ hx]

/-- The next datum of a sum is the sum of the next data. -/
@[simp]
theorem nextDatum_add (p q : Matrix n a R → Λ) :
    nextDatum b (p + q) = nextDatum b p + nextDatum b q := by
  funext x
  by_cases hx : x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1
  · simp [nextDatum_apply _ hx.1 hx.2, add_div]
  · simp [nextDatum_eq_zero _ hx]

/-- The next datum of a scalar multiple is the scalar multiple of the next datum. -/
@[simp]
theorem nextDatum_smul (c : Λ) (p : Matrix n a R → Λ) :
    nextDatum b (c • p) = c • nextDatum b p := by
  funext x
  by_cases hx : x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1
  · simp [nextDatum_apply _ hx.1 hx.2, mul_div_assoc]
  · simp [nextDatum_eq_zero _ hx]

/-- Pairing the next datum of `p` with a function `g` is averaging `p (-η) * g (η s; 0 1)` over the
blocks `s`, summed over `η`. -/
theorem sum_nextDatum_mul [Fintype R] [Fintype a] [Fintype b] [Fintype n] [DecidableEq a]
    [DecidableEq n] (p : Matrix n a R → Λ) (g : Matrix (n ⊕ b) (a ⊕ b) R → Λ) :
    ∑ x, nextDatum b p x * g x =
      (∑ η, ∑ s, p (-η) * g (fromBlocks η s 0 1)) / Nat.card (Matrix n b R) := by
  classical
  rw [Matrix.sum_fromBlocks, Finset.sum_div]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single 0 (fun C _ hC ↦ ?_) (by simp), Finset.sum_eq_single 1
    (fun D _ hD ↦ ?_) (by simp), nextDatum_fromBlocks, div_mul_eq_mul_div]
  · rw [nextDatum_eq_zero p (by simpa using hD), zero_mul]
  · exact Finset.sum_eq_zero fun D _ ↦ by rw [nextDatum_eq_zero p (by simp [hC]), zero_mul]

/-- Conjugating the next datum is taking the next datum of the conjugate function. -/
@[simp]
theorem star_nextDatum [StarRing Λ] (p : Matrix n a R → Λ) :
    star (nextDatum b p) = nextDatum b (star p) := by
  funext x
  by_cases hx : x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1
  · simp [nextDatum, hx]
  · simp [nextDatum_eq_zero _ hx]

end NextDatum

end TauCeti

namespace MulChar

variable {R Λ a b n : Type*} [CommRing R] [Fintype R] [Fintype a] [Fintype b] [Fintype n]
  [DecidableEq a] [DecidableEq b] [DecidableEq n]

omit [Fintype R] [Fintype a] [DecidableEq a] in
/-- A function `L` of `(n ⊕ b) × (n ⊕ (a ⊕ b))` matrices that transforms by `χ ∘ det` under
`GL_{n ⊕ b}(R)` acting on the left satisfies
`L (1 A (B + s D); 0 0 (g D)) = χ (det g) * L (1 A B; 0 0 D)` for invertible `g`. -/
private theorem apply_fromCols_fromBlocks_mul [CommMonoidWithZero Λ] {χ : MulChar R Λ}
    {L : Matrix (n ⊕ b) (n ⊕ (a ⊕ b)) R → Λ}
    (hL : ∀ (h : GL (n ⊕ b) R) (x : Matrix (n ⊕ b) (n ⊕ (a ⊕ b)) R),
      L ((h : Matrix (n ⊕ b) (n ⊕ b) R) * x) = χ (h : Matrix (n ⊕ b) (n ⊕ b) R).det * L x)
    (A : Matrix n a R) (B s : Matrix n b R) (g : GL b R) (D : Matrix b b R) :
    L (fromCols (fromRows 1 0) (fromBlocks A (B + s * D) 0 ((g : Matrix b b R) * D))) =
      χ (g : Matrix b b R).det * L (fromCols (fromRows 1 0) (fromBlocks A B 0 D)) := by
  have hdet : IsUnit (fromBlocks (1 : Matrix n n R) s 0 (g : Matrix b b R)).det := by
    simp [det_fromBlocks_zero₂₁]
  have h := hL (GeneralLinearGroup.mk'' _ hdet) (fromCols (fromRows 1 0) (fromBlocks A B 0 D))
  rw [GeneralLinearGroup.val_mk'', det_fromBlocks_zero₂₁, det_one, one_mul, mul_fromCols,
    fromBlocks_mul_fromRows, fromBlocks_multiply] at h
  simpa using h

omit [Fintype R] [Fintype a] [DecidableEq a] in
/-- A function of `(n ⊕ b) × (n ⊕ (a ⊕ b))` matrices that transforms by `χ ∘ det` under
`GL_{n ⊕ b}(R)` acting on the left takes the same value at `(1 η s; 0 0 1)` for all `s`. -/
private theorem apply_fromCols_fromBlocks_eq [CommMonoidWithZero Λ] {χ : MulChar R Λ}
    {L : Matrix (n ⊕ b) (n ⊕ (a ⊕ b)) R → Λ}
    (hL : ∀ (h : GL (n ⊕ b) R) (x : Matrix (n ⊕ b) (n ⊕ (a ⊕ b)) R),
      L ((h : Matrix (n ⊕ b) (n ⊕ b) R) * x) = χ (h : Matrix (n ⊕ b) (n ⊕ b) R).det * L x)
    (η : Matrix n a R) (s : Matrix n b R) :
    L (fromCols (fromRows 1 0) (fromBlocks η s 0 1)) =
      L (fromCols (fromRows 1 0) (fromBlocks η 0 0 1)) := by
  simpa using apply_fromCols_fromBlocks_mul hL η 0 s 1 1

/-- Reindexing the columns of its arguments along `a ⊕ (n ⊕ b) ≃ n ⊕ (a ⊕ b)` keeps the
transformation law of the first function of a square law: the function
`fun x ↦ L (x.submatrix id (Equiv.sumLeftComm a n b))` transforms by `χ ∘ det` under
`GL_{n ⊕ b}(R)` acting on the left. -/
private theorem SquareLaw.apply_mul_left_comp_submatrix [CommSemiring Λ] {χ : MulChar R Λ}
    {c : Λ} {L : Matrix (n ⊕ b) (a ⊕ (n ⊕ b)) R → Λ} {L' : Matrix (a ⊕ (n ⊕ b)) a R → Λ}
    (hL : χ.SquareLaw c L L') (h : GL (n ⊕ b) R) (x : Matrix (n ⊕ b) (n ⊕ (a ⊕ b)) R) :
    L (((h : Matrix (n ⊕ b) (n ⊕ b) R) * x).submatrix id (Equiv.sumLeftComm a n b)) =
      χ (h : Matrix (n ⊕ b) (n ⊕ b) R).det * L (x.submatrix id (Equiv.sumLeftComm a n b)) := by
  rw [← hL.apply_mul_left, submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]

/-- The square law at the block points `(-y; 0)`, with the arguments reindexed along
`a ⊕ (n ⊕ b) ≃ n ⊕ (a ⊕ b)`. -/
private theorem SquareLaw.card_mul_apply_fromRows_eq [CommSemiring Λ] {χ : MulChar R Λ} {c : Λ}
    {L : Matrix (n ⊕ b) (a ⊕ (n ⊕ b)) R → Λ} {L' : Matrix (a ⊕ (n ⊕ b)) a R → Λ}
    (hL : χ.SquareLaw c L L') (y : Matrix n a R) :
    Nat.card (GL a R) * L' ((fromRows y (fromRows 1 0)).submatrix (Equiv.sumLeftComm a n b) id) =
      c * Nat.card (GL (n ⊕ b) R) * L ((fromCols (fromRows 1 0)
        (fromBlocks (-y) 0 0 1)).submatrix id (Equiv.sumLeftComm a n b)) := by
  convert hL.card_mul_apply_eq (fromRows (-y) 0) using 3
  · ext (i | i | i) j <;> simp
  · ext (i | i) (j | j | j) <;> simp [Matrix.one_apply]

/-- **The finite square law against the next datum.** If `L` and `L'` satisfy the square law with
constant `c`, read along the splitting `a ⊕ (n ⊕ b) ≃ n ⊕ (a ⊕ b)`, then for every function `p` of
`n × a` matrices,
`#GL_a(R) * ∑ y, p y * L' (y; 1; 0) = c * #GL_{n ⊕ b}(R) * ∑ x, next(p) x * L (1 x)`,
where `(y; 1; 0)` stacks `y` over the inclusion of `a` in `a ⊕ b` and `(1 x)` places the inclusion
of `n` in `n ⊕ b` left of `x`, both reindexed along the splitting. -/
theorem SquareLaw.card_mul_sum_eq_mul_card_mul_sum_nextDatum [Semifield Λ]
    {χ : MulChar R Λ} {c : Λ} {L : Matrix (n ⊕ b) (a ⊕ (n ⊕ b)) R → Λ}
    {L' : Matrix (a ⊕ (n ⊕ b)) a R → Λ} (hL : χ.SquareLaw c L L') (p : Matrix n a R → Λ) :
    Nat.card (GL a R) *
        ∑ y, p y * L' ((fromRows y (fromRows 1 0)).submatrix (Equiv.sumLeftComm a n b) id) =
      c * Nat.card (GL (n ⊕ b) R) * ∑ x, TauCeti.nextDatum b p x *
        L ((fromCols (fromRows 1 0) x).submatrix id (Equiv.sumLeftComm a n b)) := by
  have hpt (y : Matrix n a R) := hL.card_mul_apply_fromRows_eq y
  by_cases hM : (Nat.card (Matrix n b R) : Λ) = 0
  · -- Then `#GL_{n ⊕ b}(R)` vanishes in `Λ` as well, and both sides are `0`.
    obtain ⟨k, hk⟩ := TauCeti.natCard_matrix_dvd_natCard_GL_sum n b R
    have hGL : (Nat.card (GL (n ⊕ b) R) : Λ) = 0 := by rw [hk, Nat.cast_mul, hM, zero_mul]
    rw [hGL, mul_zero, zero_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [mul_left_comm, hpt, hGL, mul_zero, zero_mul, mul_zero]
  rw [TauCeti.sum_nextDatum_mul]
  -- Read `L` on the matrices `(1 x)` before the reindexing.
  simp_rw [apply_fromCols_fromBlocks_eq (L := fun x ↦ L (x.submatrix id (Equiv.sumLeftComm a n b)))
    hL.apply_mul_left_comp_submatrix, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hM,
    ← Equiv.sum_comp (Equiv.neg (Matrix n a R)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_left_comm, hpt, Equiv.neg_apply, neg_neg, mul_left_comm]

/-! ### The Fourier form of the square law -/

/-- The pairing of `L (1 x)` with the Fourier transform of the conjugate of a next datum. -/
private theorem sum_traceFourier_star_nextDatum_mul {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    {χ : MulChar R ℂ} {γ : ℂ}
    (hγ : ∀ f : Matrix b b R → ℂ, (∀ (g : GL b R) (D : Matrix b b R),
      f ((g : Matrix b b R) * D) = χ (g : Matrix b b R).det * f D) →
        ψ.traceFourier f 1 = γ * f 1)
    {L : Matrix (n ⊕ b) (n ⊕ (a ⊕ b)) R → ℂ}
    (hL : ∀ (h : GL (n ⊕ b) R) (x : Matrix (n ⊕ b) (n ⊕ (a ⊕ b)) R),
      L ((h : Matrix (n ⊕ b) (n ⊕ b) R) * x) = χ (h : Matrix (n ⊕ b) (n ⊕ b) R).det * L x)
    (p : Matrix a n R → ℂ) :
    ∑ x, ψ.traceFourier (star (TauCeti.nextDatum b p)) x * L (fromCols (fromRows 1 0) x) =
      Nat.card (Matrix n b R) * γ *
        ∑ A, ψ.traceFourier (star p) (-A) * L (fromCols (fromRows 1 0) (fromBlocks A 0 0 1)) := by
  have hM : (Nat.card (Matrix a b R) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  -- The sum over the lower right block is a determinant Gauss sum.
  have hD (A : Matrix n a R) (B : Matrix n b R) :
      ∑ D, L (fromCols (fromRows 1 0) (fromBlocks A B 0 D)) * ψ D.trace =
        γ * L (fromCols (fromRows 1 0) (fromBlocks A 0 0 1)) := by
    have h := hγ (fun D ↦ L (fromCols (fromRows 1 0) (fromBlocks A B 0 D)))
      (fun g D ↦ by simpa using apply_fromCols_fromBlocks_mul hL A B 0 g D)
    simpa [AddChar.traceFourier_apply, apply_fromCols_fromBlocks_eq hL] using h
  calc _ = (∑ η, ∑ s, star p (-η) *
          ψ.traceFourier (fun x ↦ L (fromCols (fromRows 1 0) x)) (fromBlocks η s 0 1)) /
            Nat.card (Matrix a b R) := by
        rw [TauCeti.star_nextDatum, AddChar.sum_traceFourier_mul, TauCeti.sum_nextDatum_mul]
    _ = ∑ η, star p (-η) * (Nat.card (Matrix n b R) * γ *
          ∑ A, ψ (η * A).trace * L (fromCols (fromRows 1 0) (fromBlocks A 0 0 1))) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [← Finset.mul_sum, hψ.sum_traceFourier_fromBlocks, mul_div_assoc,
          mul_div_cancel_left₀ _ hM]
        congr 1
        have hA (A : Matrix n a R) : ∑ B, ∑ D, L (fromCols (fromRows 1 0) (fromBlocks A B 0 D)) *
            (ψ (η * A).trace * ψ D.trace) = Nat.card (Matrix n b R) * γ *
              (ψ (η * A).trace * L (fromCols (fromRows 1 0) (fromBlocks A 0 0 1))) := by
          simp_rw [mul_left_comm _ (ψ (η * A).trace), ← Finset.mul_sum, hD, Finset.sum_const,
            Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl fun A _ ↦ hA A, ← Finset.mul_sum]
    _ = _ := by
        rw [← Equiv.sum_comp (Equiv.neg (Matrix a n R)), Finset.mul_sum]
        simp_rw [AddChar.traceFourier_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
        simp only [Equiv.neg_apply, neg_neg, Pi.star_apply, Matrix.neg_mul, trace_neg,
          trace_mul_comm η A]
        ring

end MulChar

namespace AddChar

open MulChar

variable {R : Type*} [CommRing R] [Fintype R]

/-- **The Fourier form of the finite square law.** Let `ψ` be a primitive additive character of
`R` and `χ` a primitive multiplicative character (for every `e ≠ 0` some `1 + c₀ e` is a unit
with `χ (1 + c₀ e) ≠ 1`). There is `γ` with `‖γ‖ ^ 2 * #R ^ (#b * (#b + 2 #n)) = 1` such that,
whenever `L` and `L'` satisfy the square law with constant `c`, read along
`a ⊕ (n ⊕ b) ≃ n ⊕ (a ⊕ b)`, for every function `p` of `a × n` matrices
`#GL_a(R) * ∑ y, F(conj p) y * L' (y; 1; 0)` is
`γ * c * #GL_{n ⊕ b}(R) * ∑ x, F(conj next(p)) x * L (1 x)`, where `F` is the Fourier transform
for the trace pairing (`AddChar.traceFourier`), `conj` the complex conjugate, the next datum
`next(p)` is formed with the roles of `n` and `a` exchanged, and the arguments of `L` and `L'` are
reindexed along the splitting. For `a = n ⊕ b` the two cardinalities are equal and nonzero, so
they cancel. -/
theorem IsPrimitive.exists_sum_traceFourier_mul_eq_of_squareLaw {n a b : Type*} [Fintype n]
    [Fintype a] [Fintype b] [DecidableEq n] [DecidableEq a] [DecidableEq b] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) {χ : MulChar R ℂ}
    (hχ : ∀ e : R, e ≠ 0 → ∃ c₀ : R, IsUnit (1 + c₀ * e) ∧ χ (1 + c₀ * e) ≠ 1) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 * (Nat.card R : ℝ) ^ (Nat.card b * (Nat.card b + 2 * Nat.card n)) = 1 ∧
      ∀ (c : ℂ) (L : Matrix (n ⊕ b) (a ⊕ (n ⊕ b)) R → ℂ) (L' : Matrix (a ⊕ (n ⊕ b)) a R → ℂ),
        χ.SquareLaw c L L' → ∀ p : Matrix a n R → ℂ,
          Nat.card (GL a R) * ∑ y, ψ.traceFourier (star p) y *
              L' ((fromRows y (fromRows 1 0)).submatrix (Equiv.sumLeftComm a n b) id) =
            γ * c * Nat.card (GL (n ⊕ b) R) * ∑ x, ψ.traceFourier (star (TauCeti.nextDatum b p)) x *
              L ((fromCols (fromRows 1 0) x).submatrix id (Equiv.sumLeftComm a n b)) := by
  obtain ⟨γb, hγb, hF⟩ := hψ.exists_traceFourier_eq_mul_inv_det (n := b) hχ
  have hR : (Nat.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hM : (Nat.card (Matrix n b R) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcard : (Nat.card (Matrix n b R) : ℝ) ^ 2 * ‖γb‖ ^ 2 =
      (Nat.card R : ℝ) ^ (Nat.card b * (Nat.card b + 2 * Nat.card n)) := by
    rw [hγb, ← Nat.card_eq_fintype_card, card_matrix, card_matrix]
    push_cast
    rw [← pow_mul, ← pow_add]
    ring_nf
  have hγb0 : γb ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at hcard
    exact pow_ne_zero _ hR hcard.symm
  refine ⟨(Nat.card (Matrix n b R) * γb)⁻¹, ?_, fun c L L' hL p ↦ ?_⟩
  · rw [norm_inv, norm_mul, Complex.norm_natCast, inv_pow, mul_pow, hcard,
      inv_mul_cancel₀ (pow_ne_zero _ hR)]
  have hγ (f : Matrix b b R → ℂ) (hf : ∀ (g : GL b R) (D : Matrix b b R),
      f ((g : Matrix b b R) * D) = χ (g : Matrix b b R).det * f D) :
      ψ.traceFourier f 1 = γb * f 1 := by
    rw [hF f hf 1, det_one, map_one, mul_one]
  -- Apply the Fourier computation to `L` read on the matrices `(1 x)` before the reindexing.
  rw [sum_traceFourier_star_nextDatum_mul hψ hγ
      (L := fun x ↦ L (x.submatrix id (Equiv.sumLeftComm a n b)))
      hL.apply_mul_left_comp_submatrix,
    ← Equiv.sum_comp (Equiv.neg (Matrix n a R)), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Equiv.neg_apply, mul_left_comm (Nat.card (GL a R) : ℂ), hL.card_mul_apply_fromRows_eq,
    neg_neg]
  field_simp

end AddChar
