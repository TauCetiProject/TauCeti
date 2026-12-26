/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Spin.HighestWeight
public import TauCeti.Algebra.TemperleyLieb.Spin.Symmetrizer
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.TemperleyLieb.Spin.CupDet
import TauCeti.Algebra.TemperleyLieb.Spin.Faithful
import TauCeti.Algebra.TemperleyLieb.Spin.WeightZero
import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace

/-!
# The commutant of `SL₂` on tensor powers: the Rumer–Teller–Weyl theorem

Let `K` be an infinite field of any characteristic. The commutant of `SL₂(K)` on the `n`-th tensor
power of `K²` is the image of the Temperley–Lieb algebra on `n` strands at the loop value `-2`, in
its spin representation at `q = 1`
(`TauCeti.TemperleyLieb.range_spinRep_one_eq_centralizer`). As this representation is injective
(`TauCeti.TemperleyLieb.spinRep_injective`), the Temperley–Lieb algebra is isomorphic to the
commutant (`TauCeti.TemperleyLieb.equivCentralizer`).

Two matrices suffice, over every commutative ring: a matrix is in the image as soon as it commutes
with `!![1, 1; 0, 1]` and with one matrix `diag(α, α⁻¹)`, if `α ^ (2 * j) - 1` is not a zero divisor
for `1 ≤ j ≤ n` (`TauCeti.TemperleyLieb.mem_range_spinRep_one_of_commute`). Some condition on `α` is
needed: over the field with two elements, `SL₂` is finite and its commutant can be larger.

## The proof

The vector of `n` nested cups on `2 * n` strands, as a matrix, is the `n`-th Kronecker power `C` of
an invertible `2 × 2` matrix. Let `M` commute with the two matrices. Then `M * C`, as a vector on
`2 * n` strands, is fixed by both of them. An element `x` of the Temperley–Lieb algebra can be
chosen such that the vector of its image times `C` has the same values at all Dyck words
(`TauCeti.TemperleyLieb.dyckEval_bijective`), and an invariant vector is determined by these values
(`TauCeti.TemperleyLieb.eq_zero_of_mulVec_eq_of_forall_dyckWord`). As `C` is invertible, `M` is the
image of `x`.

## Main definitions

* `TauCeti.TemperleyLieb.equivCentralizer`: the isomorphism of the Temperley–Lieb algebra with the
  commutant.

## Main results

* `TauCeti.TemperleyLieb.commute_spinRep_one_kroneckerPower`: at `q = 1`, the spin representation
  commutes with the Kronecker powers of all `2 × 2` matrices.
* `TauCeti.TemperleyLieb.mem_range_spinRep_one_of_commute`: a sufficient condition for a matrix to
  be in the image, over commutative rings.
* `TauCeti.TemperleyLieb.range_spinRep_one_eq_centralizer`: the commutant over infinite fields.

## References

* G. Rumer, E. Teller and H. Weyl, *Eine für die Valenztheorie geeignete Basis der binären
  Vektorinvarianten*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1932), 499–504.
* G. Kuperberg, *Spiders for rank 2 Lie algebras*, Comm. Math. Phys. 180 (1996), 109–151,
  Theorem 2.2.
-/

public section

open _root_.Matrix

namespace TauCeti.TemperleyLieb

/-- Permutations of the tensor factors commute with a matrix acting in every factor. -/
theorem commute_spinPerm_kroneckerPower {R : Type*} [CommSemiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (g : Matrix Bool Bool R) :
    Commute (spinPerm R n σ) (g.kroneckerPower (Fin n)) := by
  rw [spinPerm_eq_permMatrixHom, Matrix.kroneckerPower_eq_kroneckerPi, commute_iff_eq]
  simpa only [Equiv.symm_symm, Function.comp_def] using
    permMatrixHom_piCongrLeft'_mul_kroneckerPi σ.symm fun _ : Fin n ↦ g

variable {R : Type*} [CommRing R] {n : ℕ} {δ : R}
  (hδ : δ = -(((1 : Rˣ) : R) + (((1 : Rˣ)⁻¹ : Rˣ) : R)))

/-- At `q = 1`, the spin model commutes with the action of every `2 × 2` matrix on the tensor
power. -/
theorem commute_spinRep_one_kroneckerPower (g : Matrix Bool Bool R) (x : TemperleyLieb R δ n) :
    Commute (spinRep 1 hδ x) (g.kroneckerPower (Fin n)) := by
  induction x using TemperleyLieb.induction with
  | e i =>
    rw [spinRep_one_e]
    exact (commute_spinPerm_kroneckerPower _ g).sub_left (Commute.one_left _)
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r _
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy

/-- The vector of `n` nested cups at `q = 1`, as a matrix. -/
private abbrev cupMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) R :=
  (Matrix.of (spinCup (1 : Rˣ))).kroneckerPower (Fin n)

private theorem cupMatrix_mul_transpose : cupMatrix R n * (cupMatrix R n)ᵀ = 1 := by
  have h : Matrix.of (spinCup (1 : Rˣ)) * (Matrix.of (spinCup (1 : Rˣ)))ᵀ = 1 := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply]
  rw [transpose_kroneckerPower, ← kroneckerPower_mul, h, kroneckerPower_one]

/-- A matrix in the commutant sends the nested cups to an invariant vector. -/
private theorem mul_cupMatrix_eq {M : Matrix (Fin n → Bool) (Fin n → Bool) R}
    {g : Matrix Bool Bool R} (hg : g.det = 1) (h : Commute M (g.kroneckerPower (Fin n))) :
    g.kroneckerPower (Fin n) * (M * cupMatrix R n) * (g.kroneckerPower (Fin n))ᵀ =
      M * cupMatrix R n := by
  rw [← mul_assoc, ← h.eq, mul_assoc, mul_assoc, ← mul_assoc _ (cupMatrix R n),
    transpose_kroneckerPower, ← kroneckerPower_mul, ← kroneckerPower_mul,
    mul_spinCup_one_mul_transpose_eq_det_smul, hg, one_smul]

/-- The first `n` of `2 * n` strands in their order, and the last `n` in the opposite order. -/
private def halves (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  ((Equiv.refl _).sumCongr Fin.revPerm).trans finSumFinEquiv

private theorem ofFn_eq (w : Fin (n + n) → Bool) :
    List.ofFn w = List.ofFn (w ∘ halves n ∘ .inl) ++
      List.ofFn fun i ↦ (w ∘ halves n ∘ .inr) i.rev := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [Fin.append_left]
    simp [halves]
  · rw [Fin.append_right]
    simp [halves]

/-- The evaluation at a Dyck word is an entry of the matrix of the nested cups, after the action of
the algebra. -/
private theorem dyckEval_eq (x : TemperleyLieb R δ n) (p : {p : DyckWord // p.semilength = n})
    {w : Fin (n + n) → Bool} (hw : List.ofFn w = p.val.boolWord) :
    dyckEval 1 hδ n x p =
      (spinRep 1 hδ x * cupMatrix R n) (w ∘ halves n ∘ .inl) (w ∘ halves n ∘ .inr) := by
  rw [dyckEval_apply, ← hw, ofFn_eq, Stream'.append_append_stream, streamRep_ofFn_append]
  simp only [nestedCup_ofFn_append, Fin.rev_rev, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    kroneckerPower_apply, Matrix.of_apply]

/-- A matrix `E` that commutes with the two matrices is zero if `E` applied to the nested cups
vanishes at the Dyck words. -/
private theorem eq_zero_of_commute {E : Matrix (Fin n → Bool) (Fin n → Bool) R} (α : Rˣ)
    (hα : ∀ j, 1 ≤ j → j ≤ n → (α : R) ^ (2 * j) - 1 ∈ nonZeroDivisors R)
    (hu : Commute E ((unipotent : Matrix Bool Bool R).kroneckerPower (Fin n)))
    (ht : Commute E
      ((Matrix.diagonal fun b ↦ if b then ((α⁻¹ : Rˣ) : R) else α).kroneckerPower (Fin n)))
    (hE : ∀ (y : DyckWord) (w : Fin (n + n) → Bool), List.ofFn w = y.boolWord →
      (E * cupMatrix R n) (w ∘ halves n ∘ .inl) (w ∘ halves n ∘ .inr) = 0) : E = 0 := by
  let v : (Fin (n + n) → Bool) → R := fun w ↦
    (E * cupMatrix R n) (w ∘ halves n ∘ .inl) (w ∘ halves n ∘ .inr)
  have hinv {g : Matrix Bool Bool R} (hg : g.det = 1)
      (h : Commute E (g.kroneckerPower (Fin n))) :
      (g.kroneckerPower (Fin (n + n))).mulVec v = v := by
    funext w
    rw [kroneckerPower_mulVec_comp_sum g (halves n) (E * cupMatrix R n), mul_cupMatrix_eq hg h]
  have hv : v = 0 := by
    refine eq_zero_of_mulVec_eq_of_forall_dyckWord α (fun j h1 hj he ↦ ?_)
      (hinv det_unipotent hu) (hinv (by simp) ht) hE
    obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by have := Nat.even_iff.1 he; omega⟩
    exact hα i (by omega) (by omega)
  have hmul : E * cupMatrix R n = 0 := by
    ext s t
    have h := congrFun hv (Sum.elim s t ∘ (halves n).symm)
    have h1 : (Sum.elim s t ∘ (halves n).symm) ∘ halves n ∘ Sum.inl = s := by ext; simp
    have h2 : (Sum.elim s t ∘ (halves n).symm) ∘ halves n ∘ Sum.inr = t := by ext; simp
    rw [Matrix.zero_apply]
    simpa only [v, h1, h2, Pi.zero_apply] using h
  rw [← mul_one E, ← cupMatrix_mul_transpose, ← mul_assoc, hmul, zero_mul]

/-- **A sufficient condition for the image of the spin model at `q = 1`.** Over any commutative
ring, a matrix on the `n`-th tensor power of `R²` that commutes with the unipotent matrix
`!![1, 1; 0, 1]` and with one diagonal matrix `diag(α, α⁻¹)`, for a unit `α` such that
`α ^ (2 * j) - 1` is not a zero divisor for `1 ≤ j ≤ n`, is the image of an element of the
Temperley–Lieb algebra. -/
theorem mem_range_spinRep_one_of_commute {M : Matrix (Fin n → Bool) (Fin n → Bool) R} (α : Rˣ)
    (hα : ∀ j, 1 ≤ j → j ≤ n → (α : R) ^ (2 * j) - 1 ∈ nonZeroDivisors R)
    (hu : Commute M ((unipotent : Matrix Bool Bool R).kroneckerPower (Fin n)))
    (ht : Commute M
      ((Matrix.diagonal fun b ↦ if b then ((α⁻¹ : Rˣ) : R) else α).kroneckerPower (Fin n))) :
    M ∈ (spinRep (n := n) (1 : Rˣ) hδ).range := by
  have hword (p : {p : DyckWord // p.semilength = n}) :
      ∃ w : Fin (n + n) → Bool, List.ofFn w = p.val.boolWord := by
    have hl : p.val.boolWord.length = n + n := by rw [p.val.length_boolWord, p.property, two_mul]
    exact ⟨fun i ↦ p.val.boolWord.get (i.cast hl.symm), by
      rw [← List.ofFn_congr hl p.val.boolWord.get, List.ofFn_get]⟩
  choose w hw using hword
  obtain ⟨x, hx⟩ := (dyckEval_bijective (n := n) 1 hδ).surjective fun p ↦
    (M * cupMatrix R n) (w p ∘ halves n ∘ .inl) (w p ∘ halves n ∘ .inr)
  refine ⟨x, (sub_eq_zero.1 (eq_zero_of_commute α hα
    (hu.sub_left (commute_spinRep_one_kroneckerPower hδ _ x))
    (ht.sub_left (commute_spinRep_one_kroneckerPower hδ _ x)) fun y s hs ↦ ?_)).symm⟩
  have hy : y.semilength = n := by
    have h := y.length_boolWord
    rw [← hs, List.length_ofFn] at h
    omega
  have hs' : s = w ⟨y, hy⟩ := List.ofFn_injective (hs.trans (hw ⟨y, hy⟩).symm)
  have h := (congrFun hx ⟨y, hy⟩).symm.trans (dyckEval_eq hδ x ⟨y, hy⟩ (hw ⟨y, hy⟩))
  rw [sub_mul, Matrix.sub_apply, hs']
  exact sub_eq_zero.2 h

/-- **The Rumer–Teller–Weyl theorem on endomorphisms.** Over every infinite field, of any
characteristic, the image of the Temperley–Lieb algebra on `n` strands at the loop value `-2` in the
endomorphisms of the `n`-th tensor power of `K²` is the commutant of `SL₂(K)`. -/
theorem range_spinRep_one_eq_centralizer {K : Type*} [Field K] [Infinite K] {δ : K}
    (hδ : δ = -(((1 : Kˣ) : K) + (((1 : Kˣ)⁻¹ : Kˣ) : K))) (n : ℕ) :
    (spinRep (n := n) (1 : Kˣ) hδ).range =
      Subalgebra.centralizer K (Set.range fun g : Matrix.SpecialLinearGroup Bool K ↦
        (g : Matrix Bool Bool K).kroneckerPower (Fin n)) := by
  refine le_antisymm ?_ fun M hM ↦ ?_
  · rintro _ ⟨x, rfl⟩
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    exact (commute_spinRep_one_kroneckerPower hδ g x).eq.symm
  · rw [Subalgebra.mem_centralizer_iff] at hM
    have h := not_forall_pow_eq_one (R := K) (mul_ne_zero two_ne_zero n.factorial_ne_zero)
    push Not at h
    obtain ⟨a, ha, h⟩ := h
    refine mem_range_spinRep_one_of_commute hδ (Units.mk0 a ha)
      (fun j h1 hj ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ h ?_)
      (hM _ ⟨⟨_, det_unipotent⟩, rfl⟩).symm (hM _ ⟨⟨_, ?_⟩, rfl⟩).symm
    · obtain ⟨c, hc⟩ := Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial h1 hj)
      rw [hc, pow_mul, ← Units.val_mk0 ha, sub_eq_zero.1 h0, one_pow]
    · exact Matrix.det_diagonal.trans (by simp [ha])

/-- **The endomorphism algebra of a tensor power.** Over an infinite field `K`, the Temperley–Lieb
algebra on `n` strands at the loop value `-2` is isomorphic to the algebra of the endomorphisms of
the `n`-th tensor power of `K²` that commute with `SL₂(K)`. -/
noncomputable def equivCentralizer {K : Type*} [Field K] [Infinite K] {δ : K}
    (hδ : δ = -(((1 : Kˣ) : K) + (((1 : Kˣ)⁻¹ : Kˣ) : K))) (n : ℕ) :
    TemperleyLieb K δ n ≃ₐ[K]
      Subalgebra.centralizer K (Set.range fun g : Matrix.SpecialLinearGroup Bool K ↦
        (g : Matrix Bool Bool K).kroneckerPower (Fin n)) :=
  (AlgEquiv.ofInjective (spinRep 1 hδ) (spinRep_injective 1 hδ)).trans
    (Subalgebra.equivOfEq _ _ (range_spinRep_one_eq_centralizer hδ n))

/-- The isomorphism with the commutant is the spin representation at `q = 1`. -/
@[simp]
theorem coe_equivCentralizer_apply {K : Type*} [Field K] [Infinite K] {δ : K}
    (hδ : δ = -(((1 : Kˣ) : K) + (((1 : Kˣ)⁻¹ : Kˣ) : K))) {n : ℕ} (x : TemperleyLieb K δ n) :
    (equivCentralizer hδ n x : Matrix (Fin n → Bool) (Fin n → Bool) K) = spinRep 1 hδ x := (rfl)

/-- The inverse of the isomorphism with the commutant is a section of the spin representation. -/
@[simp]
theorem spinRep_equivCentralizer_symm_apply {K : Type*} [Field K] [Infinite K] {δ : K}
    (hδ : δ = -(((1 : Kˣ) : K) + (((1 : Kˣ)⁻¹ : Kˣ) : K))) {n : ℕ}
    (M : Subalgebra.centralizer K (Set.range fun g : Matrix.SpecialLinearGroup Bool K ↦
      (g : Matrix Bool Bool K).kroneckerPower (Fin n))) :
    spinRep 1 hδ ((equivCentralizer hδ n).symm M) = M := by
  rw [← coe_equivCentralizer_apply, AlgEquiv.apply_symm_apply]

end TauCeti.TemperleyLieb
