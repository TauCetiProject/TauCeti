/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Trace
public import TauCeti.LinearAlgebra.Finsupp.SignReversal
public import TauCeti.Data.Fin.Tuple.Sort

/-!
# The atomic model of positive letters is the Jimbo representation

Let `ι` be a linearly ordered alphabet all of whose letters are positive, and `q` a unit of a
commutative ring `R`, with `Q = q ^ 2` and `gᵢ = q Tᵢ`. On a two-letter block `{a ⊗ b, b ⊗ a}`,
`a < b`, the signed checked R-matrix `TauCeti.signedCheckedR pos q` has the matrix
`[[Q - 1, -q], [-q, 0]]`, while in the Jimbo R-matrix `TauCeti.KnotTheory.jimboGenerator q` on the
alphabet with the reversed order the matrix of `q Tᵢ` is `[[Q - 1, q], [q, 0]]`. The two differ
only in the sign of the off-diagonal entries, and this sign is removed by the diagonal *word sign*
`ε(w) = sign (Tuple.sort w)`, the sign of the stable sorting permutation of the word `w`: it
changes sign when two different adjacent letters are exchanged
(`Tuple.sign_sort_comp_swap`), and it is `1` on weakly increasing words.

For an order isomorphism `e : ιᵒᵈ ≃o κ` from the reversed alphabet, the linear isomorphism
`TauCeti.signedReversalEquiv e` of word spaces sends the basis word `w` to `ε(w)` times the
relabelled word `e ∘ toDual ∘ w`. It conjugates the signed checked R-matrix on two adjacent
strands to `q` times the Jimbo R-matrix at the *same* parameter `q`
(`TauCeti.signedCheckedR_eq_conj_jimboGenerator`). Hence the signed checked representation
`TauCeti.TypeAHeckeAlgebra.signedChecked pos q` of the Hecke algebra on `n` strands is conjugate to
the Jimbo representation `TauCeti.TypeAHeckeAlgebra.jimbo κ q`
(`TauCeti.TypeAHeckeAlgebra.signedChecked_eq_conj_jimbo`). Without the word sign, the colour
reversal alone conjugates the signed checked R-matrix to `-q` times the Jimbo R-matrix at the
parameter `-q` (`TauCeti.signedCheckedR_eq_jimboGenerator`); on the Hecke algebra this is the
comparison through the sign twist `TauCeti.TypeAHeckeAlgebra.negEquiv`, `Tᵢ ↦ -Tᵢ`
(`TauCeti.TypeAHeckeAlgebra.signedChecked_eq_conj_jimbo_negEquiv`).

Since the word sign is diagonal, the comparison carries product densities to product densities,
with the weights pulled back along the relabelling. So the atomic trace of weights `p ∘ e ∘ toDual`
is the trace of the Jimbo representation against the product density of `p`
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_eq_trace_jimbo`). For the colours `Fin N`, reversed by
`Fin.rev`, Turaev's enhancement weights `q ^ (N - 1 - 2a)` pull back to the inverse weights
`q⁻¹ ^ (N - 1 - 2a)`, proportional to `Q ^ a`: the atomic trace of these weights is exactly the
Turaev–Jimbo weighted trace `TauCeti.TypeAHeckeAlgebra.jimboWeightedTrace`
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_jimboWeight_inv_eq_jimboWeightedTrace`). All of this
holds over every commutative ring and every unit `q`.

## Main definitions

* `TauCeti.signedReversalEquiv`: the word-sign twisted colour reversal of word spaces.

## Main results

* `TauCeti.signedCheckedR_eq_conj_jimboGenerator`: on adjacent strands the signed checked
  R-matrix of positive letters is conjugate to `q` times the Jimbo R-matrix at `q`.
* `TauCeti.TypeAHeckeAlgebra.signedChecked_eq_conj_jimbo`: the signed checked representation of
  positive letters is conjugate to the Jimbo representation at the same parameter.
* `TauCeti.TypeAHeckeAlgebra.signedChecked_eq_conj_jimbo_negEquiv`: it is also the Jimbo
  representation at `-q`, through the colour reversal and the sign twist.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_eq_trace_jimbo`: atomic traces of positive letters are
  density-weighted traces of the Jimbo representation.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_jimboWeight_inv_eq_jimboWeightedTrace`: with the
  inverse enhancement weights the atomic trace is the Turaev–Jimbo weighted trace.

## References

* M. Jimbo, *A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation*, Lett.
  Math. Phys. 11 (1986), 247–252.
* V. G. Turaev, *The Yang-Baxter equation and invariants of links*, Invent. Math. 92 (1988),
  527–553.
* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7, for the signed product model.
-/

public section

open Function Finsupp OrderDual

namespace TauCeti

variable {R : Type*} [CommRing R] {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {n : ℕ}

/-- The word-sign twisted colour reversal: for an order isomorphism `e : ιᵒᵈ ≃o κ` from the
reversed alphabet, the linear isomorphism of word spaces sending the basis word `w` to
`sign (Tuple.sort w)` times the relabelled word `e ∘ toDual ∘ w`. -/
noncomputable def signedReversalEquiv (e : ιᵒᵈ ≃o κ) :
    ((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → κ) →₀ R) :=
  (signEquiv R fun w : Fin n → ι ↦ Equiv.Perm.sign (Tuple.sort w)).trans
    (Finsupp.domLCongr (Equiv.arrowCongr (Equiv.refl (Fin n)) (toDual.trans e.toEquiv)))

/-- The word-sign twisted colour reversal on a single word. -/
@[simp]
theorem signedReversalEquiv_single (e : ιᵒᵈ ≃o κ) (w : Fin n → ι) (c : R) :
    signedReversalEquiv e (single w c) =
      single (fun i ↦ e (toDual (w i))) ((Equiv.Perm.sign (Tuple.sort w) : ℤ) • c) := by
  rw [signedReversalEquiv, LinearEquiv.trans_apply, signEquiv_single, Finsupp.domLCongr_single]
  -- `Equiv.arrowCongr` relabels the word by composing with the change of letters.
  rfl

/-- The inverse of the word-sign twisted colour reversal on a single relabelled word. -/
theorem signedReversalEquiv_symm_single (e : ιᵒᵈ ≃o κ) (w : Fin n → ι) (c : R) :
    (signedReversalEquiv e).symm (single (fun i ↦ e (toDual (w i))) c) =
      single w ((Equiv.Perm.sign (Tuple.sort w) : ℤ) • c) := by
  rw [LinearEquiv.symm_apply_eq, signedReversalEquiv_single, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul]

/-- The coefficient of the relabelled word `e ∘ toDual ∘ w` in the word-sign twisted colour
reversal of `v` is the word sign of `w` times the coefficient of `w` in `v`. -/
@[simp]
theorem signedReversalEquiv_apply (e : ιᵒᵈ ≃o κ) (v : (Fin n → ι) →₀ R) (w : Fin n → ι) :
    signedReversalEquiv e v (fun i ↦ e (toDual (w i))) =
      (Equiv.Perm.sign (Tuple.sort w) : ℤ) • v w := by
  -- `Equiv.arrowCongr` relabels the word by composing with the change of letters.
  have hw : (Equiv.arrowCongr (Equiv.refl (Fin n)) (toDual.trans e.toEquiv)).symm
      (fun i ↦ e (toDual (w i))) = w := by
    ext i
    simp
  rw [signedReversalEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, equivMapDomain_apply, hw, signEquiv_apply]

variable (pos : ι → Prop) [DecidablePred pos]

/-- The word-sign twisted colour reversal on a basis word, with the word sign as a scalar. -/
private theorem signedReversalEquiv_single_one (e : ιᵒᵈ ≃o κ) (w : Fin n → ι) :
    signedReversalEquiv (R := R) e (single w 1) =
      ((Equiv.Perm.sign (Tuple.sort w) : ℤ) : R) • single (fun i ↦ e (toDual (w i))) 1 := by
  rw [signedReversalEquiv_single, ← smul_single_one, Int.smul_one_eq_cast]

/-- On two adjacent strands, the word-sign twisted colour reversal intertwines the signed checked
R-matrix of positive letters with `q` times the Jimbo R-matrix at `q`, on basis words. -/
private theorem signedReversalEquiv_signedCheckedR_single (hpos : ∀ a, pos a) (e : ιᵒᵈ ≃o κ)
    (q : Rˣ) (i : Fin (n - 1)) (w : Fin n → ι) :
    signedReversalEquiv e
        (signedCheckedR pos (q : R) (BraidGroup.strand i) (BraidGroup.strandSucc i) (single w 1)) =
      (q : R) • KnotTheory.jimboGenerator q (BraidGroup.strand i) (BraidGroup.strandSucc i)
        (signedReversalEquiv e (single w 1)) := by
  set j := BraidGroup.strand i
  set k := BraidGroup.strandSucc i
  have hjk : (k : ℕ) = j + 1 := by simp [j, k]
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have hswap : (fun l ↦ e (toDual ((w ∘ Equiv.swap j k) l))) =
      (fun l ↦ e (toDual (w l))) ∘ Equiv.swap j k := rfl
  rw [signedReversalEquiv_single_one, map_smul, KnotTheory.jimboGenerator_single_one,
    signedCheckedR_single_one]
  -- In the reversed alphabet the comparison of the two letters is reversed.
  simp only [OrderIso.lt_iff_lt, OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq]
  rcases lt_trichotomy (w j) (w k) with h | h | h
  · have hsign := Tuple.sign_sort_comp_swap hjk h.ne
    simp only [h.ne, h, h.not_gt, ↓reduceIte]
    rw [map_sub, map_smul, map_smul, signedReversalEquiv_single_one,
      signedReversalEquiv_single_one, hswap, hsign]
    push_cast
    match_scalars <;>
      first | ring1 | linear_combination ((Equiv.Perm.sign (Tuple.sort w) : ℤ) : R) * hq
  · simp only [h, ↓reduceIte, hpos, map_smul, signedReversalEquiv_single_one]
    match_scalars
    ring
  · have hsign := Tuple.sign_sort_comp_swap hjk h.ne'
    simp only [h.ne', h, h.not_gt, ↓reduceIte]
    rw [map_neg, map_smul, signedReversalEquiv_single_one, hswap, hsign]
    push_cast
    match_scalars
    ring

/-- **The Jimbo comparison through the word sign.** If every letter is positive, then on two
adjacent strands the signed checked R-matrix at a unit `q` is the conjugate of `q` times the Jimbo
R-matrix at the same parameter `q` on the reversed alphabet `κ`, by the word-sign twisted colour
reversal. -/
theorem signedCheckedR_eq_conj_jimboGenerator (hpos : ∀ a, pos a) (e : ιᵒᵈ ≃o κ) (q : Rˣ)
    (i : Fin (n - 1)) :
    signedCheckedR pos (q : R) (BraidGroup.strand i) (BraidGroup.strandSucc i) =
      (signedReversalEquiv (R := R) e).symm.conj
        ((q : R) •
          KnotTheory.jimboGenerator q (BraidGroup.strand i) (BraidGroup.strandSucc i)) := by
  rw [LinearEquiv.symm_conj_apply]
  ext w : 2
  simp only [LinearMap.coe_comp, comp_apply, lsingle_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.eq_symm_apply]
  exact signedReversalEquiv_signedCheckedR_single pos hpos e q i w

/-- Conjugating a product density by the word-sign twisted colour reversal pulls its weights back
along the relabelling. -/
theorem signedReversalEquiv_symm_conj_productDensity (e : ιᵒᵈ ≃o κ) (p : κ → R) :
    (signedReversalEquiv (R := R) (n := n) e).symm.conj (productDensity p) =
      productDensity fun a ↦ p (e (toDual a)) := by
  rw [LinearEquiv.symm_conj_apply]
  ext w : 2
  simp only [LinearMap.coe_comp, comp_apply, lsingle_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_eq, productDensity_single_one, map_smul,
    signedReversalEquiv_single_one, map_smul, productDensity_single_one, smul_comm]

namespace TypeAHeckeAlgebra

/-- **The atomic model of positive letters is the Jimbo representation.** If every letter is
positive, the signed checked representation of the Hecke algebra on `n` strands at a unit `q` is
the conjugate of the Jimbo representation at the same parameter `q` on the reversed alphabet `κ`,
by the word-sign twisted colour reversal. -/
theorem signedChecked_eq_conj_jimbo (hpos : ∀ a, pos a) (e : ιᵒᵈ ≃o κ) (q : Rˣ)
    (x : TypeAHeckeAlgebra R q n) :
    signedChecked pos q x = (signedReversalEquiv e).symm.conj (jimbo κ q x) := by
  have h : signedChecked pos q =
      ((signedReversalEquiv (R := R) (n := n) e).symm.conjAlgEquiv R).toAlgHom.comp
        (jimbo κ q) := by
    refine hom_ext fun i ↦ ?_
    have hq : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := q.inv_mul
    rw [signedChecked_T, signedCheckedR_eq_conj_jimboGenerator pos hpos e q i, map_smul, smul_smul,
      hq, one_smul, AlgHom.comp_apply, jimbo_T, AlgEquiv.toAlgHom_apply,
      LinearEquiv.conjAlgEquiv_apply, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact congr($h x)

/-- **The atomic model of positive letters through the sign twist.** If every letter is positive,
the signed checked representation of the Hecke algebra on `n` strands at a unit `q` is the
conjugate, by the colour reversal of words, of the Jimbo representation at the parameter `-q`
composed with the sign twist `TauCeti.TypeAHeckeAlgebra.negEquiv`, `T i ↦ -T i`. -/
theorem signedChecked_eq_conj_jimbo_negEquiv (hpos : ∀ a, pos a) (q : Rˣ)
    (x : TypeAHeckeAlgebra R q n) :
    signedChecked pos q x =
      (Finsupp.domLCongr (Equiv.arrowCongr (Equiv.refl (Fin n)) toDual) :
        ((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → ιᵒᵈ) →₀ R)).symm.conj
        (jimbo ιᵒᵈ (-q) (negEquiv R q n x)) := by
  set f : ((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → ιᵒᵈ) →₀ R) :=
    Finsupp.domLCongr (Equiv.arrowCongr (Equiv.refl (Fin n)) toDual)
  have h : signedChecked pos q =
      ((f.symm.conjAlgEquiv R).toAlgHom.comp (jimbo ιᵒᵈ (-q))).comp
        (negEquiv R q n).toAlgHom := by
    refine hom_ext fun i ↦ ?_
    have hq : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := q.inv_mul
    have hT : (negEquiv R q n).toAlgHom (T q i) = -T (-q) i := negEquiv_T i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hT, map_neg, jimbo_T, map_neg, signedChecked_T,
      signedCheckedR_eq_jimboGenerator pos q hpos, map_smul, smul_smul, mul_neg, hq]
    simp only [AlgEquiv.toAlgHom_apply, LinearEquiv.conjAlgEquiv_apply, LinearEquiv.conj_apply,
      LinearEquiv.symm_symm, f]
    module
  exact congr($h x)

/-- **Atomic traces of positive letters are Jimbo traces.** If every letter is positive, the
atomic trace with weights pulled back along `e : ιᵒᵈ ≃o κ` is the trace of the Jimbo
representation at the same parameter against the product density of the weights `p`. -/
theorem atomicTrace_eq_trace_jimbo (hpos : ∀ a, pos a) (e : ιᵒᵈ ≃o κ) (q : Rˣ) (p : κ → R)
    (x : TypeAHeckeAlgebra R q n) :
    atomicTrace pos q (fun a ↦ p (e (toDual a))) n x =
      LinearMap.trace R ((Fin n → κ) →₀ R) (jimbo κ q x * productDensity p) := by
  rw [atomicTrace_apply, signedChecked_eq_conj_jimbo pos hpos e,
    ← signedReversalEquiv_symm_conj_productDensity e p, Module.End.mul_eq_comp,
    ← LinearEquiv.conj_comp, LinearMap.trace_conj', Module.End.mul_eq_comp]

/-- **The Turaev–Jimbo weighted trace as an atomic trace.** For the colours `Fin N`, all
positive, the atomic trace with the inverse enhancement weights `q⁻¹ ^ (N - 1 - 2a)` is the
Turaev–Jimbo weighted trace on the Hecke algebra on `n` strands. -/
theorem atomicTrace_jimboWeight_inv_eq_jimboWeightedTrace (N : ℕ) (q : Rˣ)
    (x : TypeAHeckeAlgebra R q n) :
    atomicTrace (fun _ : Fin N ↦ True) q (KnotTheory.jimboWeight q⁻¹) n x =
      jimboWeightedTrace N q n x := by
  have hw : KnotTheory.jimboWeight (N := N) q⁻¹ =
      fun a ↦ KnotTheory.jimboWeight q (Fin.revOrderIso (toDual a)) := by
    ext a
    simp
  -- The definition of `TauCeti.KnotTheory.jimboEnhancement` is not exposed to importers, so
  -- its identification with the product density is read off coefficientwise.
  have hD : KnotTheory.jimboEnhancement (N := N) (n := n) q =
      productDensity (KnotTheory.jimboWeight q) :=
    LinearMap.ext fun v ↦ Finsupp.ext fun w ↦ by simp
  rw [hw, atomicTrace_eq_trace_jimbo _ (fun _ ↦ trivial) Fin.revOrderIso,
    jimboWeightedTrace_apply, hD]

end TypeAHeckeAlgebra

end TauCeti
