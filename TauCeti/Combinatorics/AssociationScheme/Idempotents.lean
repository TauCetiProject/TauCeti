/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Combinatorics.AssociationScheme.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Idempotents
import TauCeti.LinearAlgebra.Matrix.Averaging
import TauCeti.RingTheory.Idempotents.LinearIndependent
import TauCeti.RingTheory.Idempotents.Primitive.Central
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Primitive.Matrix

/-!
# Primitive idempotents of the Bose–Mesner algebra

The Bose–Mesner algebra of a symmetric association scheme with `d` classes on `X` has, besides
the basis of adjacency matrices `A_0, …, A_d`, a second basis `E_0, …, E_d` of pairwise orthogonal
idempotents summing to the identity, with `E_0 = J / |X|` for the all-ones matrix `J`
(`TauCeti.IsAssocScheme.exists_isPrimitiveIdempotents`). Writing each basis in terms of the
other gives the eigenmatrices of the scheme, the eigenvalue of `A_j` on the column space of `E_i`
and the values of `E_j` on the classes, and through them the Krein conditions and Delsarte's
linear-programming bounds.

A family `E` with these properties is recorded by `TauCeti.IsPrimitiveIdempotents`: a complete
family of orthogonal idempotents (Mathlib's `CompleteOrthogonalIdempotents`), all nonzero, all in
the Bose–Mesner algebra, with `E 0 = |X|⁻¹ J`. Any such family is linearly independent and spans
the Bose–Mesner algebra (`TauCeti.IsPrimitiveIdempotents.span_eq_bmAlgebra`), its members are
primitive idempotents of that algebra, symmetric and positive semidefinite, and it is unique up to
a permutation of `E_1, …, E_d` (`TauCeti.IsPrimitiveIdempotents.exists_perm_eq_comp`).

## Main definitions

* `TauCeti.IsPrimitiveIdempotents rel E`: `E` is a family of primitive idempotents of the scheme
  `rel`, the one of index `0` being `J / |X|`.

## Main results

* `TauCeti.IsAssocScheme.exists_isPrimitiveIdempotents`: the Bose–Mesner algebra of a scheme with
  `d` classes has a family of `d + 1` primitive idempotents with `E 0 = J / |X|`.
* `TauCeti.IsPrimitiveIdempotents.linearIndependent`,
  `TauCeti.IsPrimitiveIdempotents.span_eq_bmAlgebra`: such a family is a basis of the Bose–Mesner
  algebra.
* `TauCeti.IsPrimitiveIdempotents.exists_mul_eq_smul`: each matrix in the algebra acts by a scalar
  on each primitive idempotent `E_i`.
* `TauCeti.IsPrimitiveIdempotents.one_vecMul_eq_zero`: its members other than `E 0` have column
  sums zero.
* `TauCeti.IsPrimitiveIdempotents.completeOrthogonalIdempotents_bmSubalgebra`,
  `TauCeti.IsPrimitiveIdempotents.isPrimitiveIdempotent`: its members are a complete family of
  orthogonal idempotents of the Bose–Mesner algebra, each of them primitive.
* `TauCeti.IsPrimitiveIdempotents.exists_perm_eq_comp`: two such families differ by a permutation
  of the indices fixing `0`.
* `TauCeti.IsPrimitiveIdempotents.transpose_eq_self`, `TauCeti.IsPrimitiveIdempotents.posSemidef`:
  its members are symmetric and positive semidefinite.
* `TauCeti.IsPrimitiveIdempotents.dotProduct_mulVec_mulVec_eq_zero`: the column spaces of distinct
  members are orthogonal.
* `TauCeti.IsPrimitiveIdempotents.trace_apply_zero`, `TauCeti.IsPrimitiveIdempotents.sum_trace`:
  the multiplicities `m_i = tr E_i` satisfy `m_0 = 1` and `∑ i, m_i = |X|`.

## Implementation notes

The existence proof runs as follows. The Bose–Mesner algebra is a commutative finite-dimensional
real algebra, so `1` is a sum of finitely many orthogonal primitive idempotents of it. Each of its
elements is a symmetric matrix, hence by the spectral theorem a combination of idempotents of the
algebra it generates, and every idempotent of the algebra is a sum of primitive ones; so the
primitive idempotents span the algebra, and there are `d + 1` of them. Finally `J / |X|` is an
idempotent of trace one, hence primitive, hence one of them.

## References

* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, Theorem 1.4.1
  (with the uniqueness argument in its proof), Theorem 1.5.1 and the choice of `E_0` on p. 11.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.2.
-/

public section

open Matrix

namespace TauCeti

variable {X : Type*} [Fintype X]

variable [DecidableEq X] {d : ℕ}

/-- A family of primitive idempotents of a scheme with class function `rel`: a complete family
`E_0, …, E_d` of orthogonal idempotents, all nonzero and all in the Bose–Mesner algebra, the one of
index `0` being `J / |X|` for the all-ones matrix `J`. On a scheme such a family exists
(`TauCeti.IsAssocScheme.exists_isPrimitiveIdempotents`) and is unique up to the order of
`E_1, …, E_d` (`TauCeti.IsPrimitiveIdempotents.exists_perm_eq_comp`). -/
structure IsPrimitiveIdempotents (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) :
    Prop where
  /-- The `E i` are orthogonal idempotents summing to the identity. -/
  complete : CompleteOrthogonalIdempotents E
  /-- Every `E i` is nonzero. -/
  ne_zero : ∀ i, E i ≠ 0
  /-- Every `E i` lies in the Bose–Mesner algebra. -/
  mem_bmAlgebra : ∀ i, E i ∈ bmAlgebra rel
  /-- The idempotent of index `0` is `J / |X|`. -/
  apply_zero : E 0 = (Fintype.card X : ℝ)⁻¹ • Matrix.of fun _ _ => 1

namespace IsPrimitiveIdempotents

variable {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

/-- The nonzero idempotent `E 0` forces the point set to be nonempty. -/
theorem nonempty (hE : IsPrimitiveIdempotents rel E) : Nonempty X :=
  not_isEmpty_iff.1 fun _ ↦ hE.ne_zero 0 (Subsingleton.elim _ _)

/-- The cardinality used to normalize the first idempotent is nonzero. -/
theorem natCast_card_ne_zero (hE : IsPrimitiveIdempotents rel E) : (Fintype.card X : ℝ) ≠ 0 := by
  have := hE.nonempty
  positivity

/-- A family of primitive idempotents is linearly independent. -/
theorem linearIndependent (hE : IsPrimitiveIdempotents rel E) : LinearIndependent ℝ E :=
  hE.complete.toOrthogonalIdempotents.linearIndependent hE.ne_zero

/-- The `d + 1` primitive idempotents span the Bose–Mesner algebra: they are a second basis of it,
besides the adjacency matrices. -/
theorem span_eq_bmAlgebra (hE : IsPrimitiveIdempotents rel E) :
    Submodule.span ℝ (Set.range E) = bmAlgebra rel := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hE.mem_bmAlgebra i
  · rw [finrank_span_eq_card hE.linearIndependent, Fintype.card_fin, bmAlgebra_eq_span]
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) (adjMat rel)

/-- Every matrix of the Bose–Mesner algebra acts on each primitive idempotent by a scalar. -/
theorem exists_mul_eq_smul (hE : IsPrimitiveIdempotents rel E) {M : Matrix X X ℝ}
    (hM : M ∈ bmAlgebra rel) (i : Fin (d + 1)) : ∃ c : ℝ, M * E i = c • E i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hE.span_eq_bmAlgebra.symm ▸ hM)
  exact ⟨c i, by simp [Finset.sum_mul, hE.complete.toOrthogonalIdempotents.mul_eq]⟩

/-- The column sums of every primitive idempotent other than `E 0 = J / |X|` are zero. -/
theorem one_vecMul_eq_zero (hE : IsPrimitiveIdempotents rel E) {i : Fin (d + 1)} (hi : i ≠ 0) :
    1 ᵥ* E i = 0 := by
  obtain ⟨z⟩ := hE.nonempty
  have h := congrArg (fun M : Matrix X X ℝ ↦ M.row z) (hE.complete.ortho hi.symm)
  have hrow : (Matrix.of fun _ _ : X ↦ (1 : ℝ)).row z = 1 := by ext; simp
  rw [row_mul_eq_vecMul_row, hE.apply_zero, row_smul, Pi.smul_apply, smul_vecMul,
    hrow, row_zero, Pi.zero_apply] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hE.natCast_card_ne_zero)

/-- The row sums of every primitive idempotent other than `E 0 = J / |X|` are zero. -/
theorem mulVec_one_eq_zero (hE : IsPrimitiveIdempotents rel E) {i : Fin (d + 1)} (hi : i ≠ 0) :
    E i *ᵥ 1 = 0 := by
  obtain ⟨z⟩ := hE.nonempty
  have h := congrArg (fun M : Matrix X X ℝ ↦ M.col z) (hE.complete.ortho hi)
  have hcol : (Matrix.of fun _ _ : X ↦ (1 : ℝ)).col z = 1 := by ext; simp
  rw [col_mul_eq_mulVec_col, hE.apply_zero, col_smul, Pi.smul_apply, mulVec_smul,
    hcol, col_zero, Pi.zero_apply] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hE.natCast_card_ne_zero)

/-- On a scheme, every primitive idempotent is symmetric. -/
theorem transpose_eq_self (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) : (E i)ᵀ = E i :=
  h.transpose_eq_self_of_mem_bmAlgebra (hE.mem_bmAlgebra i)

/-- On a scheme, every primitive idempotent is positive semidefinite, being a symmetric
idempotent: `E i = (E i)ᵀ * E i`. -/
theorem posSemidef (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) : (E i).PosSemidef := by
  have hpsd := posSemidef_conjTranspose_mul_self (E i)
  rwa [conjTranspose_eq_transpose_of_trivial, hE.transpose_eq_self h,
    (hE.complete.idem i).eq] at hpsd

/-- On a scheme, the column spaces of distinct primitive idempotents are orthogonal:
`(E_i v) ⬝ (E_l w) = 0` for `i ≠ l`. -/
theorem dotProduct_mulVec_mulVec_eq_zero (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {i l : Fin (d + 1)} (hil : i ≠ l) (v w : X → ℝ) :
    (E i *ᵥ v) ⬝ᵥ (E l *ᵥ w) = 0 := by
  rw [← hE.transpose_eq_self h i, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    hE.complete.ortho hil, zero_mulVec, dotProduct_zero]

/-- Every primitive idempotent has nonzero trace: its multiplicity is nonzero. -/
theorem trace_ne_zero (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) : (E i).trace ≠ 0 :=
  fun htr => hE.ne_zero i ((Matrix.IsIdempotentElem.trace_eq_zero_iff (hE.complete.idem i)).1 htr)

/-- The multiplicity of the idempotent `E 0 = J / |X|` is `1`. -/
theorem trace_apply_zero (hE : IsPrimitiveIdempotents rel E) : (E 0).trace = 1 := by
  have := hE.nonempty
  rw [hE.apply_zero, ← TauCeti.Matrix.averaging_eq_inv_card_smul_of_one,
    TauCeti.Matrix.trace_averaging]

/-- The multiplicities `tr E_i` of the primitive idempotents add up to `|X|`. -/
theorem sum_trace (hE : IsPrimitiveIdempotents rel E) :
    ∑ i, (E i).trace = Fintype.card X := by
  rw [← trace_sum, hE.complete.complete, trace_one]

/-- On a scheme, a family of primitive idempotents is a complete family of orthogonal idempotents
of the Bose–Mesner algebra itself, not only of the matrix ring. -/
theorem completeOrthogonalIdempotents_bmSubalgebra (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) :
    CompleteOrthogonalIdempotents
      fun i ↦ (⟨E i, (h.mem_bmSubalgebra).2 (hE.mem_bmAlgebra i)⟩ : h.bmSubalgebra) :=
  (CompleteOrthogonalIdempotents.map_injective_iff h.bmSubalgebra.val.toRingHom
    Subtype.val_injective).1 hE.complete

/-- On a scheme, every member of a family of primitive idempotents is a primitive idempotent of
the Bose–Mesner algebra: it is not the sum of two nonzero orthogonal idempotents of the algebra. -/
theorem isPrimitiveIdempotent (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i : Fin (d + 1)) :
    IsPrimitiveIdempotent
      (⟨E i, (h.mem_bmSubalgebra).2 (hE.mem_bmAlgebra i)⟩ : h.bmSubalgebra) := by
  refine isPrimitiveIdempotent_of_eq_zero_or_eq
    ((hE.completeOrthogonalIdempotents_bmSubalgebra h).idem i).eq
    (fun h0 ↦ hE.ne_zero i (congrArg Subtype.val h0)) fun f hf _ hfi ↦ ?_
  -- The element `f = f * E i` of the algebra is a multiple of `E i`.
  obtain ⟨c, hc⟩ := hE.exists_mul_eq_smul ((h.mem_bmSubalgebra).1 f.property) i
  have hmul := congrArg Subtype.val hfi
  rw [Subalgebra.coe_mul] at hmul
  have hfi : (f : Matrix X X ℝ) = c • E i := hmul.symm.trans hc
  -- As `f` is idempotent and `E i ≠ 0`, the coefficient `c` is `0` or `1`.
  have hcc : IsIdempotentElem c := by
    have hff := congrArg Subtype.val hf.eq
    rw [Subalgebra.coe_mul, hfi, smul_mul_smul_comm, (hE.complete.idem i).eq] at hff
    exact smul_left_injective ℝ (hE.ne_zero i) hff
  rcases hcc.eq_zero_or_one with h0 | h1
  · exact Or.inl (Subtype.ext (by rw [hfi, h0, zero_smul, ZeroMemClass.coe_zero]))
  · exact Or.inr (Subtype.ext (by rw [hfi, h1, one_smul]))

/-- **Uniqueness of the primitive idempotents.** On a scheme, two families of primitive
idempotents differ by a permutation of the indices fixing `0`. -/
theorem exists_perm_eq_comp (h : IsAssocScheme rel) {F : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (hF : IsPrimitiveIdempotents rel F) :
    ∃ σ : Equiv.Perm (Fin (d + 1)), σ 0 = 0 ∧ F = E ∘ σ := by
  let := h.bmCommRing
  obtain ⟨σ, hσ⟩ :=
    (hF.completeOrthogonalIdempotents_bmSubalgebra h).exists_equiv_of_isPrimitiveIdempotent
      (hE.completeOrthogonalIdempotents_bmSubalgebra h) (hF.isPrimitiveIdempotent h)
      (hE.isPrimitiveIdempotent h)
  have hσ' (i : Fin (d + 1)) : F i = E (σ i) := congrArg Subtype.val (hσ i)
  refine ⟨σ, hE.linearIndependent.injective ?_, funext hσ'⟩
  rw [← hσ', hE.apply_zero, hF.apply_zero]

end IsPrimitiveIdempotents

namespace IsAssocScheme

variable {rel : X → X → Fin (d + 1)}

/-- The Bose–Mesner algebra of a scheme is spanned by its idempotents: each of its elements is a
symmetric matrix, hence a combination of idempotents of the algebra it generates. -/
private theorem span_setOf_isIdempotentElem_bmSubalgebra (h : IsAssocScheme rel) :
    Submodule.span ℝ {f : h.bmSubalgebra | IsIdempotentElem f} = ⊤ := by
  refine eq_top_iff.2 fun b _ ↦ ?_
  suffices hb' : (b : Matrix X X ℝ) ∈
      (Submodule.span ℝ {f : h.bmSubalgebra | IsIdempotentElem f}).map
        h.bmSubalgebra.val.toLinearMap by
    obtain ⟨b', hb', hbb'⟩ := Submodule.mem_map.1 hb'
    rwa [← Subtype.val_injective hbb']
  rw [Submodule.map_span]
  have hb : (b : Matrix X X ℝ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact h.transpose_eq_self_of_mem_bmAlgebra ((h.mem_bmSubalgebra).1 b.property)
  refine Submodule.span_mono ?_ hb.mem_span_setOf_isIdempotentElem
  rintro P ⟨hP, hPP⟩
  have hPB : P ∈ h.bmSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 b.property) hP
  exact ⟨⟨P, hPB⟩, Subtype.ext hPP.eq, rfl⟩

/-- **The primitive idempotents of an association scheme.** The Bose–Mesner algebra of a
symmetric association scheme with `d` classes has a family of `d + 1` primitive idempotents, the
first being `J / |X|` (Godsil, Theorems 1.4.1 and 1.5.1). -/
theorem exists_isPrimitiveIdempotents (h : IsAssocScheme rel) :
    ∃ E, IsPrimitiveIdempotents rel E := by
  let := h.bmCommRing
  have : Nonempty X := h.nonempty
  have : IsArtinianRing h.bmSubalgebra := isArtinian_of_tower ℝ inferInstance
  -- `1` is a sum of orthogonal primitive idempotents `e` of the Bose–Mesner algebra.
  obtain ⟨n, e, he, hep⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (A := h.bmSubalgebra)
  -- They span it, as all idempotents do, so they form a basis and `n = d + 1`.
  have hn : n = d + 1 := by
    have hcard := finrank_span_eq_card (R := ℝ)
      (he.toOrthogonalIdempotents.linearIndependent fun i ↦ (hep i).ne_zero)
    rw [he.span_range_eq_span_setOf_isIdempotentElem ℝ hep,
      h.span_setOf_isIdempotentElem_bmSubalgebra, finrank_top, Fintype.card_fin] at hcard
    rw [← hcard, ← h.finrank_bmAlgebra, ← h.toSubmodule_bmSubalgebra,
      Subalgebra.finrank_toSubmodule]
  subst hn
  -- `J / |X|` is a primitive idempotent of the Bose–Mesner algebra, hence one of the `e i`.
  let J₀ : h.bmSubalgebra := ⟨TauCeti.Matrix.averaging ℝ X, (h.mem_bmSubalgebra).2 <| by
    rw [TauCeti.Matrix.averaging_eq_inv_card_smul_of_one]
    exact Submodule.smul_mem _ _ (matrixOf_mem_bmAlgebra rel fun _ ↦ 1)⟩
  have hJ₀ : IsPrimitiveIdempotent J₀ :=
    IsPrimitiveIdempotent.of_map h.bmSubalgebra.val Subtype.val_injective
      (TauCeti.Matrix.isPrimitiveIdempotent_averaging ℝ X)
  obtain ⟨i₀, hi₀, -⟩ := he.existsUnique_eq_of_isPrimitiveIdempotent hep hJ₀
  -- Reindex so that `J / |X|` comes first.
  let σ := Equiv.swap 0 i₀
  refine ⟨fun i ↦ (e (σ i) : Matrix X X ℝ), ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact ((CompleteOrthogonalIdempotents.equiv σ).2 he).map h.bmSubalgebra.val.toRingHom
  · exact fun h0 ↦ (hep (σ i)).ne_zero (Subtype.ext h0)
  · exact (h.mem_bmSubalgebra).1 (e (σ i)).property
  · simp [σ, ← hi₀, J₀, TauCeti.Matrix.averaging_eq_inv_card_smul_of_one]

end IsAssocScheme

end TauCeti
