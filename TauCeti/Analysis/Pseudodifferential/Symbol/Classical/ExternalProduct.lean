/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.ConicLift
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
import TauCeti.Analysis.Pseudodifferential.FourierSchur

/-!
# The small-cone cut-off external product of classical symbols

Let `P` and `Q` be operators of order `m` on `ℝⁿ` and `ℝⁿ'` with full symbols `a` and `b`, and let
`a'` and `b'` be full symbols of their formal adjoints `P*` and `Q*`. On a product `ℝᴺ`, with linear
maps `P₁ : ℝᴺ → ℝⁿ` and `P₂ : ℝᴺ → ℝⁿ'` such as the two coordinate projections, the external
product of `P` and `Q` is the block operator

`[[P ⊗ 1, -(1 ⊗ Q*)], [1 ⊗ Q, P* ⊗ 1]] : (V₀ ⊗ W₀) ⊕ (V₁ ⊗ W₁) → (V₁ ⊗ W₀) ⊕ (V₀ ⊗ W₁)`,

the even-to-odd part of the graded tensor product of `D_P = [[0, P*], [P, 0]]` and
`D_Q = [[0, Q*], [Q, 0]]`. Its entries `a(P₁ x, P₁ ξ)`, `b(P₂ x, P₂ ξ)`, ... are not symbols on the
product, since their frequency derivatives do not decay near the axes `P₁ ξ = 0` and `P₂ ξ = 0`.
Cutting each of them off in a small cone around its axis (`TauCeti.ClassicalSymbol.conicLift`), with
the same cutoff `c₁` for `a` and `a'` and the same cutoff `c₂` for `b` and `b'`, gives the classical
symbol of order `m` on `ℝᴺ`

`[[c₁ a ⊗ 1, -(1 ⊗ c₂ b')], [1 ⊗ c₂ b, c₁ a' ⊗ 1]]`

(`TauCeti.ClassicalSymbol.smallConeExternalProduct`), with values in the block operators with four
independent entries (`ContinuousLinearMap.externalProductBlockOfEntries`). The entries are
independent because the full symbol of a formal adjoint is not in general the pointwise adjoint of
the full symbol.

The homogeneous terms of the block are the blocks of the lifted homogeneous terms
(`TauCeti.ClassicalSymbol.coefficient_term_smallConeExternalProduct`), and its principal symbol is
the block of the lifted principal symbols
(`TauCeti.ClassicalSymbol.coefficient_principal_smallConeExternalProduct`). When the principal
symbols of `a'` and `b'` are the pointwise adjoints of those of `a` and `b`, at covectors with
`‖P₁ ξ‖² + ‖P₂ ξ‖² = ‖ξ‖²` the principal symbol of the block is the small-cone cut-off external
product `A_ε` of the principal symbols of `a` and `b`, the homogeneous symbol
`TauCeti.HomogeneousSymbol.smallConeExternalProduct` read through `(P₁, P₂)`
(`TauCeti.ClassicalSymbol.coefficient_principal_smallConeExternalProduct_of_adjoint`). So the
block is elliptic when `a` and `b` are and `0 < |ε| ≤ 1`
(`TauCeti.ClassicalSymbol.IsElliptic.smallConeExternalProduct`), and its principal symbol is
then positive relative to the uncut block of the principal symbols of `a` and `b`
(`ClassicalSymbol.IsElliptic.re_inner_externalProductBlock_principal_smallConeExternalProduct_pos`).
Finally, the position derivatives of the difference between the uncut block and the block symbol
are `O(ε ^ m ⟨ξ⟩ ^ m)` over compact sets of positions, uniformly in `ε` and `R`
(`TauCeti.ClassicalSymbol.exists_norm_mixedDeriv_sub_smallConeExternalProduct_le`), the bounds
the weighted Fourier–Schur estimate converts into operator bounds: after localization by a
compactly supported cutoff `ψ`, the quantizations of the uncut block and of the block symbol are
`O(ε ^ m)` apart as operators `H^s → H^{s - m}`, for every real `s`
(`exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_smallConeExternalProduct_le`).
For `m = 1` and `s = 1` this is the bound `C ε` from `H¹` to `L²`.

## Main declarations

* `TauCeti.ClassicalSymbol.smallConeExternalProduct`: the block of the lifts of `a`, `a'`, `b` and
  `b'`, a classical symbol of order `m` on `ℝᴺ`.
* `TauCeti.ClassicalSymbol.coefficient_toSymbol_smallConeExternalProduct`,
  `TauCeti.ClassicalSymbol.coefficient_term_smallConeExternalProduct`,
  `TauCeti.ClassicalSymbol.coefficient_principal_smallConeExternalProduct`: its full symbol, its
  homogeneous terms and its principal symbol, entry by entry.
* `TauCeti.ClassicalSymbol.coefficient_principal_smallConeExternalProduct_of_adjoint`: its
  principal symbol is the small-cone cut-off external product of the principal symbols of `a` and
  `b`.
* `TauCeti.ClassicalSymbol.IsElliptic.smallConeExternalProduct`: it is elliptic when `a` and `b`
  are.
* `ClassicalSymbol.IsElliptic.re_inner_externalProductBlock_principal_smallConeExternalProduct_pos`:
  its principal symbol is then positive relative to the uncut block of the principal symbols.
* `TauCeti.ClassicalSymbol.exists_norm_mixedDeriv_sub_smallConeExternalProduct_le`: it is close to
  the uncut block in its position derivatives.
* `exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_smallConeExternalProduct_le`:
  after localization, its quantization is close to that of the uncut block from `H^s` to
  `H^{s - m}`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §2,
  p. 490 (the external product of symbol complexes) and §9, pp. 526–530 (the external product of
  elliptic operators).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct InnerProductSpace
open ContinuousLinearMap

namespace TauCeti

namespace ClassicalSymbol

variable {N n n' : ℕ} {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀]
  [InnerProductSpace ℂ W₀] [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] {m : ℝ}

/-! ### The entries of the block -/

section Entries

/-- A complex-linear map as a real-linear map. The real structure on the target is fixed here, in a
context where it can only be the restriction of the complex one: on the spaces of block operators
between Hilbert sums of tensor products, instance search for it also finds the real action through
the left tensor factor (`TensorProduct.leftModule`), for which the normed structure required by
`TauCeti.ClassicalSymbol.map` is not found. -/
private def toRealCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (L : E →L[ℂ] F) : E →L[ℝ] F :=
  L.restrictScalars ℝ

variable (V₀ V₁ W₀ W₁)

/-- The block `[[A ⊗ 1, 0], [0, 0]]` as a real-linear map of its upper left entry. -/
private def entryFstFst :=
  toRealCLM (E := V₀ →L[ℂ] V₁)
    (F := WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)) →L[ℂ] WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁)))
    ((externalProductBlockOfEntriesL ℂ V₀ V₁ W₀ W₁).comp ((inl ℂ _ _).comp (inl ℂ _ _)))

/-- The block `[[0, 0], [0, A' ⊗ 1]]` as a real-linear map of its lower right entry. -/
private def entrySndSnd :=
  toRealCLM (E := V₁ →L[ℂ] V₀)
    (F := WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)) →L[ℂ] WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁)))
    ((externalProductBlockOfEntriesL ℂ V₀ V₁ W₀ W₁).comp ((inl ℂ _ _).comp (inr ℂ _ _)))

/-- The block `[[0, 0], [1 ⊗ B, 0]]` as a real-linear map of its lower left entry. -/
private def entrySndFst :=
  toRealCLM (E := W₀ →L[ℂ] W₁)
    (F := WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)) →L[ℂ] WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁)))
    ((externalProductBlockOfEntriesL ℂ V₀ V₁ W₀ W₁).comp ((inr ℂ _ _).comp (inl ℂ _ _)))

/-- The block `[[0, -(1 ⊗ B')], [0, 0]]` as a real-linear map of its upper right entry. -/
private def entryFstSnd :=
  toRealCLM (E := W₁ →L[ℂ] W₀)
    (F := WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)) →L[ℂ] WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁)))
    ((externalProductBlockOfEntriesL ℂ V₀ V₁ W₀ W₁).comp ((inr ℂ _ _).comp (inr ℂ _ _)))

variable {V₀ V₁ W₀ W₁}

/-- The block with independent entries is the sum of its four single-entry blocks. -/
private theorem entry_add_entry_add_entry_add_entry (A : V₀ →L[ℂ] V₁) (A' : V₁ →L[ℂ] V₀)
    (B : W₀ →L[ℂ] W₁) (B' : W₁ →L[ℂ] W₀) :
    entryFstFst V₀ V₁ W₀ W₁ A + entrySndSnd V₀ V₁ W₀ W₁ A' + entrySndFst V₀ V₁ W₀ W₁ B +
        entryFstSnd V₀ V₁ W₀ W₁ B' =
      externalProductBlockOfEntries A A' B B' := by
  simp only [entryFstFst, entrySndSnd, entrySndFst, entryFstSnd, toRealCLM,
    coe_restrictScalars', coe_comp, Function.comp_apply, ← map_add]
  simp

end Entries

/-! ### The block symbol -/

variable (P₁ : CoordinateSpace N →L[ℝ] CoordinateSpace n)
  (P₂ : CoordinateSpace N →L[ℝ] CoordinateSpace n') (χ : ConicCutoff)
  (φ : FrequencyCutoff (CoordinateSpace N)) {ε R : ℝ}

/-- **The small-cone cut-off external product of classical symbols.** For classical symbols `a`,
`a'` of order `m` on `ℝⁿ` and `b`, `b'` of order `m` on `ℝⁿ'`, for instance the full symbols of
operators `P`, `P*`, `Q` and `Q*`, and linear maps `P₁ : ℝᴺ → ℝⁿ` and `P₂ : ℝᴺ → ℝⁿ'`, the
classical symbol of order `m` on `ℝᴺ` whose value at `(x, ξ)` is the block

`[[c₁ a ⊗ 1, -(1 ⊗ c₂ b')], [1 ⊗ c₂ b, c₁ a' ⊗ 1]] : (V₀ ⊗ W₀) ⊕ (V₁ ⊗ W₁) → (V₁ ⊗ W₀) ⊕ (V₀ ⊗ W₁)`

of the lifts `c₁(ξ) a(P₁ x, P₁ ξ)`, `c₂(ξ) b(P₂ x, P₂ ξ)`, ... of the four symbols, each cut off
near its axis with the cutoff `c_i = TauCeti.conicLiftCutoff P_i χ φ ε R`
(`TauCeti.ClassicalSymbol.conicLift`), for `ε ≠ 0` and `R ≥ 1`. -/
def smallConeExternalProduct (hε : ε ≠ 0) (hR : 1 ≤ R) (a : ClassicalSymbol n V₀ V₁ m)
    (a' : ClassicalSymbol n V₁ V₀ m) (b : ClassicalSymbol n' W₀ W₁ m)
    (b' : ClassicalSymbol n' W₁ W₀ m) :
    ClassicalSymbol N (WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)))
      (WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁))) m :=
  (a.conicLift P₁ χ φ hε hR).map (entryFstFst V₀ V₁ W₀ W₁) +
    (a'.conicLift P₁ χ φ hε hR).map (entrySndSnd V₀ V₁ W₀ W₁) +
    (b.conicLift P₂ χ φ hε hR).map (entrySndFst V₀ V₁ W₀ W₁) +
    (b'.conicLift P₂ χ φ hε hR).map (entryFstSnd V₀ V₁ W₀ W₁)

variable (hε : ε ≠ 0) (hR : 1 ≤ R) (a : ClassicalSymbol n V₀ V₁ m)
  (a' : ClassicalSymbol n V₁ V₀ m) (b : ClassicalSymbol n' W₀ W₁ m)
  (b' : ClassicalSymbol n' W₁ W₀ m)

@[simp]
theorem coefficient_toSymbol_smallConeExternalProduct (q : CoordinateSpace N × CoordinateSpace N) :
    (smallConeExternalProduct P₁ P₂ χ φ hε hR a a' b b').toSymbol.coefficient q =
      externalProductBlockOfEntries
        ((conicLiftCutoff P₁ χ φ ε R q.2 : ℂ) • a.toSymbol.coefficient (P₁ q.1, P₁ q.2))
        ((conicLiftCutoff P₁ χ φ ε R q.2 : ℂ) • a'.toSymbol.coefficient (P₁ q.1, P₁ q.2))
        ((conicLiftCutoff P₂ χ φ ε R q.2 : ℂ) • b.toSymbol.coefficient (P₂ q.1, P₂ q.2))
        ((conicLiftCutoff P₂ χ φ ε R q.2 : ℂ) • b'.toSymbol.coefficient (P₂ q.1, P₂ q.2)) := by
  rw [← entry_add_entry_add_entry_add_entry]
  simp only [smallConeExternalProduct, toSymbol_add, Symbol.coefficient_add, Pi.add_apply,
    toSymbol_map, Symbol.coefficient_map, toSymbol_conicLift, Symbol.coefficient_conicLift]

@[simp]
theorem coefficient_term_smallConeExternalProduct (j : ℕ)
    (q : CoordinateSpace N × CoordinateSpace N) :
    ((smallConeExternalProduct P₁ P₂ χ φ hε hR a a' b b').term j).coefficient q =
      externalProductBlockOfEntries
        (((a.term j).conicLift P₁ P₁ χ ε).coefficient q)
        (((a'.term j).conicLift P₁ P₁ χ ε).coefficient q)
        (((b.term j).conicLift P₂ P₂ χ ε).coefficient q)
        (((b'.term j).conicLift P₂ P₂ χ ε).coefficient q) := by
  rw [← entry_add_entry_add_entry_add_entry]
  simp only [smallConeExternalProduct, term_add, HomogeneousSymbol.coefficient_add, Pi.add_apply,
    term_map, HomogeneousSymbol.coefficient_map, term_conicLift]

@[simp]
theorem coefficient_principal_smallConeExternalProduct (x ξ : CoordinateSpace N) :
    (smallConeExternalProduct P₁ P₂ χ φ hε hR a a' b b').principal.coefficient (x, ξ) =
      externalProductBlockOfEntries
        (χ (‖P₁ ξ‖ ^ 2 / (ε ^ 2 * ‖ξ‖ ^ 2)) • a.principal.coefficient (P₁ x, P₁ ξ))
        (χ (‖P₁ ξ‖ ^ 2 / (ε ^ 2 * ‖ξ‖ ^ 2)) • a'.principal.coefficient (P₁ x, P₁ ξ))
        (χ (‖P₂ ξ‖ ^ 2 / (ε ^ 2 * ‖ξ‖ ^ 2)) • b.principal.coefficient (P₂ x, P₂ ξ))
        (χ (‖P₂ ξ‖ ^ 2 / (ε ^ 2 * ‖ξ‖ ^ 2)) • b'.principal.coefficient (P₂ x, P₂ ξ)) := by
  rw [coefficient_principal, coefficient_term_smallConeExternalProduct]
  simp

/-! ### The principal symbol is the small-cone cut-off external product -/

section Principal

variable [CompleteSpace V₀] [CompleteSpace V₁] [CompleteSpace W₀] [CompleteSpace W₁]

/-- **The principal symbol of the block is the small-cone cut-off external product.** If the
principal symbols of `a'` and `b'` are the pointwise adjoints of those of `a` and `b`, as for the
full symbols of two operators `P`, `Q` and of their formal adjoints, then at every covector `ξ`
with `‖P₁ ξ‖² + ‖P₂ ξ‖² = ‖ξ‖²` the principal symbol of the block is the small-cone cut-off
external product `A_ε` (`TauCeti.HomogeneousSymbol.smallConeExternalProduct`) of the principal
symbols of `a` and `b`, read at `((P₁ x, P₂ x), (P₁ ξ, P₂ ξ))`. -/
theorem coefficient_principal_smallConeExternalProduct_of_adjoint
    (ha : a'.principal = a.principal.adjoint) (hb : b'.principal = b.principal.adjoint)
    (x : CoordinateSpace N) {ξ : CoordinateSpace N}
    (hξ : ‖P₁ ξ‖ ^ 2 + ‖P₂ ξ‖ ^ 2 = ‖ξ‖ ^ 2) :
    (smallConeExternalProduct P₁ P₂ χ φ hε hR a a' b b').principal.coefficient (x, ξ) =
      (a.principal.smallConeExternalProduct χ ε b.principal).coefficient
        ((P₁ x, P₂ x), (P₁ ξ, P₂ ξ)) := by
  rw [coefficient_principal_smallConeExternalProduct, ha, hb,
    HomogeneousSymbol.coefficient_smallConeExternalProduct, hξ,
    ← externalProductBlockOfEntries_adjoint_adjoint]
  simp only [HomogeneousSymbol.coefficient_adjoint, ← Complex.coe_smul,
    ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal, mul_comm (ε ^ 2)]

/-- **The principal symbol of the block is positive relative to the uncut block.** If `a` and `b`
are elliptic and the principal symbols of `a'` and `b'` are the pointwise adjoints of those of `a`
and `b`, then at every nonzero covector `ξ` with `‖P₁ ξ‖² + ‖P₂ ξ‖² = ‖ξ‖²`, for `0 < |ε| ≤ 1`
and every `w ≠ 0`,

`0 < re ⟪A w, σ(x, ξ) w⟫`,

where `σ` is the principal symbol of the block and `A` the uncut external product block of the
principal symbols `a (P₁ x, P₁ ξ)` and `b (P₂ x, P₂ ξ)`. This is
`TauCeti.HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProduct_pos`
through `TauCeti.ClassicalSymbol.coefficient_principal_smallConeExternalProduct_of_adjoint`. -/
theorem IsElliptic.re_inner_externalProductBlock_principal_smallConeExternalProduct_pos
    (ha : a.IsElliptic) (hb : b.IsElliptic) (ha' : a'.principal = a.principal.adjoint)
    (hb' : b'.principal = b.principal.adjoint) (hε1 : |ε| ≤ 1) (x : CoordinateSpace N)
    {ξ : CoordinateSpace N} (hξ : ξ ≠ 0) (hP : ‖P₁ ξ‖ ^ 2 + ‖P₂ ξ‖ ^ 2 = ‖ξ‖ ^ 2)
    {w : WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))} (hw : w ≠ 0) :
    0 < RCLike.re ⟪externalProductBlock (a.principal.coefficient (P₁ x, P₁ ξ))
        (b.principal.coefficient (P₂ x, P₂ ξ)) w,
      (smallConeExternalProduct P₁ P₂ χ φ hε hR a a' b b').principal.coefficient (x, ξ) w⟫_ℂ := by
  rw [coefficient_principal_smallConeExternalProduct_of_adjoint P₁ P₂ χ φ hε hR a a' b b' ha' hb' x
    hP]
  refine (isElliptic_def.1 ha).re_inner_externalProductBlock_smallConeExternalProduct_pos
    (isElliptic_def.1 hb) χ hε hε1 _ _ (fun h ↦ hξ ?_) hw
  -- `(P₁ ξ, P₂ ξ) ≠ 0`, since the squares of the norms of its components add up to `‖ξ‖²`
  rw [Prod.mk_eq_zero] at h
  simpa [h.1, h.2] using hP.symm

variable [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ W₀]
  [FiniteDimensional ℂ W₁]

/-- **The block of elliptic symbols is elliptic.** If `a` and `b` are elliptic between
finite-dimensional fibres, the principal symbols of `a'` and `b'` are the pointwise adjoints of
those of `a` and `b`, `‖P₁ ξ‖² + ‖P₂ ξ‖² = ‖ξ‖²` for every `ξ`, as for the two coordinate
projections of an orthogonal splitting, and `0 < |ε| ≤ 1`, then the block is elliptic. -/
theorem IsElliptic.smallConeExternalProduct (ha : a.IsElliptic) (hb : b.IsElliptic)
    (ha' : a'.principal = a.principal.adjoint) (hb' : b'.principal = b.principal.adjoint)
    (hP : ∀ ξ, ‖P₁ ξ‖ ^ 2 + ‖P₂ ξ‖ ^ 2 = ‖ξ‖ ^ 2) (hε1 : |ε| ≤ 1) :
    (smallConeExternalProduct P₁ P₂ χ φ hε hR a a' b b').IsElliptic := by
  refine isElliptic_iff.2 fun x ξ hξ ↦ ?_
  rw [coefficient_principal_smallConeExternalProduct_of_adjoint P₁ P₂ χ φ hε hR a a' b b' ha' hb' x
    (hP ξ)]
  refine HomogeneousSymbol.isElliptic_iff.1
    ((isElliptic_def.1 ha).smallConeExternalProduct (isElliptic_def.1 hb) χ hε hε1) _ _ ?_
  -- `(P₁ ξ, P₂ ξ) ≠ 0`, since the squares of the norms of its components add up to `‖ξ‖² ≠ 0`
  intro h
  have h₁ : P₁ ξ = 0 := congrArg Prod.fst h
  have h₂ : P₂ ξ = 0 := congrArg Prod.snd h
  exact hξ (by simpa [h₁, h₂] using (hP ξ).symm)

end Principal

/-! ### Closeness to the uncut block -/

/-- The difference `p(P x, P ξ) - c(ξ) p(P x, P ξ)` between a symbol read through `P` and its
lift is smooth. -/
private theorem contDiff_coefficient_comp_sub_conicLift {k : ℕ} {U U' : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup U'] [NormedSpace ℂ U']
    (P : CoordinateSpace N →L[ℝ] CoordinateSpace k) (p : Symbol k U U' m) :
    ContDiff ℝ ∞ fun q : CoordinateSpace N × CoordinateSpace N ↦
      p.coefficient (P q.1, P q.2) - (p.conicLift P χ φ hε hR).coefficient q :=
  (p.contDiff_coefficient.comp (P.prodMap P).contDiff).sub
    (p.conicLift P χ φ hε hR).contDiff_coefficient

/-- The mixed derivatives of a sum `Φ₁ ∘ f₁ + Φ₂ ∘ f₂ + Φ₃ ∘ f₃ + Φ₄ ∘ f₄` of images of smooth
functions under continuous linear maps are bounded by `∑ ‖Φᵢ‖ ‖∂ fᵢ‖`. -/
private theorem norm_mixedDeriv_comp_add_comp_add_comp_add_comp_le {A₁ A₂ A₃ A₄ B : Type*}
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    [NormedAddCommGroup A₃] [NormedSpace ℝ A₃] [NormedAddCommGroup A₄] [NormedSpace ℝ A₄]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (Φ₁ : A₁ →L[ℝ] B) (Φ₂ : A₂ →L[ℝ] B)
    (Φ₃ : A₃ →L[ℝ] B) (Φ₄ : A₄ →L[ℝ] B) {f₁ : CoordinateSpace N × CoordinateSpace N → A₁}
    {f₂ : CoordinateSpace N × CoordinateSpace N → A₂}
    {f₃ : CoordinateSpace N × CoordinateSpace N → A₃}
    {f₄ : CoordinateSpace N × CoordinateSpace N → A₄} (hf₁ : ContDiff ℝ ∞ f₁)
    (hf₂ : ContDiff ℝ ∞ f₂) (hf₃ : ContDiff ℝ ∞ f₃) (hf₄ : ContDiff ℝ ∞ f₄)
    (α β : List (Fin N)) (x ξ : CoordinateSpace N) :
    ‖mixedDeriv α β (Φ₁ ∘ f₁ + Φ₂ ∘ f₂ + Φ₃ ∘ f₃ + Φ₄ ∘ f₄) x ξ‖ ≤
      ‖Φ₁‖ * ‖mixedDeriv α β f₁ x ξ‖ + ‖Φ₂‖ * ‖mixedDeriv α β f₂ x ξ‖ +
        ‖Φ₃‖ * ‖mixedDeriv α β f₃ x ξ‖ + ‖Φ₄‖ * ‖mixedDeriv α β f₄ x ξ‖ := by
  have hc₁ : ContDiff ℝ ∞ (Φ₁ ∘ f₁) := Φ₁.contDiff.comp hf₁
  have hc₁₂ : ContDiff ℝ ∞ (Φ₁ ∘ f₁ + Φ₂ ∘ f₂) := hc₁.add (Φ₂.contDiff.comp hf₂)
  have hc₁₂₃ : ContDiff ℝ ∞ (Φ₁ ∘ f₁ + Φ₂ ∘ f₂ + Φ₃ ∘ f₃) := hc₁₂.add (Φ₃.contDiff.comp hf₃)
  rw [mixedDeriv_add hc₁₂₃ (Φ₄.contDiff.comp hf₄), mixedDeriv_add hc₁₂ (Φ₃.contDiff.comp hf₃),
    mixedDeriv_add hc₁ (Φ₂.contDiff.comp hf₂)]
  exact norm_add₄_le.trans (add_le_add (add_le_add (add_le_add
    (Φ₁.norm_mixedDeriv_comp_left_le hf₁ α β x ξ) (Φ₂.norm_mixedDeriv_comp_left_le hf₂ α β x ξ))
    (Φ₃.norm_mixedDeriv_comp_left_le hf₃ α β x ξ)) (Φ₄.norm_mixedDeriv_comp_left_le hf₄ α β x ξ))

/-- **The block is close to the uncut block.** For `m ≥ 0` and a compact set `K` of positions,
the position derivatives of the difference between the uncut block

`[[a(P₁ x, P₁ ξ) ⊗ 1, -(1 ⊗ b'(P₂ x, P₂ ξ))], [1 ⊗ b(P₂ x, P₂ ξ), a'(P₁ x, P₁ ξ) ⊗ 1]]`

and the block symbol are bounded by `C ε ^ m ⟨ξ⟩ ^ m` on `K`, uniformly in the cutoffs and in
`0 < ε`, `R ≥ max 1 ε⁻¹`. As for each entry
(`TauCeti.Symbol.exists_norm_mixedDeriv_sub_conicLift_le`), no frequency derivatives are
controlled. -/
theorem exists_norm_mixedDeriv_sub_smallConeExternalProduct_le (hm : 0 ≤ m)
    {K : Set (CoordinateSpace N)} (hK : IsCompact K) (α : List (Fin N)) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (φ : FrequencyCutoff (CoordinateSpace N)) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R → ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α [] (fun q ↦ externalProductBlockOfEntries
            (a.toSymbol.coefficient (P₁ q.1, P₁ q.2)) (a'.toSymbol.coefficient (P₁ q.1, P₁ q.2))
            (b.toSymbol.coefficient (P₂ q.1, P₂ q.2)) (b'.toSymbol.coefficient (P₂ q.1, P₂ q.2)) -
          (smallConeExternalProduct P₁ P₂ χ φ hε.ne' hR₁ a a' b b').toSymbol.coefficient q) x ξ‖ ≤
          C * ε ^ m * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Symbol.exists_norm_mixedDeriv_sub_conicLift_le P₁ hm a.toSymbol hK α
  obtain ⟨C₂, hC₂0, hC₂⟩ := Symbol.exists_norm_mixedDeriv_sub_conicLift_le P₁ hm a'.toSymbol hK α
  obtain ⟨C₃, hC₃0, hC₃⟩ := Symbol.exists_norm_mixedDeriv_sub_conicLift_le P₂ hm b.toSymbol hK α
  obtain ⟨C₄, hC₄0, hC₄⟩ := Symbol.exists_norm_mixedDeriv_sub_conicLift_le P₂ hm b'.toSymbol hK α
  set Φ₁ := entryFstFst V₀ V₁ W₀ W₁
  set Φ₂ := entrySndSnd V₀ V₁ W₀ W₁
  set Φ₃ := entrySndFst V₀ V₁ W₀ W₁
  set Φ₄ := entryFstSnd V₀ V₁ W₀ W₁
  refine ⟨‖Φ₁‖ * C₁ + ‖Φ₂‖ * C₂ + ‖Φ₃‖ * C₃ + ‖Φ₄‖ * C₄, by positivity,
    fun χ φ ε R hε hR₁ hR x hx ξ ↦ ?_⟩
  -- The difference of the blocks is the sum of the images of the four differences.
  have hsplit : (fun q ↦ externalProductBlockOfEntries
      (a.toSymbol.coefficient (P₁ q.1, P₁ q.2)) (a'.toSymbol.coefficient (P₁ q.1, P₁ q.2))
      (b.toSymbol.coefficient (P₂ q.1, P₂ q.2)) (b'.toSymbol.coefficient (P₂ q.1, P₂ q.2)) -
        (smallConeExternalProduct P₁ P₂ χ φ hε.ne' hR₁ a a' b b').toSymbol.coefficient q) =
      Φ₁ ∘ (fun q ↦ a.toSymbol.coefficient (P₁ q.1, P₁ q.2) -
          (a.toSymbol.conicLift P₁ χ φ hε.ne' hR₁).coefficient q) +
        Φ₂ ∘ (fun q ↦ a'.toSymbol.coefficient (P₁ q.1, P₁ q.2) -
          (a'.toSymbol.conicLift P₁ χ φ hε.ne' hR₁).coefficient q) +
        Φ₃ ∘ (fun q ↦ b.toSymbol.coefficient (P₂ q.1, P₂ q.2) -
          (b.toSymbol.conicLift P₂ χ φ hε.ne' hR₁).coefficient q) +
        Φ₄ ∘ (fun q ↦ b'.toSymbol.coefficient (P₂ q.1, P₂ q.2) -
          (b'.toSymbol.conicLift P₂ χ φ hε.ne' hR₁).coefficient q) := by
    funext q
    rw [coefficient_toSymbol_smallConeExternalProduct, ← entry_add_entry_add_entry_add_entry,
      ← entry_add_entry_add_entry_add_entry]
    simp only [Pi.add_apply, Function.comp_apply, map_sub, Symbol.coefficient_conicLift]
    abel
  have hd₁ := contDiff_coefficient_comp_sub_conicLift χ φ hε.ne' hR₁ P₁ a.toSymbol
  have hd₂ := contDiff_coefficient_comp_sub_conicLift χ φ hε.ne' hR₁ P₁ a'.toSymbol
  have hd₃ := contDiff_coefficient_comp_sub_conicLift χ φ hε.ne' hR₁ P₂ b.toSymbol
  have hd₄ := contDiff_coefficient_comp_sub_conicLift χ φ hε.ne' hR₁ P₂ b'.toSymbol
  rw [hsplit]
  refine (norm_mixedDeriv_comp_add_comp_add_comp_add_comp_le Φ₁ Φ₂ Φ₃ Φ₄ hd₁ hd₂ hd₃ hd₄ α []
    x ξ).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left (hC₁ χ φ hε hR₁ hR x hx ξ) (norm_nonneg Φ₁)
  have e₂ := mul_le_mul_of_nonneg_left (hC₂ χ φ hε hR₁ hR x hx ξ) (norm_nonneg Φ₂)
  have e₃ := mul_le_mul_of_nonneg_left (hC₃ χ φ hε hR₁ hR x hx ξ) (norm_nonneg Φ₃)
  have e₄ := mul_le_mul_of_nonneg_left (hC₄ χ φ hε hR₁ hR x hx ξ) (norm_nonneg Φ₄)
  exact (add_le_add (add_le_add (add_le_add e₁ e₂) e₃) e₄).trans_eq (by ring)

/-! ### The Sobolev estimate of the cutoff error -/

section Sobolev

open MeasureTheory FourierTransform
open scoped SchwartzMap

/-- The slices of a continuous function are almost everywhere strongly measurable. This is stated
for a general normed target: on the spaces of block operators between Hilbert sums of tensor
products, instance search for the metrizability of the target runs into the real action through the
left tensor factor (`TensorProduct.leftModule`), as for `toRealCLM`, and times out. -/
private theorem aestronglyMeasurable_slice {F : Type*} [NormedAddCommGroup F]
    {f : CoordinateSpace N × CoordinateSpace N → F} (hf : Continuous f) (x : CoordinateSpace N) :
    AEStronglyMeasurable fun ξ ↦ f (x, ξ) :=
  (hf.comp (Continuous.prodMk_right x)).aestronglyMeasurable

/-- The uncut block is smooth in the position and the frequency. -/
private theorem contDiff_externalProductBlockOfEntries_coefficient :
    ContDiff ℝ ∞ fun q : CoordinateSpace N × CoordinateSpace N ↦ externalProductBlockOfEntries
      (a.toSymbol.coefficient (P₁ q.1, P₁ q.2)) (a'.toSymbol.coefficient (P₁ q.1, P₁ q.2))
      (b.toSymbol.coefficient (P₂ q.1, P₂ q.2)) (b'.toSymbol.coefficient (P₂ q.1, P₂ q.2)) := by
  simp_rw [← entry_add_entry_add_entry_add_entry]
  have h₁ := a.toSymbol.contDiff_coefficient.comp (P₁.prodMap P₁).contDiff
  have h₂ := a'.toSymbol.contDiff_coefficient.comp (P₁.prodMap P₁).contDiff
  have h₃ := b.toSymbol.contDiff_coefficient.comp (P₂.prodMap P₂).contDiff
  have h₄ := b'.toSymbol.contDiff_coefficient.comp (P₂.prodMap P₂).contDiff
  exact (((entryFstFst V₀ V₁ W₀ W₁).contDiff.comp h₁).add
    ((entrySndSnd V₀ V₁ W₀ W₁).contDiff.comp h₂)).add
    ((entrySndFst V₀ V₁ W₀ W₁).contDiff.comp h₃) |>.add
    ((entryFstSnd V₀ V₁ W₀ W₁).contDiff.comp h₄)

/-- **The Sobolev estimate of the cutoff error of the block.** Let `a`, `a'` and `b`, `b'` be
classical symbols of order `m ≥ 0` and `ψ` a smooth compactly supported function on `ℝᴺ`. For every
real `s` there is a constant `C` such that

`‖ψ (Op(A) u - Op(A_ε) u)‖_{H^{s - m}} ≤ C ε ^ m ‖u‖_{H^s}`

for every Schwartz function `u`, every conic cutoff `χ`, every frequency cutoff `φ`, and all
`ε > 0` and `R ≥ max 1 ε⁻¹`. Here `A` is the uncut block

`[[a(P₁ x, P₁ ξ) ⊗ 1, -(1 ⊗ b'(P₂ x, P₂ ξ))], [1 ⊗ b(P₂ x, P₂ ξ), a'(P₁ x, P₁ ξ) ⊗ 1]]`

and `A_ε` is the block symbol `TauCeti.ClassicalSymbol.smallConeExternalProduct`. The Sobolev
norms are the weighted `L²` norms of the Fourier transforms. So after localization in the position
the difference of the quantizations of the uncut and the cut-off block is `O(ε ^ m)` in the operator
norm `H^s → H^{s - m}`, uniformly in the cutoffs and in `R`; for `m > 0` the cut-off quantization
converges to the uncut one as `ε → 0`. For operators of order `m = 1` and `s = 1` this is the bound
`C ε` from `H¹` to `L²`. -/
theorem exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_smallConeExternalProduct_le
    (hm : 0 ≤ m) {ψ : CoordinateSpace N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (φ : FrequencyCutoff (CoordinateSpace N)) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ u : 𝓢(CoordinateSpace N, WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))),
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
            𝓕 (fun x ↦ ψ x • (quantizeSchwartzValue (fun q ↦ externalProductBlockOfEntries
                (a.toSymbol.coefficient (P₁ q.1, P₁ q.2))
                (a'.toSymbol.coefficient (P₁ q.1, P₁ q.2))
                (b.toSymbol.coefficient (P₂ q.1, P₂ q.2))
                (b'.toSymbol.coefficient (P₂ q.1, P₂ q.2))) u x -
              quantizeSchwartzValue
                (smallConeExternalProduct P₁ P₂ χ φ hε.ne' hR₁ a a' b b').toSymbol.coefficient
                u x)) ξ) 2 volume ≤
          ENNReal.ofReal (C * ε ^ m) *
            eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
  -- The position derivatives of the difference of the blocks are `O(ε ^ m ⟨ξ⟩ ^ m)`, and the
  -- weighted Fourier–Schur estimate needs no frequency derivatives.
  choose D _ hD using fun α : List (Fin N) ↦
    exists_norm_mixedDeriv_sub_smallConeExternalProduct_le P₁ P₂ a a' b b' hm
      (hψc : IsCompact (tsupport ψ)) α
  obtain ⟨C, hC, hFS⟩ :=
    exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_le_of_norm_mixedDeriv_le
      (V := WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)))
      (W := WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁))) hψ hψc m s D
  refine ⟨C, hC, fun χ φ ε R hε hR₁ hR u ↦ ?_⟩
  set A : CoordinateSpace N × CoordinateSpace N → _ := fun q ↦ externalProductBlockOfEntries
    (a.toSymbol.coefficient (P₁ q.1, P₁ q.2)) (a'.toSymbol.coefficient (P₁ q.1, P₁ q.2))
    (b.toSymbol.coefficient (P₂ q.1, P₂ q.2)) (b'.toSymbol.coefficient (P₂ q.1, P₂ q.2))
  set Aε := (smallConeExternalProduct P₁ P₂ χ φ hε.ne' hR₁ a a' b b').toSymbol
  have hA : ContDiff ℝ ∞ A := contDiff_externalProductBlockOfEntries_coefficient P₁ P₂ a a' b b'
  -- The difference of the two quantizations is the quantization of the difference of the blocks.
  have hOp (x : CoordinateSpace N) :
      quantizeSchwartzValue A u x - quantizeSchwartzValue Aε.coefficient u x =
        quantizeSchwartzValue (A - Aε.coefficient) u x := by
    obtain ⟨C₁, -, hC₁⟩ := Symbol.exists_norm_coefficient_comp_prodMap_le P₁ hm a.toSymbol x
    obtain ⟨C₂, -, hC₂⟩ := Symbol.exists_norm_coefficient_comp_prodMap_le P₁ hm a'.toSymbol x
    obtain ⟨C₃, -, hC₃⟩ := Symbol.exists_norm_coefficient_comp_prodMap_le P₂ hm b.toSymbol x
    obtain ⟨C₄, -, hC₄⟩ := Symbol.exists_norm_coefficient_comp_prodMap_le P₂ hm b'.toSymbol x
    obtain ⟨C₅, -, hC₅⟩ := Aε.exists_bound_coefficient_slice x
    refine (quantizeSchwartzValue_sub_left (C := C₁ + C₂ + C₃ + C₄) (m := m)
      (aestronglyMeasurable_slice hA.continuous x) (fun ξ ↦ ?_)
      (aestronglyMeasurable_slice Aε.contDiff_coefficient.continuous x) hC₅ u).symm
    refine (norm_externalProductBlockOfEntries_le _ _ _ _).trans ?_
    linarith [hC₁ ξ, hC₂ ξ, hC₃ ξ, hC₄ ξ]
  simp_rw [hOp]
  exact hFS _ (ε ^ m) (hA.sub Aε.contDiff_coefficient) (by positivity)
    (fun α x hx ξ ↦ hD α χ φ hε hR₁ hR x hx ξ) u

end Sobolev

end ClassicalSymbol

end TauCeti
