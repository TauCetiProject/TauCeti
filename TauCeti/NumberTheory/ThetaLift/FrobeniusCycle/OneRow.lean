/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRow
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# One-row tableau coordinates and Frobenius-cycle symmetric powers

When a family of Young diagrams `μ : Φ → YoungDiagram` consists of single rows of length `a` on a
subset `Q ⊆ Φ` indexed by `t : ZMod N ≃ Subtype Q`, the multi-place tableau coordinates
`∀ τ, BoundedSSYT n (μ τ)` split into a Frobenius-cycle exponent `Exponent N n a` on `Q` and the
remaining factor `∀ τ : {τ // ¬Q τ}, BoundedSSYT n (μ τ)` outside `Q`. Under this splitting, the
scaled multi-place Schur matrix `(∏ s, c s) ^ a * prodSchurMatrix μ z` factors as the product of
the remaining Schur matrix outside `Q` and the transpose of
`blockLetterRep a (fun s ↦ c s • (z (t s))ᵀ)`.

## Main definitions

* `TauCeti.DualWeylModule.piOneRowEquivExponent`: equivalence between `ZMod N`-families of one-row
  tableaux of length `a` and `FrobeniusCycle.Exponent N n a`.
* `TauCeti.DualWeylModule.oneRowCoordEquivExponentProd`: the coordinate equivalence splitting
  `∀ τ, BoundedSSYT n (μ τ)` into `FrobeniusCycle.Exponent N n a` on `Q` and the remaining factor
  outside `Q`.

## Main results

* `TauCeti.DualWeylModule.prod_pow_mul_prodSchurMatrix_eq_mul_blockLetterRep`: the multi-place Schur
  matrix scaled by `(∏ s, c s) ^ a` factors into the remaining Schur matrix outside `Q` and the
  transpose of `blockLetterRep a (fun s ↦ c s • (z (t s))ᵀ)`.

## Provenance

Adapted from `New.Columns.exists_weylIndex_equiv` in
`New/UpperBound/Divisibility/HeckeEdges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Matrix MvPolynomial TauCeti.FrobeniusCycle

namespace TauCeti.DualWeylModule

section Splitting

variable {Φ : Type*} {N n a : ℕ}

/-- A family of one-row tableaux of length `a` indexed by `ZMod N` is equivalent to a
Frobenius-cycle exponent of degree `a` in each letter. -/
def piOneRowEquivExponent [NeZero N] :
    (ZMod N → BoundedSSYT n (YoungDiagram.rect 1 a)) ≃ Exponent N n a :=
  (Equiv.piCongrRight fun _ ↦
      (BoundedSSYT.rowMultisetEquiv (YoungDiagram.le_rect_iff.mp le_rfl).1).trans
        (Sym.cast (by rw [YoungDiagram.card_rect, one_mul]))).trans
    (Exponent.equivPiSym (N := N) n a).symm

/-- The `(b, s)`-entry of `piOneRowEquivExponent f` is the weight of `b` in the tableau `f s`. -/
@[simp]
theorem piOneRowEquivExponent_apply_val [NeZero N]
    (f : ZMod N → BoundedSSYT n (YoungDiagram.rect 1 a)) (b : Fin n) (s : ZMod N) :
    (piOneRowEquivExponent f).val (b, s) = (f s).weight b := by
  rw [BoundedSSYT.weight_eq_toFinsupp (YoungDiagram.le_rect_iff.mp le_rfl).1,
    Multiset.toFinsupp_apply]
  simp [piOneRowEquivExponent, BoundedSSYT.rowMultisetEquiv_apply_coe]

/-- The weight of `b` in the `s`-th tableau of `piOneRowEquivExponent.symm β` is `β.val (b, s)`. -/
@[simp high]
theorem piOneRowEquivExponent_symm_apply_weight [NeZero N]
    (β : Exponent N n a) (s : ZMod N) (b : Fin n) :
    ((piOneRowEquivExponent (N := N) (n := n) (a := a)).symm β s).weight b = β.val (b, s) := by
  have h := piOneRowEquivExponent_apply_val
    ((piOneRowEquivExponent (N := N) (n := n) (a := a)).symm β) b s
  simpa using h.symm

/-- Coordinate splitting: when `t : ZMod N ≃ Subtype Q` indexes places where `μ` is a single row
of length `a`, the tableau coordinates split into `Exponent N n a` on `Q` and the remaining
coordinates outside `Q`. -/
def oneRowCoordEquivExponentProd [NeZero N] {Q : Φ → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q) (μ : Φ → YoungDiagram) (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a) :
    (∀ τ : Φ, BoundedSSYT n (μ τ)) ≃
      Exponent N n a × (∀ τ : {τ : Φ // ¬Q τ}, BoundedSSYT n (μ τ)) :=
  let eQ : (∀ τ : Subtype Q, BoundedSSYT n (μ τ)) ≃
      (ZMod N → BoundedSSYT n (YoungDiagram.rect 1 a)) :=
    (Equiv.piCongrLeft (fun τ : Subtype Q ↦ BoundedSSYT n (μ τ)) t).symm.trans
      (Equiv.piCongrRight fun s ↦ Equiv.cast (congrArg (BoundedSSYT n) (hμ s)))
  (Equiv.piEquivPiSubtypeProd Q _).trans
    ((eQ.trans piOneRowEquivExponent).prodCongr (Equiv.refl _))

/-- The `(b, s)`-entry of the exponent component of `oneRowCoordEquivExponentProd t μ hμ A` is the
weight of `b` in `A (t s)`. -/
@[simp]
theorem oneRowCoordEquivExponentProd_apply_fst_val [NeZero N] {Q : Φ → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q) (μ : Φ → YoungDiagram) (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (A : ∀ τ : Φ, BoundedSSYT n (μ τ)) (b : Fin n) (s : ZMod N) :
    (oneRowCoordEquivExponentProd (n := n) t μ hμ A).1.val (b, s) = (A (t s)).weight b := by
  simp only [oneRowCoordEquivExponentProd, Equiv.trans_apply, Equiv.piEquivPiSubtypeProd_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, piOneRowEquivExponent_apply_val,
    Equiv.piCongrRight_apply, Pi.map_apply, Equiv.piCongrLeft_symm_apply, Equiv.cast_apply]
  rw [BoundedSSYT.weight_cast (hμ s)]

/-- The remaining component of `oneRowCoordEquivExponentProd t μ hμ A` is the restriction of `A`
outside `Q`. -/
@[simp]
theorem oneRowCoordEquivExponentProd_apply_snd [NeZero N] {Q : Φ → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q) (μ : Φ → YoungDiagram) (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (A : ∀ τ : Φ, BoundedSSYT n (μ τ)) (τ : {τ : Φ // ¬Q τ}) :
    (oneRowCoordEquivExponentProd (n := n) t μ hμ A).2 τ = A τ.val :=
  (rfl)

/-- At a place `t s` in `Q`, the weight of the inverse image under `oneRowCoordEquivExponentProd`
is the `s`-th slice of its exponent component. -/
@[simp high]
theorem weight_oneRowCoordEquivExponentProd_symm_apply [NeZero N] {Q : Φ → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q) (μ : Φ → YoungDiagram) (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (p : Exponent N n a × (∀ τ : {τ : Φ // ¬Q τ}, BoundedSSYT n (μ τ))) (s : ZMod N) (b : Fin n) :
    ((oneRowCoordEquivExponentProd (n := n) t μ hμ).symm p (t s)).weight b = p.1.val (b, s) := by
  have h := oneRowCoordEquivExponentProd_apply_fst_val (n := n) t μ hμ
    ((oneRowCoordEquivExponentProd (n := n) t μ hμ).symm p) b s
  simpa using h.symm

/-- At a place `τ` outside `Q`, the inverse image under `oneRowCoordEquivExponentProd` is the
corresponding coordinate of the remaining factor. -/
@[simp]
theorem oneRowCoordEquivExponentProd_symm_apply_of_not_mem [NeZero N] {Q : Φ → Prop}
    [DecidablePred Q] (t : ZMod N ≃ Subtype Q) (μ : Φ → YoungDiagram)
    (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (p : Exponent N n a × (∀ τ : {τ : Φ // ¬Q τ}, BoundedSSYT n (μ τ)))
    {τ : Φ} (hτ : ¬Q τ) :
    (oneRowCoordEquivExponentProd (n := n) t μ hμ).symm p τ = p.2 ⟨τ, hτ⟩ := by
  have h := oneRowCoordEquivExponentProd_apply_snd (n := n) t μ hμ
    ((oneRowCoordEquivExponentProd (n := n) t μ hμ).symm p) ⟨τ, hτ⟩
  simpa using h.symm

/-- **Factorization of `prodSchurMatrix` on one-row places.** With
`J = oneRowCoordEquivExponentProd`, `(∏ s, c s) ^ a * prodSchurMatrix μ z A B` factors into the
remaining Schur matrix outside `Q` times the transpose of
`blockLetterRep a (fun s ↦ c s • (z (t s))ᵀ)`. -/
theorem prod_pow_mul_prodSchurMatrix_eq_mul_blockLetterRep [Fintype Φ] [NeZero N] {R : Type*}
    [CommRing R]
    {Q : Φ → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (μ : Φ → YoungDiagram) (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (c : ZMod N → R) (z : Φ → Matrix (Fin n) (Fin n) R)
    (A B : ∀ τ : Φ, BoundedSSYT n (μ τ)) :
    let J := oneRowCoordEquivExponentProd (n := n) t μ hμ
    (∏ s : ZMod N, c s) ^ a * prodSchurMatrix μ z A B =
      prodSchurMatrix (fun τ : {τ : Φ // ¬Q τ} ↦ μ τ) (fun τ ↦ z τ) (J A).2 (J B).2 *
        blockLetterRep a (fun s : ZMod N ↦ c s • (z (t s))ᵀ) (J B).1 (J A).1 := by
  classical
  intro J
  have hval (X : ∀ τ : Φ, BoundedSSYT n (μ τ)) :
      (J X).1.val = ∑ s : ZMod N, (X (t s)).weight.mapDomain (fun b : Fin n ↦ (b, s)) := by
    ext ⟨b, s⟩
    rw [_root_.sum_apply, Finset.sum_eq_single s]
    · rw [Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective s)]
      exact oneRowCoordEquivExponentProd_apply_fst_val t μ hμ X b s
    · intro s' _ hs'
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨_, h'⟩; exact hs' (Prod.mk.inj h').2
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hmono : monomial (∑ s : ZMod N, (A (t s)).weight.mapDomain (fun b : Fin n ↦ (b, s)))
      (1 : R) = ∏ s : ZMod N, rename (fun b : Fin n ↦ (b, s))
        (monomial (A (t s)).weight (1 : R)) := by
    rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun s _ ↦ (rename_monomial _ _ _).symm
  have hblock : blockLetterRep a (fun s : ZMod N ↦ c s • (z (t s))ᵀ) (J B).1 (J A).1 =
      ∏ s : ZMod N, c s ^ a * schurMatrix (μ (t s)) (z (t s)) (A (t s)) (B (t s)) := by
    rw [blockLetterRep_apply, hval A, hval B, hmono, map_prod]
    simp_rw [polynomialAction_blockDiagonal_rename]
    rw [coeff_prod_rename_mapDomain]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hrow : (μ (t s)).colLen 0 ≤ 1 := by
      rw [hμ s]; exact (YoungDiagram.le_rect_iff.mp le_rfl).1
    have hcard : (μ (t s)).card = a := by rw [hμ s, YoungDiagram.card_rect, one_mul]
    rw [← Matrix.transpose_smul,
      ← schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one hrow,
      schurMatrix_smul, hcard, Matrix.smul_apply, smul_eq_mul]
  rw [hblock, prodSchurMatrix_apply, prodSchurMatrix_apply,
    ← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, ← mul_assoc, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, mul_comm]
  simp only [J, oneRowCoordEquivExponentProd_apply_snd]

end Splitting

end TauCeti.DualWeylModule
