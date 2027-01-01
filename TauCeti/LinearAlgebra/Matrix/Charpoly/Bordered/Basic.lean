/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Hautus
public import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Common eigenvalues of a bordered matrix and its leading block

A square matrix `x` indexed by `ι ⊕ Unit` is its leading block `x.toBlocks₁₁`, indexed by `ι`,
bordered by one extra row and column. Write `e = Pi.single (Sum.inr ()) 1` for the last standard
basis vector and `V_H = {v | v (Sum.inr ()) = 0}` for the coordinate hyperplane on which the
leading block acts.

A scalar `c` is an eigenvalue of both `x` and `x.toBlocks₁₁` exactly when `x` has an eigenvector
with eigenvalue `c` in `V_H`, or a left eigenvector with eigenvalue `c` in `V_H`
(`Matrix.isRoot_charpoly_and_isRoot_charpoly_toBlocks₁₁_iff`); this holds over every domain. Over
an algebraically closed field the characteristic polynomials of `x` and of `x.toBlocks₁₁` are
therefore coprime exactly when neither kind of eigenvector exists
(`Matrix.isCoprime_charpoly_toBlocks₁₁_iff`). By the Hautus test this says that `e` is a cyclic
vector of both `xᵀ` and `x`: the pair `(x, eᵀ)` is observable and the pair `(x, e)` is
controllable. In this form the criterion holds over every field
(`Matrix.isCoprime_charpoly_toBlocks₁₁_iff_isObservable_and_isControllable`).

These are the linear-algebra criteria of Nelson and Venkatesh for the unitary Gan–Gross–Prasad
pair over an algebraically closed field. Its standard model is `GL(k^ι) ⊂ GL(k^ι ⊕ k)`, where
`h ↦ diag(h, 1)` fixes `e` and `V_H = k^ι`; the projection `x ↦ x_H` of the Lie algebra
`𝔤𝔩(k^ι ⊕ k)` to `𝔤𝔩(k^ι)` takes the leading block. The space `V` of the pair is
`k^ι ⊕ k` together with its dual, on which `x` acts by `-xᵀ`, so a left eigenvector of `x` in
`V_H` with eigenvalue `c` is an eigenvector in the dual copy of `V_H` with eigenvalue `-c`. In
this language the first result is [NV21, Lemma 14.4] and the last one is the cyclicity criterion
of [NV21, Lemma 14.8], `k₁[x]e = V`, for the condition that `x` and `x_H` have no common
eigenvalue. This condition characterizes the elements `x` whose `GL(k^ι)`-orbit is closed with
finite stabilizer [NV21, Theorem 14.2]; see `Matrix.isStable_iff_isCoprime_unitary`.

## Main results

* `Matrix.isRoot_charpoly_and_isRoot_charpoly_toBlocks₁₁_iff`: a common eigenvalue of `x` and its
  leading block is the eigenvalue of an eigenvector or of a left eigenvector of `x` in `V_H`.
* `Matrix.isCoprime_charpoly_toBlocks₁₁_iff`: over an algebraically closed field, `x` and its
  leading block have coprime characteristic polynomials exactly when `x` has no eigenvector and no
  left eigenvector in `V_H`.
* `Matrix.isCoprime_charpoly_toBlocks₁₁_iff_isObservable_and_isControllable`: the same condition
  says that `e` is a cyclic vector of `xᵀ` and of `x`.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  **226** (2021), 1–209: §14.
-/

public section

open Polynomial

namespace Matrix

variable {R K ι : Type*} [Fintype ι]

section CommRing

variable [CommRing R] [IsDomain R] [DecidableEq ι]

/-- **Common eigenvalues of a bordered matrix and its leading block** (Nelson–Venkatesh, Lemma 14.4,
unitary case). Over a domain, `c` is an eigenvalue of both `x` and its leading block
`x.toBlocks₁₁` if and only if `x` has an eigenvector, or a left eigenvector, with eigenvalue `c`
vanishing on the last coordinate. -/
theorem isRoot_charpoly_and_isRoot_charpoly_toBlocks₁₁_iff (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R)
    (c : R) :
    x.charpoly.IsRoot c ∧ x.toBlocks₁₁.charpoly.IsRoot c ↔
      (∃ v, v ≠ 0 ∧ v (Sum.inr ()) = 0 ∧ x *ᵥ v = c • v) ∨
        ∃ w, w ≠ 0 ∧ w (Sum.inr ()) = 0 ∧ w ᵥ* x = c • w := by
  refine ⟨fun ⟨hx, hA⟩ => ?_, ?_⟩
  · obtain ⟨v, hv₀, hv⟩ := isRoot_charpoly_iff_exists_mulVec_eq_smul.1 hx
    obtain ⟨u, hu₀, hu⟩ := isRoot_charpoly_iff_exists_vecMul_eq_smul.1 hA
    -- Extend the left eigenvector `u` of the leading block by zero. Then `w ᵥ* x` is `c • w` up
    -- to the last coordinate, where it takes the value `β`.
    set w : ι ⊕ Unit → R := Sum.elim u 0
    set β := (w ᵥ* x) (Sum.inr ())
    have hw : w ᵥ* x = c • w + Pi.single (Sum.inr ()) β := by
      funext j
      rcases j with j | ⟨⟩
      · have h := congrFun (vecMul_toBlocks₁₁_comp_inl x (w := w) rfl) j
        rw [show w ∘ Sum.inl = u from rfl, hu] at h
        simpa [w] using h.symm
      · simp [w, β]
    by_cases hβ : β = 0
    · refine Or.inr ⟨w, fun h => hu₀ (funext fun i => congrFun h (Sum.inl i)), rfl, ?_⟩
      rw [hw, hβ, Pi.single_zero, add_zero]
    · -- Pairing `w` with `x *ᵥ v = c • v` forces `β * v (Sum.inr ()) = 0`.
      refine Or.inl ⟨v, hv₀, ?_, hv⟩
      have h := dotProduct_mulVec w x v
      rw [hv, hw, add_dotProduct, smul_dotProduct, dotProduct_smul, single_dotProduct,
        left_eq_add] at h
      exact (mul_eq_zero.1 h).resolve_left hβ
  · -- A vector vanishing on the last coordinate is determined by its restriction to `ι`.
    have comp_inl_ne_zero {v : ι ⊕ Unit → R} (hv : v ∘ Sum.inr = 0) (hv₀ : v ≠ 0) :
        v ∘ Sum.inl ≠ 0 := fun h => hv₀ <| by
      rw [← Sum.elim_comp_inl_inr v, h, hv, Sum.elim_zero_zero]
    rintro (⟨v, hv₀, hvH, hv⟩ | ⟨w, hw₀, hwH, hw⟩)
    · replace hvH : v ∘ Sum.inr = 0 := funext fun _ => hvH
      refine ⟨isRoot_charpoly_iff_exists_mulVec_eq_smul.2 ⟨v, hv₀, hv⟩,
        isRoot_charpoly_iff_exists_mulVec_eq_smul.2 ⟨v ∘ Sum.inl, comp_inl_ne_zero hvH hv₀, ?_⟩⟩
      rw [toBlocks₁₁_mulVec_comp_inl x hvH, hv, Pi.smul_comp]
    · replace hwH : w ∘ Sum.inr = 0 := funext fun _ => hwH
      refine ⟨isRoot_charpoly_iff_exists_vecMul_eq_smul.2 ⟨w, hw₀, hw⟩,
        isRoot_charpoly_iff_exists_vecMul_eq_smul.2 ⟨w ∘ Sum.inl, comp_inl_ne_zero hwH hw₀, ?_⟩⟩
      rw [vecMul_toBlocks₁₁_comp_inl x hwH, hw, Pi.smul_comp]

end CommRing

section IsAlgClosed

variable [Field K] [IsAlgClosed K] [DecidableEq ι]

/-- **Disjoint spectra of a bordered matrix and its leading block.** Over an algebraically closed
field, the characteristic polynomials of `x` and of its leading block `x.toBlocks₁₁` are coprime
if and only if `x` has no eigenvector and no left eigenvector vanishing on the last
coordinate. -/
theorem isCoprime_charpoly_toBlocks₁₁_iff (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) :
    IsCoprime x.charpoly x.toBlocks₁₁.charpoly ↔
      (∀ (c : K) (v : ι ⊕ Unit → K), x *ᵥ v = c • v → v (Sum.inr ()) = 0 → v = 0) ∧
        ∀ (c : K) (w : ι ⊕ Unit → K), w ᵥ* x = c • w → w (Sum.inr ()) = 0 → w = 0 := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K]
  simp only [coe_aeval_eq_eval, ← IsRoot.def, ← not_and_or,
    isRoot_charpoly_and_isRoot_charpoly_toBlocks₁₁_iff, not_or, not_exists, forall_and]
  refine and_congr (forall_congr' fun c => forall_congr' fun v => ?_)
    (forall_congr' fun c => forall_congr' fun w => ?_) <;> tauto

end IsAlgClosed

section Field

variable [Field K] [DecidableEq ι]

/-- **The cyclicity criterion for disjoint spectra** (Nelson–Venkatesh, Lemma 14.8, unitary case).
Let `e` be the last standard basis vector. Over a field, the characteristic polynomials of `x` and
of its leading block `x.toBlocks₁₁` are coprime if and only if `e` is a cyclic vector of both `xᵀ`
and `x`: the pair `(x, eᵀ)` is observable and the pair `(x, e)` is controllable. -/
theorem isCoprime_charpoly_toBlocks₁₁_iff_isObservable_and_isControllable
    (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) :
    IsCoprime x.charpoly x.toBlocks₁₁.charpoly ↔
      IsObservable x (replicateRow Unit (Pi.single (Sum.inr ()) 1)) ∧
        IsControllable x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) := by
  -- All three conditions are insensitive to extending scalars to an algebraic closure.
  let f := algebraMap K (AlgebraicClosure K)
  have hrow : replicateRow Unit (Pi.single (Sum.inr ()) 1) =
      (replicateRow Unit (Pi.single (Sum.inr ()) 1) : Matrix Unit (ι ⊕ Unit) K).map f := by
    ext i j
    simp [Pi.single_apply, apply_ite f]
  have hcol : replicateCol Unit (Pi.single (Sum.inr ()) 1) =
      (replicateCol Unit (Pi.single (Sum.inr ()) 1) : Matrix (ι ⊕ Unit) Unit K).map f := by
    ext i j
    simp [Pi.single_apply, apply_ite f]
  have hcop : IsCoprime x.charpoly x.toBlocks₁₁.charpoly ↔
      IsCoprime (x.map f).charpoly (x.map f).toBlocks₁₁.charpoly := by
    rw [toBlocks₁₁_map, charpoly_map, charpoly_map, isCoprime_map]
  have hobs := f.isObservable_map_iff (A := x) (C := replicateRow Unit (Pi.single (Sum.inr ()) 1))
  have hctr := f.isControllable_map_iff (A := x) (B := replicateCol Unit (Pi.single (Sum.inr ()) 1))
  rw [← hrow] at hobs
  rw [← hcol] at hctr
  rw [hcop, ← hobs, ← hctr]
  -- Over the algebraic closure, the criterion is the Hautus test.
  rw [isCoprime_charpoly_toBlocks₁₁_iff, isObservable_iff_forall_mulVec_eq_smul,
    isControllable_iff_forall_vecMul_eq_smul]
  simp [replicateRow_mulVec_eq_const, mulVec_replicateCol_eq_const, funext_iff]

end Field

end Matrix
