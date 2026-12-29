/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDD
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.LinearAlgebra.Multilinear.TensorProduct
import TauCeti.RingTheory.Idempotents.Corner.Peirce

/-!
# Associativity of the box tensor product with a type `DD` structure

Gluing two bordered cobordisms `P = ^B P_A` and `Q = ^A Q_C` (type `DA` bimodules) to the first
boundary component of a bordered three-manifold with two boundary components, whose type `DD`
bimodule is `N` over `C` and `E`, can be done in either order. This file proves that the two box
tensor products agree:

`(P ⊠_I Q) ⊠ N = P ⊠ (Q ⊠ N)`

as type `DD` structures over `B` and `E`, once their generators are identified by the
reassociation `((y, z), x) ↦ (y, (z, x))`
(`TauCeti.TypeDAStructure.reindex_boxTensorTypeDD_boxTensorTypeDA`). Here `P ⊠_I Q` is the box
tensor product of type `DA` bimodules over the idempotents of `A`
(`TauCeti.TypeDAStructure.boxTensorTypeDA`) and `⊠ N` the box tensor product with a type `DD`
structure (`TauCeti.TypeDAStructure.boxTensorTypeDD`), which pairs the extension `P ⊗ [I_E]` of a
bimodule by the identity bimodule of `E` with `N` over the idempotents of `A ⊗ E`.

The proof reduces to the associativity with type `D` structures,
`(P ⊠_I Q) ⊠_I N = P ⊠_I (Q ⊠_I N)`
(`TauCeti.TypeDAStructure.reindex_boxTensorTypeD_boxTensorTypeDA`), through the compatibility
of the box tensor product with the extension by `[I_E]`:

* **The coefficients of `(P ⊠ Q) ⊗ [I_E]` are those of `(P ⊗ [I_E]) ⊠ (Q ⊗ [I_E])`**
  (`TauCeti.TypeDAStructure.rTensor_boxTypeDA_coeff_apply`). The coefficient of `(P ⊠ Q) ⊗ [I_E]`
  from `(y ⊗ z) ⊗ u` to `(y' ⊗ z') ⊗ u'` is that of `(P ⊗ [I_E]) ⊠ (Q ⊗ [I_E])` from
  `(y ⊗ u) ⊗ (z ⊗ u)` to `(y' ⊗ u') ⊗ (z' ⊗ u')`, between generators carrying the same
  idempotent of `E` in both factors. On pure tensors `aᵢ ⊗ eᵢ`, a term of the
  right side along a cut of the inputs into blocks and a path of generators `zₜ ⊗ vₜ` of
  `Q ⊗ [I_E]` is the term of `P ⊠ Q` along the same cut and the path `zₜ`, tensored with
  `ιE u (ιE v₀ ε₁ ιE v₁) ⋯ (ιE vₖ₋₁ εₖ ιE vₖ) ιE u'`, where `εₜ` is the ordered product of the
  `eᵢ` in the `t`-th block. For orthogonal idempotents summing to `1`, the sum over the paths
  `vₜ` from `u` to `u'` is `ιE u ε₁ ⋯ εₖ ιE u'`, and along a nondecreasing cut
  `ε₁ ⋯ εₖ = e₁ ⋯ eₙ`; along a cut with a decreasing step both terms vanish.

As for type `D` structures, each of the three products of two factors has to be a finite sum, so the
operations of `P` need no bound when `Q` is left bounded and `N` is bounded. The extension by
`[I_E]` keeps left boundedness (`TauCeti.TypeDAStructure.IsLeftBounded.rTensor`).

## Main definitions

* `TauCeti.TypeDAStructure.boxTensorTypeDDGeneratorsAssoc`: the reassociation of the generators
  of `(P ⊠_I Q) ⊠ N` and `P ⊠ (Q ⊠ N)`.

## Main results

* `TauCeti.TypeDAStructure.rTensor_boxTypeDA_coeff_apply`: the coefficients of the extension of
  `P ⊠ Q` by the identity bimodule of `E` are those of the box tensor product of the extensions
  on the generators `(y ⊗ u) ⊗ (z ⊗ u)` with matching idempotents of `E`.
* `TauCeti.TypeDAStructure.reindex_boxTensorTypeDD_boxTensorTypeDA`: associativity
  `(P ⊠_I Q) ⊠ N = P ⊠ (Q ⊠ N)`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of bimodules and their associativity).
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

namespace TypeDAStructure

variable {R A B C E : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] [Ring E] [Algebra R E] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {dE : E →ₗ[R] E} {S T U : Type*} {ιB : S → B} {ιA : T → A} {ιE : U → E} {Y Z : Type*}
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
  (P : TypeDAStructure dA dB ιB Y) (Q : TypeDAStructure dC dA ιA Z) [CharP R 2]
  {hE : IsUngradedDGAlgebra dE} {hι : ∀ u, dE (ιE u) = 0} {hιι : ∀ u, ιE u * ιE u = ιE u}
  {hsum : ∑ u, ιE u = 1}

/-! ### Extending a box tensor product by the identity -/

section RTensorBox

omit [DecidableEq Y] [DecidableEq Z] [CharP R 2] in
/-- The term of the coefficient of `P ⊠ Q` along a cut `x` with a decreasing step vanishes. -/
private theorem coeff_blockMatrix_eq_zero_of_lt {n k : ℕ} (a : Fin n → C)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z) {t : Fin k}
    (ht : x t.succ < x t.castSucc) :
    P.coeff k (fun t => Q.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) = 0 :=
  MultilinearMap.map_coord_zero _ t (by rw [Q.blockMatrix_apply_of_lt _ ht, Matrix.zero_apply])

variable (hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0)

include hιo in
/-- **The coefficients of `(P ⊠ Q) ⊗ [I_E]` are those of `(P ⊗ [I_E]) ⊠ (Q ⊗ [I_E])` on generators
with matching idempotents of `E`.** Let `^B P_A` and `^A Q_C` be type `DA` bimodules, with `Q` left
bounded or the operations of `P` vanishing from some arity on, and let `E` be a differential algebra
whose idempotents are orthogonal cycles summing to `1`. Then the coefficient of `(P ⊠ Q) ⊗ [I_E]`
from `(y ⊗ z) ⊗ u` to `(y' ⊗ z') ⊗ u'` is that of `(P ⊗ [I_E]) ⊠ (Q ⊗ [I_E])` from
`(y ⊗ u) ⊗ (z ⊗ u)` to `(y' ⊗ u') ⊗ (z' ⊗ u')`, whose two factors carry the same idempotents `u` and
`u'` of `E`. -/
theorem rTensor_boxTypeDA_coeff_apply (hdB : IsUngradedDGAlgebra dB)
    (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C ⊗[R] E)
    (y y' : Y) (z z' : Z) (u u' : U) :
    ((P.boxTypeDA Q hdB hPQ).rTensor ιE hE hι hιι hsum).coeff n c ((y, z), u) ((y', z'), u') =
      (P.rTensor ιE hE hι hιι hsum).boxTypeDACoeff (Q.rTensor ιE hE hι hιι hsum)
        (hdB.tensorProduct hE) n c ((y, u), (z, u)) ((y', u'), (z', u')) := by
  obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hPQ n
  obtain ⟨K₂, hK₂⟩ := (P.rTensor ιE hE hι hιι hsum).exists_forall_ge_boxTypeDACoeff_eq_sum
    (Q.rTensor ιE hE hι hιι hsum) (hdB.tensorProduct hE) (hPQ.imp IsLeftBounded.rTensor
      fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩) n
  -- Both sides are multilinear in the inputs, so it suffices to compare them on pure tensors.
  have hext := MultilinearMap.map_apply_eq_map_apply_of_tmul
    (f := ((P.boxTypeDA Q hdB hPQ).rTensor ιE hE hι hιι hsum).coeff n)
    (g := (P.rTensor ιE hE hι hιι hsum).boxTypeDACoeff (Q.rTensor ιE hE hι hιι hsum)
      (hdB.tensorProduct hE) n)
    (Matrix.entryLinearMap R (B ⊗[R] E) ((y, z), u) ((y', z'), u'))
    (Matrix.entryLinearMap R (B ⊗[R] E) ((y, u), (z, u)) ((y', u'), (z', u')))
    (m := c) fun a e => by
    simp only [Matrix.entryLinearMap_apply, rTensor_coeff_tmul_apply, boxTypeDA_coeff,
      hK₁ (max K₁ K₂) (le_max_left _ _), hK₂ (max K₁ K₂) (le_max_right _ _),
      TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [blockMatrix_rTensor_tmul_apply, rTensor_coeff_tmul_apply]
    rw [← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
    by_cases hc : x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = z ∧ w (Fin.last k) = z'
    · obtain ⟨h0, hl, hw0, hwl⟩ := hc
      simp only [h0, hl, hw0, hwl, true_and, ite_true, ← TensorProduct.tmul_ite,
        ← TensorProduct.tmul_sum, (CompleteOrthogonalIdempotents.sum_ite_mul_prod_ofFn_mul
          ⟨⟨hιι, fun u v huv => hιo u v huv⟩, hsum⟩)]
      by_cases hx : ∀ t : Fin k, x t.castSucc ≤ x t.succ
      · rw [List.prod_ofFn_prod_ofFn_blocks e x hx h0 hl]
      · -- A decreasing step of the cut makes both terms vanish.
        obtain ⟨t, ht⟩ := not_forall.mp hx
        rw [coeff_blockMatrix_eq_zero_of_lt P Q a x w (not_le.mp ht), Matrix.zero_apply,
          TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    · rw [ite_eq_right hc, TensorProduct.zero_tmul]
      exact (Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hc (by tauto)).symm
  simpa only [Matrix.entryLinearMap_apply] using hext

end RTensorBox

/-! ### Associativity with a type `DD` structure -/

section Associativity

variable {V : Type*} {ιC : V → C} {idemA : Y → T} {idemC : Z → V} [DecidableEq T] [DecidableEq V]
  {X : Type*} [Fintype X] [DecidableEq X] (N : TypeDDStructure dC dE ιC ιE X)

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq U] in
/-- Entries of the extensions by `[I_E]` agree when the entries of the bimodules do. -/
private theorem rTensor_coeff_apply_congr {Y' : Type*} [Fintype Y']
    (P' : TypeDAStructure dA dB ιB Y') (e : Y' → Y)
    (h : ∀ n a i j, P.coeff n a (e i) (e j) = P'.coeff n a i j) (n : ℕ) (c : Fin n → A ⊗[R] E)
    (i j : Y') (u u' : U) :
    (P.rTensor ιE hE hι hιι hsum).coeff n c (e i, u) (e j, u') =
      (P'.rTensor ιE hE hι hιι hsum).coeff n c (i, u) (j, u') := by
  simpa only [Matrix.entryLinearMap_apply] using MultilinearMap.map_apply_eq_map_apply_of_tmul
    (Matrix.entryLinearMap R (B ⊗[R] E) (e i, u) (e j, u'))
    (Matrix.entryLinearMap R (B ⊗[R] E) (i, u) (j, u'))
    (fun a b => by simp only [Matrix.entryLinearMap_apply, rTensor_coeff_tmul_apply, h]) c

/-- The **reassociation of generators** `((y, z), x) ↦ (y, (z, x))`, from those of `(P ⊠_I Q) ⊠ N`
to those of `P ⊠ (Q ⊠ N)`, for a type `DD` structure `N`: both are the triples whose idempotents
match over `A` and over `C`. -/
def boxTensorTypeDDGeneratorsAssoc (hQ : Q.IsRightIdemCompatible ιC idemC)
    (hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0) (hdA : IsUngradedDGAlgebra dA)
    (hE : IsUngradedDGAlgebra dE) (hι : ∀ u, dE (ιE u) = 0) (hιι : ∀ u, ιE u * ιE u = ιE u)
    (hsum : ∑ u, ιE u = 1) (hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0)
    (hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    {r : {p : Y × Z // idemA p.1 = Q.idem p.2} × X // idemC r.1.val.2 = (N.idem r.2).1} ≃
      {r : Y × {q : Z × X // idemC q.1 = (N.idem q.2).1} //
        idemA r.1 = ((Q.boxTensorTypeDD N hQ hιC hdA hE hι hιι hsum hιo hQN).idem r.2).1} where
  toFun r := ⟨(r.val.1.val.1, ⟨(r.val.1.val.2, r.val.2), r.property⟩), by
    rw [boxTensorTypeDD_idem]
    exact r.val.1.property⟩
  invFun r := ⟨(⟨(r.val.1, r.val.2.val.1), by
    simpa only [boxTensorTypeDD_idem] using r.property⟩, r.val.2.val.2), r.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {N} {hQ : Q.IsRightIdemCompatible ιC idemC} {hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0}
  {hdA : IsUngradedDGAlgebra dA} {hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0}
  {hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0}

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] [DecidableEq T] in
@[simp]
theorem coe_boxTensorTypeDDGeneratorsAssoc_apply
    (r : {r : {p : Y × Z // idemA p.1 = Q.idem p.2} × X // idemC r.1.val.2 = (N.idem r.2).1}) :
    (Q.boxTensorTypeDDGeneratorsAssoc N hQ hιC hdA hE hι hιι hsum hιo hQN r :
        Y × {q : Z × X // idemC q.1 = (N.idem q.2).1}) =
      (r.val.1.val.1, ⟨(r.val.1.val.2, r.val.2), r.property⟩) :=
  (rfl)

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] [DecidableEq T] in
@[simp]
theorem coe_fst_boxTensorTypeDDGeneratorsAssoc_symm_apply
    (r : {r : Y × {q : Z × X // idemC q.1 = (N.idem q.2).1} //
      idemA r.1 = ((Q.boxTensorTypeDD N hQ hιC hdA hE hι hιι hsum hιo hQN).idem r.2).1}) :
    (((Q.boxTensorTypeDDGeneratorsAssoc N hQ hιC hdA hE hι hιι hsum hιo hQN).symm r).val.1 :
        Y × Z) = (r.val.1, r.val.2.val.1) :=
  (rfl)

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] [DecidableEq T] in
@[simp]
theorem snd_boxTensorTypeDDGeneratorsAssoc_symm_apply
    (r : {r : Y × {q : Z × X // idemC q.1 = (N.idem q.2).1} //
      idemA r.1 = ((Q.boxTensorTypeDD N hQ hιC hdA hE hι hιι hsum hιo hQN).idem r.2).1}) :
    ((Q.boxTensorTypeDDGeneratorsAssoc N hQ hιC hdA hE hι hιι hsum hιo hQN).symm r).val.2 =
      r.val.2.val.2 :=
  (rfl)

variable (N)

/-- The coefficients of `(P ⊠_I Q) ⊠ N` and `P ⊠ (Q ⊠ N)`, read on the extensions by `[I_E]`: the
coefficient of `((P ⊠_I Q) ⊗ [I_E]) ⊠ N` from `((y ⊗ z) ⊗ u) ⊗ x` is that of
`(P ⊗ [I_E]) ⊠ (Q ⊠ N)` from `(y ⊗ u) ⊗ (z ⊗ x)`, where `u` is the idempotent of `E` of `x`. -/
private theorem boxCoeff_rTensor_boxTensorTypeDA (hdA : IsUngradedDGAlgebra dA)
    (hdB : IsUngradedDGAlgebra dB) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hPN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hQ : Q.IsRightIdemCompatible ιC idemC) (hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0)
    (hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0) (hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0)
    (p p' : {p : Y × Z // idemA p.1 = Q.idem p.2}) (x x' : X)
    (hx : idemC p.val.2 = (N.idem x).1) (hx' : idemC p'.val.2 = (N.idem x').1) :
    ((P.boxTensorTypeDA Q hP hιA hdB hPQ).rTensor ιE hE hι hιι hsum).boxCoeff N
        ((p, (N.idem x).2), x) ((p', (N.idem x').2), x') =
      (P.rTensor ιE hE hι hιι hsum).boxCoeff (Q.boxTensorTypeDD N hQ hιC hdA hE hι hιι hsum hιo hQN)
        ((p.val.1, (N.idem x).2), ⟨(p.val.2, x), hx⟩)
        ((p'.val.1, (N.idem x').2), ⟨(p'.val.2, x'), hx'⟩) := by
  have hK : (∃ K, ∀ k, K ≤ k → P.coeff k = 0) →
      ∃ K, ∀ k, K ≤ k → (P.rTensor ιE hE hι hιι hsum).coeff k = 0 :=
    fun ⟨K, hK⟩ => ⟨K, fun k hk => P.rTensor_coeff_eq_zero (hK k hk)⟩
  have hPQ' := hPQ.imp (IsLeftBounded.rTensor (hC := hE) (hι := hι) (hιι := hιι) (hsum := hsum)) hK
  have hQN' : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → (Q.rTensor ιE hE hι hιι hsum).coeff l = 0 :=
    hQN.imp_right fun ⟨L, hL⟩ => ⟨L, fun l hl => Q.rTensor_coeff_eq_zero (hL l hl)⟩
  set u := (N.idem x).2
  set u' := (N.idem x').2
  calc _ = ((P.rTensor ιE hE hι hιι hsum).boxTypeDA (Q.rTensor ιE hE hι hιι hsum)
          (hdB.tensorProduct hE) hPQ').boxCoeff N (((p.val.1, u), (p.val.2, u)), x)
          (((p'.val.1, u'), (p'.val.2, u')), x') := by
        -- `(P ⊠_I Q) ⊗ [I_E]` is `(P ⊗ [I_E]) ⊠ (Q ⊗ [I_E])` on these generators.
        rw [boxCoeff_eq_boxMatrix, boxCoeff_eq_boxMatrix]
        refine (boxMatrix_apply_congr ((P.rTensor ιE hE hι hιι hsum).boxTypeDA
          (Q.rTensor ιE hE hι hιι hsum) (hdB.tensorProduct hE) hPQ').coeff N
          ((P.boxTensorTypeDA Q hP hιA hdB hPQ).rTensor ιE hE hι hιι hsum).coeff
          (fun q => ((q.1.val.1, q.2), (q.1.val.2, q.2)))
          (fun q => ((q.1.val.1, q.2), (q.1.val.2, q.2))) (fun k a i j => ?_) (p, u) (p', u') x
          x').symm
        have hcoeff : ∀ n a (i j : {p : Y × Z // idemA p.1 = Q.idem p.2}),
            (P.boxTypeDA Q hdB hPQ).coeff n a i.val j.val =
              (P.boxTensorTypeDA Q hP hιA hdB hPQ).coeff n a i j := fun n a i j => by
          rw [boxTensorTypeDA_coeff, boxTypeDA_coeff]
        rw [boxTypeDA_coeff, ← rTensor_boxTypeDA_coeff_apply P Q hιo hdB hPQ]
        exact rTensor_coeff_apply_congr (P.boxTypeDA Q hdB hPQ)
          (P.boxTensorTypeDA Q hP hιA hdB hPQ)
          Subtype.val hcoeff k a i.1 j.1 i.2 j.2
    _ = (P.rTensor ιE hE hι hιι hsum).boxCoeff
          ((Q.rTensor ιE hE hι hιι hsum).boxTypeD N (hdA.tensorProduct hE) hQN')
          ((p.val.1, u), ((p.val.2, u), x)) ((p'.val.1, u'), ((p'.val.2, u'), x')) :=
        boxCoeff_boxTypeDA _ _ N (hdA.tensorProduct hE) (hdB.tensorProduct hE) hPQ'
          (hPN.imp_right hK) hQN' _ _ _ _ _ _
    _ = (P.rTensor ιE hE hι hιι hsum).boxCoeff
          ((Q.rTensor ιE hE hι hιι hsum).boxTensorTypeD N (hQ.rTensor hιo)
            (Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne hιC hιo) (hdA.tensorProduct hE)
            hQN')
          ((p.val.1, u), ⟨((p.val.2, u), x), Prod.ext hx rfl⟩)
          ((p'.val.1, u'), ⟨((p'.val.2, u'), x'), Prod.ext hx' rfl⟩) := by
        -- Restricting `Q ⊗ [I_E] ⊠ N` to the matching generators does not change the iterates.
        simp only [boxCoeff_apply]
        refine finsum_congr fun k => ?_
        rw [boxTensorTypeD_eq_restrict, TypeDStructure.iteratedCoeff_restrict]
    _ = _ := by
        rw [boxTensorTypeDD_eq_reindex]
        simp only [boxCoeff_apply, TypeDStructure.iteratedCoeff_reindex]
        congr! 4 <;> exact Subtype.ext (by rw [coe_boxTensorTypeDDEquiv_symm_apply])

/-- **Associativity of the box tensor product with a type `DD` structure,
`(P ⊠_I Q) ⊠ N = P ⊠ (Q ⊠ N)`.** For type `DA` bimodules `^B P_A` and `^A Q_C` compatible with right
idempotents `idemA` and `idemC`, over orthogonal idempotents of `A` and of `C`, and a type `DD`
structure `N` over `C` and a differential algebra `E` whose idempotents are orthogonal cycles
summing to `1`, with each of the three products of two of them finite, that is, `Q` left bounded or
the operations of `P` vanishing from some arity on, `N` bounded or those of `P` vanishing from some
arity on, and `N` bounded or those of `Q` vanishing from some arity on, the type `DD` structures
`(P ⊠_I Q) ⊠ N` and `P ⊠ (Q ⊠ N)` over `B` and `E` agree once their generators are identified by the
reassociation `((y, z), x) ↦ (y, (z, x))`
(`TauCeti.TypeDAStructure.boxTensorTypeDDGeneratorsAssoc`). -/
theorem reindex_boxTensorTypeDD_boxTensorTypeDA (hdA : IsUngradedDGAlgebra dA)
    (hdB : IsUngradedDGAlgebra dB) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hPN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hQ : Q.IsRightIdemCompatible ιC idemC) (hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0)
    (hE : IsUngradedDGAlgebra dE) (hι : ∀ u, dE (ιE u) = 0) (hιι : ∀ u, ιE u * ιE u = ιE u)
    (hsum : ∑ u, ιE u = 1) (hιo : ∀ u v, u ≠ v → ιE u * ιE v = 0)
    (hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    ((P.boxTensorTypeDA Q hP hιA hdB hPQ).boxTensorTypeDD N
        (IsRightIdemCompatible.boxTensorTypeDA P hQ) hιC hdB hE hι hιι hsum hιo
        ((or_and_left.mpr ⟨hPN, hQN⟩).imp_right fun h =>
          P.exists_forall_ge_boxTensorTypeDA_coeff_eq_zero Q h.1 h.2)).reindex
        (Q.boxTensorTypeDDGeneratorsAssoc N hQ hιC hdA hE hι hιι hsum hιo hQN) =
      P.boxTensorTypeDD (Q.boxTensorTypeDD N hQ hιC hdA hE hι hιι hsum hιo hQN) hP hιA hdB hE hι
        hιι hsum hιo (Q.isBounded_boxTensorTypeDD_or N hQ hιC hdA hιo hQN hPQ hPN) := by
  refine TypeDStructure.ext (funext fun r => ?_) (Matrix.ext fun r r' => ?_)
  · simp only [TypeDStructure.reindex_idem, boxTensorTypeDD_idem, boxTensorTypeDA_idem,
      coe_fst_boxTensorTypeDDGeneratorsAssoc_symm_apply,
      snd_boxTensorTypeDDGeneratorsAssoc_symm_apply]
  · rw [TypeDStructure.reindex_coeff, boxTensorTypeDD_coeff, boxTensorTypeDD_coeff]
    simp only [boxTensorTypeDD_idem]
    exact boxCoeff_rTensor_boxTensorTypeDA P Q N hdA hdB hP hιA hPQ hPN hQ hιC hιo hQN _ _ _ _
      r.val.2.property r'.val.2.property

end Associativity

end TypeDAStructure

end TauCeti
