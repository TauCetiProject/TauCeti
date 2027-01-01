/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Finite

/-!
# The exterior product of alternating maps on complementary vectors

Mathlib's `AlternatingMap.domCoprod` is the exterior product of alternating maps, a sum over
shuffles. If the first factor vanishes as soon as one of its arguments is one of the vectors `v j`,
then on the vectors `u i` followed by the `v j` only the trivial shuffle contributes. This applies
to forms pulled back from the two factors of a product.

The continuous counterpart, for the paired wedge and with the vanishing condition on the second
factor, is `ContinuousAlternatingMap.pairedWedge_apply_append_of_forall`.

## Main results

* `AlternatingMap.domCoprod_apply_sumElim`: the value `a u ⊗ b v`.
* `AlternatingMap.mul'_domCoprod_apply_eq_mul`: exterior products of forms with values in an algebra
  are proportional if the products of values on all shuffles are.
* `Matrix.mul'_domCoprod_det_fst_snd`: the exterior product of the determinants of two blocks of
  rows is the determinant of the matrix with these rows.
-/

public section

open Equiv Matrix Module TensorProduct

namespace AlternatingMap

variable {R M N₁ N₂ ιa ιb : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [Fintype ιa] [Fintype ιb]
  [DecidableEq ιa] [DecidableEq ιb]

/-- **The exterior product on complementary vectors.** If the alternating map `a` vanishes as soon
as one of its arguments is one of the vectors `v j`, the exterior product of `a` and `b` takes the
value `a u ⊗ b v` on the vectors `u i` followed by the vectors `v j`. -/
theorem domCoprod_apply_sumElim (a : M [⋀^ιa]→ₗ[R] N₁) (b : M [⋀^ιb]→ₗ[R] N₂) (u : ιa → M)
    (v : ιb → M) (h : ∀ (w : ιa → M) (i : ιa) (j : ιb), w i = v j → a w = 0) :
    a.domCoprod b (Sum.elim u v) = a u ⊗ₜ b v := by
  rw [domCoprod_apply, _root_.sum_apply]
  refine (Fintype.sum_eq_single (Quotient.mk'' 1) fun σ hσ ↦ ?_).trans
    (by simp [domCoprod.summand_mk''])
  induction σ using Quotient.inductionOn with | h σ
  -- A shuffle other than the trivial one puts some `v j` among the arguments of `a`.
  obtain ⟨i, j, hij⟩ : ∃ i j, σ (.inl i) = .inr j := by
    by_contra! hne
    refine hσ (Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)).symm
    rw [inv_one, one_mul]
    refine Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
    rintro _ ⟨i, rfl⟩
    rcases hi : σ (.inl i) with i' | j
    · exact ⟨i', rfl⟩
    · exact absurd hi (hne i j)
  have h0 : a (fun i ↦ Sum.elim u v (σ (.inl i))) = 0 := h _ i j (by simp [hij])
  simp [domCoprod.summand_mk'', h0]

/-- **Comparison of exterior products.** Let `a`, `b` and `a'`, `b'` be alternating forms with
values in an algebra `S`, possibly linear over different rings. If for every permutation `σ` the
products of the values of `a` and `b` on the vectors `w ∘ σ` are `c` times those of `a'` and `b'` on
the vectors `w' ∘ σ`, then the exterior product of `a` and `b` on `w` is `c` times that of `a'` and
`b'` on `w'`. -/
theorem mul'_domCoprod_apply_eq_mul {R' S M' : Type*} [CommSemiring R'] [CommRing S] [Algebra R S]
    [Algebra R' S] [AddCommMonoid M'] [Module R' M'] {a : M [⋀^ιa]→ₗ[R] S} {b : M [⋀^ιb]→ₗ[R] S}
    {a' : M' [⋀^ιa]→ₗ[R'] S} {b' : M' [⋀^ιb]→ₗ[R'] S} {w : ιa ⊕ ιb → M} {w' : ιa ⊕ ιb → M'} {c : S}
    (h : ∀ σ : Perm (ιa ⊕ ιb), a (fun i ↦ w (σ (.inl i))) * b (fun j ↦ w (σ (.inr j))) =
      c * (a' (fun i ↦ w' (σ (.inl i))) * b' fun j ↦ w' (σ (.inr j)))) :
    LinearMap.mul' R S (a.domCoprod b w) = c * LinearMap.mul' R' S (a'.domCoprod b' w') := by
  simp only [domCoprod_apply, _root_.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ
  simp only [domCoprod.summand_mk'', _root_.smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, coe_multilinearMap, Units.smul_def, map_zsmul,
    LinearMap.mul'_apply, h σ, mul_smul_comm]

end AlternatingMap

namespace Matrix

open AlternatingMap

variable {ιa ιb S : Type*} [Fintype ιa] [Fintype ιb] [DecidableEq ιa] [DecidableEq ιb]
  [CommRing S]

/-- **The exterior product of two determinants is a determinant.** For matrices `P` and `Q` whose
rows are the two blocks of rows of a square matrix, the exterior product of the determinant of the
coordinates in the first block and the determinant of the coordinates in the second one, evaluated
on the columns, is the determinant of the square matrix. -/
theorem mul'_domCoprod_det_fst_snd (P : Matrix ιa (ιa ⊕ ιb) S) (Q : Matrix ιb (ιa ⊕ ιb) S) :
    LinearMap.mul' S S
      (((Pi.basisFun S ιa).det.compLinearMap (LinearMap.fst S (ιa → S) (ιb → S))).domCoprod
        ((Pi.basisFun S ιb).det.compLinearMap (LinearMap.snd S (ιa → S) (ιb → S)))
        fun k ↦ (P.col k, Q.col k)) = (fromRows P Q).det := by
  let E := (Pi.basisFun S ιa).prod (Pi.basisFun S ιb)
  let D₁ := (Pi.basisFun S ιa).det.compLinearMap (LinearMap.fst S (ιa → S) (ιb → S))
  let D₂ := (Pi.basisFun S ιb).det.compLinearMap (LinearMap.snd S (ιa → S) (ιb → S))
  -- In top degree a form is its value on a basis times the determinant.
  have hE : (E : ιa ⊕ ιb → (ιa → S) × (ιb → S)) =
      Sum.elim (fun i ↦ (Pi.basisFun S ιa i, 0)) fun i ↦ (0, Pi.basisFun S ιb i) := by
    ext k <;> rcases k with k | k <;> simp [E]
  have h1 : (LinearMap.mul' S S).compAlternatingMap (D₁.domCoprod D₂) E = 1 := by
    rw [hE, LinearMap.compAlternatingMap_apply, domCoprod_apply_sumElim]
    · simp only [D₁, D₂, compLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.mul'_apply, Basis.det_self, mul_one]
    · intro w i j hw
      exact (Pi.basisFun S ιa).det.map_coord_zero i (by simp [hw])
  have hD := eq_smul_basis_det E ((LinearMap.mul' S S).compAlternatingMap (D₁.domCoprod D₂))
  rw [h1, one_smul] at hD
  rw [← LinearMap.compAlternatingMap_apply, hD, Basis.det_apply]
  congr 1
  ext k l
  rcases k with k | k <;> simp [E, Basis.toMatrix_apply]

end Matrix
