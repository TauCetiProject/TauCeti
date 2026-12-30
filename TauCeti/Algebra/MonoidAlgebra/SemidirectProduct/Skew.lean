/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Lift
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The algebra of a semidirect product

For groups `L` and `W`, a homomorphism `φ : W →* MulAut L` and a commutative
semiring `A`, the action of `W` on `L` induces an action on `A[L]` by permuting
the indices of the coefficients.

## Main results

* `SemidirectProduct.skewAlgEquiv` identifies the monoid algebra of the semidirect
  product with the skew monoid algebra of `W` over `A[L]`.
* `SemidirectProduct.skewAlgEquiv_single` and `SemidirectProduct.skewAlgEquiv_symm_single`
  give the two maps on single terms.

For the extended affine Weyl group at parameter one, take `L` to be the affine Weyl
group and `W` the subgroup of length-zero elements. The skew product then records
the action of the length-zero elements on the affine factor.
-/

public section

noncomputable section

namespace SemidirectProduct

variable {L : Type u} {W : Type v} [Group L] [Group W]
variable (A : Type w) [CommSemiring A] (φ : W →* MulAut L)

open MonoidAlgebra

/-- The semidirect product algebra as a skew monoid algebra, with the action
induced by `φ` on the indices of `A[L]`. -/
def skewAlgEquiv :
    letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := A) (A := A)).comp φ)
    letI : SMulCommClass W A A[L] :=
      SMul.comp.smulCommClass ((domCongrAut (R := A) (A := A)).comp φ)
    A[L ⋊[φ] W] ≃ₐ[A] SkewMonoidAlgebra A[L] W := by
  letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := A) (A := A)).comp φ)
  letI : SMulCommClass W A A[L] := SMul.comp.smulCommClass ((domCongrAut (R := A) (A := A)).comp φ)
  have act (g : W) (l : L) (r : A) : g • single l r = single (φ g l) r := by
    exact domCongr_single (R := A) (φ g) l r
  let f : L ⋊[φ] W →* SkewMonoidAlgebra A[L] W :=
    { toFun := fun x => SkewMonoidAlgebra.single x.right (single x.left 1)
      map_one' := by
        simp only [one_left, one_right, ← MonoidAlgebra.one_def, SkewMonoidAlgebra.single_one_one]
      map_mul' := fun x y => by simp [SkewMonoidAlgebra.single_mul_single, act] }
  let F := MonoidAlgebra.lift A (SkewMonoidAlgebra A[L] W) (L ⋊[φ] W) f
  have forward (x : L ⋊[φ] W) (r : A) :
      F (single x r) = SkewMonoidAlgebra.single x.right (single x.left r) := by
    simp [F, lift_single, f, SkewMonoidAlgebra.smul_single, smul_single]
  let i := mapDomainAlgHom A A (inl : L →* L ⋊[φ] W)
  let j := (of A (L ⋊[φ] W)).comp inr
  have cov {b : A[L]} {g : W} : i (g • b) * j g = j g * i b := by
    induction b using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, add_mul, mul_add, hx, hy]
    | single l r =>
      have h : (inl (φ g l) : L ⋊[φ] W) * inr g = inr g * inl l := by
        simp only [inl_aut, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      simp [act, i, j, h]
  let G := SkewMonoidAlgebra.liftNCAlgHom i j cov
  have backward (g : W) (l : L) (r : A) :
      G (SkewMonoidAlgebra.single g (single l r)) = single (⟨l, g⟩ : L ⋊[φ] W) r := by
    simp [G, SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom,
      i, j, mk_eq_inl_mul_inr]
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply AlgHom.ext
    intro x
    induction x using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g b =>
      induction b using induction_linear with
      | zero => simp
      | add x y hx hy => simp only [SkewMonoidAlgebra.single_add, map_add, hx, hy]
      | single l r => simp [backward, forward]
  · apply AlgHom.ext
    intro x
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single y r => simp [forward, backward]

/-- A single term becomes a single term in each factor, with the same coefficient. -/
@[simp]
theorem skewAlgEquiv_single (x : L ⋊[φ] W) (r : A) :
    letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := A) (A := A)).comp φ)
    letI : SMulCommClass W A A[L] :=
      SMul.comp.smulCommClass ((domCongrAut (R := A) (A := A)).comp φ)
    skewAlgEquiv A φ (single x r) = SkewMonoidAlgebra.single x.right (single x.left r) := by
  let := MulSemiringAction.compHom A[L] ((domCongrAut (R := A) (A := A)).comp φ)
  let : SMulCommClass W A A[L] :=
    SMul.comp.smulCommClass ((domCongrAut (R := A) (A := A)).comp φ)
  rw [← AlgEquiv.toAlgHom_apply, skewAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, lift_single]
  simp [SkewMonoidAlgebra.smul_single, smul_single]

/-- The inverse combines the two indices into a semidirect product element. -/
@[simp]
theorem skewAlgEquiv_symm_single (l : L) (g : W) (r : A) :
    letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := A) (A := A)).comp φ)
    letI : SMulCommClass W A A[L] :=
      SMul.comp.smulCommClass ((domCongrAut (R := A) (A := A)).comp φ)
    (skewAlgEquiv A φ).symm (SkewMonoidAlgebra.single g (single l r)) = single ⟨l, g⟩ r := by
  let := MulSemiringAction.compHom A[L] ((domCongrAut (R := A) (A := A)).comp φ)
  let : SMulCommClass W A A[L] :=
    SMul.comp.smulCommClass ((domCongrAut (R := A) (A := A)).comp φ)
  rw [AlgEquiv.symm_apply_eq, skewAlgEquiv_single]

end SemidirectProduct
