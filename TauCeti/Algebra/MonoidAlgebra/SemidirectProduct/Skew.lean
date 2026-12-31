/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Lift
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# The algebra of a semidirect product

Let `L` and `W` be groups, `φ : W →* MulAut L` an action, `R` a commutative semiring
and `A` a semiring with an `R`-algebra structure. The induced action on `A[L]` permutes
the indices and fixes the coefficients, which need not commute with each other.

## Main results

* `MonoidHom.skewAlgEquiv` identifies the monoid algebra of the semidirect product
  with the skew monoid algebra of `W` over `A[L]` as `R`-algebras.
* `MonoidHom.skewAlgEquiv_single` and `MonoidHom.skewAlgEquiv_symm_single`
  give the two maps on single terms.

For the extended affine Weyl group at parameter one, take `L` to be the affine Weyl
group and `W` the subgroup of length-zero elements. The skew product then records
the action of the length-zero elements on the affine factor.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, §§2–3, for the motivating application.
* Mathlib's `MonoidAlgebra.curryAlgEquiv` treats direct products. The two maps here use
  `MonoidAlgebra.liftNCAlgHom` and `SkewMonoidAlgebra.liftNCAlgHom`.
-/

public section

noncomputable section

namespace MonoidHom

variable {L : Type u} {W : Type v} [Group L] [Group W]
variable (φ : W →* MulAut L) (R : Type w) (A : Type z) [CommSemiring R] [Semiring A] [Algebra R A]

open MonoidAlgebra SemidirectProduct

/-- The semidirect product algebra as a skew monoid algebra over `R`, with the action
induced by `φ` on the indices of `A[L]`. -/
def skewAlgEquiv :
    letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := R) (A := A)).comp φ)
    letI : SMulCommClass W R A[L] :=
      SMul.comp.smulCommClass ((domCongrAut (R := R) (A := A)).comp φ)
    A[L ⋊[φ] W] ≃ₐ[R] SkewMonoidAlgebra A[L] W := by
  letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := R) (A := A)).comp φ)
  letI : SMulCommClass W R A[L] := SMul.comp.smulCommClass ((domCongrAut (R := R) (A := A)).comp φ)
  have act (g : W) (l : L) (r : A) : g • single l r = single (φ g l) r :=
    domCongr_single (R := R) (φ g) l r
  let c : A →ₐ[R] SkewMonoidAlgebra A[L] W :=
    { toRingHom := SkewMonoidAlgebra.singleOneRingHom.comp singleOneRingHom
      commutes' := by simp [SkewMonoidAlgebra.singleOneRingHom] }
  let f : L ⋊[φ] W →* SkewMonoidAlgebra A[L] W :=
    { toFun := fun x => SkewMonoidAlgebra.single x.right (single x.left 1)
      map_one' := by
        simp only [one_left, one_right, ← MonoidAlgebra.one_def, SkewMonoidAlgebra.single_one_one]
      map_mul' := fun x y => by simp [SkewMonoidAlgebra.single_mul_single, act] }
  let F := MonoidAlgebra.liftNCAlgHom c f fun r x => by
    simp [Commute, SemiconjBy, c, f, SkewMonoidAlgebra.singleOneRingHom, act]
  have forward (x : L ⋊[φ] W) (r : A) :
      F (single x r) = SkewMonoidAlgebra.single x.right (single x.left r) := by
    simp [F, c, f, SkewMonoidAlgebra.singleOneRingHom]
  let i := mapDomainAlgHom R A (SemidirectProduct.inl : L →* L ⋊[φ] W)
  let j := (of A (L ⋊[φ] W)).comp SemidirectProduct.inr
  have cov {b : A[L]} {g : W} : i (g • b) * j g = j g * i b := by
    induction b using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, add_mul, mul_add, hx, hy]
    | single l r => simp [act, i, j, inr_mul_inl]
  let G := SkewMonoidAlgebra.liftNCAlgHom i j cov
  have backward (g : W) (l : L) (r : A) :
      G (SkewMonoidAlgebra.single g (single l r)) = single (⟨l, g⟩ : L ⋊[φ] W) r := by
    simp [G, SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom,
      i, j, mk_eq_inl_mul_inr]
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · apply AlgHom.toAddMonoidHom_injective
    apply SkewMonoidAlgebra.addHom_ext'
    intro g
    apply MonoidAlgebra.addMonoidHom_ext
    intro l r
    simp [backward, forward]
  · apply AlgHom.toAddMonoidHom_injective
    apply MonoidAlgebra.addMonoidHom_ext
    intro x r
    simp [forward, backward]

/-- A single term becomes a single term in each factor, with the same coefficient. -/
@[simp]
theorem skewAlgEquiv_single (x : L ⋊[φ] W) (r : A) :
    letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := R) (A := A)).comp φ)
    letI : SMulCommClass W R A[L] :=
      SMul.comp.smulCommClass ((domCongrAut (R := R) (A := A)).comp φ)
    φ.skewAlgEquiv R A (single x r) = SkewMonoidAlgebra.single x.right (single x.left r) := by
  let := MulSemiringAction.compHom A[L] ((domCongrAut (R := R) (A := A)).comp φ)
  let : SMulCommClass W R A[L] :=
    SMul.comp.smulCommClass ((domCongrAut (R := R) (A := A)).comp φ)
  rw [← AlgEquiv.toAlgHom_apply, skewAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom]
  simp [SkewMonoidAlgebra.singleOneRingHom]

/-- The inverse combines the two indices into a semidirect product element. -/
@[simp]
theorem skewAlgEquiv_symm_single (l : L) (g : W) (r : A) :
    letI := MulSemiringAction.compHom A[L] ((domCongrAut (R := R) (A := A)).comp φ)
    letI : SMulCommClass W R A[L] :=
      SMul.comp.smulCommClass ((domCongrAut (R := R) (A := A)).comp φ)
    (φ.skewAlgEquiv R A).symm (SkewMonoidAlgebra.single g (single l r)) = single ⟨l, g⟩ r := by
  let := MulSemiringAction.compHom A[L] ((domCongrAut (R := R) (A := A)).comp φ)
  let : SMulCommClass W R A[L] :=
    SMul.comp.smulCommClass ((domCongrAut (R := R) (A := A)).comp φ)
  rw [AlgEquiv.symm_apply_eq, skewAlgEquiv_single]

end MonoidHom
