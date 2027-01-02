/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-!
# Points of the semidirect product with a finite constant group

Let a finite group `Γ` act on a commutative Hopf algebra `H` over `R` by `ρ : Γ →* Aut H`, and let
`J = Spec H ⋊ Γ_R` be the semidirect product. Each `R`-algebra `A` has a homomorphism from the
abstract semidirect product `H(A) ⋊ Γ` to `J(A)`, where `H(A)` is the group of the points of `Spec
H` in `A`. In general, a point of `J` in `A` can lie over different elements of `Γ` on the different
components of `Spec A`. The points in an arbitrary algebra, and the isomorphism of `H(A) ⋊ Γ` with
`J(A)` for connected `Spec A`, are in
`TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LocallyConstant`.

A homomorphism from an affine group with connected fibers to `J` factors through the normal factor
`Spec H`. It is enough that `0` is the only function on the first group that is idempotent and zero
at the identity section.

## Main definitions

* `TauCeti.ConstantGroup.semidirectPoint`: the homomorphism from `H(A) ⋊ Γ` to `J(A)`.

## Main results

* `TauCeti.ConstantGroup.ofConv_semidirectPoint_apply`: the value of a point at a function
  from `Γ` to `H`.
* `TauCeti.ConstantGroup.semidirectPoint_inl` and `TauCeti.ConstantGroup.semidirectPoint_inr`: the
  points of the two factors.
* `TauCeti.ConstantGroup.semidirectPoint_conj_inl`: conjugation by a point of the normal factor.
* `TauCeti.ConstantGroup.mapDomain_coordinateRightHom_semidirectPoint`: the projection to the acting
  factor on points.
* `TauCeti.ConstantGroup.coordinateInl_comp_pointConjugationBialgEquiv`: conjugation by the point
  `γ` of `Γ_R` acts on the normal factor through `ρ`.
* `TauCeti.ConstantGroup.ofConv_semidirectPoint_coordinateRightHom_delta`: the value of a point at
  the indicator function of an element of `Γ`.
* `TauCeti.ConstantGroup.counit_eq_counit_semidirectProductAlgEquiv`,
  `TauCeti.ConstantGroup.map_semidirectProductAlgEquiv_comul` and
  `TauCeti.ConstantGroup.semidirectProductAlgEquiv_antipode`: the Hopf algebra structure on the
  functions from `Γ` to `H`.
* `TauCeti.ConstantGroup.exists_eq_semidirectPoint_of_mapValue_eq`: descent of points along an
  injective homomorphism of algebras of values.
* `TauCeti.ConstantGroup.exists_mapDomain_coordinateInl_eq`: a criterion for a point to be in the
  normal factor.
* `TauCeti.ConstantGroup.comp_coordinateInl_bijective`: homomorphisms from a connected group.
* `MonoidHom.ofConv_mapDomain_coordinateInl_semidirectProductAlgEquiv_symm_single`: the value at a
  point of the normal factor of a function on `Spec H`, extended by zero to `J`.
* `MonoidHom.conj_mapDomain_coordinateInl_ne`: if `Spec H` is commutative, its points do not
  conjugate two different points of `Spec H` to each other in `J`.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
variable {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H)
variable (A : Type u) [CommRing A] [Algebra R A]

/-- The homomorphism from the abstract semidirect product `H(A) ⋊ Γ` to the points in `A` of the
affine group `Spec H ⋊ Γ_R`. -/
def semidirectPoint :
    WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ →*
      WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A) :=
  letI := (action ρ).semidirectProductGrpObj
  ((CommHopfAlgCat.grpObjPointsMulEquiv (action ρ).coordinateHopfAlgebra
      (op (CommAlgCat.of R A))).symm.trans
    ((action ρ).pointMulEquiv (op (CommAlgCat.of R A)))).symm.toMonoidHom.comp
    (SemidirectProduct.map
      (CommHopfAlgCat.grpObjPointsMulEquiv H (op (CommAlgCat.of R A))).symm.toMonoidHom
      ((CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ))
        (op (CommAlgCat.of R A))).symm.toMonoidHom.comp
          ((AlgHom.mapValue (Algebra.ofId R A)).comp (toPoints R Γ)))
      fun γ ↦ by
        ext1 n
        have h := (MulEquiv.eq_symm_apply _).mpr (action_act_eval ρ (.of R A) γ n)
        simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          GrpObj.Action.toMulAutHom_apply, pointsAction_apply, ← map_inv, AlgHom.mapValue_apply,
          toPoints_apply]
        exact h.symm)

variable {A}

-- Not `@[simp]`: the lemmas below on `semidirectPoint` and `coordinateInl` are not in `simp` normal
-- form. In their left sides `simp` rewrites the carrier of `(action ρ).coordinateHopfAlgebra` to
-- the tensor product `H ⊗[R] coordinateRing R Γ`.

/-- The point with components `n` and `γ` sends a function from `Γ` to `H` to the value of `n` at
its `γ`-component. -/
theorem ofConv_semidirectPoint_apply (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ)
    (f : (action ρ).coordinateHopfAlgebra) :
    (semidirectPoint ρ A x).ofConv f = x.left.ofConv (semidirectProductAlgEquiv ρ f x.right) := by
  rw [← lift_ofId_comp_eval_coordinateAlgEquiv, semidirectPoint, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, (action ρ).ofConv_pointMulEquiv_symm,
    AlgHom.comp_apply]
  congr 2 <;>
    simp only [SemidirectProduct.map_left, SemidirectProduct.map_right, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgHom.mapValue_apply, toPoints_apply] <;>
    rw [CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply_unop_hom]

/-- The points of the semidirect product are natural in the algebra of values. -/
theorem mapValue_semidirectPoint {B : Type u} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ) :
    AlgHom.mapValue φ (semidirectPoint ρ A x) =
      semidirectPoint ρ B ⟨AlgHom.mapValue φ x.left, x.right⟩ := by
  ext f
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, ofConv_semidirectPoint_apply]

/-- The inclusion of the normal factor, on points. -/
theorem semidirectPoint_inl (n : WithConv (H →ₐ[R] A)) :
    semidirectPoint ρ A (SemidirectProduct.inl n) =
      BialgHom.mapDomain (action ρ).coordinateInl.hom n := by
  have h := (action ρ).pointMulEquiv_mapDomain_coordinateInl (.of R A) n
  rw [← MulEquiv.eq_symm_apply] at h
  rw [h, semidirectPoint, MonoidHom.comp_apply, SemidirectProduct.map_inl]
  simp

/-- A function `f` on the normal factor, extended by zero to the other components, has at a point
`n` of the normal factor the value of `n` at `f`. -/
@[simp↓]
theorem _root_.MonoidHom.ofConv_mapDomain_coordinateInl_semidirectProductAlgEquiv_symm_single
    [DecidableEq Γ] (n : WithConv (H →ₐ[R] A)) (f : H) :
    (BialgHom.mapDomain (action ρ).coordinateInl.hom n).ofConv
      ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) = n.ofConv f := by
  rw [← semidirectPoint_inl, ofConv_semidirectPoint_apply, AlgEquiv.apply_symm_apply]
  simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, Pi.single_eq_same]

/-- If `H` is cocommutative, no point of the normal factor `Spec H` conjugates a point `n` of the
normal factor to a different point `m` of the normal factor. -/
theorem _root_.MonoidHom.conj_mapDomain_coordinateInl_ne [Coalgebra.IsCocomm R H]
    (h : WithConv (H →ₐ[R] A)) {n m : WithConv (H →ₐ[R] A)} (hnm : n ≠ m) :
    let i := BialgHom.mapDomain (A := A) (action ρ).coordinateInl.hom
    i h * i n * (i h)⁻¹ ≠ i m := by
  simpa only [map_mul, map_inv] using (BialgHom.mapDomain_injective_of_surjective _
    (action ρ).coordinateInl_surjective).ne (a₁ := h * n * h⁻¹) (by rwa [mul_inv_cancel_comm])

/-- Conjugation by a point of the normal factor, on points. -/
theorem semidirectPoint_conj_inl (n : WithConv (H →ₐ[R] A))
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ) :
    semidirectPoint ρ A (MulAut.conj (SemidirectProduct.inl n) x) =
      BialgHom.mapDomain (action ρ).coordinateInl.hom n * semidirectPoint ρ A x *
        (BialgHom.mapDomain (action ρ).coordinateInl.hom n)⁻¹ := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, semidirectPoint_inl]

/-- The inclusion of the acting factor, on points: an element `γ` of `Γ` gives the constant point
`γ` of `Γ_R`. -/
theorem semidirectPoint_inr (γ : Γ) :
    semidirectPoint ρ A (SemidirectProduct.inr γ) =
      BialgHom.mapDomain (action ρ).coordinateInr.hom
        (toConv ((Algebra.ofId R A).comp (eval R Γ γ))) := by
  have h := (action ρ).pointMulEquiv_mapDomain_coordinateInr (.of R A)
    (toConv ((Algebra.ofId R A).comp (eval R Γ γ)))
  rw [← MulEquiv.eq_symm_apply] at h
  rw [h, semidirectPoint, MonoidHom.comp_apply, SemidirectProduct.map_inr]
  simp

/-- The projection to the acting factor, on points: a point with components `n` and `γ` goes to the
constant point `γ` of `Γ_R`. -/
theorem mapDomain_coordinateRightHom_semidirectPoint
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ) :
    BialgHom.mapDomain (action ρ).coordinateRightHom.hom (semidirectPoint ρ A x) =
      toConv ((Algebra.ofId R A).comp (eval R Γ x.right)) := by
  rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul, map_mul, semidirectPoint_inl,
    semidirectPoint_inr]
  have hl : BialgHom.mapDomain (action ρ).coordinateRightHom.hom
      (BialgHom.mapDomain (action ρ).coordinateInl.hom x.left) = 1 :=
    BialgHom.mapDomain_mapDomain_eq_one (action ρ).coordinateInl_coordinateRightHom x.left
  rw [hl, one_mul]
  ext f
  simp [(action ρ).coordinateInr_coordinateRightHom f]

/-- The value at a pair `x` of the function on `Spec H ⋊ Γ_R` that is the indicator function of
`γ ∈ Γ` is `1` for `x.right = γ` and `0` otherwise. -/
theorem ofConv_semidirectPoint_coordinateRightHom_delta [DecidableEq Γ]
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ) (γ : Γ) :
    (semidirectPoint ρ A x).ofConv ((action ρ).coordinateRightHom.hom (delta R Γ γ)) =
      if x.right = γ then 1 else 0 := by
  rw [← BialgHom.mapDomain_apply_apply, mapDomain_coordinateRightHom_semidirectPoint]
  split_ifs with h
  · simp [← h]
  · simp [eval_delta_of_ne R Γ h]

/-- The points of the acting factor given by elements of `Γ` are natural in the algebra of
values. -/
theorem mapValue_semidirectPoint_inr {B : Type u} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (γ : Γ) :
    AlgHom.mapValue φ (semidirectPoint ρ A (SemidirectProduct.inr γ)) =
      semidirectPoint ρ B (SemidirectProduct.inr γ) := by
  rw [mapValue_semidirectPoint]
  congr 1
  ext <;> simp

/-- The universal point of the normal factor `Spec H` gives the inclusion of `Spec H`, as a point of
the semidirect product in `H`. -/
theorem semidirectPoint_inl_id :
    semidirectPoint ρ H (SemidirectProduct.inl (toConv (AlgHom.id R H))) =
      toConv ((action ρ).coordinateInl.hom : (action ρ).coordinateHopfAlgebra →ₐ[R] H) := by
  rw [semidirectPoint_inl, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]

/-- Conjugation by the point `γ` of the constant group acts on the normal factor through `ρ`. In
coordinates, the automorphism of `Spec H` given by `γ` is the inverse of `ρ γ`. -/
theorem coordinateInl_comp_pointConjugationBialgEquiv (γ : Γ) :
    (action ρ).coordinateInl.hom.comp
        (HopfAlgebra.pointConjugationBialgEquiv
          (semidirectPoint ρ R (SemidirectProduct.inr γ))).toBialgHom =
      ((ρ γ)⁻¹).asIso.hom.hom.comp (action ρ).coordinateInl.hom := by
  refine BialgHom.ext fun f ↦ ?_
  have h := congrArg (fun p ↦ p.ofConv f) <| HopfAlgebra.toConv_comp_pointConjugationBialgEquiv
    (action ρ).coordinateInl.hom (semidirectPoint ρ R (SemidirectProduct.inr γ))
  rw [mapValue_semidirectPoint_inr, ← semidirectPoint_inl_id, ← map_inv, ← map_mul, ← map_mul,
    ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut, semidirectPoint_inl,
    BialgHom.mapDomain_apply_apply, pointsAction_apply_apply] at h
  simpa only [ofConv_toConv, AlgHom.id_apply, BialgHom.coe_toAlgHom, BialgHom.comp_apply] using h

/-- The inclusion of the normal factor takes the component at the identity of `Γ`. -/
theorem coordinateInl_apply (f : (action ρ).coordinateHopfAlgebra) :
    (action ρ).coordinateInl.hom f = semidirectProductAlgEquiv ρ f 1 := by
  have h := congrArg (fun p ↦ p.ofConv f) (semidirectPoint_inl_id ρ)
  simpa only [ofConv_semidirectPoint_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    ofConv_toConv, AlgHom.id_apply, BialgHom.coe_toAlgHom] using h.symm

/-- **The counit** of the semidirect product is the counit of the component at the identity of `Γ`.
-/
theorem counit_eq_counit_semidirectProductAlgEquiv (f : (action ρ).coordinateHopfAlgebra) :
    Coalgebra.counit (R := R) f = Coalgebra.counit (R := R) (semidirectProductAlgEquiv ρ f 1) := by
  rw [← coordinateInl_apply, CoalgHomClass.counit_comp_apply]

/-- **The comultiplication** of the semidirect product, in components: on the pair `(γ, γ')` it is
the comultiplication of the component at `γ * γ'`, with `ρ γ⁻¹` applied to the second tensor
factor. On points, `ρ γ⁻¹` gives the action of `γ`, so this is the multiplication
`(n, γ) (n', γ') = (n · γ n', γ γ')`. -/
theorem map_semidirectProductAlgEquiv_comul (f : (action ρ).coordinateHopfAlgebra) (γ γ' : Γ) :
    Algebra.TensorProduct.map
        ((Pi.evalAlgHom R (fun _ ↦ H) γ).comp (semidirectProductAlgEquiv ρ).toAlgHom)
        ((Pi.evalAlgHom R (fun _ ↦ H) γ').comp (semidirectProductAlgEquiv ρ).toAlgHom)
        (Coalgebra.comul (R := R) f) =
      Algebra.TensorProduct.map (AlgHom.id R H) ((ρ γ⁻¹).asIso.hom.hom : H →ₐ[R] H)
        (Coalgebra.comul (R := R) (semidirectProductAlgEquiv ρ f (γ * γ'))) := by
  let x : WithConv (H →ₐ[R] H ⊗[R] H) ⋊[pointsAction ρ (H ⊗[R] H)] Γ :=
    ⟨toConv Algebra.TensorProduct.includeLeft, γ⟩
  let y : WithConv (H →ₐ[R] H ⊗[R] H) ⋊[pointsAction ρ (H ⊗[R] H)] Γ :=
    ⟨toConv Algebra.TensorProduct.includeRight, γ'⟩
  have h := congrArg (fun p ↦ p.ofConv f) (map_mul (semidirectPoint ρ (H ⊗[R] H)) x y)
  simp only [ofConv_semidirectPoint_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    AlgHom.convMul_apply] at h
  have hl : Algebra.TensorProduct.map
        ((Pi.evalAlgHom R (fun _ ↦ H) γ).comp (semidirectProductAlgEquiv ρ).toAlgHom)
        ((Pi.evalAlgHom R (fun _ ↦ H) γ').comp (semidirectProductAlgEquiv ρ).toAlgHom) =
      Algebra.TensorProduct.lift (semidirectPoint ρ (H ⊗[R] H) x).ofConv
        (semidirectPoint ρ (H ⊗[R] H) y).ofConv fun _ _ ↦ .all _ _ :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
        ofConv_semidirectPoint_apply, ofConv_semidirectPoint_apply]
      simp [x, y]
  have hr : Algebra.TensorProduct.map (AlgHom.id R H) ((ρ γ⁻¹).asIso.hom.hom : H →ₐ[R] H) =
      Algebra.TensorProduct.lift x.left.ofConv (pointsAction ρ (H ⊗[R] H) x.right y.left).ofConv
        fun _ _ ↦ .all _ _ :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [x, y, pointsAction_apply]
  rw [hl, hr, h]

/-- **The antipode** of the semidirect product, in components. This is the inverse
`(n, γ)⁻¹ = (γ⁻¹ n⁻¹, γ⁻¹)`. -/
theorem semidirectProductAlgEquiv_antipode (f : (action ρ).coordinateHopfAlgebra) (γ : Γ) :
    semidirectProductAlgEquiv ρ (HopfAlgebra.antipode R f) γ =
      HopfAlgebra.antipode R ((ρ γ).asIso.hom.hom (semidirectProductAlgEquiv ρ f γ⁻¹)) := by
  have h := congrArg (fun p ↦ p.ofConv f)
    (map_inv (semidirectPoint ρ H) ⟨toConv (AlgHom.id R H), γ⟩)
  rw [ofConv_semidirectPoint_apply, algHom_inv_apply, ofConv_semidirectPoint_apply,
    SemidirectProduct.inv_left, SemidirectProduct.inv_right, pointsAction_apply_apply,
    algHom_inv_apply] at h
  simpa using h.symm

/-- **Descent of points along an injective homomorphism `φ` of algebras of values.** If the image
under `φ` of a point of the semidirect product has components in `H(B)` and `Γ`, then so does the
point. -/
theorem exists_eq_semidirectPoint_of_mapValue_eq {B : Type u} [CommRing B] [Algebra R B]
    {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {F : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)}
    {x : WithConv (H →ₐ[R] B) ⋊[pointsAction ρ B] Γ}
    (hF : AlgHom.mapValue φ F = semidirectPoint ρ B x) :
    ∃ n : WithConv (H →ₐ[R] A),
      F = semidirectPoint ρ A ⟨n, x.right⟩ ∧ AlgHom.mapValue φ n = x.left := by
  have h (f : (action ρ).coordinateHopfAlgebra) :
      φ (F.ofConv f) = x.left.ofConv (semidirectProductAlgEquiv ρ f x.right) := by
    rw [← ofConv_semidirectPoint_apply, ← hF, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply]
  -- The component in `H(A)` is `F` on the constant functions from `Γ` to `H`.
  refine ⟨toConv (F.ofConv.comp ((semidirectProductAlgEquiv ρ).symm.toAlgHom.comp
    (Pi.constAlgHom R Γ H))), ?_, ?_⟩
  · ext f
    apply hφ
    rw [h, ofConv_semidirectPoint_apply]
    simp [h]
  · ext a
    simp [h]

/-- A point of the semidirect product determines its component in `H(A)`. -/
theorem left_eq_of_semidirectPoint_eq {x y : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ}
    (h : semidirectPoint ρ A x = semidirectPoint ρ A y) : x.left = y.left := by
  ext a
  simpa only [ofConv_semidirectPoint_apply, AlgEquiv.apply_symm_apply] using
    congrArg (fun p ↦ p.ofConv ((semidirectProductAlgEquiv ρ).symm fun _ ↦ a)) h

/-- Over a nonzero algebra, a point determines its two components. -/
theorem semidirectPoint_injective [Nontrivial A] :
    Function.Injective (semidirectPoint ρ A) := by
  classical
  intro x y hxy
  refine SemidirectProduct.ext (left_eq_of_semidirectPoint_eq ρ hxy) ?_
  have h : x.left.ofConv (Pi.single (M := fun _ ↦ H) x.right 1 x.right) =
      y.left.ofConv (Pi.single (M := fun _ ↦ H) x.right 1 y.right) := by
    simpa only [ofConv_semidirectPoint_apply, AlgEquiv.apply_symm_apply] using
      congrArg (fun p ↦ p.ofConv ((semidirectProductAlgEquiv ρ).symm (Pi.single x.right 1))) hxy
  by_contra hne
  simp [Ne.symm hne] at h

/-- **Points of the normal factor.** A point of the semidirect product is in the normal factor if it
is zero at the idempotents of the coordinate algebra that are zero on the normal factor. -/
theorem exists_mapDomain_coordinateInl_eq {p : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)}
    (hp : ∀ e, IsIdempotentElem e → (action ρ).coordinateInl.hom e = 0 → p.ofConv e = 0) :
    ∃ n : WithConv (H →ₐ[R] A), BialgHom.mapDomain (action ρ).coordinateInl.hom n = p := by
  classical
  let E := semidirectProductAlgEquiv ρ
  refine ⟨toConv (p.ofConv.comp (E.symm.toAlgHom.comp (Pi.constAlgHom R Γ H))), ?_⟩
  ext f
  let e := E.symm (1 - Pi.single 1 1)
  have he : p.ofConv e = 0 := by
    refine hp e ?_ (by rw [coordinateInl_apply, AlgEquiv.apply_symm_apply]; simp)
    refine IsIdempotentElem.map (IsIdempotentElem.one_sub ?_) E.symm
    rw [IsIdempotentElem, ← Pi.single_mul, one_mul]
  let c := E.symm (Pi.constAlgHom R Γ H (E f 1))
  have hf : c - f = e * (c - f) := by
    apply E.injective
    ext γ
    by_cases hγ : γ = 1 <;> simp [c, e, hγ]
  have h := congrArg p.ofConv hf
  rw [map_mul, he, zero_mul, map_sub, sub_eq_zero] at h
  rw [BialgHom.mapDomain_apply_apply, coordinateInl_apply]
  simpa only [ofConv_toConv, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using h

/-- **Homomorphisms from a connected group.** Let `B` be a bialgebra in which `0` is the only
idempotent with counit `0`. Then a homomorphism from `Spec B` to the semidirect product
`Spec H ⋊ Γ_R` factors uniquely through `Spec H`. -/
theorem comp_coordinateInl_bijective {B : Type u} [CommRing B] [Bialgebra R B]
    (hB : ∀ e : B, IsIdempotentElem e → Coalgebra.counit (R := R) e = 0 → e = 0) :
    Function.Bijective fun φ : H →ₐc[R] B ↦ φ.comp (action ρ).coordinateInl.hom := by
  have hs := (action ρ).coordinateInl_surjective
  refine ⟨fun φ ψ h ↦ BialgHom.ext fun a ↦ ?_, fun L ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := hs a
    exact DFunLike.congr_fun h f
  · obtain ⟨n, hn⟩ := exists_mapDomain_coordinateInl_eq ρ
      (p := toConv (L : (action ρ).coordinateHopfAlgebra →ₐ[R] B)) fun e he h0 ↦
        hB _ (he.map L) <| (CoalgHomClass.counit_comp_apply L e).trans <| by
          rw [← CoalgHomClass.counit_comp_apply (action ρ).coordinateInl.hom, h0, map_zero]
    have hL (f : (action ρ).coordinateHopfAlgebra) :
        L f = n.ofConv ((action ρ).coordinateInl.hom f) := by
      rw [← BialgHom.mapDomain_apply_apply, hn, ofConv_toConv, BialgHom.coe_toAlgHom]
    -- So `L` is zero on the kernel of the surjection `coordinateInl` and descends to `H`.
    have hker : (HopfIdeal.kerOfSurjective _ hs).toIdeal ≤ RingHom.ker L.toAlgHom.toRingHom := by
      intro f hf
      rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective] at hf
      simp [RingHom.mem_ker, hL, hf]
    refine ⟨(Bialgebra.Quotient.liftBialgHom _ L hker).comp
      (HopfIdeal.kerLiftBialgEquiv _ hs).symm.toBialgHom, BialgHom.ext fun f ↦ ?_⟩
    simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
      HopfIdeal.kerLiftBialgEquiv_symm_apply, Bialgebra.Quotient.liftBialgHom_mk]

end

end TauCeti.ConstantGroup
