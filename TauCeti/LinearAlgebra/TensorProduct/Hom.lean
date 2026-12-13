/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import TauCeti.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Logic.Function.Basic

/-!
# Scalar extension of linear-map spaces

For a finite projective source module, extending the scalars of the space of linear maps is the
same as taking linear maps between the scalar-extended modules: if `P` and `Q` are base changes
of `M` and `N` to `S`, then `P →ₗ[S] Q` is the base change of `M →ₗ[R] N`
(`IsBaseChange.linearMapLeftRight_of_projective`). Mathlib proves this for a finite free source
(`IsBaseChange.linearMapLeftRight`); a finite projective module is a retract of a finite free one,
and the comparison map is natural in the source, so the free case passes to retracts.

This file also identifies Mathlib's `LinearMap.baseChangeHom` as the scalar-extension map, so
`IsBaseChange.equiv` supplies the comparison equivalence and `IsBaseChange.equiv_tmul` evaluates
it on pure tensors.

`Module.End.baseChangeAlgEquiv` packages the endomorphism comparison as an algebra equivalence,
with composition as multiplication, for finite projective modules.
-/

public section

open TensorProduct

namespace IsBaseChange

variable {R S M N P Q : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [Module S P] [IsScalarTower R S P]
  [AddCommMonoid Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]

/-- **Linear maps out of a finite projective module commute with base change.** If `α : M → P`
and `β : N → Q` exhibit `P` and `Q` as the base changes of `M` and `N` to `S`, and `M` is finite
projective, then `P →ₗ[S] Q` is the base change of `M →ₗ[R] N`, through the map sending `g` to the
unique `S`-linear map `P → Q` extending `β ∘ g`. -/
theorem linearMapLeftRight_of_projective [Module.Finite R M] [Module.Projective R M]
    {α : M →ₗ[R] P} (j : IsBaseChange S α) {β : N →ₗ[R] Q} (k : IsBaseChange S β) :
    IsBaseChange S (linearMapLeftRightHom j β) := by
  obtain ⟨n, p, i, -, -, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  set F := Fin n → R
  have jF := TensorProduct.isBaseChange R F S
  -- `M` is a retract of the free module `F`, and `P` of its base change `S ⊗[R] F`.
  let pS : S ⊗[R] F →ₗ[S] P := LinearMap.liftBaseChange S (α ∘ₗ p)
  let iS : P →ₗ[S] S ⊗[R] F := j.lift (TensorProduct.mk R S F 1 ∘ₗ i)
  have hpiS (x : P) : pS (iS x) = x := by
    induction x using j.inductionOn with
    | tmul m => simp [pS, iS, j.lift_eq, ← LinearMap.comp_apply p i, hpi]
    | smul s x h => simp [h]
    | add x y hx hy => simp [hx, hy]
  -- The comparison maps for `M` and for `F`; the second is bijective since `F` is free.
  let ΦM := LinearMap.liftBaseChange S (linearMapLeftRightHom j β)
  let ΦF := LinearMap.liftBaseChange S (linearMapLeftRightHom jF β)
  have hΦF : Function.Bijective ΦF := by
    convert (jF.linearMapLeftRight k).equiv.bijective using 1
    exact congr_arg DFunLike.coe (AlgebraTensorModule.ext fun s y ↦ by simp [ΦF])
  -- The comparison maps commute with composition with the retraction and the section.
  have hp (x : M →ₗ[R] N) : linearMapLeftRightHom jF β (x ∘ₗ p) =
      linearMapLeftRightHom j β x ∘ₗ pS := by
    refine jF.algHom_ext _ _ fun v ↦ ?_
    rw [linearMapLeftRightHom_comp_apply]
    simp [pS]
  have hi (y : F →ₗ[R] N) : linearMapLeftRightHom j β (y ∘ₗ i) =
      linearMapLeftRightHom jF β y ∘ₗ iS := by
    refine j.algHom_ext _ _ fun m ↦ ?_
    simp [iS, j.lift_eq, -mk_apply]
  have ha (z : S ⊗[R] (M →ₗ[R] N)) :
      ΦF ((LinearMap.lcomp R N p).baseChange S z) = ΦM z ∘ₗ pS := by
    induction z with
    | tmul s x => simp [ΦF, ΦM, ← hp, LinearMap.smul_comp, LinearMap.lcomp_apply']
    | add x y hx hy => simp [hx, hy, LinearMap.add_comp]
  have hb (z : S ⊗[R] (F →ₗ[R] N)) :
      ΦM ((LinearMap.lcomp R N i).baseChange S z) = ΦF z ∘ₗ iS := by
    induction z with
    | tmul s y => simp [ΦF, ΦM, ← hi, LinearMap.smul_comp, LinearMap.lcomp_apply']
    | add x y hx hy => simp [hx, hy, LinearMap.add_comp]
  have hd (g : P →ₗ[S] Q) : (g ∘ₗ pS) ∘ₗ iS = g := by
    ext x
    simp [hpiS]
  -- Hence `ΦM` is a retract of the bijection `ΦF`, so it is bijective.
  exact of_equiv (LinearEquiv.ofBijective ΦM (Function.bijective_of_retract (a := fun z ↦
    (LinearMap.lcomp R N p).baseChange S z) (b := (· ∘ₗ pS)) (d := (· ∘ₗ iS)) hΦF ha hb
    (LinearMap.baseChange_leftInverse (LinearMap.lcomp_comp_lcomp_eq_id hpi)) hd)) fun x ↦
    (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul S _)

end IsBaseChange

namespace LinearMap

/-- Linear maps out of a finite projective module commute with scalar extension of both
modules. -/
theorem isBaseChange_baseChangeHom (R A M N : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module.Projective R M] [Module.Finite R M]
    [AddCommMonoid N] [Module R N] :
    IsBaseChange A (baseChangeHom R A M N) := by
  convert! (TensorProduct.isBaseChange R M A).linearMapLeftRight_of_projective
    (TensorProduct.isBaseChange R N A) using 1
  ext f m
  exact (IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange R M A)
    ((TensorProduct.mk R A N) 1) f m).symm

end LinearMap

namespace Module.End

variable (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module.Projective R M] [Module.Finite R M]

/-- The endomorphism algebra of a finite projective module commutes with arbitrary scalar
extension. A pure tensor `s ⊗ f` acts as `s` times the scalar extension of `f`. -/
noncomputable def baseChangeAlgEquiv :
    S ⊗[R] Module.End R M ≃ₐ[S] Module.End S (S ⊗[R] M) :=
  AlgEquiv.ofBijective (LinearMap.tensorProductEnd R S M) (by
    have h : (LinearMap.tensorProductEnd R S M).toLinearMap =
        (LinearMap.isBaseChange_baseChangeHom R S M M).equiv.toLinearMap := by
      apply AlgebraTensorModule.ext
      intro s f
      simp [IsBaseChange.equiv_tmul]
    convert (LinearMap.isBaseChange_baseChangeHom R S M M).equiv.bijective using 1
    exact congr_arg DFunLike.coe h)

/-- The endomorphism scalar-extension comparison on pure tensors. -/
@[simp]
theorem baseChangeAlgEquiv_tmul (s : S) (f : Module.End R M) :
    baseChangeAlgEquiv R S M (s ⊗ₜ[R] f) = s • f.baseChange S := by
  simpa only [baseChangeAlgEquiv, AlgEquiv.ofBijective_apply] using
    LinearMap.tensorProductEnd_tmul s f

end Module.End
