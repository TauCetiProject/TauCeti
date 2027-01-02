/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.InnerTwist.Basic

/-!
# Scalar extension of the class-function equivalence of an inner twist

If the automorphisms of `L` over `k` have fixed field the base field, the class-function
isomorphism of an inner twist is compatible with extension to any commutative base algebra.
Over a common algebra for the new base and the extension field, it agrees with the geometric
pullback under the canonical tensor-tower comparisons.
-/

public section

open CategoryTheory TensorProduct
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
variable {H H' : _root_.CommHopfAlgCat.{u} k}
variable {e : baseChange (K := L) H' ≅ baseChange (K := L) H}

section ScalarExtension

variable (E : Type*) [CommRing E] [Algebra k E]

/-- Extend the class-function equivalence of an inner twist to a commutative algebra. The
automorphisms of `L` over `k` must have fixed field the base field. -/
noncomputable def classFunctionsInnerTwistEquivBaseChange (he : IsInnerTwist e) :
    classFunctions E (E ⊗[k] H') ≃ₐ[E] classFunctions E (E ⊗[k] H) :=
  (classFunctionsBaseChangeEquiv k E H').symm.trans <|
    (Algebra.TensorProduct.congr .refl (classFunctionsInnerTwistEquiv he)).trans
      (classFunctionsBaseChangeEquiv k E H)

/-- If the automorphisms of `L` over `k` have fixed field `k`, the descended class-function
equivalence extended to the commutative `k`-algebra `E` acts on an elementary tensor
by extending the pullback on that class function. -/
@[simp]
theorem coe_classFunctionsInnerTwistEquivBaseChange_tmul (he : IsInnerTwist e)
    (s : E) (f : classFunctions k H') :
    (classFunctionsInnerTwistEquivBaseChange E he
      (classFunctionsBaseChangeEquiv k E H' (s ⊗ₜ[k] f)) : E ⊗[k] H) =
      s ⊗ₜ[k] (classFunctionsInnerTwistEquiv he f : H) := by
  simp [classFunctionsInnerTwistEquivBaseChange, coe_classFunctionsBaseChangeEquiv_tmul]

end ScalarExtension

variable (E : Type u) [CommRing E] [Algebra k E]
variable {M : Type*} [CommRing M] [Algebra k M] [Algebra L M] [Algebra E M]
  [IsScalarTower k L M] [IsScalarTower k E M]

/-- If the automorphisms of `L` over `k` have fixed field `k`, extending the inner-twist
isomorphism to a commutative `k`-algebra `E` agrees with geometric pullback
in a common commutative algebra
`M` with compatible scalar towers through `E` and the extension field `L`. -/
theorem baseChangeTowerIso_classFunctionsInnerTwistEquivBaseChange_apply
    (he : IsInnerTwist e) (f : classFunctions E (E ⊗[k] H')) :
    (baseChangeTowerIso (E := E) k M H).hom.hom
        ((1 : M) ⊗ₜ[E] (classFunctionsInnerTwistEquivBaseChange E he f : E ⊗[k] H)) =
      (((baseChangeTowerIso (E := L) k M H').symm ≪≫
          (baseChangeFunctor (K := M)).mapIso e) ≪≫
        baseChangeTowerIso (E := L) k M H).hom.hom
          ((baseChangeTowerIso (E := E) k M H').hom.hom
            ((1 : M) ⊗ₜ[E] (f : E ⊗[k] H'))) := by
  obtain ⟨z, rfl⟩ := (classFunctionsBaseChangeEquiv k E H').surjective f
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [Functor.mapIso_hom, baseChangeFunctor_map]
    simp only [coe_classFunctionsInnerTwistEquivBaseChange_tmul,
      coe_classFunctionsBaseChangeEquiv_tmul, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    simp only [baseChangeTowerIso_hom_apply (E := E) k M H,
      baseChangeTowerIso_hom_apply (E := E) k M H',
      baseChangeTowerIso_inv_apply (E := L) k M H']
    -- Use the geometric comparison backwards on this elementary tensor before reducing
    -- the outer tower comparison, which needs the coordinate to be a pure tensor.
    rw [baseChangeMap_apply_tmul, ← one_tmul_classFunctionsInnerTwistEquiv_apply he x]
    simp only [baseChangeTowerIso_hom_apply (E := L) k M H, one_smul]
  | add x y hx hy => simp only [map_add, Subalgebra.coe_add, TensorProduct.tmul_add, hx, hy]

/-- If the automorphisms of `L` over `k` have fixed field the base field and the common commutative
algebra `M` has compatible towers through the extension field `L` and the new base `E`, with `E → M`
injective, the geometric pullback of an inner twist descends uniquely over `E`. For an algebraic
extension `L/k` and an extension field `E`, one may take an algebraic closure of `E` as `M`. -/
theorem existsUnique_classFunctionsInnerTwistEquiv_baseChange
    (hEM : Function.Injective (algebraMap E M))
    (he : IsInnerTwist e) :
    ∃! q : classFunctions E (E ⊗[k] H') ≃ₐ[E] classFunctions E (E ⊗[k] H),
      ∀ f : classFunctions E (E ⊗[k] H'),
        (baseChangeTowerIso (E := E) k M H).hom.hom ((1 : M) ⊗ₜ[E] (q f : E ⊗[k] H)) =
          (((baseChangeTowerIso (E := L) k M H').symm ≪≫
              (baseChangeFunctor (K := M)).mapIso e) ≪≫
            baseChangeTowerIso (E := L) k M H).hom.hom
              ((baseChangeTowerIso (E := E) k M H').hom.hom
                ((1 : M) ⊗ₜ[E] (f : E ⊗[k] H'))) := by
  refine ⟨classFunctionsInnerTwistEquivBaseChange E he,
    baseChangeTowerIso_classFunctionsInnerTwistEquivBaseChange_apply E he, ?_⟩
  intro q hq
  apply AlgEquiv.ext
  intro f
  apply Subtype.ext
  apply Algebra.TensorProduct.includeRight_injective (A := M) hEM
  apply (Function.LeftInverse.injective
    (_root_.CommHopfAlgCat.inv_hom_apply (baseChangeTowerIso (E := E) k M H)))
  exact (hq f).trans (baseChangeTowerIso_classFunctionsInnerTwistEquivBaseChange_apply E he f).symm

end TauCeti.GaloisPoints
