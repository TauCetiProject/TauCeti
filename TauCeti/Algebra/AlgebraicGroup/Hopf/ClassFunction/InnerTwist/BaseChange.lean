/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.InnerTwist.Basic

/-!
# Scalar extension of the conjugacy quotient isomorphism of an inner twist

The isomorphism of class-function algebras induced by an inner twist is compatible with scalar
extension along any field extension. Over a common extension of the new field and the splitting
field, its pullback is the geometric pullback, using the canonical tensor-tower comparisons.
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
variable (E : Type u) [CommRing E] [Algebra k E]

/-- The extension of the descended inner-twist isomorphism to a field extension. -/
noncomputable def classFunctionsInnerTwistEquivBaseChange (he : IsInnerTwist e) :
    classFunctions E (E ⊗[k] H') ≃ₐ[E] classFunctions E (E ⊗[k] H) :=
  (classFunctionsBaseChangeEquiv k E H').symm.trans <|
    (Algebra.TensorProduct.congr .refl (classFunctionsInnerTwistEquiv he)).trans
      (classFunctionsBaseChangeEquiv k E H)

/-- The scalar extension acts on an elementary class function by extending its pullback. -/
@[simp]
theorem coe_classFunctionsInnerTwistEquivBaseChange_tmul (he : IsInnerTwist e)
    (s : E) (f : classFunctions k H') :
    (classFunctionsInnerTwistEquivBaseChange E he
      (classFunctionsBaseChangeEquiv k E H' (s ⊗ₜ[k] f)) : E ⊗[k] H) =
      s ⊗ₜ[k] (classFunctionsInnerTwistEquiv he f : H) := by
  simp [classFunctionsInnerTwistEquivBaseChange, coe_classFunctionsBaseChangeEquiv_tmul]

variable {M : Type u} [CommRing M] [Algebra k M] [Algebra L M] [Algebra E M]
  [IsScalarTower k L M] [IsScalarTower k E M]

/-- Over any common extension of the splitting field and the new base field, the scalar
extension of the inner-twist isomorphism induces the geometric pullback. The two sides are
identified in the coordinate algebra over the common extension by the tower comparisons. -/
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
    simp only [coe_classFunctionsInnerTwistEquivBaseChange_tmul,
      coe_classFunctionsBaseChangeEquiv_tmul, Iso.trans_hom, Iso.symm_hom,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, Functor.mapIso_hom]
    rw [baseChangeTowerIso_hom_apply (E := E) (k := k) (K := M) (H := H),
      baseChangeTowerIso_hom_apply (E := E) (k := k) (K := M) (H := H'),
      baseChangeTowerIso_inv_apply (E := L) (k := k) (K := M) (H := H'),
      baseChangeMap_apply_tmul, ← one_tmul_classFunctionsInnerTwistEquiv_apply he x,
      baseChangeTowerIso_hom_apply (E := L) (k := k) (K := M) (H := H), one_smul]
  | add x y hx hy => simp only [map_add, Subalgebra.coe_add, TensorProduct.tmul_add, hx, hy]

/-- After extension of the base field, the transported geometric pullback still has a unique
descent on class functions. For an algebraic splitting field and an arbitrary extension field
`E`, one can take `M` to be an algebraic closure of `E` and embed the splitting field in it. -/
theorem existsUnique_classFunctionsInnerTwistEquiv_baseChange
    [Module.Flat E (E ⊗[k] H)] (hEM : Function.Injective (algebraMap E M))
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
