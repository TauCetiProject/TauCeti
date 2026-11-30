/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cone.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import TauCeti.CategoryTheory.Monoidal.Cartesian.SMulVAddDistrib

/-!
# Actions of vector bundles on cones

Let `X` be a scheme. A cone `C = Spec_X (⨁ₙ Aₙ)` over `X` carries the contraction action of the
multiplicative monoid of the affine line `𝔸¹_X`
(`TauCeti.AlgebraicGeometry.gradedRelativeSpecSMul`), and so does the linear scheme
`E = 𝕍(F) = Spec_X (Sym F)` of a quasicoherent sheaf `F`, which is moreover a commutative group
scheme over `X`; when `F` is finite locally free, `E` is the vector bundle with sheaf of sections
`F∨`. Following Behrend and Fantechi, an *action of `E` on
the cone `C`* is an action `E ×_X C ⟶ C` of the group scheme `E` which is a morphism of cones,
that is, which commutes with the contractions: `c • (e +ᵥ x) = c • e +ᵥ c • x`. In the language of
`TauCeti.CategoryTheory.SMulVAddDistribClass`, it is an action of the additive monoid object `E`
of `Over X` on `C` that distributes over the actions of `𝔸¹_X`. Cones with such an action are the
local building blocks `[C/E]` of the cone stacks of Behrend–Fantechi, such as the intrinsic normal
cone.

This file supplies the basic examples and constructions:
* translation of `𝕍(F)` on itself is an action by a morphism of cones
  (`TauCeti.AlgebraicGeometry.smulVAddDistribClass_relativeSpecSymmetricAlgebra`);
* more generally, a linear map `𝕍(F) ⟶ 𝕍(G)`, induced by a map `G ⟶ F` of quasicoherent sheaves,
  makes `𝕍(F)` act on the abelian cone `𝕍(G)` by translation through it
  (`TauCeti.AlgebraicGeometry.smulVAddDistribClass_relativeSpecSymmetricAlgebra_map`);
* a closed subcone `Spec_X (⨁ₙ Bₙ) ⟶ Spec_X (⨁ₙ Aₙ)` that is invariant under an action by a
  morphism of cones inherits such an action
  (`TauCeti.AlgebraicGeometry.smulVAddDistribClass_ofMono_relativeSpec_map`). In particular a cone
  `C` that is invariant under the translation of `𝕍(F)` on its abelian hull `𝕍(A₁)` through a
  linear map `𝕍(F) ⟶ 𝕍(A₁)` inherits an action of `𝕍(F)`
  (`GradedQuasicoherentAlgebra.IsConeAlgebra.smulVAddDistribClass_ofMono`);
* for an action by a morphism of cones, the orbit morphism `E ⟶ C`, `e ↦ e +ᵥ 0` of the vertex
  `0` of `C` is a morphism of cones
  (`TauCeti.AlgebraicGeometry.isModHom_vadd_gradedRelativeSpecVertex`).

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
* W. Fulton, *Intersection Theory*, 2nd ed., Appendix B.5 (cones).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra TauCeti.CategoryTheory

universe u

noncomputable section

variable {X : Scheme.{u}}

section Linear

attribute [local instance] AddModObj.regular in
/-- **Translation on a linear scheme is a morphism of cones.** The action of the group scheme
`𝕍(F) = Spec_X (Sym F)` on itself by addition distributes over the scalar multiplication by the
affine line `𝔸¹_X`: `c • (e + e') = c • e + c • e'`. -/
instance smulVAddDistribClass_relativeSpecSymmetricAlgebra (F : QuasicoherentSheaf X) :
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :=
  (smulVAddDistribClass_regular_iff _ _).2 fun _ c e e' ↦ by
    simpa only [Hom.smul_def, smul_relativeSpecSymmetricAlgebra] using
      lift_add_right_comp_relativeSpecSymmetricAlgebraSMul F c e e'

/-- **Vector bundles act on abelian cones through linear maps.** For a map `a : G ⟶ F` of
quasicoherent sheaves, the linear scheme `𝕍(F)` acts on `𝕍(G)` by translation through the
induced homomorphism `𝕍(F) ⟶ 𝕍(G)`, and this action is a morphism of cones. -/
theorem smulVAddDistribClass_relativeSpecSymmetricAlgebra_map {G F : QuasicoherentSheaf X}
    (a : G ⟶ F) :
    letI := AddModObj.regular ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G))))
    letI := AddMod.scalarRestriction ((MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map ((symmetricAlgebra X).map a).op))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G))))
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G)))) :=
  letI := AddModObj.regular ((MorphismProperty.Over.forget _ _ X).obj
    ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G))))
  SMulVAddDistribClass.scalarRestriction _

end Linear

section Subcone

variable {A B : GradedQuasicoherentAlgebra X}
  {E : Over X} [AddMonObj E] [ModObj (𝔸(PUnit.{u + 1}; X).asOver X) E]
  [AddModObj E ((MorphismProperty.Over.forget _ _ X).obj
    ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]

/-- **Invariant closed subcones.** Let `E` act on `Spec_X (⨁ₙ Aₙ)` by a morphism of cones, and let
`g : A ⟶ B` be a graded quotient, an epimorphism in every positive degree with `𝒪_X ⟶ B₀` an
epimorphism, so that `Spec_X (⨁ₙ Bₙ)` is a closed subcone. If the subcone is invariant under `E`,
that is, the action restricts to a morphism `v : E ×_X Spec_X (⨁ₙ Bₙ) ⟶ Spec_X (⨁ₙ Bₙ)`, then the
induced action of `E` on the subcone (`TauCeti.CategoryTheory.AddModObj.ofMono`) is again a
morphism of cones. -/
theorem smulVAddDistribClass_ofMono_relativeSpec_map
    [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) E
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]
    (g : A ⟶ B) [Epi B.obj.toMon.one] (hg : ∀ n, 0 < n → Epi (g.hom.hom.hom n))
    (v : E ⊗ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj B))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj B))))
    (hv : v ≫ (MorphismProperty.Over.forget _ _ X).map
        ((relativeSpec X).map (toQuasicoherentAlgebra.map g).op) =
      E ◁ (MorphismProperty.Over.forget _ _ X).map
        ((relativeSpec X).map (toQuasicoherentAlgebra.map g).op) ≫ AddModObj.vadd (M := E)) :
    letI := mono_relativeSpec_map_toQuasicoherentAlgebra_map g hg
    letI := AddModObj.ofMono _ v hv
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) E
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj B)))) :=
  letI := mono_relativeSpec_map_toQuasicoherentAlgebra_map g hg
  letI := AddModObj.ofMono _ v hv
  have := AddModObj.isAddModHom_ofMono _ v hv
  SMulVAddDistribClass.of_mono ((MorphismProperty.Over.forget _ _ X).map
    ((relativeSpec X).map (toQuasicoherentAlgebra.map g).op))

/-- **Cones invariant under translation in their abelian hull.** Let `C = Spec_X (⨁ₙ Aₙ)` be a
cone, a closed subcone of its abelian hull `𝕍(A₁)`, and let `a : A₁ ⟶ F` be a map of quasicoherent
sheaves, so that `𝕍(F)` acts on `𝕍(A₁)` by translation through `𝕍(a) : 𝕍(F) ⟶ 𝕍(A₁)`. If `C` is
invariant under this action, that is, `(e, x) ↦ 𝕍(a)(e) + x` restricts to a morphism
`v : 𝕍(F) ×_X C ⟶ C`, then the induced action of `𝕍(F)` on `C` is a morphism of cones. -/
theorem GradedQuasicoherentAlgebra.IsConeAlgebra.smulVAddDistribClass_ofMono (hA : A.IsConeAlgebra)
    {F : QuasicoherentSheaf X} (a : degreeOne.obj A ⟶ F)
    (v : (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))) ⊗
        (MorphismProperty.Over.forget _ _ X).obj
          ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))
    (hv : v ≫ (MorphismProperty.Over.forget _ _ X).map ((relativeSpec X).map
        (toQuasicoherentAlgebra.map (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))).op) =
      _ ◁ (MorphismProperty.Over.forget _ _ X).map ((relativeSpec X).map
        (toQuasicoherentAlgebra.map (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))).op) ≫
        (MorphismProperty.Over.forget _ _ X).map
          ((relativeSpec X).map ((symmetricAlgebra X).map a).op) ▷ _ ≫ AddMonObj.add) :
    -- the abelian hull `𝕍(A₁)` is written `Spec_X (⨁ₙ Symⁿ A₁)`, the relative spectrum of the
    -- graded algebra `Sym A₁`, which is the codomain of the closed embedding of `C`; it is
    -- `𝕍(A₁)` because `symmetricAlgebra` is the abbreviation
    -- `gradedSymmetricAlgebra ⋙ toQuasicoherentAlgebra`
    letI : AddModObj ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (degreeOne.obj A)))))
        ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
          (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)))))) :=
      AddModObj.regular _
    letI := AddMod.scalarRestriction ((MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map ((symmetricAlgebra X).map a).op))
      ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
        (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A))))))
    letI := hA.isIso_one
    letI := mono_relativeSpec_map_toQuasicoherentAlgebra_map
      (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))
      fun n _ ↦ hA.epi_gradedSymmetricAlgebraLift n
    letI := AddModObj.ofMono _ v hv
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) :=
  letI : AddModObj ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (degreeOne.obj A)))))
      ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
        (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)))))) :=
    AddModObj.regular _
  letI := AddMod.scalarRestriction ((MorphismProperty.Over.forget _ _ X).map
    ((relativeSpec X).map ((symmetricAlgebra X).map a).op))
    ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
      (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A))))))
  letI := hA.isIso_one
  have : SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
        (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)))))) :=
    smulVAddDistribClass_relativeSpecSymmetricAlgebra_map a
  smulVAddDistribClass_ofMono_relativeSpec_map
    (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))
    (fun n _ ↦ hA.epi_gradedSymmetricAlgebraLift n) v hv

end Subcone

section Vertex

variable (A : GradedQuasicoherentAlgebra X) [IsIso A.obj.toMon.one] {E : Over X} [AddMonObj E]
  [ModObj (𝔸(PUnit.{u + 1}; X).asOver X) E]
  [AddModObj E ((MorphismProperty.Over.forget _ _ X).obj
    ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]
  [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) E
    ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]

/-- **The orbit of the vertex.** If `E` acts on `C = Spec_X (⨁ₙ Aₙ)` by a morphism of cones, the
orbit morphism `E ⟶ C`, `e ↦ e +ᵥ 0`, of the vertex `0` of `C` commutes with the contractions,
so it is a morphism of cones. -/
instance isModHom_vadd_gradedRelativeSpecVertex :
    IsModHom (𝔸(PUnit.{u + 1}; X).asOver X)
      (𝟙 E +ᵥ (toUnit E ≫ gradedRelativeSpecVertex A)) :=
  SMulVAddDistribClass.isModHom_vadd _ fun _ c ↦ by
    rw [Hom.smul_def, smul_gradedRelativeSpec,
      lift_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecSMul]

end Vertex

end

end TauCeti.AlgebraicGeometry
