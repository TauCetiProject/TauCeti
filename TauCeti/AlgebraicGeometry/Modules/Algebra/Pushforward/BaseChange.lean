/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange

import TauCeti.AlgebraicGeometry.Modules.Algebra.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Scheme.HomExt

/-!
# Functions on base changes of an affine morphism over affine opens

For an affine morphism `π : G ⟶ X` and a morphism `f : Y ⟶ X`, write `π' : G ×_X Y ⟶ Y` for the
base change. Direct image along `π` commutes with base change, so the underlying sheaf of modules
of the function algebra of `G ×_X Y` is `π'_* 𝒪_{G ×_X Y} ≅ f^* π_* 𝒪_G`
(`CategoryTheory.Over.pullbackFunctionAlgebraIso`, a case of
`CategoryTheory.IsPullback.pullbackPushforwardUnitIso`). Compatibility of this isomorphism with
multiplication is not asserted.

Over affine opens `U` of `X` and `V ≤ f⁻¹ U` of `Y`, this file compares the coordinate algebras of
`G ×_X Spec Γ(X, U)` and of `(G ×_X Y) ×_Y Spec Γ(Y, V)`. Through the identifications of sections
with coordinate algebras (`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`), pullback
of functions along `(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Spec Γ(X, U)` is pullback of sections of
`π_* 𝒪_G` along `f`, which is a base change because `π_* 𝒪_G` is quasi-coherent
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE_appLE`). Hence
`Γ((G ×_X Y) ×_Y Spec Γ(Y, V), ⊤)` is the base change of `Γ(G ×_X Spec Γ(X, U), ⊤)` along
`f^♯ : Γ(X, U) → Γ(Y, V)` (`CategoryTheory.Over.isBaseChange_pullbackAffineOpensAlgHom`).

## Main definitions

* `CategoryTheory.Over.pullbackFunctionAlgebraIso G f`: the isomorphism
  `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}` of the underlying sheaves of modules of the function algebras.
* `CategoryTheory.Over.pullbackAffineOpensMap G f hU hV h`: for affine opens `U` of `X` and
  `V ≤ f⁻¹ U` of `Y`, the morphism `(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Spec Γ(X, U)`.
* `CategoryTheory.Over.pullbackAffineOpensAlgHom G f hU hV h`: pullback of functions along it, as
  a `Γ(X, U)`-algebra map.

## Main results

* `CategoryTheory.Over.pullbackFst_comp_pullbackFst_appLE`: pullback of a function on `π⁻¹ U`
  along `(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Y ⟶ G` is, through the identifications of sections
  with coordinate algebras, pullback of sections of `π_* 𝒪_G` along `f`.
* `CategoryTheory.Over.isBaseChange_pullbackAffineOpensAlgHom`: functions on base changes of an
  affine morphism over affine opens form a base change.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, where
  this base change of coordinate algebras is used for the universal quotient of the Grassmannian.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry

namespace CategoryTheory.Over

variable {X Y : Scheme.{u}} (G : Over X) (f : Y ⟶ X)

/-- The underlying module of the function algebra of the base change `G ×_X Y` is the pullback of
that of `G`: `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}` in `Y.Modules`, because `π` is affine. This is an
isomorphism of the underlying sheaves of modules only; compatibility with multiplication is not
asserted. -/
noncomputable def pullbackFunctionAlgebraIso [IsAffineHom G.hom] :
    (Scheme.Modules.pullback f).obj G.hom.pushforwardStructureAlgebra.X ≅
      ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X :=
  (IsPullback.of_hasPullback G.hom f).pullbackPushforwardUnitIso

/-- `CategoryTheory.Over.pullbackFunctionAlgebraIso` is the base change isomorphism
`CategoryTheory.IsPullback.pullbackPushforwardUnitIso` of the defining fibre product square. -/
theorem pullbackFunctionAlgebraIso_hom [IsAffineHom G.hom] :
    (pullbackFunctionAlgebraIso G f).hom =
      (IsPullback.of_hasPullback G.hom f).pullbackPushforwardUnitIso.hom :=
  (rfl)

variable {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U)

/-- For affine opens `U` of `X` and `V ≤ f⁻¹ U` of `Y`, the canonical morphism
`(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Spec Γ(X, U)` of base changes of `G`, lying over
`Spec Γ(Y, V) ⟶ Spec Γ(X, U)`. -/
noncomputable def pullbackAffineOpensMap :
    Limits.pullback ((Over.pullback f).obj G).hom hV.fromSpec ⟶
      Limits.pullback G.hom hU.fromSpec :=
  Limits.pullback.map _ _ _ _ (Limits.pullback.fst G.hom f) (Spec.map (f.appLE U V h)) f
    Limits.pullback.condition.symm (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV h).symm

/-- `CategoryTheory.Over.pullbackAffineOpensMap` lies over the projection `G ×_X Y ⟶ G`. -/
@[reassoc (attr := simp)]
theorem pullbackAffineOpensMap_fst :
    pullbackAffineOpensMap G f hU hV h ≫ Limits.pullback.fst G.hom hU.fromSpec =
      Limits.pullback.fst _ _ ≫ Limits.pullback.fst G.hom f :=
  Limits.pullback.lift_fst _ _ _

/-- `CategoryTheory.Over.pullbackAffineOpensMap` lies over `Spec Γ(Y, V) ⟶ Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem pullbackAffineOpensMap_snd :
    pullbackAffineOpensMap G f hU hV h ≫ Limits.pullback.snd G.hom hU.fromSpec =
      Limits.pullback.snd _ _ ≫ Spec.map (f.appLE U V h) :=
  Limits.pullback.lift_snd _ _ _

include h in
/-- The composite `(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Y ⟶ G` maps into `π⁻¹ U`. -/
theorem top_le_preimage_pullbackFst_comp_pullbackFst :
    ⊤ ≤ (Limits.pullback.fst ((Over.pullback f).obj G).hom hV.fromSpec ≫
      Limits.pullback.fst G.hom f) ⁻¹ᵁ (G.hom ⁻¹ᵁ U) := by
  rw [Scheme.Hom.comp_preimage]
  exact (Scheme.Hom.isPullback_pullbackFst_fromSpec _ hV).toCommSq.top_le_preimage_preimage.trans
    (Scheme.Hom.preimage_mono _
      ((IsPullback.of_hasPullback G.hom f).toCommSq.preimage_le_preimage_of_le h))

variable [IsAffineHom G.hom]

/-- **Pullback of functions to an affine part of a base change.** For affine opens `U` of `X` and
`V ≤ f⁻¹ U` of `Y`, pulling a function `s` on `π⁻¹ U` back along
`(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Y ⟶ G` is, through
`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`, pullback of `s`, as a section of
`π_* 𝒪_G`, along `f`, followed by `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}`. -/
theorem pullbackFst_comp_pullbackFst_appLE (s : Γ(G.hom.pushforwardStructureAlgebra.X, U)) :
    (Limits.pullback.fst ((Over.pullback f).obj G).hom hV.fromSpec ≫
        Limits.pullback.fst G.hom f).appLE (G.hom ⁻¹ᵁ U) ⊤
        (top_le_preimage_pullbackFst_comp_pullbackFst G f hV h) s =
      ((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv hV
        ((pullbackFunctionAlgebraIso G f).hom.app V
          (f.pullbackSectionsLE G.hom.pushforwardStructureAlgebra.X U V h s)) := by
  -- `rw` with these lemmas fails: the target is not type-correct at implicit transparency, as
  -- sections of `π_* 𝒪_G` are functions on `π⁻¹ U` only up to unfolding
  refine Eq.trans ?_ (Scheme.Hom.pushforwardSectionsLinearEquiv_apply _ hV _).symm
  refine Eq.trans ?_ (congrArg _
    ((IsPullback.of_hasPullback G.hom f).pullbackPushforwardUnitIso_hom_app_pullbackSectionsLE h
      s)).symm
  exact (Scheme.Hom.appLE_appLE_of_comp_eq rfl _ _ _ s).symm

/-- `Γ((G ×_X Y) ×_Y Spec Γ(Y, V), ⊤)` as a `Γ(X, U)`-algebra through `f^♯ : Γ(X, U) → Γ(Y, V)`. -/
@[instance_reducible]
noncomputable def pullbackAffineOpensAlgebra :
    Algebra Γ(X, U) Γ(Limits.pullback ((Over.pullback f).obj G).hom hV.fromSpec, ⊤) :=
  Algebra.compHom _ (f.appLE U V h).hom

/-- `f^♯ : Γ(X, U) → Γ(Y, V)` and `CategoryTheory.Over.pullbackAffineOpensAlgebra` form a scalar
tower. -/
theorem isScalarTower_pullbackAffineOpensAlgebra :
    letI := (f.appLE U V h).hom.toAlgebra
    letI := pullbackAffineOpensAlgebra G f hV h
    IsScalarTower Γ(X, U) Γ(Y, V)
      Γ(Limits.pullback ((Over.pullback f).obj G).hom hV.fromSpec, ⊤) :=
  letI := (f.appLE U V h).hom.toAlgebra
  letI := pullbackAffineOpensAlgebra G f hV h
  .of_algebraMap_eq' rfl

/-- The canonical morphism of base changes is compatible on global functions with the algebra
structures over `Γ(X, U)` and `Γ(Y, V)`. -/
theorem pullbackAffineOpensMap_appTop_algebraMap (r : Γ(X, U)) :
    (pullbackAffineOpensMap G f hU hV h).appTop
        (algebraMap Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤) r) =
      algebraMap Γ(Y, V) Γ(Limits.pullback ((Over.pullback f).obj G).hom hV.fromSpec, ⊤)
        (f.appLE U V h r) := by
  have key := congrArg Scheme.Hom.appTop (pullbackAffineOpensMap_snd G f hU hV h)
  simp only [Scheme.Hom.comp_appTop] at key
  rw [Scheme.Hom.algebraMap_pullbackFromSpec G.hom hU,
    Scheme.Hom.algebraMap_pullbackFromSpec _ hV, ← CommRingCat.comp_apply, key,
    CommRingCat.comp_apply, ← CommRingCat.comp_apply _ (Spec.map _).appTop,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

/-- Pullback of functions along `CategoryTheory.Over.pullbackAffineOpensMap`, as a
`Γ(X, U)`-algebra map. -/
noncomputable def pullbackAffineOpensAlgHom :
    letI := pullbackAffineOpensAlgebra G f hV h
    Γ(Limits.pullback G.hom hU.fromSpec, ⊤) →ₐ[Γ(X, U)]
      Γ(Limits.pullback ((Over.pullback f).obj G).hom hV.fromSpec, ⊤) :=
  letI := pullbackAffineOpensAlgebra G f hV h
  { (pullbackAffineOpensMap G f hU hV h).appTop.hom with
    commutes' r := pullbackAffineOpensMap_appTop_algebraMap G f hU hV h r }

/-- The ring map underlying `CategoryTheory.Over.pullbackAffineOpensAlgHom` is the map of global
functions of `CategoryTheory.Over.pullbackAffineOpensMap`. -/
@[simp]
theorem ofHom_pullbackAffineOpensAlgHom :
    letI := pullbackAffineOpensAlgebra G f hV h
    CommRingCat.ofHom (pullbackAffineOpensAlgHom G f hU hV h : _ →+* _) =
      (pullbackAffineOpensMap G f hU hV h).appTop :=
  (rfl)

/-- `CategoryTheory.Over.pullbackAffineOpensAlgHom` applies the map of global functions of
`CategoryTheory.Over.pullbackAffineOpensMap`. Not `@[simp]`: the simp set rewrites
`((Over.pullback f).obj G).hom` inside the type of its left-hand side (`Over.pullback_obj_hom`). -/
theorem pullbackAffineOpensAlgHom_apply (x : Γ(Limits.pullback G.hom hU.fromSpec, ⊤)) :
    letI := pullbackAffineOpensAlgebra G f hV h
    pullbackAffineOpensAlgHom G f hU hV h x = (pullbackAffineOpensMap G f hU hV h).appTop x :=
  (rfl)

/-- Through `AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`, pullback of functions
along `CategoryTheory.Over.pullbackAffineOpensMap` is pullback of sections of `π_* 𝒪_G` along `f`,
followed by `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}`. -/
theorem pullbackAffineOpensMap_appTop_pushforwardSectionsLinearEquiv
    (s : Γ(G.hom.pushforwardStructureAlgebra.X, U)) :
    (pullbackAffineOpensMap G f hU hV h).appTop (G.hom.pushforwardSectionsLinearEquiv hU s) =
      ((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv hV
        ((pullbackFunctionAlgebraIso G f).hom.app V
          (f.pullbackSectionsLE G.hom.pushforwardStructureAlgebra.X U V h s)) := by
  rw [Scheme.Hom.pushforwardSectionsLinearEquiv_apply G.hom hU s,
    Scheme.Hom.appTop_appLE_of_comp_eq (pullbackAffineOpensMap_fst G f hU hV h) _
      (top_le_preimage_pullbackFst_comp_pullbackFst G f hV h) s]
  exact pullbackFst_comp_pullbackFst_appLE G f hV h s

/-- `CategoryTheory.Over.pullbackAffineOpensMap_appTop_pushforwardSectionsLinearEquiv`, with the
pullback of sections as a `Γ(X, U)`-linear map and the two identifications of sections over `V`
composed. -/
theorem pullbackAffineOpensMap_appTop_pushforwardSectionsLinearEquiv_eq_trans_apply
    (s : Γ(G.hom.pushforwardStructureAlgebra.X, U)) :
    letI := Module.compHom
      Γ((Scheme.Modules.pullback f).obj G.hom.pushforwardStructureAlgebra.X, V) (f.appLE U V h).hom
    (pullbackAffineOpensMap G f hU hV h).appTop (G.hom.pushforwardSectionsLinearEquiv hU s) =
      ((Scheme.Modules.sectionsLinearEquiv (pullbackFunctionAlgebraIso G f) V).trans
        (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv hV))
        ((f.pullbackSectionsLE G.hom.pushforwardStructureAlgebra.X U V h).toLinearMapOfCompHom
          (fun _ _ ↦ rfl) s) := by
  let := Module.compHom
    Γ((Scheme.Modules.pullback f).obj G.hom.pushforwardStructureAlgebra.X, V) (f.appLE U V h).hom
  exact (pullbackAffineOpensMap_appTop_pushforwardSectionsLinearEquiv G f hU hV h s).trans <|
    (congrArg (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv hV)
      (Scheme.Modules.sectionsLinearEquiv_apply _ _ _).symm).trans <|
    congrArg ((Scheme.Modules.sectionsLinearEquiv (pullbackFunctionAlgebraIso G f) V).trans
      (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv hV))
      (congrFun (LinearMap.coe_toLinearMapOfCompHom _ _) s).symm

/-- **Functions on base changes of an affine morphism form a base change.** For affine opens `U`
of `X` and `V ≤ f⁻¹ U` of `Y`, pullback of functions along
`(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Spec Γ(X, U)` exhibits `Γ((G ×_X Y) ×_Y Spec Γ(Y, V), ⊤)` as
the base change of `Γ(G ×_X Spec Γ(X, U), ⊤)` along `f^♯ : Γ(X, U) → Γ(Y, V)`. -/
theorem isBaseChange_pullbackAffineOpensAlgHom :
    letI := (f.appLE U V h).hom.toAlgebra
    letI := pullbackAffineOpensAlgebra G f hV h
    haveI := isScalarTower_pullbackAffineOpensAlgebra G f hV h
    IsBaseChange Γ(Y, V) (pullbackAffineOpensAlgHom G f hU hV h).toLinearMap := by
  let := (f.appLE U V h).hom.toAlgebra
  let := pullbackAffineOpensAlgebra G f hV h
  have := isScalarTower_pullbackAffineOpensAlgebra G f hV h
  let := Module.compHom
    Γ((Scheme.Modules.pullback f).obj G.hom.pushforwardStructureAlgebra.X, V)
    (f.appLE U V h).hom
  have := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V)
    Γ((Scheme.Modules.pullback f).obj G.hom.pushforwardStructureAlgebra.X, V)
  exact (IsBaseChange.iff_of_equiv_comm (G.hom.pushforwardSectionsLinearEquiv hU)
    ((Scheme.Modules.sectionsLinearEquiv (pullbackFunctionAlgebraIso G f) V).trans
      (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv hV))
    (LinearMap.ext fun s ↦
      pullbackAffineOpensMap_appTop_pushforwardSectionsLinearEquiv_eq_trans_apply G f hU hV h s)).mp
    (f.isBaseChange_pullbackSectionsLE_appLE G.hom.pushforwardStructureAlgebra.X hU
      hV h)

end CategoryTheory.Over
