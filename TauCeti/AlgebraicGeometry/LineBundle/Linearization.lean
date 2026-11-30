/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.GroupAction.Invariants
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.CategoryTheory.Sites.Descent.Linearization

/-!
# Linearized invertible sheaves

Let `S` be a scheme, `G` a monoid object of `S`-schemes, for instance a group scheme over `S`,
acting on an `S`-scheme `X` by `γ : G ×_S X ⟶ X`. A `G`-linearization of an `𝒪_X`-module `M` is
an isomorphism `γ^* M ≅ pr₂^* M` over `G ×_S X` satisfying the cocycle and unit conditions
(Mumford–Fogarty–Kirwan, Definition 1.6). This file specializes the linearized objects
`CategoryTheory.Pseudofunctor.LinearizedObject` of a pseudofunctor to the pseudofunctor of modules
on `S`-schemes:

* `TauCeti.AlgebraicGeometry.LinearizedModule G X`: `G`-linearized `𝒪_X`-modules;
* `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf G X`: those whose underlying module is
  invertible, with the forgetful functor `LinearizedInvertibleSheaf.forget` to invertible sheaves
  on `X` and the pullback `LinearizedInvertibleSheaf.pullFunctor` along `G`-equivariant morphisms;
* `LinearizedInvertibleSheaf.trivial G X`: the structure sheaf with its trivial linearization, the
  pullback of `𝒪_S` (`LinearizedInvertibleSheaf.forgetObjTrivialIso`).

A morphism of linearized sheaves must respect the linearizations, so a linearized invertible
sheaf `D` has fewer endomorphisms than its underlying invertible sheaf: they are the
multiplications by the `G`-invariant global functions
`TauCeti.AlgebraicGeometry.invariantGlobalSections`, those `r` with `γ^♯ r = pr₂^♯ r`
(`LinearizedInvertibleSheaf.endMulEquiv`), and its automorphisms are the multiplications by the
invariant units (`LinearizedInvertibleSheaf.autMulEquiv`). In particular the automorphisms of the
trivial linearized sheaf are the invariant units, `autMulEquiv (trivial G X)`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Chapter 1, §3,
  Definition 1.6.
* The Stacks Project, Chapter *Groupoid Schemes*, Section *Equivariant quasi-coherent sheaves*.
-/

public noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Pseudofunctor

variable {S : Scheme.{u}} (G X : Over S) [MonObj G] [ModObj G X]

/-- `G`-linearized `𝒪_X`-modules, for a monoid object `G` of `S`-schemes acting on an `S`-scheme
`X`. -/
abbrev LinearizedModule : Type _ :=
  (Descent.modulesPseudofunctor.over S).LinearizedObject G X

namespace LinearizedModule

/-- A linearized module is invertible when its underlying `𝒪_X`-module is. -/
def isInvertible : ObjectProperty (LinearizedModule G X) :=
  (SheafOfModules.isInvertible X.left).inverseImage (LinearizedObject.forget _ G X)

variable {G X} in
/-- A linearized module is invertible exactly when its underlying module is. -/
lemma isInvertible_iff (D : LinearizedModule G X) :
    isInvertible G X D ↔ SheafOfModules.isInvertible X.left D.obj :=
  Iff.rfl

end LinearizedModule

/-- `G`-linearized invertible sheaves on `X`. -/
abbrev LinearizedInvertibleSheaf : Type _ :=
  (LinearizedModule.isInvertible G X).FullSubcategory

namespace LinearizedInvertibleSheaf

instance (D : LinearizedInvertibleSheaf G X) : SheafOfModules.isInvertible X.left D.obj.obj :=
  D.property

/-- The invertible sheaf underlying a linearized invertible sheaf. Exposed so that its underlying
module is definitionally that of the linearized sheaf: the statements below use this to type
multiplications by global functions on `(forget G X).obj D` as endomorphisms of `D`. -/
@[expose]
def forget : LinearizedInvertibleSheaf G X ⥤ InvertibleSheaf X.left :=
  ObjectProperty.lift _ ((LinearizedModule.isInvertible G X).ι ⋙
    LinearizedObject.forget _ G X) fun D ↦ (LinearizedModule.isInvertible_iff _).1 D.property

variable {G X} in
/-- The underlying module of the forgotten invertible sheaf is that of the linearized sheaf. -/
@[simp]
lemma forget_obj_obj (D : LinearizedInvertibleSheaf G X) : ((forget G X).obj D).obj = D.obj.obj :=
  (rfl)

variable {G X} in
/-- The forgetful functor keeps the underlying morphism of modules. -/
@[simp]
lemma forget_map_hom {D₁ D₂ : LinearizedInvertibleSheaf G X} (φ : D₁ ⟶ D₂) :
    ((forget G X).map φ).hom = φ.hom.hom :=
  rfl

instance : (forget G X).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (LinearizedObject.hom_ext (congrArg (·.hom) h))

instance : (forget G X).ReflectsIsomorphisms :=
  have : (forget G X ⋙ (SheafOfModules.isInvertible X.left).ι).ReflectsIsomorphisms :=
    inferInstanceAs
      ((LinearizedModule.isInvertible G X).ι ⋙ LinearizedObject.forget _ G X).ReflectsIsomorphisms
  reflectsIsomorphisms_of_comp _ (SheafOfModules.isInvertible X.left).ι

/-- The structure sheaf with its trivial linearization: the pullback of `𝒪_S`. Exposed so that its
underlying module reduces to the pullback of `𝒪_S`: the types of `forgetObjTrivialIso_hom_hom` and
`forgetObjTrivialIso_inv_hom` need this. -/
@[expose]
def trivial : LinearizedInvertibleSheaf G X :=
  ⟨LinearizedObject.ofObj _ G X (InvertibleSheaf.trivial S).obj,
    (LinearizedModule.isInvertible_iff _).2
      (SheafOfModules.isInvertible_pullback (hM := (InvertibleSheaf.trivial S).property) _ _)⟩

/-- The linearized module underlying the trivial linearized sheaf is the pullback of `𝒪_S` with
its trivial linearization. -/
lemma trivial_obj :
    (trivial G X).obj = LinearizedObject.ofObj _ G X (InvertibleSheaf.trivial S).obj :=
  (rfl)

/-- The invertible sheaf underlying the trivial linearized sheaf is the structure sheaf. -/
def forgetObjTrivialIso : (forget G X).obj (trivial G X) ≅ InvertibleSheaf.trivial X.left :=
  ObjectProperty.isoMk _ (InvertibleSheaf.pullbackTrivialObjIso (toUnit X).left)

/-- The identification of the trivial linearized sheaf with the structure sheaf is
`InvertibleSheaf.pullbackTrivialObjIso`. -/
@[simp]
lemma forgetObjTrivialIso_hom_hom :
    (forgetObjTrivialIso G X).hom.hom =
      (InvertibleSheaf.pullbackTrivialObjIso (toUnit X).left).hom := by
  unfold forgetObjTrivialIso
  rfl

/-- The inverse identification of the trivial linearized sheaf with the structure sheaf is that of
`InvertibleSheaf.pullbackTrivialObjIso`. -/
@[simp]
lemma forgetObjTrivialIso_inv_hom :
    (forgetObjTrivialIso G X).inv.hom =
      (InvertibleSheaf.pullbackTrivialObjIso (toUnit X).left).inv := by
  unfold forgetObjTrivialIso
  rfl

variable {G X}

/-- The multiplication by a global function `r` on a linearized invertible sheaf `D` is compatible
with its linearization exactly when `r` is `G`-invariant. -/
lemma comm_iff_mem_invariantGlobalSections (D : LinearizedInvertibleSheaf G X)
    (r : Γ(X.left, ⊤)) :
    ((Descent.modulesPseudofunctor.over S).map γ[G,X].op.toLoc).toFunctor.map
        (((forget G X).obj D).obj.globalSectionsSmul r : D.obj.obj ⟶ D.obj.obj) ≫ D.obj.iso.hom =
      D.obj.iso.hom ≫
        ((Descent.modulesPseudofunctor.over S).map (snd G X).op.toLoc).toFunctor.map
          (((forget G X).obj D).obj.globalSectionsSmul r : D.obj.obj ⟶ D.obj.obj) ↔
    r ∈ invariantGlobalSections G X := by
  have : SheafOfModules.isInvertible (G ⊗ X).left
      ((Scheme.Modules.pullback (snd G X).left).obj D.obj.obj) :=
    SheafOfModules.isInvertible_pullback _ _
  -- Pulling back multiplication by `r` gives multiplication by `γ^♯ r` and `pr₂^♯ r`, which
  -- commute with the linearization; cancelling it leaves the equality of the multiplications.
  refine (Eq.congr
    ((congrArg (· ≫ D.obj.iso.hom) (Scheme.Modules.pullback_map_globalSectionsSmul _ _ r)).trans
      (Scheme.Modules.globalSectionsSmul_naturality D.obj.iso.hom _))
    (congrArg (D.obj.iso.hom ≫ ·) (Scheme.Modules.pullback_map_globalSectionsSmul _ _ r))).trans ?_
  exact (D.obj.iso.cancel_iso_hom_left _ _).trans <|
    (Scheme.Modules.globalSectionsSmul_injective
      ((Scheme.Modules.pullback (snd G X).left).obj D.obj.obj)).eq_iff.trans
    mem_invariantGlobalSections_iff.symm

/-- **Endomorphisms of a linearized invertible sheaf.** They are the multiplications by the
`G`-invariant global functions on `X`. -/
def endMulEquiv (D : LinearizedInvertibleSheaf G X) : End D ≃* invariantGlobalSections G X where
  toFun φ := ⟨(Scheme.Modules.globalSectionsActionRingEquiv
      ((forget G X).obj D).obj).symm (End.of φ.asHom.hom.hom),
      (comm_iff_mem_invariantGlobalSections D _).1
        ((Scheme.Modules.globalSectionsSmul_globalSectionsActionRingEquiv_symm
          ((forget G X).obj D).obj φ.asHom.hom.hom).symm ▸ φ.asHom.hom.comm)⟩
  invFun r := End.of (ObjectProperty.homMk
    ⟨((forget G X).obj D).obj.globalSectionsSmul r,
      (comm_iff_mem_invariantGlobalSections D r).2 r.property⟩)
  left_inv φ := by
    ext : 1
    apply ObjectProperty.hom_ext
    apply LinearizedObject.hom_ext
    exact Scheme.Modules.globalSectionsSmul_globalSectionsActionRingEquiv_symm
      ((forget G X).obj D).obj φ.asHom.hom.hom
  right_inv r := by
    ext : 1
    simp
  map_mul' φ ψ := Subtype.ext (by
    rw [Subring.coe_mul, ← map_mul (Scheme.Modules.globalSectionsActionRingEquiv
      ((forget G X).obj D).obj).symm]
    refine congrArg _ (End.ext ?_)
    simp only [End.mul_asHom, ObjectProperty.FullSubcategory.comp_hom,
      LinearizedObject.comp_hom]
    -- The two sides differ only in reading the composite in the fibre of the module pseudofunctor
    -- or in `X.left.Modules`, which agree definitionally.
    rfl)

/-- An endomorphism of a linearized invertible sheaf is the multiplication by its invariant
function. -/
@[simp]
lemma globalSectionsSmul_endMulEquiv (D : LinearizedInvertibleSheaf G X) (φ : End D) :
    ((forget G X).obj D).obj.globalSectionsSmul (endMulEquiv D φ) = φ.asHom.hom.hom :=
  Scheme.Modules.globalSectionsSmul_globalSectionsActionRingEquiv_symm
    ((forget G X).obj D).obj φ.asHom.hom.hom

/-- The endomorphism of a linearized invertible sheaf given by an invariant function `r` is the
multiplication by `r`. -/
@[simp]
lemma endMulEquiv_symm_apply_asHom_hom_hom (D : LinearizedInvertibleSheaf G X)
    (r : invariantGlobalSections G X) :
    ((endMulEquiv D).symm r).asHom.hom.hom = ((forget G X).obj D).obj.globalSectionsSmul r :=
  (rfl)

/-- **Automorphisms of a linearized invertible sheaf.** They are the multiplications by the
`G`-invariant units of `Γ(X, 𝒪_X)`. For the trivial linearized sheaf `trivial G X` this is the
group of automorphisms of the unit of the groupoid of linearized invertible sheaves. -/
def autMulEquiv (D : LinearizedInvertibleSheaf G X) : Aut D ≃* (invariantGlobalSections G X)ˣ :=
  (Aut.unitsEndEquivAut _).symm.trans (Units.mapEquiv (endMulEquiv D))

/-- An automorphism of a linearized invertible sheaf is the multiplication by its invariant
unit. -/
@[simp]
lemma globalSectionsSmul_autMulEquiv (D : LinearizedInvertibleSheaf G X) (φ : Aut D) :
    ((forget G X).obj D).obj.globalSectionsSmul (autMulEquiv D φ : invariantGlobalSections G X) =
      φ.asIso.hom.hom.hom :=
  globalSectionsSmul_endMulEquiv D (.of φ.asIso.hom)

/-- The automorphism of a linearized invertible sheaf given by an invariant unit `u` is the
multiplication by `u`. -/
@[simp]
lemma autMulEquiv_symm_apply_asIso_hom_hom_hom (D : LinearizedInvertibleSheaf G X)
    (u : (invariantGlobalSections G X)ˣ) :
    ((autMulEquiv D).symm u).asIso.hom.hom.hom =
      ((forget G X).obj D).obj.globalSectionsSmul (u : invariantGlobalSections G X) :=
  endMulEquiv_symm_apply_asHom_hom_hom D u

section Pull

variable {Z : Over S} [ModObj G Z] (f : X ⟶ Z) [IsModHom G f]

/-- Pullback of linearized invertible sheaves along a `G`-equivariant morphism of `S`-schemes.
Exposed because the type of `pullFunctor_map_hom` and the definition of `forgetPullFunctorIso`
need the image of `D` to reduce to the pullback of its underlying linearized module. -/
@[expose]
def pullFunctor : LinearizedInvertibleSheaf G Z ⥤ LinearizedInvertibleSheaf G X :=
  ObjectProperty.lift _ ((LinearizedModule.isInvertible G Z).ι ⋙
    LinearizedObject.pullFunctor _ G f) fun D ↦ (LinearizedModule.isInvertible_iff _).2
      (SheafOfModules.isInvertible_pullback f.left D.obj.obj)

/-- The underlying linearized module of the pullback is the pullback of linearized modules. -/
@[simp]
lemma pullFunctor_obj_obj (D : LinearizedInvertibleSheaf G Z) :
    ((pullFunctor f).obj D).obj = D.obj.pull f :=
  (rfl)

/-- The pullback of a morphism is the pullback of the underlying morphism of linearized modules. -/
@[simp]
lemma pullFunctor_map_hom {D₁ D₂ : LinearizedInvertibleSheaf G Z} (φ : D₁ ⟶ D₂) :
    ((pullFunctor f).map φ).hom = (LinearizedObject.pullFunctor _ G f).map φ.hom :=
  rfl

/-- Pulling back a linearized invertible sheaf pulls back its underlying invertible sheaf. -/
def forgetPullFunctorIso :
    pullFunctor f ⋙ forget G X ≅ forget G Z ⋙ InvertibleSheaf.pullback f.left :=
  Iso.refl _

/-- The identification of the underlying invertible sheaf of a pullback is the identity. -/
@[simp]
lemma forgetPullFunctorIso_hom_app (D : LinearizedInvertibleSheaf G Z) :
    (forgetPullFunctorIso f).hom.app D = 𝟙 _ := by
  unfold forgetPullFunctorIso
  rfl

/-- The inverse identification of the underlying invertible sheaf of a pullback is the
identity. -/
@[simp]
lemma forgetPullFunctorIso_inv_app (D : LinearizedInvertibleSheaf G Z) :
    (forgetPullFunctorIso f).inv.app D = 𝟙 _ := by
  unfold forgetPullFunctorIso
  rfl

end Pull

end LinearizedInvertibleSheaf

end TauCeti.AlgebraicGeometry
