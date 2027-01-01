/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Family
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.BraidedFunctor
public import TauCeti.CategoryTheory.Tannaka.FiberFunctor.BaseChange
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FpqcStack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Category.Cat
import TauCeti.CategoryTheory.Category.Basic
import TauCeti.CategoryTheory.Sites.Descent.BraidedFunctor
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# The stack of fiber functors

Let `k` be a field and `C` an abelian `k`-linear braided (in practice symmetric) monoidal category.
The fiber functors on `C` over commutative `k`-algebras form a fibred category over affine
`k`-schemes, the pseudofunctor `TauCeti.FiberFunctor.family k C`: its fibre over `Spec R` is the
category of fiber functors over `R`, and pullback along `Spec S ⟶ Spec R` is base change along
`R ⟶ S`. This file shows that it is a stack for the fpqc topology
(`TauCeti.FiberFunctor.isStack_family`). It is the fibred category `FIB(C)` of Deligne and Milne;
for a Tannakian category `C` it is the gerbe attached to `C`.

Descent has two parts.

* *Morphisms.* For fiber functors `ω₁` and `ω₂` over `R`, the morphisms of tensor functors between
  their base changes to `R`-algebras form an fpqc sheaf, `(family k C).sheafHom`. If `C` is rigid,
  every such morphism is an isomorphism, so this is the sheaf of tensor isomorphisms from `ω₁` to
  `ω₂`, and the fibres of `family k C` are groupoids.
* *Objects.* Modules form an fpqc stack, so tensor functors to modules do too
  (`CategoryTheory.Pseudofunctor.isStack_braidedFunctor`). A tensor functor to `R`-modules is a
  fiber functor as soon as its base changes along an fpqc covering of `R` are
  (`TauCeti.FiberFunctor.exists_toBraidedFunctor_eq_of_covering`): `k`-linearity, exactness and
  finite projectivity of the values can all be checked on the covering.

## Main definitions and results

* `TauCeti.FiberFunctor.family`: the fibred category of fiber functors over affine `k`-schemes.
* `TauCeti.FiberFunctor.familyForgetToBraided`: its fully faithful transformation to the tensor
  functors from `C` to modules.
* `TauCeti.FiberFunctor.isStack_family`: fiber functors form a stack for the fpqc topology.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), §3.
* P. Deligne, *Catégories tannakiennes*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math.
  87 (1990), §§1 and 3.
-/

public section

universe v₁ u u₁

open CategoryTheory ModuleCat Limits MonoidalCategory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.FiberFunctor

variable (k : Type u) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- **The fibred category of fiber functors** on `C` over affine `k`-schemes: the restriction of
`TauCeti.FiberFunctor.pseudofunctor` along `(CommAlgCat k)ᵒᵖᵒᵖ ⥤ CommAlgCat k`. Its fibre over
`Spec R` is the category of fiber functors over `R`, and pullback is base change. -/
-- Exposed so that the fibres are, by definition, the categories of fiber functors.
@[expose]
noncomputable def family : LocallyDiscrete ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ᵖ Cat :=
  (unopUnop (CommAlgCat.{u} k)).toPseudofunctor.comp (pseudofunctor k C)

/-- The fibre of `family k C` over `Spec R` is the category of fiber functors over `R`. -/
@[simp]
theorem family_obj (S : LocallyDiscrete ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    (family k C).obj S = Cat.of (FiberFunctor k C S.as.unop.unop) :=
  rfl

/-- Pullback in `family k C` is base change of fiber functors. -/
@[simp]
theorem family_map {S T : LocallyDiscrete ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) :
    (family k C).map f = (baseChange C f.as.unop.unop.hom).toCatHom :=
  rfl

private theorem forgetToBraided_map_mapId (S : LocallyDiscrete ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (ω : FiberFunctor k C S.as.unop.unop) :
    (((CommAlgCat.moduleFamily k).braidedFunctor C).mapId S).hom.toNatTrans.app
        ω.toBraidedFunctor =
      (forgetToBraided k C S.as.unop.unop).map (((family k C).mapId S).hom.toNatTrans.app ω) := by
  refine BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦ ?_
  refine Eq.trans ?_ (baseChangeId_hom_app_hom_hom_app ω X).symm
  exact (congrArg (fun e ↦ e.hom.app (ω.obj X)) (extendScalarsId'_rfl (R₂ := S.as.unop.unop))).symm

private theorem forgetToBraided_map_mapComp {S T U : LocallyDiscrete ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) (ω : FiberFunctor k C S.as.unop.unop) :
    (forgetToBraided k C U.as.unop.unop).map (((family k C).mapComp f g).hom.toNatTrans.app ω) =
      (((CommAlgCat.moduleFamily k).braidedFunctor C).mapComp f g).hom.toNatTrans.app
        ω.toBraidedFunctor := by
  refine BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦ ?_
  refine (baseChangeComp_hom_app_hom_hom_app f.as.unop.unop.hom g.as.unop.unop.hom ω X).trans ?_
  exact congrArg (fun e ↦ e.hom.app (ω.obj X)) (extendScalarsComp'_rfl
    f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)

/-- Forgetting that a tensor functor to modules is a fiber functor, as a transformation from
`family k C` to the tensor functors from `C` to the module pseudofunctor. Its components are the
fully faithful functors `TauCeti.FiberFunctor.forgetToBraided`, and it commutes with pullback
strictly. -/
noncomputable def familyForgetToBraided :
    family k C ⟶ (CommAlgCat.moduleFamily.{u} k).braidedFunctor C :=
  Pseudofunctor.StrongTrans.ofComponents (F := family k C)
    (H := (CommAlgCat.moduleFamily.{u} k).braidedFunctor C)
    (fun S ↦ forgetToBraided k C S.as.unop.unop)
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun S ω ↦ (Category.id_comp _).trans (forgetToBraided_map_mapId k C S ω))
    (fun f g ω ↦ Category.comp_eq_comp_comp_of_eq_id rfl rfl
      (CategoryTheory.Functor.map_id _ _)
      (forgetToBraided_map_mapComp k C f g ω))

/-- The components of `familyForgetToBraided` are the forgetful functors. -/
@[simp]
theorem familyForgetToBraided_app_toFunctor (S : LocallyDiscrete ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    ((familyForgetToBraided k C).app S).toFunctor = forgetToBraided k C S.as.unop.unop :=
  (rfl)

variable {k C}

/-- A tensor functor from `C` to `A`-modules is a fiber functor if its base changes along the arrows
of an fpqc covering of `A` are fiber functors: `k`-linearity, exactness and finite projectivity of
the values are local for the fpqc topology. -/
theorem exists_toBraidedFunctor_eq_of_covering {A : CommAlgCat.{u} k} {R : Sieve (op A)}
    (hR : R ∈ CommAlgCat.fpqcTopology k (op A)) (ω : BraidedFunctor C (ModuleCat.{u} A))
    (h : ∀ ⦃B : CommAlgCat.{u} k⦄ (f : A ⟶ B), R f.op → ∃ ω' : FiberFunctor k C B,
      Nonempty (ω.toFunctor ⋙ extendScalars.{u, u, u} f.hom.toRingHom ≅ ω'.toFunctor)) :
    ∃ ω' : FiberFunctor k C A, ω'.toBraidedFunctor = ω := by
  obtain ⟨n, B, f, hf, hRf⟩ := CommAlgCat.mem_fpqcTopology_iff.1 hR
  choose ω' e using fun i ↦ h (f i) (hRf i)
  replace e (i) := (e i).some
  have hfin (X : C) := finite_and_projective_of_extendScalars_of_faithfullyFlat_pi hf (M := ω.obj X)
    fun i ↦ ⟨.equiv ((e i).app X).symm.toLinearEquiv, .of_equiv ((e i).app X).symm.toLinearEquiv⟩
  -- A morphism of modules is determined by its extensions of scalars along the covering.
  have hext {M N : ModuleCat.{u} A} {φ ψ : M ⟶ N} (hφ : ∀ ⦃B : CommAlgCat.{u} k⦄ (f : A ⟶ B),
      R f.op → (extendScalars.{u, u, u} f.hom.toRingHom).map φ =
        (extendScalars.{u, u, u} f.hom.toRingHom).map ψ) : φ = ψ :=
    ((CommAlgCat.moduleFamily k).isPrestackFor' R hR).fullyFaithful.map_injective <|
      Pseudofunctor.DescentData.hom_ext fun i ↦ hφ i.obj.hom.unop i.property
  have hadd : ω.toFunctor.Additive := ⟨fun {X Y a b} ↦ hext fun B f hf ↦ by
    obtain ⟨ω', ⟨e⟩⟩ := h f hf
    have : (ω.toFunctor ⋙ extendScalars.{u, u, u} f.hom.toRingHom).Additive :=
      Functor.additive_of_iso e.symm
    exact (ω.toFunctor ⋙ extendScalars.{u, u, u} f.hom.toRingHom).map_add.trans
      (extendScalars.{u, u, u} f.hom.toRingHom).map_add.symm⟩
  have hlin : ω.toFunctor.Linear k := ⟨fun {X Y} a c ↦ hext fun B f hf ↦ by
    obtain ⟨ω', ⟨e⟩⟩ := h f hf
    have := Functor.linear_of_iso k e.symm
    have h₁ : (extendScalars.{u, u, u} f.hom.toRingHom).map (c • ω.map a) =
        algebraMap k B c • (extendScalars.{u, u, u} f.hom.toRingHom).map (ω.map a) := by
      have h₂ : c • ω.map a = algebraMap k A c • ω.map a := rfl
      rw [h₂, extendScalars_map_smul]
      congr 1
      exact f.hom.commutes c
    exact ((ω.toFunctor ⋙ extendScalars.{u, u, u} f.hom.toRingHom).map_smul c a).trans h₁.symm⟩
  have hex : ∀ T : ShortComplex C, T.Exact → (T.map ω.toFunctor).Exact := fun T hT ↦
    (hf.forall_extendScalars_map_exact_iff _).1 fun i ↦ by
      exact (ShortComplex.exact_iff_of_iso (T.mapNatIso (e i))).2 (hT.map (ω' i).toFunctor)
  have hex := ((Functor.exact_tfae ω.toFunctor).out 2 4).1 hex
  exact ⟨{ ω with
    linear := hlin
    preservesFiniteLimits := hex.1
    preservesFiniteColimits := hex.2
    finite X := (hfin X).1
    projective X := (hfin X).2 }, rfl⟩

/-- **Fiber functors form a stack for the fpqc topology.** -/
instance isStack_family : (family k C).IsStack (CommAlgCat.fpqcTopology k) :=
  .of_isStackFor fun S R hR ↦ ⟨by
    have := (((CommAlgCat.moduleFamily k).braidedFunctor C).isStackFor' R hR).isEquivalence
    refine (familyForgetToBraided k C).isEquivalence_toDescentData_of_essImage _
      (fun U ↦ fullyFaithfulForgetToBraided k C U.unop) fun z hz ↦ ?_
    obtain ⟨ω, hω⟩ := exists_toBraidedFunctor_eq_of_covering hR z fun B f hf ↦ by
      obtain ⟨ω', ⟨e⟩⟩ := hz ⟨Over.mk f.op, hf⟩
      exact ⟨ω', ⟨(BraidedFunctor.toFunctorIso e).symm⟩⟩
    exact ⟨ω, ⟨eqToIso hω⟩⟩⟩

/-- For fiber functors `ω₁` and `ω₂` over `R`, the morphisms between their base changes to
`R`-algebras form a sheaf for the fpqc topology. If `C` is rigid these are the tensor
isomorphisms. -/
noncomputable example {R : CommAlgCat.{u} k} (ω₁ ω₂ : FiberFunctor k C R) :
    Sheaf ((CommAlgCat.fpqcTopology k).over (op R)) (Type _) :=
  (family k C).sheafHom (CommAlgCat.fpqcTopology k) (S := op R) ω₁ ω₂

end TauCeti.FiberFunctor
