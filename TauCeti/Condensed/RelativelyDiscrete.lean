/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Condensed.Discrete.Basic
public import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation
public import TauCeti.Topology.Algebra.Module.FGContinuous.Tensor
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Condensed.TopComparison
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Relatively discrete condensed algebras

Let `R` be a topological ring, for instance `ℤ_ℓ`, and `A` an `R`-algebra without a topology. The
relatively discrete condensed `R`-algebra of `A` has as its sections over a compact Hausdorff space
`S` the FG-continuous functions `S → A`: those that take values in a finitely generated
`R`-submodule and are continuous for the module topology of that submodule (`TauCeti.FGContinuous`).
No sheafification is needed, because this condition is local for finite jointly surjective families
of compact Hausdorff spaces.

For a noetherian profinite ring `R`, the sections over each `S` are the tensor product
`A ⊗[R] C(S, R)` (`TauCeti.tensorAlgEquivFGContinuous`). If moreover `R` lies in `Type (u + 1)`, the
universe of the condensed algebras, the relatively discrete algebra of `A` is the condensed algebra
`A_disc ⊗_{R_disc} R` that Fargues and Scholze use as the coefficients of an L-parameter with values
in a group over `ℤ_ℓ`. The ring `ℤ_ℓ` itself lies in `Type`, so this statement applies to
`ULift ℤ_ℓ`. The file proves it in the form of the universal property of the tensor product of
algebras: the relatively discrete algebra of `A` is the coproduct, in condensed `R`-algebras, of the
discrete condensed algebra on `A` and the condensed algebra of continuous functions to `R`, and
hence, since the discrete condensed algebra on `R` is initial, their pushout over `R_disc`
(`TauCeti.isPushout_relativelyDiscrete`).

The points of an affine `R`-scheme with values in this condensed algebra are given by
`TauCeti.condensedPoints`.

## Main definitions

* `TauCeti.relativelyDiscrete R`: the functor from commutative `R`-algebras to condensed commutative
  `R`-algebras.
* `TauCeti.relativelyDiscreteSectionsEquiv`: its sections are the FG-continuous functions.
* `TauCeti.discreteToRelativelyDiscrete` and `TauCeti.scalarsToRelativelyDiscrete`: the morphisms
  to the relatively discrete algebra of `A` from the discrete condensed algebra on `A` and from the
  condensed algebra of continuous functions to `R`. The first is induced by the morphism of
  presheaves `TauCeti.constPresheafToRelativelyDiscrete`.
* `TauCeti.isColimitRelativelyDiscreteCofan`: the relatively discrete algebra of `A` is the
  coproduct of the discrete algebra on `A` and the condensed algebra of `R`, for a noetherian
  profinite ring `R` in `Type (u + 1)`.

## Main results

* `TauCeti.isPushout_relativelyDiscrete`: for such `R`, the relatively discrete algebra of `A` is
  the pushout of these two algebras over the discrete algebra on `R`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

universe w u

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace TauCeti

section Definition

variable (R : Type w) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The presheaf `S ↦ {f : S → A | f FG-continuous}` of `R`-algebras. -/
private noncomputable def relativelyDiscretePresheaf (A : CommAlgCat.{u + 1} R) :
    CompHaus.{u}ᵒᵖ ⥤ CommAlgCat.{u + 1} R where
  obj S := .of R (fgContinuousSubalgebra R S.unop A)
  map π := CommAlgCat.ofHom (fgContinuousComap R A π.unop.hom.hom)
  map_id S := congrArg CommAlgCat.ofHom (fgContinuousComap_id R S.unop A)
  map_comp π ρ := congrArg CommAlgCat.ofHom
    (fgContinuousComap_comp R A π.unop.hom.hom ρ.unop.hom.hom)

/-- The FG-continuous functions, as a subpresheaf of the presheaf of all functions, that is, of the
functions that are continuous for the indiscrete topology of `A`. -/
-- By the definition of `TopCat.toCondensedSet`, the sections over `S` are the continuous maps from
-- `S` to `A` with the indiscrete topology `⊤`, and restriction is `ContinuousMap.comp`. The proof
-- of the sheaf condition below uses this too.
private def fgContinuousSubfunctor (A : CommAlgCat.{u + 1} R) :
    Subfunctor (TopCat.toCondensedSet.{u} (@TopCat.of A ⊤)).obj where
  obj S := {g | FGContinuous R (@ContinuousMap.toFun S.unop A _ ⊤ g)}
  map π _ hg := hg.comp π.unop.hom.hom.continuous

/-- FG-continuity is local on compact Hausdorff spaces. -/
private theorem isSheaf_relativelyDiscretePresheaf (A : CommAlgCat.{u + 1} R) :
    Presheaf.IsSheaf (coherentTopology CompHaus.{u}) (relativelyDiscretePresheaf R A) := by
  apply Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp _ (forget (CommAlgCat.{u + 1} R))
  have h : Presheaf.IsSheaf (coherentTopology CompHaus.{u})
      (fgContinuousSubfunctor R A).toFunctor := by
    rw [isSheaf_iff_isSheaf_of_type, Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1
      (TopCat.toCondensedSet.{u} (@TopCat.of A ⊤)).property)]
    intro S g hg
    obtain ⟨ι, _, X, π, hπ, h⟩ := (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily _).1 hg
    exact .of_forall_comp (fun i ↦ (π i).hom.hom.continuous)
      (((CompHaus.effectiveEpiFamily_tfae X π).out 1 3).1 hπ) h
  let e : (fgContinuousSubfunctor R A).toFunctor ≅
      relativelyDiscretePresheaf R A ⋙ forget (CommAlgCat.{u + 1} R) :=
    NatIso.ofComponents (fun S ↦ Equiv.toIso
    { toFun g := ⟨@ContinuousMap.toFun S.unop A _ ⊤ g.val,
        mem_fgContinuousSubalgebra.2 g.property⟩
      invFun f := ⟨@ContinuousMap.mk S.unop A _ ⊤ f.val continuous_top,
        mem_fgContinuousSubalgebra.1 f.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun π ↦ by
        ext g
        exact Subtype.ext (funext fun s ↦ (fgContinuousComap_apply R π.unop.hom.hom
          ⟨_, mem_fgContinuousSubalgebra.2 g.property⟩ s).symm)
  exact (Presheaf.isSheaf_of_iso_iff e).1 h

/-- **The relatively discrete condensed algebra** of an `R`-algebra `A`, functorially in `A`: its
sections over a compact Hausdorff space `S` are the FG-continuous functions `S → A`. -/
noncomputable def relativelyDiscrete :
    CommAlgCat.{u + 1} R ⥤ Condensed.{u} (CommAlgCat.{u + 1} R) where
  obj A := ⟨relativelyDiscretePresheaf R A, isSheaf_relativelyDiscretePresheaf R A⟩
  map {A B} φ := ⟨{
    app S := CommAlgCat.ofHom (fgContinuousCompLeft R S.unop φ.hom)
    naturality _ _ π := congrArg CommAlgCat.ofHom
      (fgContinuousCompLeft_comp_fgContinuousComap R φ.hom π.unop.hom.hom) }⟩
  map_id A := by
    apply Sheaf.hom_ext
    ext S : 2
    exact congrArg CommAlgCat.ofHom (fgContinuousCompLeft_id R S.unop A)
  map_comp φ ψ := by
    apply Sheaf.hom_ext
    ext S : 2
    exact congrArg CommAlgCat.ofHom (fgContinuousCompLeft_comp R S.unop φ.hom ψ.hom)

variable {R}

/-- The sections of the relatively discrete condensed algebra of `A` over a compact Hausdorff space
`S` are the FG-continuous functions from `S` to `A`. -/
noncomputable def relativelyDiscreteSectionsEquiv (A : CommAlgCat.{u + 1} R) (S : CompHaus.{u}) :
    ((relativelyDiscrete R).obj A).obj.obj (op S) ≃ₐ[R] fgContinuousSubalgebra R S A :=
  .refl (R := R) (A₁ := fgContinuousSubalgebra R S A)

/-- Restriction of sections along `π : T ⟶ S` is composition with `π`. -/
@[simp]
theorem relativelyDiscreteSectionsEquiv_map {A : CommAlgCat.{u + 1} R} {S T : CompHaus.{u}}
    (π : T ⟶ S) (x : ((relativelyDiscrete R).obj A).obj.obj (op S)) :
    relativelyDiscreteSectionsEquiv A T ((((relativelyDiscrete R).obj A).obj.map π.op).hom x) =
      fgContinuousComap R A π.hom.hom (relativelyDiscreteSectionsEquiv A S x) := (rfl)

/-- An algebra homomorphism acts on sections by composition. -/
@[simp]
theorem relativelyDiscreteSectionsEquiv_map_app {A B : CommAlgCat.{u + 1} R} (φ : A ⟶ B)
    {S : CompHaus.{u}} (x : ((relativelyDiscrete R).obj A).obj.obj (op S)) :
    relativelyDiscreteSectionsEquiv B S ((((relativelyDiscrete R).map φ).hom.app (op S)).hom x) =
      fgContinuousCompLeft R S φ.hom (relativelyDiscreteSectionsEquiv A S x) := (rfl)

end Definition

section ConstantPresheaf

variable {R : Type w} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (A : CommAlgCat.{u + 1} R)

/-- The morphism from the constant presheaf on `A` to the relatively discrete algebra of `A` that
sends an element of `A` to the constant function with this value. For `R` in `Type (u + 1)`, it
induces `TauCeti.discreteToRelativelyDiscrete` on the sheafification of the constant presheaf. -/
noncomputable def constPresheafToRelativelyDiscrete :
    (Functor.const CompHaus.{u}ᵒᵖ).obj A ⟶ ((relativelyDiscrete R).obj A).obj where
  app S := CommAlgCat.ofHom (constFGContinuous R S.unop A)
  -- By the definition of `relativelyDiscrete`, restriction along `π` is `fgContinuousComap`; the
  -- restriction maps of the constant presheaf are identities.
  naturality _ _ π := (Category.id_comp _).trans
    (congrArg CommAlgCat.ofHom (fgContinuousComap_comp_constFGContinuous π.unop.hom.hom).symm)

/-- The morphism from the constant presheaf sends an element of `A` to the constant function with
this value. -/
-- The source of the morphism of algebras is given as `A`, the simp normal form of the value of the
-- constant presheaf.
@[simp]
theorem constPresheafToRelativelyDiscrete_app (S : CompHaus.{u}) (a : A) :
    relativelyDiscreteSectionsEquiv A S (CommAlgCat.Hom.hom (A := A)
      ((constPresheafToRelativelyDiscrete A).app (op S)) a) = constFGContinuous R S A a := (rfl)

variable {A} {B : CommAlgCat.{u + 1} R} (φ : A ⟶ B)

/-- The morphism from the constant presheaf on `A` to the relatively discrete algebra of `A` is
natural in `A`. -/
@[reassoc]
theorem constPresheafToRelativelyDiscrete_naturality :
    (Functor.const CompHaus.{u}ᵒᵖ).map φ ≫ constPresheafToRelativelyDiscrete B =
      constPresheafToRelativelyDiscrete A ≫ ((relativelyDiscrete R).map φ).hom := by
  -- At `S`, the definitions of `constPresheafToRelativelyDiscrete` and `relativelyDiscrete` give
  -- `constFGContinuous` and `fgContinuousCompLeft`, and that of `Functor.const` gives `φ`.
  ext S : 2
  exact congrArg CommAlgCat.ofHom (fgContinuousCompLeft_comp_constFGContinuous φ.hom).symm

end ConstantPresheaf

section Coproduct

variable {R : Type (u + 1)} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (A : CommAlgCat.{u + 1} R)

/-- The inclusion of the discrete condensed algebra on `A`, as the constant functions. -/
noncomputable def discreteToRelativelyDiscrete :
    (Condensed.discrete (CommAlgCat.{u + 1} R)).obj A ⟶ (relativelyDiscrete R).obj A :=
  ⟨sheafifyLift _ (constPresheafToRelativelyDiscrete A) ((relativelyDiscrete R).obj A).property⟩

/-- Before sheafification, the inclusion of the discrete condensed algebra is the inclusion of the
constant functions. -/
-- `Condensed.discrete` is by definition the sheafification of the constant presheaf. The `reassoc`
-- form is not a simp lemma, because `simp` proves it from this one.
@[simp, reassoc]
theorem toSheafify_comp_discreteToRelativelyDiscrete_hom :
    toSheafify (coherentTopology CompHaus.{u}) ((Functor.const CompHaus.{u}ᵒᵖ).obj A) ≫
      (discreteToRelativelyDiscrete A).hom = constPresheafToRelativelyDiscrete A :=
  toSheafify_sheafifyLift _ _ _

/-- The morphism from the condensed algebra of continuous functions to `R`, induced by the structure
map `R → A`. -/
noncomputable def scalarsToRelativelyDiscrete :
    (relativelyDiscrete R).obj (.of R R) ⟶ (relativelyDiscrete R).obj A :=
  (relativelyDiscrete R).map (CommAlgCat.ofHom (Algebra.ofId R A))

/-- The inclusion of the discrete condensed algebra sends an element of `A` to the constant
function with this value. -/
-- The source of the morphism of algebras is given as `A`, the simp normal form of the value of the
-- constant presheaf.
@[simp]
theorem discreteToRelativelyDiscrete_app_toSheafify (S : CompHaus.{u}) (a : A) :
    relativelyDiscreteSectionsEquiv A S (((discreteToRelativelyDiscrete A).hom.app (op S)).hom
      (CommAlgCat.Hom.hom (A := A) ((toSheafify (coherentTopology CompHaus.{u})
        ((Functor.const CompHaus.{u}ᵒᵖ).obj A)).app (op S)) a)) =
      constFGContinuous R S A a :=
  (congrArg (relativelyDiscreteSectionsEquiv A S)
    congr($(toSheafify_comp_discreteToRelativelyDiscrete_hom A).app (op S) |>.hom a)).trans
    (constPresheafToRelativelyDiscrete_app A S a)

/-- The inclusion of the condensed algebra of `R` composes functions with the structure map
`R → A`. -/
@[simp]
theorem scalarsToRelativelyDiscrete_app (S : CompHaus.{u})
    (x : ((relativelyDiscrete R).obj (.of R R)).obj.obj (op S)) :
    relativelyDiscreteSectionsEquiv A S (((scalarsToRelativelyDiscrete A).hom.app (op S)).hom x) =
      fgContinuousCompLeft R S (Algebra.ofId R A) (relativelyDiscreteSectionsEquiv _ S x) :=
  relativelyDiscreteSectionsEquiv_map_app _ x

variable {A} {B : CommAlgCat.{u + 1} R} (φ : A ⟶ B)

/-- The inclusion of the discrete condensed algebra on `A` is natural in `A`. -/
-- Not a simp lemma: `Condensed.discrete_map` is one, and it rewrites the left-hand side.
@[reassoc]
theorem discreteToRelativelyDiscrete_naturality :
    (Condensed.discrete (CommAlgCat.{u + 1} R)).map φ ≫ discreteToRelativelyDiscrete B =
      discreteToRelativelyDiscrete A ≫ (relativelyDiscrete R).map φ := by
  refine constantSheaf_hom_ext _ ?_
  -- `Condensed.discrete` is by definition the constant sheaf functor.
  refine (toSheafify_comp_constantSheaf_map_hom_assoc _ φ
    (discreteToRelativelyDiscrete B).hom).trans ?_
  rw [toSheafify_comp_discreteToRelativelyDiscrete_hom,
    constPresheafToRelativelyDiscrete_naturality]
  exact (toSheafify_comp_discreteToRelativelyDiscrete_hom_assoc A _).symm

/-- The morphism from the condensed algebra of `R` to the relatively discrete algebra of `A` is
natural in `A`. -/
@[reassoc (attr := simp)]
theorem scalarsToRelativelyDiscrete_comp_map :
    scalarsToRelativelyDiscrete A ≫ (relativelyDiscrete R).map φ =
      scalarsToRelativelyDiscrete B := by
  rw [scalarsToRelativelyDiscrete, ← Functor.map_comp]
  exact congrArg _ (CommAlgCat.hom_ext (Subsingleton.elim _ _))

variable (A)
variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]

/-- Over each compact Hausdorff space `S`, the FG-continuous functions to `A` are the coproduct of
`A` and the continuous functions to `R`. -/
private noncomputable def isColimitSectionsCofan (S : CompHaus.{u}) :
    IsColimit (BinaryCofan.mk (CommAlgCat.ofHom (constFGContinuous R S A))
      (CommAlgCat.ofHom (fgContinuousCompLeft R S (Algebra.ofId R A)))) :=
  -- Replace the summand `C(S, R)` by the isomorphic algebra of FG-continuous functions to `R`.
  let e := CommAlgCat.isoMk (continuousMapAlgEquivFGContinuous R S)
  have h : e.inv ≫ CommAlgCat.ofHom (ofContinuousMapFGContinuous R S A) =
      CommAlgCat.ofHom (fgContinuousCompLeft R S (Algebra.ofId R A)) :=
    (Iso.inv_comp_eq e).2 <| by ext c : 2; ext s; simp [e]
  (BinaryCofan.isColimitCompRightIso _ e.inv
    (isColimitFGContinuousCofan.{u + 1, u} R S A)).ofIsoColimit <|
  BinaryCofan.ext (Iso.refl _) (Category.comp_id _).symm (h.trans (Category.comp_id _).symm)

/-- The presheaf of FG-continuous functions to `A` is the coproduct of the constant presheaf on `A`
and the presheaf of continuous functions to `R`. -/
private noncomputable def isColimitPresheafCofan :
    IsColimit (BinaryCofan.mk (constPresheafToRelativelyDiscrete A)
      (scalarsToRelativelyDiscrete A).hom) :=
  -- By the definitions of `constPresheafToRelativelyDiscrete`, `scalarsToRelativelyDiscrete` and
  -- `relativelyDiscrete`, the components at `S` of the two inclusions are the inclusions of
  -- `isColimitSectionsCofan`.
  evaluationJointlyReflectsColimits _ fun S ↦
    (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ _).obj S) _ _).symm
      (isColimitSectionsCofan A S.unop)

/-- **The relatively discrete condensed algebra is a tensor product.** Over a noetherian profinite
ring `R` in `Type (u + 1)`, the relatively discrete condensed algebra of `A` is the coproduct, in
condensed commutative `R`-algebras, of the discrete condensed algebra on `A` and the condensed
algebra whose sections are the continuous functions to `R`. For `ℤ_ℓ`, which lies in `Type`, this
applies to `ULift ℤ_ℓ`. -/
noncomputable def isColimitRelativelyDiscreteCofan :
    IsColimit (BinaryCofan.mk (discreteToRelativelyDiscrete A) (scalarsToRelativelyDiscrete A)) :=
  -- A pair of morphisms to a sheaf `F` gives a cofan of presheaves with point `F`, by composition
  -- of the first one with `toSheafify`, and so a unique morphism from the presheaf coproduct. By
  -- `constantSheaf_hom_ext`, morphisms out of the discrete condensed algebra, by definition a
  -- constant sheaf, can be compared after composition with `toSheafify`. The morphism of presheaves
  -- underlying a composite is by definition the composite of the underlying morphisms.
  let hP := isColimitPresheafCofan A
  let c {F : Condensed.{u} (CommAlgCat.{u + 1} R)}
      (f : (Condensed.discrete (CommAlgCat.{u + 1} R)).obj A ⟶ F)
      (g : (relativelyDiscrete R).obj (.of R R) ⟶ F) :=
    BinaryCofan.mk (toSheafify _ _ ≫ f.hom) g.hom
  BinaryCofan.IsColimit.mk _ (fun f g ↦ ⟨hP.desc (c f g)⟩)
    (fun f g ↦ constantSheaf_hom_ext _
      ((toSheafify_comp_discreteToRelativelyDiscrete_hom_assoc A (hP.desc (c f g))).trans
        (hP.fac (c f g) ⟨.left⟩)))
    (fun f g ↦ Sheaf.hom_ext (hP.fac (c f g) ⟨.right⟩))
    (fun f g m hf hg ↦ Sheaf.hom_ext (hP.uniq (c f g) m.hom (by
      subst hf hg
      rintro ⟨_ | _⟩
      · exact (toSheafify_comp_discreteToRelativelyDiscrete_hom_assoc A _).symm
      · exact (ObjectProperty.FullSubcategory.comp_hom _ _ _).symm)))

/-- **The relatively discrete condensed algebra is `A_disc ⊗_{R_disc} R`.** Over a noetherian
profinite ring `R` in `Type (u + 1)`, the relatively discrete condensed algebra of `A` is the
pushout, in condensed commutative `R`-algebras, of the discrete condensed algebra on `A` and the
condensed algebra of continuous functions to `R` over the discrete condensed algebra on `R`. -/
theorem isPushout_relativelyDiscrete :
    IsPushout ((Condensed.discrete (CommAlgCat.{u + 1} R)).map
        (CommAlgCat.ofHom (Algebra.ofId R A)))
      (discreteToRelativelyDiscrete (.of R R)) (discreteToRelativelyDiscrete A)
      (scalarsToRelativelyDiscrete A) := by
  have := (Condensed.discreteUnderlyingAdj (CommAlgCat.{u + 1} R)).isLeftAdjoint
  have h := CommAlgCat.isInitialSelf.isInitialObj
    (Condensed.discrete (CommAlgCat.{u + 1} R)) (.of R R)
  convert IsPushout.of_is_coproduct' (isColimitRelativelyDiscreteCofan A) h using 1 <;>
    exact h.hom_ext _ _

end Coproduct

end TauCeti
