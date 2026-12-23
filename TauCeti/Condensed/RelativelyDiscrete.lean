/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Condensed.Discrete.Basic
public import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation
public import TauCeti.Topology.Algebra.Module.FiniteTypeContinuous.Tensor
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Condensed.TopComparison
import TauCeti.Algebra.Category.CommAlgCat.Basic

/-!
# Relatively discrete condensed algebras

Let `R` be a topological ring, for instance `ℤ_ℓ`, and `A` an `R`-algebra without a topology. The
relatively discrete condensed `R`-algebra of `A` has as its sections over a compact Hausdorff space
`S` the finite-type continuous functions `S → A`: those that take values in a finitely generated
`R`-submodule and are continuous for the module topology of that submodule
(`TauCeti.FiniteTypeContinuous`). No sheafification is needed, because this condition is local for
finite jointly surjective families of compact Hausdorff spaces.

For a noetherian profinite ring `R`, the sections over each `S` are the tensor product
`A ⊗[R] C(S, R)` (`TauCeti.tensorAlgEquivFiniteTypeContinuous`). If moreover `R` lies in
`Type (u + 1)`, the universe of the condensed algebras, the relatively discrete algebra of `A` is
the condensed algebra `A_disc ⊗_{R_disc} R` that Fargues and Scholze use as the coefficients of an
L-parameter with values in a group over `ℤ_ℓ`. The ring `ℤ_ℓ` itself lies in `Type`, so this
statement applies to `ULift ℤ_ℓ`. The file proves it in the form of the universal property of the
tensor product of algebras: the relatively discrete algebra of `A` is the coproduct, in condensed
`R`-algebras, of the discrete condensed algebra on `A` and the condensed algebra of continuous
functions to `R`. The discrete condensed algebra on `R` is the initial condensed `R`-algebra, so
this coproduct is the pushout over `R_disc`.

The points of an affine `R`-scheme with values in this condensed algebra are given by
`TauCeti.condensedPoints`.

## Main definitions

* `TauCeti.relativelyDiscrete R`: the functor from commutative `R`-algebras to condensed
  commutative `R`-algebras.
* `TauCeti.relativelyDiscreteSectionsEquiv`: its sections are the finite-type continuous functions.
* `TauCeti.isColimitRelativelyDiscreteCofan`: the relatively discrete algebra of `A` is the
  coproduct of the discrete algebra on `A` and the condensed algebra of `R`, for `R` in
  `Type (u + 1)`.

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

/-- The presheaf `S ↦ {f : S → A | f finite-type continuous}` of `R`-algebras. -/
private noncomputable def relativelyDiscretePresheaf (A : CommAlgCat.{u + 1} R) :
    CompHaus.{u}ᵒᵖ ⥤ CommAlgCat.{u + 1} R where
  obj S := .of R (finiteTypeContinuousSubalgebra R S.unop A)
  map π := CommAlgCat.ofHom (finiteTypeContinuousComap R A π.unop.hom.hom)
  map_id S := congrArg CommAlgCat.ofHom (finiteTypeContinuousComap_id R S.unop A)
  map_comp π ρ := congrArg CommAlgCat.ofHom
    (finiteTypeContinuousComap_comp R A π.unop.hom.hom ρ.unop.hom.hom)

/-- The finite-type continuous functions, as a subpresheaf of the presheaf of all functions, that
is, of the functions that are continuous for the indiscrete topology of `A`. -/
private def finiteTypeSubfunctor (A : CommAlgCat.{u + 1} R) :
    Subfunctor (TopCat.toCondensedSet.{u} (@TopCat.of A ⊤)).obj where
  obj S := {g | FiniteTypeContinuous R (@ContinuousMap.toFun S.unop A _ ⊤ g)}
  map π _ hg := hg.comp π.unop.hom.hom.continuous

/-- Finite-type continuity is local on compact Hausdorff spaces. -/
private theorem isSheaf_relativelyDiscretePresheaf (A : CommAlgCat.{u + 1} R) :
    Presheaf.IsSheaf (coherentTopology CompHaus.{u}) (relativelyDiscretePresheaf R A) := by
  apply Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp _ (forget (CommAlgCat.{u + 1} R))
  have h : Presheaf.IsSheaf (coherentTopology CompHaus.{u})
      (finiteTypeSubfunctor R A).toFunctor := by
    rw [isSheaf_iff_isSheaf_of_type, Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1
      (TopCat.toCondensedSet.{u} (@TopCat.of A ⊤)).property)]
    intro S g hg
    obtain ⟨ι, _, X, π, hπ, h⟩ := (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily _).1 hg
    exact .of_forall_comp (fun i ↦ (π i).hom.hom.continuous)
      (((CompHaus.effectiveEpiFamily_tfae X π).out 1 3).1 hπ) h
  let e : (finiteTypeSubfunctor R A).toFunctor ≅
      relativelyDiscretePresheaf R A ⋙ forget (CommAlgCat.{u + 1} R) :=
    NatIso.ofComponents (fun S ↦ Equiv.toIso
    { toFun g := ⟨@ContinuousMap.toFun S.unop A _ ⊤ g.val,
        mem_finiteTypeContinuousSubalgebra.2 g.property⟩
      invFun f := ⟨@ContinuousMap.mk S.unop A _ ⊤ f.val continuous_top,
        mem_finiteTypeContinuousSubalgebra.1 f.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun π ↦ by
        ext g
        exact Subtype.ext (funext fun s ↦ (finiteTypeContinuousComap_apply R π.unop.hom.hom
          ⟨_, mem_finiteTypeContinuousSubalgebra.2 g.property⟩ s).symm)
  exact (Presheaf.isSheaf_of_iso_iff e).1 h

/-- **The relatively discrete condensed algebra** of an `R`-algebra `A`, functorially in `A`: its
sections over a compact Hausdorff space `S` are the finite-type continuous functions `S → A`. -/
noncomputable def relativelyDiscrete :
    CommAlgCat.{u + 1} R ⥤ Condensed.{u} (CommAlgCat.{u + 1} R) where
  obj A := ⟨relativelyDiscretePresheaf R A, isSheaf_relativelyDiscretePresheaf R A⟩
  map {A B} φ := ⟨{
    app S := CommAlgCat.ofHom (finiteTypeContinuousCompLeft R S.unop φ.hom)
    naturality _ _ π := congrArg CommAlgCat.ofHom
      (finiteTypeContinuousCompLeft_comp_comap R φ.hom π.unop.hom.hom) }⟩
  map_id A := by
    apply Sheaf.hom_ext
    ext S : 2
    exact congrArg CommAlgCat.ofHom (finiteTypeContinuousCompLeft_id R S.unop A)
  map_comp φ ψ := by
    apply Sheaf.hom_ext
    ext S : 2
    exact congrArg CommAlgCat.ofHom (finiteTypeContinuousCompLeft_comp R S.unop φ.hom ψ.hom)

variable {R}

/-- The sections of the relatively discrete condensed algebra of `A` over a compact Hausdorff space
`S` are the finite-type continuous functions from `S` to `A`. -/
noncomputable def relativelyDiscreteSectionsEquiv (A : CommAlgCat.{u + 1} R) (S : CompHaus.{u}) :
    ((relativelyDiscrete R).obj A).obj.obj (op S) ≃ₐ[R] finiteTypeContinuousSubalgebra R S A :=
  .refl (R := R) (A₁ := finiteTypeContinuousSubalgebra R S A)

/-- Restriction of sections along `π : T ⟶ S` is composition with `π`. -/
@[simp]
theorem relativelyDiscreteSectionsEquiv_map {A : CommAlgCat.{u + 1} R} {S T : CompHaus.{u}}
    (π : T ⟶ S) (x : ((relativelyDiscrete R).obj A).obj.obj (op S)) :
    relativelyDiscreteSectionsEquiv A T ((((relativelyDiscrete R).obj A).obj.map π.op).hom x) =
      finiteTypeContinuousComap R A π.hom.hom (relativelyDiscreteSectionsEquiv A S x) := (rfl)

/-- An algebra homomorphism acts on sections by composition. -/
@[simp]
theorem relativelyDiscreteSectionsEquiv_map_app {A B : CommAlgCat.{u + 1} R} (φ : A ⟶ B)
    {S : CompHaus.{u}} (x : ((relativelyDiscrete R).obj A).obj.obj (op S)) :
    relativelyDiscreteSectionsEquiv B S ((((relativelyDiscrete R).map φ).hom.app (op S)).hom x) =
      finiteTypeContinuousCompLeft R S φ.hom (relativelyDiscreteSectionsEquiv A S x) := (rfl)

end Definition

section Coproduct

variable {R : Type (u + 1)} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (A : CommAlgCat.{u + 1} R)

/-- The inclusion of the constant functions, on presheaves. -/
private noncomputable def constPresheafHom :
    (Functor.const CompHaus.{u}ᵒᵖ).obj A ⟶ ((relativelyDiscrete R).obj A).obj where
  app S := CommAlgCat.ofHom (constFiniteTypeContinuous R S.unop A)
  naturality _ _ π := (Category.id_comp _).trans
    (congrArg CommAlgCat.ofHom (finiteTypeContinuousComap_comp_const π.unop.hom.hom).symm)

/-- The inclusion of the discrete condensed algebra on `A`, as the constant functions. -/
noncomputable def discreteToRelativelyDiscrete :
    (Condensed.discrete (CommAlgCat.{u + 1} R)).obj A ⟶ (relativelyDiscrete R).obj A :=
  ⟨sheafifyLift _ (constPresheafHom A) ((relativelyDiscrete R).obj A).property⟩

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
      constFiniteTypeContinuous R S A a :=
  congr($(toSheafify_sheafifyLift _ (constPresheafHom A)
    ((relativelyDiscrete R).obj A).property).app (op S) |>.hom a)

/-- The inclusion of the condensed algebra of `R` composes functions with the structure map
`R → A`. -/
@[simp]
theorem scalarsToRelativelyDiscrete_app (S : CompHaus.{u})
    (x : ((relativelyDiscrete R).obj (.of R R)).obj.obj (op S)) :
    relativelyDiscreteSectionsEquiv A S (((scalarsToRelativelyDiscrete A).hom.app (op S)).hom x) =
      finiteTypeContinuousCompLeft R S (Algebra.ofId R A) (relativelyDiscreteSectionsEquiv _ S x) :=
  relativelyDiscreteSectionsEquiv_map_app _ x

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]

/-- Over each compact Hausdorff space `S`, the finite-type continuous functions to `A` are the
coproduct of `A` and the continuous functions to `R`. -/
private noncomputable def isColimitSectionsCofan (S : CompHaus.{u}) :
    IsColimit (BinaryCofan.mk (CommAlgCat.ofHom (constFiniteTypeContinuous R S A))
      (CommAlgCat.ofHom (finiteTypeContinuousCompLeft R S (Algebra.ofId R A)))) :=
  -- Transport the coproduct `A ⊗[R] C(S, R)` along the isomorphisms of its second summand and of
  -- its apex with algebras of finite-type continuous functions.
  (BinaryCofan.isColimitCompRightIso _
    (CommAlgCat.isoMk (continuousMapAlgEquivFiniteTypeContinuous R S).symm).hom
    (CommAlgCat.binaryCofanIsColimit A (.of R C(S, R)))).ofIsoColimit <|
  BinaryCofan.ext (CommAlgCat.isoMk (tensorAlgEquivFiniteTypeContinuous R S A))
    ((Iso.eq_comp_inv _).2 <| CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
      (congr_fun coe_tensorAlgEquivFiniteTypeContinuous (a ⊗ₜ 1)).trans
        (tensorToFiniteTypeContinuousAlgHom_tmul_one a))
    ((Iso.eq_comp_inv _).2 <| by
      ext f
      obtain ⟨c, rfl⟩ := (continuousMapAlgEquivFiniteTypeContinuous R S).surjective f
      refine (congrArg (fun c ↦ tensorAlgEquivFiniteTypeContinuous R S A (1 ⊗ₜ c))
        ((continuousMapAlgEquivFiniteTypeContinuous R S).symm_apply_apply c)).trans ?_
      ext s
      simp [Algebra.algebraMap_eq_smul_one])

/-- The presheaf of finite-type continuous functions to `A` is the coproduct of the constant
presheaf on `A` and the presheaf of continuous functions to `R`. -/
private noncomputable def isColimitPresheafCofan :
    IsColimit (BinaryCofan.mk (constPresheafHom A) (scalarsToRelativelyDiscrete A).hom) :=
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
  let hP := isColimitPresheafCofan A
  BinaryCofan.IsColimit.mk _
    (fun {F} f g ↦ ⟨hP.desc (BinaryCofan.mk (toSheafify _ _ ≫ f.hom) g.hom)⟩)
    (fun {F} f g ↦ Sheaf.hom_ext (sheafify_hom_ext _ _ _ F.property
      ((toSheafify_sheafifyLift_assoc _ _ _ _).trans (hP.fac _ ⟨.left⟩))))
    (fun f g ↦ Sheaf.hom_ext (hP.fac _ ⟨.right⟩))
    (fun {F} f g m hf hg ↦ Sheaf.hom_ext (hP.uniq (BinaryCofan.mk (toSheafify _ _ ≫ f.hom) g.hom)
      m.hom (by
        subst hf hg
        rintro ⟨_ | _⟩
        · exact (toSheafify_sheafifyLift_assoc _ _ _ _).symm
        · rfl)))

end Coproduct

end TauCeti
