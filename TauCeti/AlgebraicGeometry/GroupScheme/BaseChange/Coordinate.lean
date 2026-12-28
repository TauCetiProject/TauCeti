/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.AlgebraicGeometry.AffineGroupScheme.GlobalSections
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Coordinate Hopf algebras along affine base changes

For a group scheme `G` over `X`, and a commutative triangle
`Spec S ⟶ Spec R ⟶ X`, the coordinate Hopf algebra over `Spec S` is the scalar extension
of the coordinate Hopf algebra over `Spec R`. The comparison is a bialgebra equivalence,
so it respects the counit, comultiplication and antipode as well as the algebra structure.
Its value on `1 ⊗ x` is pullback of functions along the canonical map of fibre products.

Only the two fibre products are required to be affine, as they are when `G` is affine over `X`.
The maps to `X` can be arbitrary: no open-immersion, flatness or finiteness hypothesis is needed.
This permits comparisons over affine opens of two different bases, for example when gluing
parameter spaces of subgroup schemes after a change of base.

For a morphism `g : Y ⟶ X` and `c : Spec S ⟶ Y`, the coordinate bialgebras of `G ×_X Spec S`, along
`c ≫ g`, and of the iterated base change `(G ×_X Y) ×_Y Spec S` are identified by pullback of
functions along the canonical isomorphism of fibre products
(`CategoryTheory.Over.pullbackCompBialgEquiv`). Composed with the comparison above, this compares
coordinate Hopf algebras of `G` over affine opens of `X` with those of `G ×_X Y` over affine opens
of `Y`.

## Main definitions

* `CategoryTheory.Over.pullbackBialgEquiv`: scalar extension of coordinate bialgebras along a
  commutative triangle `Spec S ⟶ Spec R ⟶ X`.
* `CategoryTheory.Over.pullbackCompBialgEquiv`: coordinate bialgebras of an iterated base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 1.f.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped TensorProduct

universe u

namespace CategoryTheory.Over

open scoped CategoryTheory.Obj in
/-- Base change of a group scheme to an affine scheme, written using `Scheme.asOver`, carries
the pulled-back group structure. -/
noncomputable instance grpObjAsOverPullbackSpec {X : Scheme.{u}} (G : Over X) [GrpObj G]
    {R : CommRingCat.{u}} (a : Spec R ⟶ X) :
    GrpObj ((Limits.pullback G.hom a).asOver (Spec R)) :=
  inferInstanceAs (GrpObj ((Over.pullback a).obj G))

section Generic

variable {R S : CommRingCat.{u}} (f : R ⟶ S) (H : CommHopfAlgCat.{u} R)

/-- `TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso` along a morphism of bundled rings.
Private elaboration shim, not API: the original is stated for unbundled rings, and its base
`Spec (CommRingCat.of R)` only unfolds to `Spec R` at default transparency, which blocks rewriting
in composites with group schemes over `Spec R`. -/
private noncomputable def hopfSpecBaseChangeGrpIso' :
    letI := f.hom.toAlgebra
    (Over.pullback (Spec.map f)).mapGrp.obj ((hopfSpec R).obj (op H)) ≅
      (hopfSpec S).obj (op (TauCeti.CommHopfAlgCat.baseChange (K := S) H)) :=
  letI := f.hom.toAlgebra
  TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := S) H

/-- The first projection of a base-changed group scheme, with its source written through
`Functor.mapGrp`, so that it composes with morphisms of group schemes without unfolding. -/
private noncomputable def pbFst {S T : Scheme.{u}} (f : T ⟶ S) (A : Grp (Over S)) :
    ((Over.pullback f).mapGrp.obj A).X.left ⟶ A.X.left :=
  pullback.fst A.X.hom f

/-- `Spec` of `t ↦ 1 ⊗ t`, with source and target written as Hopf spectra. -/
private noncomputable def specIncludeRight :
    letI := f.hom.toAlgebra
    ((hopfSpec S).obj (op (TauCeti.CommHopfAlgCat.baseChange (K := S) H))).X.left ⟶
      ((hopfSpec R).obj (op H)).X.left :=
  letI := f.hom.toAlgebra
  Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
    (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H)))

/-- `TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_inv_hom_hom_left_fst` for the private
shims above. -/
private theorem specIncludeRight_eq :
    specIncludeRight f H = (hopfSpecBaseChangeGrpIso' f H).inv.hom.hom.left ≫ pbFst _ _ :=
  letI := f.hom.toAlgebra
  (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_inv_hom_hom_left_fst (R := R) (S := S)
    H).symm

end Generic

variable {X : Scheme.{u}} (G : Over X) [GrpObj G]
  {R S : CommRingCat.{u}} (f : R ⟶ S) (a : Spec R ⟶ X) (b : Spec S ⟶ X)
  (w : Spec.map f ≫ a = b)

/-- The comparison between direct and iterated base change in a commutative affine triangle. -/
private noncomputable def pullbackGrpIso :
    (Over.pullback b).mapGrp.obj (Grp.mk G) ≅
      (Over.pullback (Spec.map f)).mapGrp.obj
        ((Over.pullback a).mapGrp.obj (Grp.mk G)) :=
  ((Over.mapGrpPullbackCompOfEq (Spec.map f) w).app (Grp.mk G)).symm

private theorem pullbackGrpIso_hom_left :
    (pullbackGrpIso G f a b w).hom.hom.hom.left =
      ((Over.pullbackCompIsoOfEq w).inv.app G).left := by
  rw [pullbackGrpIso, Iso.symm_hom, Iso.app_inv,
    Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]

private theorem pullbackGrpIso_hom_left_pbFst :
    (pullbackGrpIso G f a b w).hom.hom.hom.left ≫ pbFst _ _ =
      Limits.pullback.mapSnd G.hom a b (Spec.map f) w := by
  apply pullback.hom_ext
  -- the iterated base change is identified with a fibre product only up to unfolding `mapGrp`
  · refine Eq.trans ?_ (Limits.pullback.mapSnd_fst G.hom a b (Spec.map f) w).symm
    erw [Category.assoc, pbFst, pullbackGrpIso_hom_left]
    exact Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ G
  · refine Eq.trans ?_ (Limits.pullback.mapSnd_snd G.hom a b (Spec.map f) w).symm
    erw [Category.assoc, pbFst, pullback.condition, pullbackGrpIso_hom_left]
    exact Over.pullbackCompIsoOfEq_inv_app_left_snd_assoc _ G _

/-- The isomorphism of Hopf spectra underlying `pullbackBialgEquiv`. -/
private noncomputable def pullbackHopfSpecIso
    [IsAffine (Limits.pullback G.hom a)] [IsAffine (Limits.pullback G.hom b)] :
    letI := f.hom.toAlgebra
    (hopfSpec S).obj
        (op (CommHopfAlgCat.of S Γ(Limits.pullback G.hom b, ⊤))) ≅
      (hopfSpec S).obj
        (op (TauCeti.CommHopfAlgCat.baseChange (K := S)
          (CommHopfAlgCat.of R Γ(Limits.pullback G.hom a, ⊤)))) :=
  -- the base changes of `G` are written through `Functor.mapGrp`, as in `pullbackGrpIso`
  (CommRingCat.globalSectionsSpecIso S (Limits.pullback G.hom b)).symm
      (X := (Over.pullback b).mapGrp.obj (Grp.mk G)) ≪≫
    pullbackGrpIso G f a b w ≪≫
    (Over.pullback (Spec.map f)).mapGrp.mapIso
      (X := (Over.pullback a).mapGrp.obj (Grp.mk G))
      (CommRingCat.globalSectionsSpecIso R (Limits.pullback G.hom a)) ≪≫
    hopfSpecBaseChangeGrpIso' f
      (CommHopfAlgCat.of R Γ(Limits.pullback G.hom a, ⊤))

private theorem pullbackHopfSpecIso_hom_left_includeRight
    [IsAffine (Limits.pullback G.hom a)] [IsAffine (Limits.pullback G.hom b)] :
    (pullbackHopfSpecIso G f a b w).hom.hom.hom.left ≫
      specIncludeRight f
        (CommHopfAlgCat.of R Γ(Limits.pullback G.hom a, ⊤)) =
      (CommRingCat.globalSectionsSpecIso S
          (Limits.pullback G.hom b)).inv.hom.hom.left ≫
        Limits.pullback.mapSnd G.hom a b (Spec.map f) w ≫
          (CommRingCat.globalSectionsSpecIso R
            (Limits.pullback G.hom a)).hom.hom.hom.left := by
  rw [specIncludeRight_eq]
  simp only [pullbackHopfSpecIso, Iso.trans_hom, Grp.comp', Mon.comp_hom', Over.comp_left,
    Category.assoc]
  -- base change of `globalSectionsSpecIso` commutes with the first projections
  have hfst : ((Over.pullback (Spec.map f)).mapGrp.mapIso
      (X := (Over.pullback a).mapGrp.obj (Grp.mk G))
      (CommRingCat.globalSectionsSpecIso R
        (Limits.pullback G.hom a))).hom.hom.hom.left ≫ pbFst _ _ =
        pbFst _ _ ≫ (CommRingCat.globalSectionsSpecIso R
          (Limits.pullback G.hom a)).hom.hom.hom.left :=
    pullback.lift_fst _ _ _
  -- the composite of the base-change isomorphism with its inverse cancels
  have hinv : (hopfSpecBaseChangeGrpIso' f
      (CommHopfAlgCat.of R Γ(Limits.pullback G.hom a, ⊤))).hom.hom.hom.left ≫
        (hopfSpecBaseChangeGrpIso' f
          (CommHopfAlgCat.of R Γ(Limits.pullback G.hom a, ⊤))).inv.hom.hom.left ≫
          pbFst _ _ = pbFst _ _ :=
    Over.hom_left_inv_left_assoc ((Grp.forget _).mapIso _) _
  rw [hinv, hfst]
  -- the sides differ only in how the implicit objects are written, `Grp.mk G` against its
  -- structure-eta expansion, which blocks rewriting with `pullbackGrpIso_hom_left_pbFst`
  exact congrArg (_ ≫ ·) ((reassoc_of% pullbackGrpIso_hom_left_pbFst G f a b w) _)

/-- Coordinate Hopf algebras commute with base change in a commutative triangle
`Spec S ⟶ Spec R ⟶ X`: scalar extension from `R` to `S` of the functions on `G ×_X Spec R`
is the coordinate bialgebra of `G ×_X Spec S`. -/
noncomputable def pullbackBialgEquiv
    [IsAffine (Limits.pullback G.hom a)] [IsAffine (Limits.pullback G.hom b)] :
    letI := f.hom.toAlgebra
    S ⊗[R] Γ(Limits.pullback G.hom a, ⊤) ≃ₐc[S]
      Γ(Limits.pullback G.hom b, ⊤) :=
  letI := f.hom.toAlgebra
  CommHopfAlgCat.ofIso (hopfSpec.fullyFaithful.preimageIso (pullbackHopfSpecIso G f a b w)).unop

private theorem SpecMap_pullbackBialgEquiv
    [IsAffine (Limits.pullback G.hom a)] [IsAffine (Limits.pullback G.hom b)] :
    letI := f.hom.toAlgebra
    Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (pullbackBialgEquiv G f a b w))) =
      (pullbackHopfSpecIso G f a b w).hom.hom.hom.left := by
  let := f.hom.toAlgebra
  have h₁ := TauCeti.hopfSpec_map_hom_hom_left
    (hopfSpec.fullyFaithful.preimageIso (pullbackHopfSpecIso G f a b w)).unop.hom
  rw [Iso.unop_hom, Quiver.Hom.op_unop, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage] at h₁
  exact h₁.symm

/-- The coordinate base-change comparison sends `1 ⊗ x` to the pullback of `x` along the
canonical morphism `G ×_X Spec S ⟶ G ×_X Spec R`. -/
@[simp]
theorem pullbackBialgEquiv_one_tmul
    [IsAffine (Limits.pullback G.hom a)] [IsAffine (Limits.pullback G.hom b)]
    (x : Γ(Limits.pullback G.hom a, ⊤)) :
    letI := f.hom.toAlgebra
    pullbackBialgEquiv G f a b w (1 ⊗ₜ x) =
      (Limits.pullback.mapSnd G.hom a b (Spec.map f) w).appTop x := by
  let := f.hom.toAlgebra
  -- Compare the maps of coordinate rings after applying `Spec`.
  have key : Spec.map (CommRingCat.ofHom
      ((RingHomClass.toRingHom (pullbackBialgEquiv G f a b w)).comp
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
          Γ(Limits.pullback G.hom a, ⊤) →ₐ[R]
            S ⊗[R] Γ(Limits.pullback G.hom a, ⊤))))) =
      Spec.map (Limits.pullback.mapSnd G.hom a b (Spec.map f) w).appTop := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    have h₁ : (Limits.pullback G.hom b).isoSpec.inv ≫
        Limits.pullback.mapSnd G.hom a b (Spec.map f) w ≫
        (Limits.pullback G.hom a).isoSpec.hom =
          Spec.map (Limits.pullback.mapSnd G.hom a b (Spec.map f) w).appTop := by
      rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
    have h₂ : (CommRingCat.globalSectionsSpecIso S
          (Limits.pullback G.hom b)).inv.hom.hom.left ≫
          Limits.pullback.mapSnd G.hom a b (Spec.map f) w ≫ (CommRingCat.globalSectionsSpecIso R
          (Limits.pullback G.hom a)).hom.hom.hom.left =
        (Limits.pullback G.hom b).isoSpec.inv ≫
          Limits.pullback.mapSnd G.hom a b (Spec.map f) w ≫
            (Limits.pullback G.hom a).isoSpec.hom := by
      -- The Hopf spectrum is a spectrum only after unfolding `hopfSpec`.
      erw [CommRingCat.globalSectionsSpecIso_inv_left, CommRingCat.globalSectionsSpecIso_hom_left]
      rfl
    exact ((congrArg (· ≫ _) (SpecMap_pullbackBialgEquiv G f a b w)).trans
      (pullbackHopfSpecIso_hom_left_includeRight G f a b w)).trans (h₂.trans h₁)
  exact ConcreteCategory.congr_hom (Spec.map_injective key) x

section Comp

open scoped CategoryTheory.Obj

variable {Y : Scheme.{u}} (g : Y ⟶ X) (c : Spec S ⟶ Y)
  [IsAffine (Limits.pullback G.hom (c ≫ g))]
  [IsAffine (Limits.pullback ((Over.pullback g).obj G).hom c)]

/-- **Coordinate Hopf algebras of an iterated base change.** For a group scheme `G` over `X` and
morphisms `c : Spec S ⟶ Y` and `g : Y ⟶ X`, the coordinate bialgebra of `G ×_X Spec S`, along
`c ≫ g`, is that of `(G ×_X Y) ×_Y Spec S`. It is pullback of functions along the canonical
isomorphism of fibre products (`CategoryTheory.Over.pullbackCompBialgEquiv_apply`). -/
noncomputable def pullbackCompBialgEquiv :
    Γ(Limits.pullback G.hom (c ≫ g), ⊤) ≃ₐc[S]
      Γ(Limits.pullback ((Over.pullback g).obj G).hom c, ⊤) :=
  CommRingCat.globalSectionsBialgEquivOfIso S
    ((Over.mapGrpPullbackCompOfEq c (a := g) rfl).app (Grp.mk G))

/-- `CategoryTheory.Over.pullbackCompBialgEquiv` is pullback of functions along the canonical
isomorphism `(G ×_X Y) ×_Y Spec S ≅ G ×_X Spec S`. -/
theorem pullbackCompBialgEquiv_apply (x : Γ(Limits.pullback G.hom (c ≫ g), ⊤)) :
    pullbackCompBialgEquiv G g c x = (pullbackLeftPullbackSndIso G.hom g c).hom.appTop x := by
  refine (CommRingCat.globalSectionsBialgEquivOfIso_apply S
    (G := Limits.pullback ((Over.pullback g).obj G).hom c) (G' := Limits.pullback G.hom (c ≫ g))
    ((Over.mapGrpPullbackCompOfEq c (a := g) rfl).app (Grp.mk G)) x).trans ?_
  -- the comparison of group schemes is the canonical isomorphism of fibre products
  have h : ((Over.mapGrpPullbackCompOfEq c (a := g) rfl).app (Grp.mk G)).hom.hom.hom.left =
      (pullbackLeftPullbackSndIso G.hom g c).hom := by
    rw [Iso.app_hom, mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app]
    apply Limits.pullback.hom_ext
    · exact (pullbackCompIsoOfEq_hom_app_left_fst rfl G).trans
        (pullbackLeftPullbackSndIso_hom_fst _ _ _).symm
    · exact (pullbackCompIsoOfEq_hom_app_left_snd rfl G).trans
        (pullbackLeftPullbackSndIso_hom_snd _ _ _).symm
  rw [h]
  -- the two sides agree up to the implicit presentation of the schemes as objects over `Spec S`
  rfl

end Comp

end CategoryTheory.Over
