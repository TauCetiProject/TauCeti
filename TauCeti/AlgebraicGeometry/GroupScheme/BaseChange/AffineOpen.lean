/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Sections
import TauCeti.AlgebraicGeometry.AffineGroupScheme.GlobalSections
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Coordinate Hopf algebras of a group scheme over the affine opens of its base

Let `π : G ⟶ X` be a group scheme over an arbitrary scheme `X` whose structure morphism is affine.
For an affine open `U` of `X`, the base change `G_U = G ×_X Spec Γ(X, U)` along
`Spec Γ(X, U) ⟶ X` is an affine group scheme over `Spec Γ(X, U)`, so its ring of global functions
`Γ(G_U, ⊤)` is a commutative Hopf algebra over `Γ(X, U)` (Mathlib's Hopf structure on the global
sections of an affine group scheme). This file proves that these Hopf algebras are compatible with
restriction, through their identification with the sections of the function algebra `π_* 𝒪_G`,
which is the input needed to cut out Hopf-ideal loci in Grassmannians of `π_* 𝒪_G` over a general
base.

* As a `Γ(X, U)`-module, `Γ(G_U, ⊤)` is the module of sections of `π_* 𝒪_G` over `U`
  (`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`, from
  `TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Sections`): the projection
  `G_U ⟶ G` is an open immersion onto `π⁻¹ U`, and `Γ(π_* 𝒪_G, U) = Γ(G, π⁻¹ U)`.
* For affine opens `V ≤ U`, the base change of `G_U` along `Spec Γ(X, V) ⟶ Spec Γ(X, U)` is
  `G_V`, as group schemes over `Spec Γ(X, V)`. Since base change of a Hopf spectrum is the
  Hopf spectrum of the scalar extension
  (`TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso`) and `Spec` is fully faithful on Hopf
  algebras, this gives an isomorphism of bialgebras
  `Γ(X, V) ⊗[Γ(X, U)] Γ(G_U, ⊤) ≃ Γ(G_V, ⊤)`
  (`CategoryTheory.Over.affineOpenRestrictBialgEquiv`). It sends `1 ⊗ x` to the pullback of `x`
  along the canonical map `G_V ⟶ G_U`
  (`CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul`), so it extends the restriction
  of sections of `π_* 𝒪_G`
  (`CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv`).

No finiteness, flatness or commutativity of `G` is assumed.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1, for group schemes affine
  over a base and their Hopf algebras.
* J. S. Milne, *Algebraic Groups* (2017), Section 1.f, for base change of Hopf algebras.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped TensorProduct

universe u

namespace CategoryTheory.Over

variable {X : Scheme.{u}} (G : Over X) [GrpObj G] {U : X.Opens} (hU : IsAffineOpen U)

open scoped CategoryTheory.Obj in
/-- The base change `G ×_X Spec Γ(X, U)` of a group scheme `G` over `X` to an affine open `U` is a
group scheme over `Spec Γ(X, U)`. -/
noncomputable instance grpObjAsOverPullbackFromSpec :
    GrpObj ((Limits.pullback G.hom hU.fromSpec).asOver (Spec Γ(X, U))) :=
  inferInstanceAs (GrpObj ((Over.pullback hU.fromSpec).obj G))

/-- `CategoryTheory.Over.grpObjAsOverPullbackFromSpec` at an affine open given as an element of
`X.affineOpens`, so that instance search finds it in families indexed by affine opens. -/
noncomputable instance grpObjAsOverPullbackFromSpecAffineOpens (U : X.affineOpens) :
    GrpObj ((Limits.pullback G.hom U.property.fromSpec).asOver (Spec Γ(X, U.val))) :=
  grpObjAsOverPullbackFromSpec G U.property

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

variable {V : X.Opens} (hV : IsAffineOpen V) (h : V ≤ U)

/-- The base change of `G` to `V` is the base change to `U` followed by base change along
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
private noncomputable def restrictGrpIso :
    (Over.pullback hV.fromSpec).mapGrp.obj (Grp.mk G) ≅
      (Over.pullback (Spec.map (X.presheaf.map (homOfLE h).op))).mapGrp.obj
        ((Over.pullback hU.fromSpec).mapGrp.obj (Grp.mk G)) :=
  ((Over.mapGrpPullbackCompOfEq (Spec.map (X.presheaf.map (homOfLE h).op))
    (hU.map_fromSpec hV (homOfLE h).op)).app (Grp.mk G)).symm

private theorem restrictGrpIso_hom_left :
    (restrictGrpIso G hU hV h).hom.hom.hom.left =
      ((Over.pullbackCompIsoOfEq (hU.map_fromSpec hV (homOfLE h).op)).inv.app G).left := by
  rw [restrictGrpIso, Iso.symm_hom, Iso.app_inv,
    Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]

/-- The canonical morphism `G ×_X Spec Γ(X, V) ⟶ G ×_X Spec Γ(X, U)` over the restriction
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
private noncomputable abbrev restrictHom :
    Limits.pullback G.hom hV.fromSpec ⟶ Limits.pullback G.hom hU.fromSpec :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (X.presheaf.map (homOfLE h).op)) (𝟙 _) (by simp)
    (by rw [Category.comp_id, hU.map_fromSpec])

private theorem restrictGrpIso_hom_left_pbFst :
    (restrictGrpIso G hU hV h).hom.hom.hom.left ≫ pbFst _ _ = restrictHom G hU hV h := by
  apply pullback.hom_ext
  -- the iterated base change is identified with a fibre product only up to unfolding `mapGrp`
  · erw [pullback.lift_fst, Category.comp_id, Category.assoc, pbFst, restrictGrpIso_hom_left]
    exact Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ G
  · erw [pullback.lift_snd, Category.assoc, pbFst, pullback.condition, restrictGrpIso_hom_left]
    exact Over.pullbackCompIsoOfEq_inv_app_left_snd_assoc _ G _

/-- The isomorphism of Hopf spectra underlying `affineOpenRestrictBialgEquiv`. -/
private noncomputable def restrictHopfSpecIso [IsAffineHom G.hom] :
    letI := Scheme.restrictionAlgebra h
    (hopfSpec Γ(X, V)).obj
        (op (CommHopfAlgCat.of Γ(X, V) Γ(Limits.pullback G.hom hV.fromSpec, ⊤))) ≅
      (hopfSpec Γ(X, V)).obj
        (op (TauCeti.CommHopfAlgCat.baseChange (K := Γ(X, V))
          (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤)))) :=
  -- the base changes of `G` are written through `Functor.mapGrp`, as in `restrictGrpIso`
  (CommRingCat.globalSectionsSpecIso Γ(X, V) (Limits.pullback G.hom hV.fromSpec)).symm
      (X := (Over.pullback hV.fromSpec).mapGrp.obj (Grp.mk G)) ≪≫
    restrictGrpIso G hU hV h ≪≫
    (Over.pullback (Spec.map (X.presheaf.map (homOfLE h).op))).mapGrp.mapIso
      (X := (Over.pullback hU.fromSpec).mapGrp.obj (Grp.mk G))
      (CommRingCat.globalSectionsSpecIso Γ(X, U) (Limits.pullback G.hom hU.fromSpec)) ≪≫
    hopfSpecBaseChangeGrpIso' (X.presheaf.map (homOfLE h).op)
      (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤))

private theorem restrictHopfSpecIso_hom_left_includeRight [IsAffineHom G.hom] :
    (restrictHopfSpecIso G hU hV h).hom.hom.hom.left ≫
      specIncludeRight (X.presheaf.map (homOfLE h).op)
        (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤)) =
      (CommRingCat.globalSectionsSpecIso Γ(X, V)
          (Limits.pullback G.hom hV.fromSpec)).inv.hom.hom.left ≫ restrictHom G hU hV h ≫
        (CommRingCat.globalSectionsSpecIso Γ(X, U)
          (Limits.pullback G.hom hU.fromSpec)).hom.hom.hom.left := by
  rw [specIncludeRight_eq]
  simp only [restrictHopfSpecIso, Iso.trans_hom, Grp.comp', Mon.comp_hom', Over.comp_left,
    Category.assoc]
  -- base change of `globalSectionsSpecIso` commutes with the first projections
  have hfst : ((Over.pullback (Spec.map (X.presheaf.map (homOfLE h).op))).mapGrp.mapIso
      (X := (Over.pullback hU.fromSpec).mapGrp.obj (Grp.mk G))
      (CommRingCat.globalSectionsSpecIso Γ(X, U)
        (Limits.pullback G.hom hU.fromSpec))).hom.hom.hom.left ≫ pbFst _ _ =
        pbFst _ _ ≫ (CommRingCat.globalSectionsSpecIso Γ(X, U)
          (Limits.pullback G.hom hU.fromSpec)).hom.hom.hom.left :=
    pullback.lift_fst _ _ _
  -- the composite of the base-change isomorphism with its inverse cancels
  have hinv : (hopfSpecBaseChangeGrpIso' (X.presheaf.map (homOfLE h).op)
      (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤))).hom.hom.hom.left ≫
        (hopfSpecBaseChangeGrpIso' (X.presheaf.map (homOfLE h).op)
          (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤))).inv.hom.hom.left ≫
          pbFst _ _ = pbFst _ _ :=
    Over.hom_left_inv_left_assoc ((Grp.forget _).mapIso _) _
  rw [hinv, hfst]
  -- the sides differ only in how the implicit objects are written, `Grp.mk G` against its
  -- structure-eta expansion, which blocks rewriting with `restrictGrpIso_hom_left_pbFst`
  exact congrArg (_ ≫ ·) ((reassoc_of% restrictGrpIso_hom_left_pbFst G hU hV h) _)

/-- **Restriction of coordinate Hopf algebras.** For affine opens `V ≤ U` of `X`, the coordinate
Hopf algebra of the base change of `G` to `V` is the scalar extension of the one over `U`:
`Γ(X, V) ⊗[Γ(X, U)] Γ(G ×_X Spec Γ(X, U), ⊤) ≃ Γ(G ×_X Spec Γ(X, V), ⊤)` as bialgebras over
`Γ(X, V)`. It is obtained from the isomorphism of group schemes over `Spec Γ(X, V)` between the
two base changes, and it extends the restriction of sections of `π_* 𝒪_G`
(`CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv`). -/
noncomputable def affineOpenRestrictBialgEquiv [IsAffineHom G.hom] :
    letI := Scheme.restrictionAlgebra h
    Γ(X, V) ⊗[Γ(X, U)] Γ(Limits.pullback G.hom hU.fromSpec, ⊤) ≃ₐc[Γ(X, V)]
      Γ(Limits.pullback G.hom hV.fromSpec, ⊤) :=
  letI := Scheme.restrictionAlgebra h
  CommHopfAlgCat.ofIso (hopfSpec.fullyFaithful.preimageIso (restrictHopfSpecIso G hU hV h)).unop

private theorem SpecMap_affineOpenRestrictBialgEquiv [IsAffineHom G.hom] :
    letI := Scheme.restrictionAlgebra h
    Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (affineOpenRestrictBialgEquiv G hU hV h))) =
      (restrictHopfSpecIso G hU hV h).hom.hom.hom.left := by
  let := Scheme.restrictionAlgebra h
  have h₁ := TauCeti.hopfSpec_map_hom_hom_left
    (hopfSpec.fullyFaithful.preimageIso (restrictHopfSpecIso G hU hV h)).unop.hom
  rw [Iso.unop_hom, Quiver.Hom.op_unop, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage] at h₁
  exact h₁.symm

/-- `affineOpenRestrictBialgEquiv` sends `1 ⊗ x` to the pullback of `x` along the canonical map
`G ×_X Spec Γ(X, V) ⟶ G ×_X Spec Γ(X, U)`. -/
@[simp]
theorem affineOpenRestrictBialgEquiv_one_tmul [IsAffineHom G.hom]
    (x : Γ(Limits.pullback G.hom hU.fromSpec, ⊤)) :
    letI := Scheme.restrictionAlgebra h
    affineOpenRestrictBialgEquiv G hU hV h (1 ⊗ₜ x) =
      (pullback.map _ _ _ _ (𝟙 _) (Spec.map (X.presheaf.map (homOfLE h).op)) (𝟙 _) (by simp)
        (by rw [Category.comp_id, hU.map_fromSpec])).appTop x := by
  let := Scheme.restrictionAlgebra h
  -- compare the two ring maps `Γ(G_U, ⊤) ⟶ Γ(G_V, ⊤)` after applying `Spec`
  have key : Spec.map (CommRingCat.ofHom
      ((RingHomClass.toRingHom (affineOpenRestrictBialgEquiv G hU hV h)).comp
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
          Γ(Limits.pullback G.hom hU.fromSpec, ⊤) →ₐ[Γ(X, U)]
            Γ(X, V) ⊗[Γ(X, U)] Γ(Limits.pullback G.hom hU.fromSpec, ⊤))))) =
      Spec.map (restrictHom G hU hV h).appTop := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    have h₁ : (Limits.pullback G.hom hV.fromSpec).isoSpec.inv ≫ restrictHom G hU hV h ≫
        (Limits.pullback G.hom hU.fromSpec).isoSpec.hom =
          Spec.map (restrictHom G hU hV h).appTop := by
      rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
    have h₂ : (CommRingCat.globalSectionsSpecIso Γ(X, V)
          (Limits.pullback G.hom hV.fromSpec)).inv.hom.hom.left ≫ restrictHom G hU hV h ≫
        (CommRingCat.globalSectionsSpecIso Γ(X, U)
          (Limits.pullback G.hom hU.fromSpec)).hom.hom.hom.left =
        (Limits.pullback G.hom hV.fromSpec).isoSpec.inv ≫
          restrictHom G hU hV h ≫ (Limits.pullback G.hom hU.fromSpec).isoSpec.hom := by
      -- the Hopf spectrum of `Γ(G_U, ⊤)` is `Spec Γ(G_U, ⊤)` only up to unfolding `hopfSpec`
      erw [CommRingCat.globalSectionsSpecIso_inv_left, CommRingCat.globalSectionsSpecIso_hom_left]
      rfl
    exact ((congrArg (· ≫ _) (SpecMap_affineOpenRestrictBialgEquiv G hU hV h)).trans
      (restrictHopfSpecIso_hom_left_includeRight G hU hV h)).trans (h₂.trans h₁)
  exact ConcreteCategory.congr_hom (Spec.map_injective key) x

/-- **`affineOpenRestrictBialgEquiv` extends restriction of sections.** Through the
identifications of the sections of `π_* 𝒪_G` over `U` and `V` with the coordinate Hopf algebras
of the base changes of `G`, the bialgebra isomorphism
`Γ(X, V) ⊗[Γ(X, U)] Γ(G ×_X Spec Γ(X, U), ⊤) ≃ Γ(G ×_X Spec Γ(X, V), ⊤)` sends `1 ⊗ s` to the
restriction of `s`. -/
theorem affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv [IsAffineHom G.hom]
    (s : Γ(G.hom.pushforwardStructureAlgebra.X, U)) :
    letI := Scheme.restrictionAlgebra h
    affineOpenRestrictBialgEquiv G hU hV h (1 ⊗ₜ G.hom.pushforwardSectionsLinearEquiv hU s) =
      G.hom.pushforwardSectionsLinearEquiv hV
        (G.hom.pushforwardStructureAlgebra.X.presheaf.map (homOfLE h).op s) := by
  have hfst : restrictHom G hU hV h ≫ pullback.fst G.hom hU.fromSpec =
      pullback.fst G.hom hV.fromSpec := by
    simp
  have key : (pullback.fst G.hom hU.fromSpec).appLE (G.hom ⁻¹ᵁ U) ⊤
      (Scheme.Hom.isPullback_pullbackFst_fromSpec G.hom hU).toCommSq.top_le_preimage_preimage ≫
        (restrictHom G hU hV h).appTop =
      G.left.presheaf.map (homOfLE (G.hom.preimage_mono h)).op ≫
        (pullback.fst G.hom hV.fromSpec).appLE (G.hom ⁻¹ᵁ V) ⊤
          (Scheme.Hom.isPullback_pullbackFst_fromSpec G.hom
            hV).toCommSq.top_le_preimage_preimage := by
    have e : (restrictHom G hU hV h).appTop =
        (restrictHom G hU hV h).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
      simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.preimage_top]
    rw [Scheme.Hom.map_appLE, e, Scheme.Hom.appLE_comp_appLE]
    -- replace `restrictHom ≫ pullback.fst` by `pullback.fst`; the inclusion proof is carried along
    simp only [hfst]
  rw [affineOpenRestrictBialgEquiv_one_tmul, Scheme.Hom.pushforwardSectionsLinearEquiv_apply,
    Scheme.Hom.pushforwardSectionsLinearEquiv_apply]
  exact ConcreteCategory.congr_hom key s

end CategoryTheory.Over
