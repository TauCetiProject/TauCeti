/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Quasicoherent
import TauCeti.AlgebraicGeometry.AffineGroupScheme.GlobalSections
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Coordinate Hopf algebras of a group scheme over the affine opens of its base

Let `π : G ⟶ X` be a group scheme over an arbitrary scheme `X` whose structure morphism is affine.
For an affine open `U` of `X`, the base change `G_U = G ×_X Spec Γ(X, U)` along
`Spec Γ(X, U) ⟶ X` is an affine group scheme over `Spec Γ(X, U)`, so its ring of global functions
`Γ(G_U, ⊤)` is a commutative Hopf algebra over `Γ(X, U)` (Mathlib's Hopf structure on the global
sections of an affine group scheme). This file identifies these Hopf algebras with the sections of
the function algebra `π_* 𝒪_G` and proves that they are compatible with restriction, which is the
input needed to cut out Hopf-ideal loci in Grassmannians of `π_* 𝒪_G` over a general base.

* As a `Γ(X, U)`-module, `Γ(G_U, ⊤)` is the module of sections of `π_* 𝒪_G` over `U`
  (`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`): the projection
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

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)

/-- The base change `Y ×_X Spec Γ(X, U)` of `f : Y ⟶ X` to an affine open `U` lies over
`Spec Γ(X, U)` through the second projection. -/
noncomputable instance overSpecPullbackFromSpec :
    (pullback f hU.fromSpec).Over (Spec Γ(X, U)) :=
  ⟨pullback.snd f hU.fromSpec⟩

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` is an open immersion, as a base change of
`Spec Γ(X, U) ⟶ X`. -/
instance isOpenImmersion_pullbackFst_fromSpec : IsOpenImmersion (pullback.fst f hU.fromSpec) :=
  have := hU.isOpenImmersion_fromSpec
  inferInstance

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` lands in `f⁻¹ U`. -/
theorem preimage_pullbackFst_fromSpec_eq_top :
    pullback.fst f hU.fromSpec ⁻¹ᵁ f ⁻¹ᵁ U = ⊤ := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
    hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` is an open immersion onto `f⁻¹ U`. -/
theorem opensRange_pullbackFst_fromSpec :
    (pullback.fst f hU.fromSpec).opensRange = f ⁻¹ᵁ U := by
  have := hU.isOpenImmersion_fromSpec
  rw [Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec]

/-- Pullback along the projection `Y ×_X Spec Γ(X, U) ⟶ Y` identifies the functions on `f⁻¹ U`
with the global functions on `Y ×_X Spec Γ(X, U)`. -/
instance isIso_pullbackFst_fromSpec_appLE :
    IsIso ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
      (preimage_pullbackFst_fromSpec_eq_top f hU).ge) := by
  rw [Scheme.Hom.appLE]
  have := (pullback.fst f hU.fromSpec).isIso_app (f ⁻¹ᵁ U)
    (opensRange_pullbackFst_fromSpec f hU).ge
  have : IsIso (homOfLE (preimage_pullbackFst_fromSpec_eq_top f hU).ge) :=
    ⟨homOfLE (preimage_pullbackFst_fromSpec_eq_top f hU).le, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  infer_instance

/-- Equal morphisms have equal `Scheme.Hom.appLE`, whatever the proofs of the inclusions. -/
private theorem appLE_eq_of_eq {A B : Scheme.{u}} {g g' : A ⟶ B} (hg : g = g') {W : B.Opens}
    {W' : A.Opens} (e : W' ≤ g ⁻¹ᵁ W) (e' : W' ≤ g' ⁻¹ᵁ W) :
    g.appLE W W' e = g'.appLE W W' e' := by
  subst hg; rfl

/-- On sections over `U`, the projection `Y ×_X Spec Γ(X, U) ⟶ Y` composed with `f` is the
canonical map `Γ(X, U) ≅ Γ(Spec Γ(X, U), ⊤)` followed by the second projection. -/
private theorem app_pullbackFst_appLE :
    f.app U ≫ (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (pullback.snd f hU.fromSpec).appTop := by
  refine (Scheme.Hom.comp_appLE _ _ _ _ _).symm.trans ?_
  refine (appLE_eq_of_eq pullback.condition _ (by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top])).trans ?_
  refine (Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤ hU.fromSpec_preimage_self.ge le_top).symm.trans ?_
  rw [hU.fromSpec_appLE_self, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

variable [IsAffineHom f]

/-- The `Γ(X, U)`-algebra structure of `Γ(Y ×_X Spec Γ(X, U), ⊤)` is the second projection on
global sections. -/
theorem algebraMap_pullbackFromSpec (r : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) r =
      (pullback.snd f hU.fromSpec).appTop ((Scheme.ΓSpecIso Γ(X, U)).inv r) := by
  have h : (pullback f hU.fromSpec).isoSpec.inv ≫ pullback.snd f hU.fromSpec =
      Spec.map ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ (pullback.snd f hU.fromSpec).appTop) := by
    rw [← IsAffineOpen.fromSpec_top, IsAffineOpen.fromSpec_comp_eq_SpecMap, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    rfl
  -- Mathlib defines the algebra structure of the global sections of an affine scheme over
  -- `Spec R` as the preimage under `Spec` of its structure morphism.
  have h' : algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) =
      (Spec.fullyFaithful.preimage
        ((pullback f hU.fromSpec).isoSpec.inv ≫ pullback.snd f hU.fromSpec)).unop.hom :=
    rfl
  rw [h', h, Spec.map_injective (Spec.map_preimage_unop _)]
  rfl

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` carries `f^♯ r` to `r`, for `r ∈ Γ(X, U)`. -/
private theorem pullbackFst_appLE_app (r : Γ(X, U)) :
    (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge (f.app U r) =
      algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) r := by
  rw [algebraMap_pullbackFromSpec, ← CommRingCat.comp_apply, app_pullbackFst_appLE,
    CommRingCat.comp_apply]

/-- **Sections of the function algebra over an affine open.** For an affine morphism `f : Y ⟶ X`
and an affine open `U` of `X`, the sections of `f_* 𝒪_Y` over `U`, that is the functions on
`f⁻¹ U`, are the global functions on the base change `Y ×_X Spec Γ(X, U)`, as `Γ(X, U)`-modules.
The map is pullback along the projection, an open immersion onto `f⁻¹ U`. -/
noncomputable def pushforwardSectionsLinearEquiv :
    Γ(f.pushforwardStructureAlgebra.X, U) ≃ₗ[Γ(X, U)] Γ(pullback f hU.fromSpec, ⊤) :=
  LinearEquiv.ofBijective (M := Γ(f.pushforwardStructureAlgebra.X, U))
    { toFun s := (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge s
      map_add' := map_add _
      map_smul' r s := by
        have key := map_mul ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
          (preimage_pullbackFst_fromSpec_eq_top f hU).ge).hom (f.app U r) s
        rw [pullbackFst_appLE_app, ← Algebra.smul_def] at key
        -- `r` acts on `Γ(f_* 𝒪_Y, U) = Γ(Y, f⁻¹ U)` by multiplication with `f^♯ r`
        exact key }
    (ConcreteCategory.bijective_of_isIso ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge))

/-- `AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv` is pullback of functions along the
projection `Y ×_X Spec Γ(X, U) ⟶ Y`. -/
theorem pushforwardSectionsLinearEquiv_apply (s : Γ(f.pushforwardStructureAlgebra.X, U)) :
    f.pushforwardSectionsLinearEquiv hU s = (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
      (preimage_pullbackFst_fromSpec_eq_top f hU).ge s := (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Over

variable {X : Scheme.{u}} (G : Over X) [GrpObj G] {U : X.Opens} (hU : IsAffineOpen U)

open scoped CategoryTheory.Obj in
/-- The base change `G ×_X Spec Γ(X, U)` of a group scheme `G` over `X` to an affine open `U` is a
group scheme over `Spec Γ(X, U)`. -/
noncomputable instance grpObjAsOverPullbackFromSpec :
    GrpObj ((Limits.pullback G.hom hU.fromSpec).asOver (Spec Γ(X, U))) :=
  inferInstanceAs (GrpObj ((Over.pullback hU.fromSpec).obj G))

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

/-- Under `Spec (S ⊗[R] H) ≅ Spec H ×_{Spec R} Spec S`, the map `t ↦ 1 ⊗ t` is the first
projection. -/
private theorem specIncludeRight_eq :
    specIncludeRight f H = (hopfSpecBaseChangeGrpIso' f H).inv.hom.hom.left ≫ pbFst _ _ := by
  let := f.hom.toAlgebra
  have e : (hopfSpecBaseChangeGrpIso' f H).hom.hom.hom.left =
      (pullbackSymmetry _ _).hom ≫ (pullbackSpecIso R S H).hom :=
    TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_hom_hom_hom_left H
  have key : (hopfSpecBaseChangeGrpIso' f H).hom.hom.hom.left ≫ specIncludeRight f H =
      pbFst _ _ := by
    rw [e]
    -- the bundled and unbundled forms of `Spec (S ⊗[R] H)` agree only up to unfolding
    erw [Category.assoc, pullbackSpecIso_hom_snd, pullbackSymmetry_hom_comp_snd]
    rfl
  rw [← key, ← Category.assoc, ← Over.comp_left, ← Mon.comp_hom', ← Grp.comp', Iso.inv_hom_id]
  exact (Category.id_comp _).symm

end Generic

private theorem grp_hom_left_inv_left {S : Scheme.{u}} {A B : Grp (Over S)} (e : A ≅ B)
    {Z : Scheme.{u}} (g : A.X.left ⟶ Z) : e.hom.hom.hom.left ≫ e.inv.hom.hom.left ≫ g = g :=
  Over.hom_left_inv_left_assoc ((Grp.forget _).mapIso e) g

private theorem mapGrp_map_left_pbFst {S T : Scheme.{u}} (f : T ⟶ S) {A B : Grp (Over S)}
    (g : A ⟶ B) :
    ((Over.pullback f).mapGrp.map g).hom.hom.left ≫ pbFst f B = pbFst f A ≫ g.hom.hom.left := by
  simp only [pbFst, Functor.mapGrp_map_hom_hom, Over.pullback_map_left]
  exact pullback.lift_fst _ _ _

/-- The base change of `G` to an affine open `U` is the Hopf spectrum of its global functions. -/
private noncomputable def affineOpenGrpIso [IsAffineHom G.hom] :
    (Over.pullback hU.fromSpec).mapGrp.obj (Grp.mk G) ≅
      (hopfSpec Γ(X, U)).obj
        (op (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤))) :=
  CommRingCat.globalSectionsSpecIso Γ(X, U) (Limits.pullback G.hom hU.fromSpec)

private theorem affineOpenGrpIso_hom_left [IsAffineHom G.hom] :
    (affineOpenGrpIso G hU).hom.hom.hom.left = (Limits.pullback G.hom hU.fromSpec).isoSpec.hom :=
  CommRingCat.globalSectionsSpecIso_hom_left _ _

private theorem affineOpenGrpIso_inv_left [IsAffineHom G.hom] :
    (affineOpenGrpIso G hU).inv.hom.hom.left = (Limits.pullback G.hom hU.fromSpec).isoSpec.inv :=
  CommRingCat.globalSectionsSpecIso_inv_left _ _

variable {V : X.Opens} (hV : IsAffineOpen V) (h : V ≤ U)

/-- The base change of `G` to `V` is the base change to `U` followed by base change along
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
private noncomputable def restrictGrpIso :
    (Over.pullback hV.fromSpec).mapGrp.obj (Grp.mk G) ≅
      (Over.pullback (Spec.map (X.presheaf.map (homOfLE h).op))).mapGrp.obj
        ((Over.pullback hU.fromSpec).mapGrp.obj (Grp.mk G)) :=
  ((Functor.mapGrpNatIso
      (Over.pullbackCompIsoOfEq (hU.map_fromSpec hV (homOfLE h).op))).app (Grp.mk G)).symm ≪≫
    Functor.mapGrpCompIso.app (Grp.mk G)

private theorem restrictGrpIso_hom_left :
    (restrictGrpIso G hU hV h).hom.hom.hom.left =
      ((Over.pullbackCompIsoOfEq (hU.map_fromSpec hV (homOfLE h).op)).inv.app G).left := by
  simp only [restrictGrpIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Grp.comp', Mon.comp_hom',
    Functor.mapGrpNatIso_inv_app_hom_hom]
  exact Category.comp_id _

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
  (affineOpenGrpIso G hV).symm ≪≫ restrictGrpIso G hU hV h ≪≫
    (Over.pullback (Spec.map (X.presheaf.map (homOfLE h).op))).mapGrp.mapIso
      (affineOpenGrpIso G hU) ≪≫
    hopfSpecBaseChangeGrpIso' (X.presheaf.map (homOfLE h).op)
      (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤))

private theorem restrictHopfSpecIso_hom_left_includeRight [IsAffineHom G.hom] :
    (restrictHopfSpecIso G hU hV h).hom.hom.hom.left ≫
      specIncludeRight (X.presheaf.map (homOfLE h).op)
        (CommHopfAlgCat.of Γ(X, U) Γ(Limits.pullback G.hom hU.fromSpec, ⊤)) =
      (affineOpenGrpIso G hV).inv.hom.hom.left ≫ restrictHom G hU hV h ≫
        (affineOpenGrpIso G hU).hom.hom.hom.left := by
  rw [specIncludeRight_eq]
  simp only [restrictHopfSpecIso, Iso.trans_hom, Iso.symm_hom, Grp.comp', Mon.comp_hom',
    Over.comp_left, Category.assoc, Functor.mapIso_hom]
  rw [grp_hom_left_inv_left, mapGrp_map_left_pbFst,
    ← Category.assoc (restrictGrpIso G hU hV h).hom.hom.hom.left, restrictGrpIso_hom_left_pbFst]
  rfl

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
    have h₂ : (affineOpenGrpIso G hV).inv.hom.hom.left ≫ restrictHom G hU hV h ≫
        (affineOpenGrpIso G hU).hom.hom.hom.left = (Limits.pullback G.hom hV.fromSpec).isoSpec.inv ≫
          restrictHom G hU hV h ≫ (Limits.pullback G.hom hU.fromSpec).isoSpec.hom := by
      -- the Hopf spectrum of `Γ(G_U, ⊤)` is `Spec Γ(G_U, ⊤)` only up to unfolding `hopfSpec`
      erw [affineOpenGrpIso_inv_left, affineOpenGrpIso_hom_left]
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
      (Scheme.Hom.preimage_pullbackFst_fromSpec_eq_top G.hom hU).ge ≫
        (restrictHom G hU hV h).appTop =
      G.left.presheaf.map (homOfLE (G.hom.preimage_mono h)).op ≫
        (pullback.fst G.hom hV.fromSpec).appLE (G.hom ⁻¹ᵁ V) ⊤
          (Scheme.Hom.preimage_pullbackFst_fromSpec_eq_top G.hom hV).ge := by
    have e : (restrictHom G hU hV h).appTop =
        (restrictHom G hU hV h).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [Scheme.Hom.map_appLE, e, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_eq_of_eq hfst _ _
  rw [affineOpenRestrictBialgEquiv_one_tmul, Scheme.Hom.pushforwardSectionsLinearEquiv_apply,
    Scheme.Hom.pushforwardSectionsLinearEquiv_apply]
  exact ConcreteCategory.congr_hom key s

end CategoryTheory.Over
