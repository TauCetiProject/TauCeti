/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.ClosedImmersion

/-!
# The incidence scheme of a morphism of quasi-coherent sheaves

Let `σ : E ⟶ F` be a morphism of modules on a scheme `X` with `F` quasi-coherent. The functional
`pointCosection` needs no more than this, while the incidence ideal sheaf and the results about it
also need `E` quasi-coherent. A morphism
`t : T ⟶ 𝕍(F) = Spec_X (Sym F)` over `X` is a linear functional `u : q^* F ⟶ 𝒪_T`, where
`q : T ⟶ X` is the structure morphism, and `σ` gives the linear functional `q^* σ ≫ u` on `q^* E`.
For the identity of `𝕍(F)` the zero scheme of this functional is the incidence scheme of `σ`. Its
`T`-points are the `u` with `q^* σ ≫ u = 0`, and it is `𝕍(coker σ)`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.pointCosection σ t`: the functional `q^* σ ≫ u`, with its
  base change `AlgebraicGeometry.Scheme.Modules.Hom.pointCosection_comp` along a morphism over `X`
  and its naturality `AlgebraicGeometry.Scheme.Modules.Hom.pointCosection_comp_relativeSpec_map`
  in `F`.
* `AlgebraicGeometry.Scheme.Modules.Hom.incidenceIdealSheaf σ`: the ideal sheaf of the incidence
  scheme.
* `AlgebraicGeometry.Scheme.Modules.Hom.existsUnique_lift_incidenceIdealSheaf_iff`: the points of
  the incidence scheme.
* `TauCeti.AlgebraicGeometry.ker_relativeSpec_map_symmetricAlgebra_left` and
  `TauCeti.AlgebraicGeometry.incidenceIso`: the incidence scheme is `𝕍(coker σ)`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_subschemeMap_incidenceIdealSheaf`: the incidence scheme
  commutes with base change.
* `AlgebraicGeometry.Scheme.Hom.comap_incidenceIdealSheaf_relativeSpecSymmetricAlgebraPullbackFst`:
  base change along `Y ⟶ X`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique II*, Définition 1.7.8 and
  Proposition 1.7.11(iv), for `𝕍(F)` and its base change.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  (5.1.1), for the case of a subbundle of a trivial bundle over a projective variety.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

/-- The scheme `Spec_X (Sym F)` over `X`. -/
local notation "𝕍(" F ")" => Functor.obj (MorphismProperty.Over.forget _ _ _)
  (Functor.obj (relativeSpec _) (op (Functor.obj (symmetricAlgebra _) F)))

/-- The morphism `Spec_X (Sym G) ⟶ Spec_X (Sym F)` over `X` induced by `η : F ⟶ G`. -/
local notation "𝕍₁(" η ")" => CategoryTheory.Functor.map (MorphismProperty.Over.forget _ _ _)
  (CategoryTheory.Functor.map (relativeSpec _)
    (Quiver.Hom.op (CategoryTheory.Functor.map (symmetricAlgebra _) η)))

variable {X : Scheme.{u}} {E : X.Modules} {F : QuasicoherentSheaf X}

namespace AlgebraicGeometry.Scheme.Modules.Hom

/-- The linear functional `q^* E ⟶ q^* F ⟶ 𝒪_T` given by a morphism `σ : E ⟶ F` and a morphism
`t : T ⟶ Spec_X (Sym F)` over `X`, where `q : T ⟶ X` is the structure morphism. -/
def pointCosection (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) {T : Over X} (t : T ⟶ 𝕍(F)) :
    (Scheme.Modules.pullback T.hom).obj E ⟶ 𝟙_ T.left.Modules :=
  -- The functional of `t` starts at the pullback of `F.obj`, which is
  -- `(QuasicoherentSheaf.toModules X).obj F` by definition.
  (Scheme.Modules.pullback T.hom).map σ ≫ relativeSpecSymmetricAlgebraPullbackHomEquiv F T t

/-- The functional of `σ` at `t` is the pullback of `σ` followed by the functional of `t`. -/
theorem pointCosection_def (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) {T : Over X}
    (t : T ⟶ 𝕍(F)) :
    σ.pointCosection t = (Scheme.Modules.pullback T.hom).map σ ≫
      relativeSpecSymmetricAlgebraPullbackHomEquiv F T t :=
  (rfl)

/-- The functional of the zero map vanishes at every point. -/
@[simp]
theorem pointCosection_zero {T : Over X} (t : T ⟶ 𝕍(F)) :
    pointCosection (0 : E ⟶ (QuasicoherentSheaf.toModules X).obj F) t = 0 := by
  rw [pointCosection_def, Functor.map_zero, zero_comp]

/-- The functional of `σ` at `g ≫ t` is the pullback along `g` of the functional at `t`. -/
theorem pointCosection_comp (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) {T' T : Over X}
    (g : T' ⟶ T) (t : T ⟶ 𝕍(F)) :
    σ.pointCosection (g ≫ t) =
      (Scheme.Modules.pullbackCongr (Over.w g)).inv.app E ≫
        (Scheme.Modules.pullbackComp g.left T.hom).inv.app E ≫
          (Scheme.Modules.pullback g.left).map (σ.pointCosection t) ≫
            (Scheme.Modules.pullbackObjUnitIso g.left).hom := by
  rw [pointCosection_def, pointCosection_def, relativeSpecSymmetricAlgebraPullbackHomEquiv_comp,
    Functor.map_comp, Category.assoc]
  -- Both squares are naturality in `σ`. By definition, its target
  -- `(QuasicoherentSheaf.toModules X).obj F` is `F.obj`, and the composite of the two pullback
  -- functors acts on `σ` one after the other (`Functor.comp_map`). `rw` sees neither.
  exact ((Scheme.Modules.pullbackCongr (Over.w g)).inv.naturality_assoc σ _).trans
    (congrArg _ ((Scheme.Modules.pullbackComp g.left T.hom).inv.naturality_assoc σ _))

/-- The **incidence ideal sheaf** of a morphism `σ : E ⟶ F` of quasi-coherent sheaves on `X`: the
ideal sheaf on `Spec_X (Sym F)` that is the image of the functional of `σ` at the identity. -/
def incidenceIdealSheaf [E.IsQuasicoherent] (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) :
    (𝕍(F)).left.IdealSheafData :=
  (σ.pointCosection (𝟙 𝕍(F))).imageIdealSheaf

/-- The incidence ideal sheaf is the image ideal of the functional of `σ` at the identity. -/
theorem incidenceIdealSheaf_def [E.IsQuasicoherent]
    (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) :
    σ.incidenceIdealSheaf = (σ.pointCosection (𝟙 𝕍(F))).imageIdealSheaf :=
  (rfl)

/-- The incidence scheme of the zero map `E ⟶ F` is the whole of `𝕍(F)`. -/
@[simp]
theorem incidenceIdealSheaf_zero [E.IsQuasicoherent] :
    incidenceIdealSheaf (0 : E ⟶ (QuasicoherentSheaf.toModules X).obj F) = ⊥ := by
  rw [incidenceIdealSheaf_def, imageIdealSheaf_eq_bot_iff, pointCosection_zero]

/-- The inverse image of the incidence ideal sheaf along a point `t` is the image ideal of the
functional of `σ` at `t`. -/
theorem comap_incidenceIdealSheaf [E.IsQuasicoherent]
    (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) {T : Over X}
    (t : T ⟶ 𝕍(F)) :
    σ.incidenceIdealSheaf.comap t.left = (σ.pointCosection t).imageIdealSheaf := by
  have h := pointCosection_comp σ t (𝟙 𝕍(F))
  rw [Category.comp_id] at h
  rw [incidenceIdealSheaf_def, ← imageIdealSheaf_pullback, h]
  -- The two functionals differ by the components at `E` of the inverses of `pullbackCongr` and
  -- `pullbackComp`. By definition these are the `hom` of `(pullbackCongr _).symm.app E` and of `e`
  -- (`Iso.app_hom`, `Iso.symm_hom`), and the composite of the two pullback functors has the value
  -- below (`Functor.comp_obj`).
  let e : (Scheme.Modules.pullback (t.left ≫ (𝕍(F)).hom)).obj E ≅
      (Scheme.Modules.pullback t.left).obj ((Scheme.Modules.pullback (𝕍(F)).hom).obj E) :=
    (Scheme.Modules.pullbackComp t.left (𝕍(F)).hom).symm.app E
  exact ((imageIdealSheaf_comp_iso _
    ((Scheme.Modules.pullbackCongr (Over.w t)).symm.app E)).trans
      (imageIdealSheaf_comp_iso _ e)).symm

/-- A point `g : T ⟶ Spec_X (Sym F)` lies in the incidence scheme of `σ` exactly when the
functional of `σ` at `g` vanishes. -/
theorem incidenceIdealSheaf_le_ker_iff [E.IsQuasicoherent]
    (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) {T : Over X}
    (g : T ⟶ 𝕍(F)) : σ.incidenceIdealSheaf ≤ g.left.ker ↔ σ.pointCosection g = 0 := by
  rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, comap_incidenceIdealSheaf,
    imageIdealSheaf_eq_bot_iff]

/-- **The universal property of the incidence scheme.** A point `g : T ⟶ Spec_X (Sym F)`, which is
a functional `u : q^* F ⟶ 𝒪_T`, factors, then uniquely, through the incidence scheme of `σ` exactly
when `q^* σ ≫ u = 0`. -/
theorem existsUnique_lift_incidenceIdealSheaf_iff [E.IsQuasicoherent]
    (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) {T : Over X}
    (g : T ⟶ 𝕍(F)) :
    (∃! h : T.left ⟶ σ.incidenceIdealSheaf.subscheme,
      h ≫ σ.incidenceIdealSheaf.subschemeι = g.left) ↔ σ.pointCosection g = 0 :=
  (Scheme.IdealSheafData.existsUnique_lift_iff_le_ker _ g.left).trans
    (incidenceIdealSheaf_le_ker_iff σ g)

/-- The functional of `σ` at the image in `Spec_X (Sym F)` of a point `t` of `Spec_X (Sym G)` is the
functional of `σ ≫ η` at `t`. -/
theorem pointCosection_comp_relativeSpec_map {G : QuasicoherentSheaf X}
    (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F) (η : F ⟶ G) {T : Over X} (t : T ⟶ 𝕍(G)) :
    σ.pointCosection (t ≫ 𝕍₁(η)) =
      pointCosection (σ ≫ (QuasicoherentSheaf.toModules X).map η) t := by
  rw [pointCosection_def, pointCosection_def,
    relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map]
  -- By definition, `(QuasicoherentSheaf.toModules X).map η` is `η.hom`, and
  -- `(QuasicoherentSheaf.toModules X).obj F` is `F.obj`. `rw` sees neither.
  exact (Functor.map_comp_assoc _ σ ((QuasicoherentSheaf.toModules X).map η) _).symm

end AlgebraicGeometry.Scheme.Modules.Hom

namespace TauCeti.AlgebraicGeometry

section Cokernel

variable {G : QuasicoherentSheaf X} {σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F} (η : F ⟶ G)

/-- A point of `Spec_X (Sym F)` at which the functional of `σ` vanishes comes from
`Spec_X (Sym G)`, if `G` is the cokernel of `σ`. -/
theorem exists_comp_relativeSpec_map_eq_of_pointCosection_eq_zero
    (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact) [Epi η.hom]
    {T : Over X} (t : T ⟶ 𝕍(F))
    (ht : σ.pointCosection t = 0) :
    ∃ t' : T ⟶ 𝕍(G), t' ≫ 𝕍₁(η) = t := by
  -- The second map of the short complex is `(QuasicoherentSheaf.toModules X).map η`, which is
  -- `η.hom` by definition. Epimorphisms in `X.Modules` are those in
  -- `SheafOfModules X.ringCatSheaf`, the category of `η.hom`, also by definition.
  have : Epi (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).g := ‹_›
  -- The pullback of `G` to `T` is the cokernel of the pullback of `σ`. The functional of `t`
  -- starts at the pullback of `F.obj`, which is `(QuasicoherentSheaf.toModules X).obj F` by
  -- definition.
  obtain ⟨v, hv⟩ := CokernelCofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ hσ.gIsCokernel (Scheme.Modules.pullback T.hom))
    (relativeSpecSymmetricAlgebraPullbackHomEquiv F T t)
    ((σ.pointCosection_def t).symm.trans ht)
  -- The point of the mapped cofork, where `v` starts, is the pullback of `G.obj` by definition.
  refine ⟨(relativeSpecSymmetricAlgebraPullbackHomEquiv G T).symm v,
    (relativeSpecSymmetricAlgebraPullbackHomEquiv F T).injective ?_⟩
  rw [relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map, Equiv.apply_symm_apply]
  -- By definition, the projection of the mapped cofork is the pullback of
  -- `(QuasicoherentSheaf.toModules X).map η`, which is `η.hom`.
  exact hv

variable [E.IsQuasicoherent]

/-- **The incidence scheme is `𝕍(coker σ)`.** Let `E ⟶ F ⟶ G ⟶ 0` be an exact sequence of
quasi-coherent modules on `X`, with first map `σ`. The incidence ideal sheaf of `σ` is the ideal
sheaf of the closed subscheme `Spec_X (Sym G)` of `Spec_X (Sym F)`. -/
theorem ker_relativeSpec_map_symmetricAlgebra_left
    (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact) [Epi η.hom] :
    (𝕍₁(η)).left.ker = σ.incidenceIdealSheaf := by
  refine Scheme.IdealSheafData.ker_eq_of_forall_le_ker_iff_exists_lift fun B _ _ a ↦ ?_
  -- By definition, the underlying scheme of `Over.mk _` is the source `Spec B` of `a`
  -- (`Over.mk_left`), and the underlying morphism of `g` is `a` (`Over.homMk_left`).
  let g : Over.mk (a ≫ (𝕍(F)).hom) ⟶ 𝕍(F) := Over.homMk a
  refine (σ.incidenceIdealSheaf_le_ker_iff g).trans
    ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := exists_comp_relativeSpec_map_eq_of_pointCosection_eq_zero η w hσ g h
    -- By definition, the underlying morphism of `b ≫ 𝕍₁(η)` is `b.left ≫ 𝕍₁(η).left`
    -- (`Over.comp_left`), and that of `g` is `a` (`Over.homMk_left`).
    exact ⟨b.left, congrArg Over.Hom.left hb⟩
  · -- The underlying morphisms of the two sides of `hg` are `a` and `b ≫ 𝕍₁(η).left` by definition
    -- (`Over.homMk_left`, `Over.comp_left`).
    have hg : g = Over.homMk b (by simp [← hb]) ≫ 𝕍₁(η) := Over.OverMorphism.ext hb.symm
    rw [hg, Scheme.Modules.Hom.pointCosection_comp_relativeSpec_map, w,
      Scheme.Modules.Hom.pointCosection_zero]

/-- **The incidence scheme is `𝕍(coker σ)`.** Let `E ⟶ F ⟶ G ⟶ 0` be an exact sequence of
quasi-coherent modules on `X`, with first map `σ`. This is the isomorphism of `Spec_X (Sym G)` with
the incidence scheme of `σ`, as closed subschemes of `Spec_X (Sym F)`. -/
def incidenceIso (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact) [Epi η.hom] :
    (𝕍(G)).left ≅ σ.incidenceIdealSheaf.subscheme :=
  have := isClosedImmersion_relativeSpec_map_symmetricAlgebra_left η
  have h := (Scheme.IdealSheafData.ker_subschemeι _).trans
    (ker_relativeSpec_map_symmetricAlgebra_left η w hσ).symm
  have := IsClosedImmersion.isIso_lift _ _ h
  asIso (IsClosedImmersion.lift _ _ h.le)

/-- The isomorphism `incidenceIso` is the lift of the closed immersion `Spec_X (Sym G)` into
`Spec_X (Sym F)` to the incidence scheme. -/
theorem incidenceIso_hom (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact) [Epi η.hom] :
    (incidenceIso η w hσ).hom = IsClosedImmersion.lift σ.incidenceIdealSheaf.subschemeι
      (𝕍₁(η)).left ((Scheme.IdealSheafData.ker_subschemeι _).trans
        (ker_relativeSpec_map_symmetricAlgebra_left η w hσ).symm).le :=
  (rfl)

/-- The isomorphism of `𝕍(coker σ)` with the incidence scheme is compatible with the closed
immersions in `Spec_X (Sym F)`. -/
@[reassoc (attr := simp)]
theorem incidenceIso_hom_subschemeι (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact) [Epi η.hom] :
    (incidenceIso η w hσ).hom ≫ σ.incidenceIdealSheaf.subschemeι = (𝕍₁(η)).left := by
  rw [incidenceIso_hom, IsClosedImmersion.lift_fac]

/-- The inverse of `incidenceIso` is compatible with the closed immersions in `Spec_X (Sym F)`. The
algebra map `Sym F ⟶ Sym G` is written in the form to which `simp` brings
`(symmetricAlgebra X).map η`. -/
@[reassoc (attr := simp)]
theorem incidenceIso_inv_relativeSpec_map_left (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact) [Epi η.hom] :
    (incidenceIso η w hσ).inv ≫ ((MorphismProperty.Over.forget _ _ _).map
      ((relativeSpec X).map (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
        ((gradedSymmetricAlgebra X).map η)).op)).left = σ.incidenceIdealSheaf.subschemeι := by
  simp [Iso.inv_comp_eq]

/-- The isomorphism of `𝕍(coker σ)` with the incidence scheme is an isomorphism over `X`. -/
@[reassoc]
theorem incidenceIso_hom_subschemeι_hom
    (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact)
    [Epi η.hom] :
    (incidenceIso η w hσ).hom ≫
      σ.incidenceIdealSheaf.subschemeι ≫
        (𝕍(F)).hom = (𝕍(G)).hom := by
  rw [incidenceIso_hom_subschemeι_assoc]
  -- In the goal `(symmetricAlgebra X).map η` is written as the image of `η` under
  -- `gradedSymmetricAlgebra X`, followed by `toQuasicoherentAlgebra`. This is its definition
  -- (`Functor.comp_map`).
  exact Over.w _

/-- The inverse of `incidenceIso` is a morphism over `X`. The algebra `Sym G` is written in the form
to which `simp` brings `(symmetricAlgebra X).obj G`. -/
@[reassoc (attr := simp)]
theorem incidenceIso_inv_relativeSpec_hom (w : σ ≫ (QuasicoherentSheaf.toModules X).map η = 0)
    (hσ : (ShortComplex.mk σ ((QuasicoherentSheaf.toModules X).map η) w).Exact) [Epi η.hom] :
    (incidenceIso η w hσ).inv ≫ ((MorphismProperty.Over.forget _ _ _).obj
      ((relativeSpec X).obj (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        ((gradedSymmetricAlgebra X).obj G))))).hom =
      σ.incidenceIdealSheaf.subschemeι ≫ (𝕍(F)).hom := by
  simp [Iso.inv_comp_eq]

end Cokernel

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {Y : Scheme.{u}} (f : Y ⟶ X) (σ : E ⟶ (QuasicoherentSheaf.toModules X).obj F)

/-- **Base change of the functional of a point.** For `f : Y ⟶ X` and a point `t` of
`Spec_Y (Sym f^* F)`, the functional of `σ` at the image of `t` in `Spec_X (Sym F)` is the
functional of `f^* σ` at `t`. -/
theorem pointCosection_map_comp_relativeSpecSymmetricAlgebraPullbackFst {T : Over Y}
    (t : T ⟶ 𝕍((QuasicoherentSheaf.pullback f).obj F)) :
    σ.pointCosection ((Over.map f).map t ≫ relativeSpecSymmetricAlgebraPullbackFst f F) =
      (Scheme.Modules.pullbackComp T.hom f).inv.app E ≫
        Scheme.Modules.Hom.pointCosection ((Scheme.Modules.pullback f).map σ ≫
          eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm) t := by
  rw [Scheme.Modules.Hom.pointCosection_def, Scheme.Modules.Hom.pointCosection_def,
    relativeSpecSymmetricAlgebraPullbackHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst]
  -- By definition, `(QuasicoherentSheaf.toModules X).obj F` is `F.obj`, the structure morphism
  -- `((Over.map f).obj T).hom` is `T.hom ≫ f` (`Over.map_obj_hom`), and the composite of the two
  -- pullback functors acts on `σ` one after the other (`Functor.comp_map`).
  exact ((Scheme.Modules.pullbackComp T.hom f).inv.naturality_assoc σ _).trans
    (congrArg (_ ≫ ·)
      (Functor.map_comp_assoc (Scheme.Modules.pullback T.hom) ((Scheme.Modules.pullback f).map σ)
        _ _).symm)

/-- **Base change of the incidence scheme.** Let `f : Y ⟶ X`. The incidence ideal sheaf of `f^* σ`
on `Spec_Y (Sym f^* F)` is the inverse image of the incidence ideal sheaf of `σ` along the
projection to `Spec_X (Sym F)`. -/
theorem comap_incidenceIdealSheaf_relativeSpecSymmetricAlgebraPullbackFst [E.IsQuasicoherent] :
    σ.incidenceIdealSheaf.comap (relativeSpecSymmetricAlgebraPullbackFst f F).left =
      Scheme.Modules.Hom.incidenceIdealSheaf ((Scheme.Modules.pullback f).map σ ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm) := by
  let T := 𝕍((QuasicoherentSheaf.pullback f).obj F)
  have h := pointCosection_map_comp_relativeSpecSymmetricAlgebraPullbackFst f σ (𝟙 T)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [Scheme.Modules.Hom.comap_incidenceIdealSheaf, h, Scheme.Modules.Hom.incidenceIdealSheaf_def]
  -- The two functionals differ by the component at `E` of the inverse of `pullbackComp`, which is
  -- `e.hom` by definition (`Iso.app_hom`, `Iso.symm_hom`). Also by definition, the structure
  -- morphism of `(Over.map f).obj T` is `T.hom ≫ f` (`Over.map_obj_hom`), and the composite of the
  -- two pullback functors has the value below (`Functor.comp_obj`).
  let e : (Scheme.Modules.pullback (T.hom ≫ f)).obj E ≅
      (Scheme.Modules.pullback T.hom).obj ((Scheme.Modules.pullback f).obj E) :=
    (Scheme.Modules.pullbackComp T.hom f).symm.app E
  exact Scheme.Modules.Hom.imageIdealSheaf_comp_iso _ e

/-- **The incidence scheme commutes with base change.** For `f : Y ⟶ X`, the incidence scheme of
`f^* σ` is the fibre product of `Y` and the incidence scheme of `σ` over `X`. -/
theorem isPullback_subschemeMap_incidenceIdealSheaf [E.IsQuasicoherent] :
    IsPullback
      (Scheme.IdealSheafData.subschemeMap
        (Scheme.Modules.Hom.incidenceIdealSheaf ((Scheme.Modules.pullback f).map σ ≫
          eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)) σ.incidenceIdealSheaf
        (relativeSpecSymmetricAlgebraPullbackFst f F).left
        (Scheme.IdealSheafData.le_map_iff_comap_le.mpr
          (comap_incidenceIdealSheaf_relativeSpecSymmetricAlgebraPullbackFst f σ).le))
      ((Scheme.Modules.Hom.incidenceIdealSheaf ((Scheme.Modules.pullback f).map σ ≫
          eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)).subschemeι ≫
        (𝕍((QuasicoherentSheaf.pullback f).obj F)).hom)
      (σ.incidenceIdealSheaf.subschemeι ≫ (𝕍(F)).hom) f :=
  Scheme.IdealSheafData.isPullback_subschemeMap_of_eq
    (comap_incidenceIdealSheaf_relativeSpecSymmetricAlgebraPullbackFst f σ).symm
    -- By definition, `(𝕍(F)).hom` is the structure morphism of `(relativeSpec X).obj _`, since `𝕍`
    -- applies `MorphismProperty.Over.forget`. The same holds over `Y`.
    (isPullback_relativeSpecSymmetricAlgebraPullbackFst f F)

end AlgebraicGeometry.Scheme.Hom
