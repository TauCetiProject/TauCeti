/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.ChangeOfBase
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import TauCeti.AlgebraicGeometry.Descent.Fpqc
import TauCeti.CategoryTheory.EffectiveEpi.Representable

/-!
# Descent of moduli problems along flat covers of the base

Let `p : B' ⟶ B` be a morphism of schemes. A moduli problem `𝒫` over `Ell/B` restricts to the
moduli problem `(E/S) ↦ 𝒫(E/S)` over `Ell/B'` (`ModuliProblem.restrict`), where `S` is regarded as
a `B`-scheme through `p`. If `𝒫` is relatively representable, so is its restriction, by the same
schemes (`RelRepData.restrict`), and if `𝒫` is represented by an object `U` of `Ell/B`, then its
restriction is represented by the base change of `U` (`ModuliProblem.restrictRepresentableBy`).

Suppose that `p` is surjective, flat and quasi-compact. This file proves converses.

* If `𝒫` satisfies the sheaf condition for the arrows of `Ell/B` which are surjective, flat and
  quasi-compact on bases (`ModuliProblem.SatisfiesFpqcDescent`), and its restriction to `Ell/B'` is
  represented by schemes affine over the base, then `𝒫` is relatively representable, again by
  schemes affine over the base. For an object `(E/S)`, the scheme representing `𝒫` over
  `S ×_B B'` carries a canonical descent datum relative to `S ×_B B' ⟶ S`, which is effective
  because the scheme is affine over `S ×_B B'`.
* A property of morphisms which descends along such covers holds for the representing schemes of
  `𝒫` as soon as it holds for those of the restriction.
* `𝒫` is rigid exactly when its restriction is.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.restrict P p`: the restriction to `Ell/B'`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.restrict`: relative-representability data of
  the restriction.
* `TauCeti.AlgebraicGeometry.ModuliProblem.restrictRepresentableBy`: the restriction of a problem
  represented by `U` is represented by the base change of `U`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.SatisfiesFpqcDescent`: the sheaf condition.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.SatisfiesFpqcDescent.exists_relRepData_of_restrict`:
  descent of relative representability.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_restrict_iff`: descent of
  properties of the representing morphisms.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_restrict_iff`: descent of rigidity.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §§1–2 and 5.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4: moduli problems over
  `Ell`, and their extension of scalars.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B B' : Scheme.{u}}

namespace ModuliProblem

/-- The **restriction** of a moduli problem over `Ell/B` along `p : B' ⟶ B`: the level structures on
an elliptic curve over a `B'`-scheme `S` are those over `S ⟶ B' ⟶ B`. -/
abbrev restrict (P : ModuliProblem B) (p : B' ⟶ B) : ModuliProblem B' :=
  (EllObj.map p).op ⋙ P

variable {P : ModuliProblem B} (p : B' ⟶ B)

/-- The presheaf on `Sch/S` attached to the restriction of `P` and an object `(E/S)` of `Ell/B'` is
the one attached to `P` and `(E/S)`. -/
noncomputable def restrictFibreIso (P : ModuliProblem B) (X : EllObj B') :
    (P.restrict p).fibre X ≅ P.fibre ((EllObj.map p).obj X) :=
  Functor.isoWhiskerRight (NatIso.op (X.baseChangeFunctorCompMapIso p)).symm P

/-- The components of `restrictFibreIso` are the maps of `P` along the components of
`EllObj.baseChangeFunctorCompMapIso`, which are identities on bases and on total spaces. -/
@[simp]
theorem restrictFibreIso_hom_app (P : ModuliProblem B) (X : EllObj B') (T : (Over X.base)ᵒᵖ) :
    (P.restrictFibreIso p X).hom.app T =
      P.map ((X.baseChangeFunctorCompMapIso p).inv.app T.unop).op :=
  (rfl)

/-- The components of the inverse of `restrictFibreIso` are the maps of `P` along the components of
`EllObj.baseChangeFunctorCompMapIso`, which are identities on bases and on total spaces. -/
@[simp]
theorem restrictFibreIso_inv_app (P : ModuliProblem B) (X : EllObj B') (T : (Over X.base)ᵒᵖ) :
    (P.restrictFibreIso p X).inv.app T =
      P.map ((X.baseChangeFunctorCompMapIso p).hom.app T.unop).op :=
  (rfl)

/-- The restriction of a relatively representable problem is relatively representable, by the same
schemes. -/
noncomputable def RelRepData.restrict (D : P.RelRepData) : (P.restrict p).RelRepData where
  rep X := D.rep ((EllObj.map p).obj X)
  representableBy X := (D.representableBy _).ofIso (P.restrictFibreIso p X).symm

/-- The restriction of a problem is represented by the same schemes. -/
@[simp]
theorem RelRepData.restrict_rep (D : P.RelRepData) (X : EllObj B') :
    (D.restrict p).rep X = D.rep ((EllObj.map p).obj X) :=
  (rfl)

/-- **Representing objects commute with change of the base scheme.** If `P` is represented by the
object `U` of `Ell/B`, then its restriction to `Ell/B'` along `p : B' ⟶ B` is represented by the
base change of `U` along `p`. An arrow `k` to this base change corresponds to the level structure
classified by the composite of `k` with the projection to `U`. -/
noncomputable def restrictRepresentableBy {U : EllObj B} (R : P.RepresentableBy U) :
    (P.restrict p).RepresentableBy (U.pullback p) where
  homEquiv {X} := (EllObj.pullbackHomEquiv p X U).trans R.homEquiv
  homEquiv_comp f g := by simp [R.homEquiv_comp]

/-- The bijection of `restrictRepresentableBy` sends an arrow to the level structure classified by
its composite with the projection of the base change. -/
theorem restrictRepresentableBy_homEquiv {U : EllObj B} (R : P.RepresentableBy U) {X : EllObj B'}
    (k : X ⟶ U.pullback p) :
    (restrictRepresentableBy p R).homEquiv k =
      R.homEquiv ((EllObj.map p).map k ≫ U.pullbackHom p) :=
  congrArg R.homEquiv (EllObj.pullbackHomEquiv_apply p k)

/-- A moduli problem over `Ell/B` **satisfies fpqc descent** when it satisfies the sheaf condition
for every arrow `X ⟶ Y` of `Ell/B` whose morphism of bases is surjective, flat and quasi-compact: a
level structure on `X` whose two pull-backs agree on every `Z ⇉ X` equalised by `X ⟶ Y` comes from
a unique level structure on `Y`. -/
structure SatisfiesFpqcDescent (P : ModuliProblem B) : Prop where
  /-- The sheaf condition for the covering consisting of the single arrow `f`. -/
  isSheafFor ⦃X Y : EllObj B⦄ (f : X ⟶ Y) [Surjective f.base] [Flat f.base]
    [QuasiCompact f.base] : Presieve.IsSheafFor P (.singleton f)

/-- If `P` satisfies fpqc descent, the presheaf `T ↦ P(E_T)` on `Sch/S` attached to an object
`(E/S)` satisfies the sheaf condition for surjective, flat and quasi-compact `T' ⟶ T`. -/
theorem SatisfiesFpqcDescent.isSheafFor_fibre (hP : P.SatisfiesFpqcDescent) {X : EllObj B}
    {T T' : Over X.base} (k : T' ⟶ T) [Surjective k.left] [Flat k.left] [QuasiCompact k.left] :
    Presieve.IsSheafFor (P.fibre X) (.singleton k) := by
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  have : Surjective (X.baseChangeFunctor.map k).base := by
    rwa [EllObj.baseChangeFunctor_map_base]
  have : Flat (X.baseChangeFunctor.map k).base := by
    rwa [EllObj.baseChangeFunctor_map_base]
  have : QuasiCompact (X.baseChangeFunctor.map k).base := by
    rwa [EllObj.baseChangeFunctor_map_base]
  refine Presieve.isSheafFor_singleton.1 (hP.isSheafFor (X.baseChangeFunctor.map k)) x
    fun {Z} g₁ g₂ hg ↦ ?_
  -- `Z` is the base change of `X` along `Z ⟶ X`, so that `g₁` and `g₂` come from `Over X.base`
  have hb : g₁.base ≫ k.left = g₂.base ≫ k.left := by
    have h := congrArg EllObj.Hom.base hg
    rw [EllObj.comp_base, EllObj.comp_base, EllObj.baseChangeFunctor_map_base] at h
    -- `h` is typed with target `(X.baseChangeFunctor.obj T).base`, which is `T.left` by definition
    exact h
  have hX : g₂ ≫ X.baseChangeFunctorHom T' = g₁ ≫ X.baseChangeFunctorHom T' := by
    rw [← EllObj.baseChangeFunctor_map_baseChangeFunctorHom k, reassoc_of% hg]
  have hX' : g₂.base ≫ T'.hom = (g₁ ≫ X.baseChangeFunctorHom T').base := by
    rw [← hX, EllObj.comp_base, EllObj.baseChangeFunctorHom_base]
  let e := EllObj.isoBaseChange (g₁ ≫ X.baseChangeFunctorHom T')
  let k₁ : Over.mk (g₁ ≫ X.baseChangeFunctorHom T').base ⟶ T' := Over.homMk g₁.base
  let k₂ : Over.mk (g₁ ≫ X.baseChangeFunctorHom T').base ⟶ T' :=
    Over.homMk g₂.base hX'
  have h₁ : e.hom ≫ X.baseChangeFunctor.map k₁ = g₁ :=
    EllObj.isoBaseChange_hom_comp_baseChangeFunctor_map g₁ rfl _
  have h₂ : e.hom ≫ X.baseChangeFunctor.map k₂ = g₂ :=
    EllObj.isoBaseChange_hom_comp_baseChangeFunctor_map g₂ hX hX'
  rw [← h₁, ← h₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  exact congrArg (P.map e.hom.op) (hx k₁ k₂ (Over.OverMorphism.ext hb))

/-- **Descent of relative representability at one object.** Let `f : X ⟶ Y` be an arrow of `Ell/B`
which is surjective, flat and quasi-compact on bases. If `P` satisfies fpqc descent and is
represented over `X` by a scheme affine over the base of `X`, then it is represented over `Y` by a
scheme affine over the base of `Y`. -/
theorem SatisfiesFpqcDescent.exists_representableBy_fibre (hP : P.SatisfiesFpqcDescent)
    {X Y : EllObj B} (f : X ⟶ Y)
    [Surjective f.base] [Flat f.base] [QuasiCompact f.base] {Z : Over X.base} [IsAffineHom Z.hom]
    (e : (P.fibre X).RepresentableBy Z) :
    ∃ Z₀ : Over Y.base, IsAffineHom Z₀.hom ∧ Nonempty ((P.fibre Y).RepresentableBy Z₀) := by
  let e' : ((Over.map f.base).op ⋙ P.fibre Y).RepresentableBy Z := e.ofIso (P.fibreIso f)
  obtain ⟨Z₀, hZ₀, g, hg⟩ := e'.descentDatum.exists_isAffineHom_baseChange_hom_isIso
  refine ⟨Z₀, hZ₀, ⟨e'.descend (fun T ↦ ?_) g⟩⟩
  have h : ((Over.mapPullbackAdj f.base).counit.app T).left = pullback.fst T.hom f.base := by simp
  have : Surjective ((Over.mapPullbackAdj f.base).counit.app T).left := h ▸ inferInstance
  have : Flat ((Over.mapPullbackAdj f.base).counit.app T).left := h ▸ inferInstance
  have : QuasiCompact ((Over.mapPullbackAdj f.base).counit.app T).left := h ▸ inferInstance
  exact hP.isSheafFor_fibre _

/-- **Descent of relative representability.** Let `p : B' ⟶ B` be surjective, flat and
quasi-compact, and let `P` be a moduli problem over `Ell/B` which satisfies fpqc descent. If the
restriction of `P` to `Ell/B'` is relatively representable and affine over `Ell/B'`, then `P` is
relatively representable and affine over `Ell/B`. -/
theorem SatisfiesFpqcDescent.exists_relRepData_of_restrict [Surjective p] [Flat p]
    [QuasiCompact p] (hP : P.SatisfiesFpqcDescent)
    (D : (P.restrict p).RelRepData) (hD : D.HasProperty @IsAffineHom) :
    ∃ D₀ : P.RelRepData, D₀.HasProperty @IsAffineHom := by
  have h (X : EllObj B) : ∃ Z₀ : Over X.base, IsAffineHom Z₀.hom ∧
      Nonempty ((P.fibre X).RepresentableBy Z₀) := by
    -- `D.rep (X.pullback p)` is a scheme over `(X.pullback p).base`, which is the base of
    -- `(EllObj.map p).obj (X.pullback p)` by definition (`EllObj.map_obj_base`). Instance search
    -- does not see through this, so the instance is stated over the base of the image.
    have : @IsAffineHom _ ((EllObj.map p).obj (X.pullback p)).base (D.rep (X.pullback p)).hom :=
      D.hasProperty_iff.1 hD _
    exact hP.exists_representableBy_fibre (X.pullbackHom p)
      ((D.representableBy (X.pullback p)).ofIso (P.restrictFibreIso p _))
  choose Z hZ e using h
  exact ⟨⟨Z, fun X ↦ (e X).some⟩, (RelRepData.hasProperty_iff _).2 hZ⟩

/-- **Descent of properties of the representing morphisms.** Let `p : B' ⟶ B` be surjective, flat
and quasi-compact. A property of morphisms which respects isomorphisms and descends along such
morphisms holds over `Ell/B` for a relatively representable problem exactly when it holds over
`Ell/B'` for the restriction. -/
theorem RelRepData.hasProperty_restrict_iff [Surjective p] [Flat p] [QuasiCompact p]
    (D : P.RelRepData) (D' : (P.restrict p).RelRepData)
    (W : MorphismProperty Scheme.{u}) [W.RespectsIso]
    [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    D'.HasProperty W ↔ D.HasProperty W := by
  rw [D'.hasProperty_congr (D.restrict p), RelRepData.hasProperty_iff, RelRepData.hasProperty_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ h _⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (D.isPullback (X.pullbackHom p)).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    (h (X.pullback p))

/-- **Descent of rigidity.** For `p : B' ⟶ B` surjective and flat, a moduli problem
over `Ell/B` is rigid exactly when its restriction to `Ell/B'` is. -/
theorem isRigid_restrict_iff [Surjective p] [Flat p] : (P.restrict p).IsRigid ↔ P.IsRigid := by
  rw [isRigid_iff, isRigid_iff]
  refine ⟨fun h X σ hσ α hα ↦ ?_, fun h X σ hσ α hα ↦ ?_⟩
  · -- base change `σ` to an arrow `σ'` over the identity, which fixes the pull-back of `α`
    let q := X.pullbackHom p
    have hq : 𝟙 _ ≫ q.base = (q ≫ σ).base := by simp [hσ]
    let σ' : X.pullback p ⟶ X.pullback p :=
      EllObj.homOfMap (EllObj.Hom.lift q (q ≫ σ) (𝟙 _) hq)
        (by rw [EllObj.Hom.lift_base]; exact Category.id_comp _)
    have hσ' : (EllObj.map p).map σ' ≫ q = q ≫ σ := by
      rw [EllObj.map_map_homOfMap, EllObj.Hom.lift_comp]
    -- the identity in `lift_base` is typed over the base of `(EllObj.map p).obj (X.pullback p)`,
    -- which is that of `X.pullback p` by definition (`EllObj.map_obj_base`)
    have hb : σ'.base = 𝟙 _ :=
      (EllObj.homOfMap_base _ _).trans (EllObj.Hom.lift_base q (q ≫ σ) (𝟙 _) hq)
    have h1 : σ' = 𝟙 _ := h σ' hb (P.map q.op α) <| by
      rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, ← Functor.map_comp_apply,
        ← op_comp, hσ', op_comp, Functor.map_comp_apply, hα]
    rw [h1, CategoryTheory.Functor.map_id, Category.id_comp] at hσ'
    have : Surjective q.total := MorphismProperty.of_isPullback q.isPullback.flip inferInstance
    have : Flat q.total := MorphismProperty.of_isPullback q.isPullback.flip inferInstance
    have : Epi q.total := Flat.epi_of_flat_of_surjective _
    refine EllObj.hom_ext ((cancel_epi q.total).1 ?_)
    rw [← EllObj.comp_total, ← hσ', EllObj.id_total, Category.comp_id]
  · have hσ' : (EllObj.map p).map σ = 𝟙 _ := h _ hσ α hα
    have h := congrArg EllObj.Hom.total hσ'
    rw [EllObj.map_map_total, EllObj.id_total] at h
    -- `h` is typed with the curve of `(EllObj.map p).obj X`, which is that of `X` by definition
    exact EllObj.hom_ext h

end ModuliProblem

end TauCeti.AlgebraicGeometry
