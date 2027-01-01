/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Points
public import TauCeti.Geometry.Shimura.Reciprocity.Functoriality
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected
import TauCeti.Geometry.Shimura.AnalyticPoints.Torus

/-!
# Canonical models of the Shimura varieties of a torus

Let `T` be a torus over `ℚ` and `h` a homomorphism from the Deligne torus to `T_ℝ`, with reflex
field `E = E(T, h)` and reflex norm `r_h`. For a level `K`, that is, a compact open subgroup of
`T(𝔸_f)`, the Shimura variety `Sh_K(T, h) = T(ℚ)\T(𝔸_f)/K` is a finite set. This file constructs its
canonical model: a finite étale scheme `S_K` over `E`, with an identification of `S_K(ℂ)` with
`Sh_K(T, h)`, such that an automorphism `σ` of `ℂ` over `E` acts by

`σ[x, a]_K = [x, r_h(s) a]_K`

for every finite idele `s` of `E` with `art_E(s) = σ|_{E^ab}`. Here `art_E` is the Artin map in the
geometric normalization.

By the reciprocity law the absolute Galois group of `E` acts continuously on the finite set
`Sh_K(T, h)` (`TauCeti.Shimura.torusGaloisAction`), and `S_K` is the finite étale `E`-scheme that
corresponds to this Galois set. The pair consisting of `S_K` and the identification of its complex
points is unique up to a unique isomorphism. The change-of-level maps and the right translations by
elements of `T(𝔸_f)` commute with the reciprocity action, and so they are defined over `E`.

No neatness is imposed on `K`: `S_K` is the coarse space, whose complex points are the double cosets
themselves.

## Main definitions

* `TauCeti.Shimura.torusModel T h`: the tower of the schemes `S_K`, as a functor from the levels to
  the finite étale `E`-schemes.
* `TauCeti.Shimura.torusModelAlgebraicClosurePoints K` and `TauCeti.Shimura.torusModelPoints K`: the
  identifications of `S_K(Eᵃˡᵍ)` and of `S_K(ℂ)` with `Sh_K(T, h)`.
* `TauCeti.Shimura.torusModelTranslation T h g`: right translation by `g ∈ T(𝔸_f)`, as an
  isomorphism over `E` from the tower to its reindexing along `K ↦ g⁻¹ K g`.

## Main results

* `TauCeti.Shimura.smul_torusModelPoints_symm_mk`: the reciprocity law on `S_K(ℂ)`.
* `TauCeti.Shimura.restrictScalars_smul_torusModelPoints_symm_mk_point`: the reciprocity law of
  every special pair of the datum `(T, h)`.
* `TauCeti.Shimura.existsUnique_iso_torusModel`: uniqueness of the canonical model.
* `TauCeti.Shimura.torusModelPoints_comp_map`,
  `TauCeti.Shimura.torusModelPoints_comp_torusModelTranslation_hom_app`: the transition maps and the
  right translations on complex points. The same formulas hold for the points in `Eᵃˡᵍ`.
* `TauCeti.Shimura.finrank_torusModel`: the degree of `S_K` over `E` is the cardinality of
  `Sh_K(T, h)`.
* `TauCeti.Shimura.nonempty_torusModel_obj_iso_of_augmentation_eq_bot`: for the trivial torus, `S_K`
  is `Spec E` at every level.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12, Definition
  12.8, p. 114.
* F. Andreatta, E. Z. Goren, B. Howard, K. Madapusi Pera, *Faltings heights of abelian varieties
  with complex multiplication*, Ann. of Math. 187 (2018), §3.1, p. 416.
-/

public section

open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField TauCeti.ClassFieldTheory
open FintypeCatDiscrete
open CategoryTheory.Over (AlgPoints)
open scoped CategoryTheory.Over
open TauCeti.AlgebraicGeometry (specOverMap)
open scoped TauCeti.PointTopology

namespace TauCeti.Shimura

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

variable (T : TorusCommHopfAlgCat ℚ)
  (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The reflex field `E(T, h)`. -/
local notation "E" => PureDatum.reflexField (PureDatum.ofTorus T h)

/-! ### Construction -/

variable {T h} in
/-- The action of the absolute Galois group of `E` on `Sh_K(T, h)` given by reciprocity. -/
private def galoisRep (K : (PureDatum.ofTorus T h).Level) :
    Gal(AlgebraicClosure E/E) →*
      Equiv.Perm (AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup) :=
  (torusGaloisAction K.isOpen).comp
    (absoluteGaloisGroupAbelianizationRestrict E (AlgebraicClosure E))

/-- An open subgroup of the absolute Galois group acts trivially on `Sh_K(T, h)`. -/
private theorem isOpen_ker_galoisRep (K : (PureDatum.ofTorus T h).Level) :
    IsOpen ((galoisRep K).ker : Set Gal(AlgebraicClosure E/E)) :=
  (isOpen_ker_torusGaloisAction K.isOpen).preimage
    (continuous_absoluteGaloisGroupAbelianizationRestrict E (AlgebraicClosure E))

/-- The Galois action on `Sh_K(T, h)` commutes with change of level. -/
private theorem levelMap_galoisRep {K K' : (PureDatum.ofTorus T h).Level} (f : K' ⟶ K)
    (σ : Gal(AlgebraicClosure E/E)) (z : AnalyticPoints (PureDatum.ofTorus T h) K'.toSubgroup) :
    LocallySymmetricSpace.levelMap (leOfHom f) (galoisRep K' σ z) =
      galoisRep K σ (LocallySymmetricSpace.levelMap (leOfHom f) z) :=
  levelMap_torusGaloisAction K.isOpen K'.isOpen (leOfHom f) _ z

/-- The tower of the finite sets `Sh_K(T, h)`, with the Galois action given by reciprocity. -/
private def galoisSet :
    (PureDatum.ofTorus T h).Level ⥤ ContAction FintypeCat.{0} Gal(AlgebraicClosure E/E) where
  obj K := (galoisRep K).toContAction (isOpen_ker_galoisRep T h K)
  map {K' K} f := (galoisRep K').toContActionHom (isOpen_ker_galoisRep T h K')
    (LocallySymmetricSpace.levelMap (leOfHom f)) (levelMap_galoisRep T h f)
  map_id K := by
    simp only [LocallySymmetricSpace.levelMap_refl, MonoidHom.toContActionHom_id]
  map_comp f g := by
    rw [← MonoidHom.toContActionHom_comp]
    simp only [LocallySymmetricSpace.levelMap_comp_levelMap]

variable {T h} in
/-- The underlying set of the Galois set at the level `K` is `Sh_K(T, h)`. In this definition and
the two lemmas after it, `galoisSet` is unfolded to `MonoidHom.toContAction` and
`MonoidHom.toContActionHom`. -/
private def galoisSetEquiv (K : (PureDatum.ofTorus T h).Level) :
    (ContAction.fiberFunctor _).obj ((galoisSet T h).obj K) ≃
      AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup :=
  (galoisRep K).toContActionFiberEquiv (isOpen_ker_galoisRep T h K)

variable {T h} in
private theorem galoisSetEquiv_smul (K : (PureDatum.ofTorus T h).Level)
    (σ : Gal(AlgebraicClosure E/E))
    (x : (ContAction.fiberFunctor _).obj ((galoisSet T h).obj K)) :
    galoisSetEquiv K (σ • x) = torusGaloisAction K.isOpen
      (absoluteGaloisGroupAbelianizationRestrict E _ σ) (galoisSetEquiv K x) :=
  (galoisRep K).toContActionFiberEquiv_smul (isOpen_ker_galoisRep T h K) σ x

variable {T h} in
private theorem galoisSetEquiv_map {K K' : (PureDatum.ofTorus T h).Level} (f : K' ⟶ K)
    (x : (ContAction.fiberFunctor _).obj ((galoisSet T h).obj K')) :
    galoisSetEquiv K ((ContAction.fiberFunctor _).map ((galoisSet T h).map f) x) =
      LocallySymmetricSpace.levelMap (leOfHom f) (galoisSetEquiv K' x) :=
  (galoisRep K').toContActionFiberEquiv_map_toContActionHom (isOpen_ker_galoisRep T h K')
    (hρ' := isOpen_ker_galoisRep T h K) _ (levelMap_galoisRep T h f) x

/-- **The canonical models of the Shimura varieties of a torus.** For a torus `T` over `ℚ` and `h`
with reflex field `E`, the functor that sends a level `K` to the finite étale `E`-scheme `S_K`
attached to the Galois set `Sh_K(T, h) = T(ℚ)\T(𝔸_f)/K`. Its complex points are computed by
`torusModelPoints`. -/
def torusModel : (PureDatum.ofTorus T h).Level ⥤ FiniteEtaleScheme (Spec (.of E)) :=
  galoisSet T h ⋙ (FiniteEtaleScheme.galoisEquivalence E (AlgebraicClosure E)).inverse

variable {T h}

/-- The Galois set of the canonical model is `Sh_K(T, h)`. -/
private def galoisSetIso : torusModel T h ⋙
    (FiniteEtaleScheme.galoisEquivalence E (AlgebraicClosure E)).functor ≅ galoisSet T h :=
  (FiniteEtaleScheme.galoisEquivalence E (AlgebraicClosure E)).congrRight.counitIso.app
    (galoisSet T h)

variable {K K' : (PureDatum.ofTorus T h).Level}

/-! ### Points in the algebraic closure of the reflex field -/

variable (K) in
/-- **The points of the canonical model in the algebraic closure of `E`** are the points of
`Sh_K(T, h)`. By `torusModelAlgebraicClosurePoints_smul` this is an identification of Galois
sets. -/
def torusModelAlgebraicClosurePoints : AlgPoints ((torusModel T h).obj K).obj (AlgebraicClosure E) ≃
    AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup :=
  (FiniteEtaleScheme.algPointsEquiv _ _).trans <|
    ((ContAction.fiberFunctor _).mapIso (galoisSetIso.app K)).toEquiv.trans (galoisSetEquiv K)

/-- The value of `torusModelAlgebraicClosurePoints`, as a composite of three maps. -/
private theorem torusModelAlgebraicClosurePoints_apply
    (P : AlgPoints ((torusModel T h).obj K).obj (AlgebraicClosure E)) :
    torusModelAlgebraicClosurePoints K P = galoisSetEquiv K ((ContAction.fiberFunctor _).map
      (galoisSetIso.app K).hom (FiniteEtaleScheme.algPointsEquiv _ _ P)) := by
  rw [torusModelAlgebraicClosurePoints, Equiv.trans_apply, Equiv.trans_apply, Iso.toEquiv_fun,
    Functor.mapIso_hom]

variable (K) in
/-- **The Galois action on `S_K(Eᵃˡᵍ)`** is the reciprocity action on `Sh_K(T, h)`. -/
@[simp]
theorem torusModelAlgebraicClosurePoints_smul (σ : Gal(AlgebraicClosure E/E))
    (P : AlgPoints ((torusModel T h).obj K).obj (AlgebraicClosure E)) :
    torusModelAlgebraicClosurePoints K (σ • P) =
      torusGaloisAction K.isOpen (absoluteGaloisGroupAbelianizationRestrict E _ σ)
        (torusModelAlgebraicClosurePoints K P) := by
  rw [torusModelAlgebraicClosurePoints_apply, torusModelAlgebraicClosurePoints_apply,
    FiniteEtaleScheme.algPointsEquiv_smul, ContAction.fiberFunctor_map_smul,
    galoisSetEquiv_smul]

/-- For `K' ≤ K`, the morphism `S_{K'} ⟶ S_K` over `E` is `[x, a]_{K'} ↦ [x, a]_K` on points in the
algebraic closure of `E`. -/
@[simp]
theorem torusModelAlgebraicClosurePoints_comp_map (f : K' ⟶ K)
    (P : AlgPoints ((torusModel T h).obj K').obj (AlgebraicClosure E)) :
    torusModelAlgebraicClosurePoints K (P ≫ ((torusModel T h).map f).hom) =
      LocallySymmetricSpace.levelMap (leOfHom f) (torusModelAlgebraicClosurePoints K' P) := by
  rw [torusModelAlgebraicClosurePoints_apply, torusModelAlgebraicClosurePoints_apply,
    FiniteEtaleScheme.algPointsEquiv_comp, ← galoisSetEquiv_map]
  exact congrArg _
    ((Functor.whiskerRight galoisSetIso.hom (ContAction.fiberFunctor _)).naturality_apply f _)

/-! ### Complex points -/

variable (K) in
/-- **The complex points of the canonical model** of `(T, h)` at the level `K` are the points of
`Sh_K(T, h)`.

The definition uses the embedding `IsAlgClosed.lift` of an algebraic closure of `E` into `ℂ`. Any
other identification with the same reciprocity law differs from this one by an automorphism of the
model (`existsUnique_iso_torusModel`). -/
def torusModelPoints : AlgPoints ((torusModel T h).obj K).obj ℂ ≃
    AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup :=
  (Equiv.ofBijective _ (Over.specOverMap_comp_bijective_of_isSepClosed _
    (IsAlgClosed.lift : AlgebraicClosure E →ₐ[E] ℂ))).symm.trans
      (torusModelAlgebraicClosurePoints K)

/-- The identifications of the points of `S_K` in the algebraic closure of `E` and in `ℂ` agree
along the embedding `IsAlgClosed.lift`. -/
@[simp]
theorem torusModelPoints_specOverMap_lift_comp
    (P : AlgPoints ((torusModel T h).obj K).obj (AlgebraicClosure E)) :
    torusModelPoints K (specOverMap (IsAlgClosed.lift : AlgebraicClosure E →ₐ[E] ℂ) ≫ P) =
      torusModelAlgebraicClosurePoints K P :=
  congrArg (torusModelAlgebraicClosurePoints K) (Equiv.ofBijective_symm_apply_apply _ _ P)

variable (K) in
/-- **The Galois action on the complex points of the canonical model.** An automorphism `σ` of `ℂ`
over `E` acts on `S_K(ℂ) = Sh_K(T, h)` by the reciprocity action of its image in `G_E^ab`. -/
@[simp]
theorem torusModelPoints_smul (σ : Gal(ℂ/E)) (P : AlgPoints ((torusModel T h).obj K).obj ℂ) :
    torusModelPoints K (σ • P) =
      torusGaloisAction K.isOpen (absoluteGaloisGroupAbelianizationRestrict E ℂ σ)
        (torusModelPoints K P) := by
  let τ : AlgebraicClosure E →ₐ[E] ℂ := IsAlgClosed.lift
  obtain ⟨P, rfl⟩ := (Over.specOverMap_comp_bijective_of_isSepClosed _ τ).2 P
  rw [← Over.specOverMap_comp_smul_of_comp_eq _ (φ := τ) (σ := τ.restrictNormalHom σ) (τ := σ)
    (AlgHom.ext (τ.restrictNormalHom_commutes σ)), torusModelPoints_specOverMap_lift_comp,
    torusModelPoints_specOverMap_lift_comp, torusModelAlgebraicClosurePoints_smul,
    τ.absoluteGaloisGroupAbelianizationRestrict_restrictNormalHom]

/-- **Change of level on complex points.** For `K' ≤ K`, the morphism `S_{K'} ⟶ S_K` over `E` is
`[x, a]_{K'} ↦ [x, a]_K` on complex points. -/
@[simp]
theorem torusModelPoints_comp_map (f : K' ⟶ K) (P : AlgPoints ((torusModel T h).obj K').obj ℂ) :
    torusModelPoints K (P ≫ ((torusModel T h).map f).hom) =
      LocallySymmetricSpace.levelMap (leOfHom f) (torusModelPoints K' P) := by
  obtain ⟨P, rfl⟩ := (Over.specOverMap_comp_bijective_of_isSepClosed _
    (IsAlgClosed.lift : AlgebraicClosure E →ₐ[E] ℂ)).2 P
  rw [Category.assoc, torusModelPoints_specOverMap_lift_comp,
    torusModelPoints_specOverMap_lift_comp, torusModelAlgebraicClosurePoints_comp_map]

/-- **The reciprocity law on the canonical model.** Let `σ ∈ Gal(ℂ/E)` and let `s` be a finite idele
of `E` whose Artin symbol, in the geometric normalization, is the image of `σ` in `G_E^ab`. Then `σ`
sends the point `[x, a]_K` of the canonical model to `[x, r_h(s) a]_K`. -/
theorem smul_torusModelPoints_symm_mk {σ : Gal(ℂ/E)} {s : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hs : absoluteGaloisGroupAbelianizationRestrict E ℂ σ = finiteIdeleArtinMap E s)
    (x : (PureDatum.ofTorus T h).Point) (a : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    σ • (torusModelPoints K).symm (.mk _ x a) =
      (torusModelPoints K).symm (.mk _ x (finiteIdelicReflexNorm T h s * a)) := by
  rw [Equiv.eq_symm_apply, torusModelPoints_smul, Equiv.apply_symm_apply, hs,
    torusGaloisAction_finiteIdeleArtinMap_mk]

/-- **The reciprocity law at the special pairs of `(T, h)`.** Let `P = (T₀, h₀)` be a special pair
of the datum `(T, h)`, with reflex field `E₀ ⊇ E`. Then an automorphism `σ` of `ℂ` over `E₀` sends
the point `[h, a]_K` of the canonical model to the conjugate `σ[h, a]_K` that the reciprocity law of
`P` prescribes. -/
theorem restrictScalars_smul_torusModelPoints_symm_mk_point
    (P : (PureDatum.ofTorus T h).SpecialPair)
    [Algebra E P.datum.reflexField] [IsScalarTower E P.datum.reflexField ℂ]
    (σ : Gal(ℂ/P.datum.reflexField)) (a : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    σ.restrictScalars E • (torusModelPoints K).symm (.mk _ P.point a) =
      (torusModelPoints K).symm (P.galoisConj K.isOpen
        (absoluteGaloisGroupAbelianizationRestrict P.datum.reflexField ℂ σ) a) := by
  obtain ⟨s, hs⟩ := surjective_finiteIdeleArtinMap P.datum.reflexField
    (absoluteGaloisGroupAbelianizationRestrict P.datum.reflexField ℂ σ)
  rw [smul_torusModelPoints_symm_mk
    (s.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm_of_isAlgClosed hs.symm).symm,
    ← hs, P.galoisConj_finiteIdeleArtinMap]
  -- The norm of `s` has the same reflex norm in `T` as `s` has in the subtorus of `P`.
  have hP : CommHopfAlgCat.baseChangeMap P.inclusion.comap ≫ P.lift = h := by
    rw [P.inclusion_comap]
    exact P.baseChangeMap_mkQuotient_comp_lift.trans (PureDatum.coe_point_ofTorus T h _)
  rw [← mapDomain_finiteIdelicReflexNorm (T := P.torus) (T' := T) P.inclusion.comap hP s,
    PureDatum.Hom.mapFiniteAdelicPoints_apply]
  -- The coordinate algebra of `ofTorus T h` reduces to that of `T` (`PureDatum.ofTorus_G`).
  rfl

variable (K) in
/-- **Uniqueness of the canonical model.** Let `X` be a finite étale `E`-scheme with an
identification `e` of `X(ℂ)` with `Sh_K(T, h)` that satisfies the reciprocity law. Then there is a
unique isomorphism `X ≅ S_K` over `E` compatible with the identifications of complex points. -/
theorem existsUnique_iso_torusModel {X : FiniteEtaleScheme (Spec (.of E))}
    (e : AlgPoints X.obj ℂ ≃ AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup)
    (he : ∀ (σ : Gal(ℂ/E)) (s : (FiniteAdeleRing (𝓞 E) E)ˣ),
      absoluteGaloisGroupAbelianizationRestrict E ℂ σ = finiteIdeleArtinMap E s →
        ∀ x a, σ • e.symm (.mk _ x a) = e.symm (.mk _ x (finiteIdelicReflexNorm T h s * a))) :
    ∃! i : X ≅ (torusModel T h).obj K,
      ∀ P : AlgPoints X.obj ℂ, torusModelPoints K (P ≫ i.hom.hom) = e P := by
  have he' (σ : Gal(ℂ/E)) (P : AlgPoints X.obj ℂ) :
      (e.trans (torusModelPoints K).symm) (σ • P) =
        σ • (e.trans (torusModelPoints K).symm) P := by
    obtain ⟨s, hs⟩ := surjective_finiteIdeleArtinMap E
      (absoluteGaloisGroupAbelianizationRestrict E ℂ σ)
    obtain ⟨z, rfl⟩ := e.symm.surjective P
    cases z using LocallySymmetricSpace.ind with | mk x a
    simp only [Equiv.trans_apply]
    rw [he σ s hs.symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      smul_torusModelPoints_symm_mk hs.symm]
  refine ⟨FiniteEtaleScheme.isoOfAlgPointsEquiv _ _ _ he', fun P ↦ by simp, fun i hi ↦ Iso.ext ?_⟩
  refine FiniteEtaleScheme.hom_ext_algPoints ℂ fun P ↦ (torusModelPoints K).injective ?_
  simp [hi]

/-- **The degree of the canonical model** over `E` is the number of points of `Sh_K(T, h)`. -/
@[simp]
theorem finrank_torusModel (s : Spec (.of E)) :
    ((torusModel T h).obj K).obj.hom.finrank s =
      Nat.card (AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup) := by
  rw [Subsingleton.elim s _, ← FiniteEtaleScheme.natCard_algPoints _ ℂ,
    Nat.card_congr (torusModelPoints K)]

/-! ### Right translation -/

variable (K) in
/-- The component at `K` of right translation by `g`. -/
private def translationIso (g : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    (torusModel T h).obj K ≅
      (torusModel T h).obj ((CompactOpenSubgroup.rightConjEquivalence g).functor.obj K) :=
  FiniteEtaleScheme.isoOfAlgPointsEquiv _ _
    ((torusModelPoints K).trans <| (LocallySymmetricSpace.translate g fun _ ↦
      CompactOpenSubgroup.inv_mul_mul_mem_rightConjEquivalence_functor_obj.symm).toEquiv.trans
        (torusModelPoints _).symm)
    fun σ P ↦ by
      simpa [Equiv.symm_apply_eq] using rightTranslation_torusGaloisAction K.isOpen
        (CompactOpenSubgroup.isOpen _) _ _ (torusModelPoints K P)

private theorem torusModelPoints_comp_translationIso_hom
    (g : (PureDatum.ofTorus T h).FiniteAdelicPoints)
    (P : AlgPoints ((torusModel T h).obj K).obj ℂ) :
    torusModelPoints _ (P ≫ (translationIso K g).hom.hom) = LocallySymmetricSpace.rightTranslation g
      (fun _ ↦ CompactOpenSubgroup.inv_mul_mul_mem_rightConjEquivalence_functor_obj.2)
      (torusModelPoints K P) := by
  simp [translationIso]

variable (T h) in
/-- **Right translation on the canonical models** by `g ∈ T(𝔸_f)`: the isomorphism over `E` from the
tower of canonical models to its reindexing along `K ↦ g⁻¹ K g`, given on complex points by
`[x, a] ↦ [x, a g]`. -/
def torusModelTranslation (g : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    torusModel T h ≅ (CompactOpenSubgroup.rightConjEquivalence g).functor ⋙ torusModel T h :=
  NatIso.ofComponents (translationIso · g) fun {K K'} f ↦
    FiniteEtaleScheme.hom_ext_algPoints ℂ fun P ↦ (torusModelPoints _).injective <| by
      simp only [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, Functor.comp_map,
        torusModelPoints_comp_translationIso_hom, torusModelPoints_comp_map,
        LocallySymmetricSpace.levelMap_rightTranslation,
        LocallySymmetricSpace.rightTranslation_levelMap]

/-- On complex points, right translation by `g` is `[x, a]_K ↦ [x, a g]`. -/
@[simp]
theorem torusModelPoints_comp_torusModelTranslation_hom_app
    (g : (PureDatum.ofTorus T h).FiniteAdelicPoints)
    (P : AlgPoints ((torusModel T h).obj K).obj ℂ) :
    torusModelPoints ((CompactOpenSubgroup.rightConjEquivalence g).functor.obj K)
        (P ≫ ((torusModelTranslation T h g).hom.app K).hom) =
      LocallySymmetricSpace.rightTranslation g
        (fun _ ↦ CompactOpenSubgroup.inv_mul_mul_mem_rightConjEquivalence_functor_obj.2)
        (torusModelPoints K P) :=
  torusModelPoints_comp_translationIso_hom g P

/-- On points in the algebraic closure of `E`, right translation by `g` is
`[x, a]_K ↦ [x, a g]`. -/
@[simp]
theorem torusModelAlgebraicClosurePoints_comp_torusModelTranslation_hom_app
    (g : (PureDatum.ofTorus T h).FiniteAdelicPoints)
    (P : AlgPoints ((torusModel T h).obj K).obj (AlgebraicClosure E)) :
    torusModelAlgebraicClosurePoints ((CompactOpenSubgroup.rightConjEquivalence g).functor.obj K)
        (P ≫ ((torusModelTranslation T h g).hom.app K).hom) =
      LocallySymmetricSpace.rightTranslation g
        (fun _ ↦ CompactOpenSubgroup.inv_mul_mul_mem_rightConjEquivalence_functor_obj.2)
        (torusModelAlgebraicClosurePoints K P) := by
  rw [← torusModelPoints_specOverMap_lift_comp, ← torusModelPoints_specOverMap_lift_comp,
    ← Category.assoc, torusModelPoints_comp_torusModelTranslation_hom_app]

/-- On complex points, the inverse of right translation by `g` is right translation by `g⁻¹`, from
the level `g⁻¹ K g` to `K`. -/
@[simp]
theorem torusModelPoints_comp_torusModelTranslation_inv_app
    (g : (PureDatum.ofTorus T h).FiniteAdelicPoints)
    (P : AlgPoints ((torusModel T h).obj
      ((CompactOpenSubgroup.rightConjEquivalence g).functor.obj K)).obj ℂ) :
    torusModelPoints K (P ≫ ((torusModelTranslation T h g).inv.app K).hom) =
      LocallySymmetricSpace.rightTranslation g⁻¹ (fun _ hk ↦ by simpa using hk)
        (torusModelPoints _ P) := by
  simp [torusModelTranslation, translationIso, LocallySymmetricSpace.translate_symm]

/-- On points in the algebraic closure of `E`, the inverse of right translation by `g` is right
translation by `g⁻¹`, from the level `g⁻¹ K g` to `K`. -/
@[simp]
theorem torusModelAlgebraicClosurePoints_comp_torusModelTranslation_inv_app
    (g : (PureDatum.ofTorus T h).FiniteAdelicPoints)
    (P : AlgPoints ((torusModel T h).obj
      ((CompactOpenSubgroup.rightConjEquivalence g).functor.obj K)).obj (AlgebraicClosure E)) :
    torusModelAlgebraicClosurePoints K (P ≫ ((torusModelTranslation T h g).inv.app K).hom) =
      LocallySymmetricSpace.rightTranslation g⁻¹ (fun _ hk ↦ by simpa using hk)
        (torusModelAlgebraicClosurePoints _ P) := by
  rw [← torusModelPoints_specOverMap_lift_comp, ← torusModelPoints_specOverMap_lift_comp,
    ← Category.assoc, torusModelPoints_comp_torusModelTranslation_inv_app]

/-- **Right translation by `1`** is the identity, once `1⁻¹ K 1` is identified with `K`. -/
theorem torusModelTranslation_one_hom :
    (torusModelTranslation T h 1).hom = (torusModel T h).leftUnitor.inv ≫
      Functor.whiskerRight (eqToHom CompactOpenSubgroup.rightConjEquivalence_functor_one.symm)
        (torusModel T h) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  have key : (torusModelTranslation T h 1).hom.app K = (torusModel T h).map
      ((eqToHom CompactOpenSubgroup.rightConjEquivalence_functor_one.symm).app K) :=
    FiniteEtaleScheme.hom_ext_algPoints ℂ fun P ↦ (torusModelPoints _).injective <| by
      simp only [torusModelPoints_comp_torusModelTranslation_hom_app, torusModelPoints_comp_map,
        LocallySymmetricSpace.rightTranslation_one]
  rw [key]
  simp only [NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
    Category.id_comp]

/-- **Right translation is a right action.** Translation by `g` followed by translation by `g'` is
translation by `g g'`, once `g'⁻¹ (g⁻¹ K g) g'` is identified with `(g g')⁻¹ K (g g')`. -/
theorem torusModelTranslation_mul_hom (g g' : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    (torusModelTranslation T h (g * g')).hom = (torusModelTranslation T h g).hom ≫
      Functor.whiskerLeft _ (torusModelTranslation T h g').hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (eqToHom (CompactOpenSubgroup.rightConjEquivalence_functor_comp g g'))
          (torusModel T h) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  have key : (torusModelTranslation T h (g * g')).hom.app K =
      (torusModelTranslation T h g).hom.app K ≫ (torusModelTranslation T h g').hom.app _ ≫
        (torusModel T h).map
          ((eqToHom (CompactOpenSubgroup.rightConjEquivalence_functor_comp g g')).app K) :=
    FiniteEtaleScheme.hom_ext_algPoints ℂ fun P ↦ (torusModelPoints _).injective <| by
      simp only [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
        torusModelPoints_comp_torusModelTranslation_hom_app, torusModelPoints_comp_map,
        LocallySymmetricSpace.rightTranslation_rightTranslation,
        LocallySymmetricSpace.levelMap_rightTranslation]
  rw [key]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Category.id_comp]

/-! ### Levels with one point -/

variable (K) in
/-- If `Sh_K(T, h)` is a single point, then the canonical model is a terminal finite étale
`E`-scheme, that is, it is `Spec E`. -/
def isTerminalTorusModelObj
    [Subsingleton (AnalyticPoints (PureDatum.ofTorus T h) K.toSubgroup)] :
    Limits.IsTerminal ((torusModel T h).obj K) :=
  have : Subsingleton (AlgPoints ((torusModel T h).obj K).obj ℂ) :=
    (torusModelPoints K).subsingleton
  let : Unique (AlgPoints ((torusModel T h).obj K).obj ℂ) :=
    uniqueOfSubsingleton ((torusModelPoints K).symm (.mk _ (Classical.arbitrary _) 1))
  FiniteEtaleScheme.isTerminalOfUniqueAlgPoints ℂ

variable (K) in
/-- **The canonical model of the trivial torus** is `Spec E` at every level. Here `E = ℚ`, by
`PureDatum.reflexField_eq_bot_of_augmentation_eq_bot`. -/
theorem nonempty_torusModel_obj_iso_of_augmentation_eq_bot
    (hT : HopfIdeal.augmentation ℚ (PureDatum.ofTorus T h).G.obj.obj = ⊥) :
    Nonempty ((torusModel T h).obj K ≅ FiniteEtaleScheme.ofHom (𝟙 (Spec (.of E)))) := by
  obtain ⟨_⟩ := AnalyticPoints.nonempty_unique_of_augmentation_eq_bot hT K.toSubgroup
  exact ⟨(isTerminalTorusModelObj K).uniqueUpToIso (FiniteEtaleScheme.isTerminalOfHomId _)⟩

end

end TauCeti.Shimura
