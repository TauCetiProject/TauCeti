/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Category.ModuleCat.Tower.DerivedLimit
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-!
# The tower of mapping cones of a map to a constant tower

Let `G` be an additive functor from `R`-modules to towers of `R`-modules and `τ : G Y ⟶ Y` a natural
map from `G Y` to the constant tower on `Y`. Applied termwise to a cochain complex `K`, it gives a
map from the complex of towers `G K` to the constant tower on `K`, whose mapping cone
`TauCeti.ModuleTower.coneToConst τ` is a complex of towers. Its `n`-th level is the mapping cone of
`(G K)ₙ ⟶ K`, and the inclusions of `K` into these cones are compatible with the transitions
(`TauCeti.ModuleTower.coneToConstInr`). There are two basic examples.

* For the tower `Y ←a₀ Y ←a₁ Y ← ⋯` and the products `a₀ ⋯ aₙ₋₁`, the cones are the derived
  quotients `K / (a₀ ⋯ aₙ₋₁)` (`TauCeti.ModuleTower.quotientTowerComplex`).
* For the tower `Hom(F₀, Y) ← Hom(F₁, Y) ← ⋯` of a sequence of algebras `F₀ → F₁ → ⋯` and evaluation
  at `1`, the cones on a K-injective complex are derived completions when the `Fₙ` are localizations
  (`TauCeti.derivedCompletionTower`).

In the second example `G` is only left exact, so `coneToConst τ` does not preserve
quasi-isomorphisms, but it does so between K-injective complexes
(`TauCeti.ModuleTower.quasiIso_coneToConst_map_of_isKInjective`). Composed with a functorial
K-injective replacement, it induces a functor `TauCeti.ModuleTower.derivedConeToConst τ` from `D(R)`
to the derived category of towers, with a natural map `M ⟶ Rlim (derivedConeToConst τ M)`
(`TauCeti.ModuleTower.toDerivedLimitConeToConst`).

The main results compute this map on a K-injective complex `J`. Let `φ : F J ⟶ J` be induced by a
natural map `F Y ⟶ Y`.

* If `F Y` is the limit of the tower `G Y`, and `lim¹` of `G` vanishes on the terms of `J`, then the
  map from `J` to the derived limit is isomorphic to the inclusion of `J` into the cone of `φ`
  (`TauCeti.ModuleTower.exists_Q_obj_mappingCone_iso_derivedLimit`).
* If `F Y` is the `n`-th level of the tower `G Y`, then the same holds for its composite with the
  projection to the `n`-th level (`TauCeti.ModuleTower.exists_Q_obj_mappingCone_iso_eval`).

## Main definitions

* `TauCeti.ModuleTower.coneToConst τ`: the mapping cones as a complex of towers, with its levels
  identified by `TauCeti.ModuleTower.coneToConstEvalIso` and its termwise limit by
  `TauCeti.ModuleTower.mappingConeIsoLimConeToConst`.
* `TauCeti.ModuleTower.derivedConeToConst τ`: the induced functor on derived categories, computed on
  K-injective complexes by `TauCeti.ModuleTower.derivedConeToConstObjIso`.
* `TauCeti.ModuleTower.toDerivedLimitConeToConst τ`: the natural map to the derived limit.

## References

* [Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/091N), for the use of such
  towers in the construction of derived completions.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory CochainComplex Opposite

universe w w' v u

namespace TauCeti.ModuleTower

section Complex

variable {R : Type u} [Ring R] {G : ModuleCat.{v} R ⥤ ModuleTower.{v} R} [G.Additive]
  (τ : G ⟶ Functor.const ℕᵒᵖ)

/-- The tower of mapping cones of `τ : G K ⟶ K`, for a natural map `τ` from `G` to constant towers
and a complex `K`, as a complex of towers. -/
@[expose]
def coneToConst : CochainComplex (ModuleCat.{v} R) ℤ ⥤ CochainComplex (ModuleTower.{v} R) ℤ :=
  NatTrans.mappingConeFunctor (NatTrans.mapHomologicalComplex τ (.up ℤ))

/-- The tower of mapping cones on `K` is the mapping cone of `τ` in complexes of towers. -/
theorem coneToConst_obj (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (coneToConst τ).obj K = mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) :=
  (rfl)

/-- The inclusions of `K` into the mapping cones of `τ`, as a natural map from the constant tower on
`K`. -/
def coneToConstInr :
    (Functor.const ℕᵒᵖ : ModuleCat.{v} R ⥤ ModuleTower.{v} R).mapHomologicalComplex (.up ℤ) ⟶
      coneToConst τ where
  app K := mappingCone.inr ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
  naturality _ _ f := (mappingCone.triangleMap _ _ _ _
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).naturality f).symm).comm₂.symm

/-- The map from the constant tower on `K` is the inclusion into the mapping cone. -/
theorem coneToConstInr_app (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (coneToConstInr τ).app K =
      mappingCone.inr ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) :=
  (rfl)

/-- If `f` is a quasi-isomorphism that `G` sends to a quasi-isomorphism, then so does the tower of
mapping cones. -/
theorem quasiIso_coneToConst_map {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L)
    [QuasiIso f] [QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map f)] :
    QuasiIso ((coneToConst τ).map f) := by
  have : QuasiIso (((Functor.const ℕᵒᵖ : ModuleCat.{v} R ⥤ ModuleTower.{v} R).mapHomologicalComplex
      (.up ℤ)).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f _
  exact mappingCone.quasiIso_map _ _ _ _
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).naturality f).symm

/-- The tower of mapping cones sends quasi-isomorphisms between K-injective complexes to
quasi-isomorphisms, with no exactness hypothesis on `G`: they are homotopy equivalences. -/
theorem quasiIso_coneToConst_map_of_isKInjective {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    [K.IsKInjective] [L.IsKInjective] (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((coneToConst τ).map f) := by
  obtain ⟨e, rfl⟩ := (IsKInjective.quasiIso_iff f).1 inferInstance
  have : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map e.hom) :=
    (G.mapHomotopyEquiv e).quasiIso_hom
  exact quasiIso_coneToConst_map τ e.hom

/-- The `n`-th term of the tower of mapping cones on `K` has vanishing `lim¹` if `G` applied to the
`(n + 1)`-st term of `K` does. -/
theorem subsingleton_limOne_coneToConst (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (h : Subsingleton (G.obj (K.X (n + 1))).limOne) :
    Subsingleton (((coneToConst τ).obj K).X n).limOne := by
  -- `mappingCone.id_X` decomposes the identity of the `n`-th term of the cone through `G` of the
  -- `(n + 1)`-st term of `K` and the constant tower on the `n`-th term.
  rw [coneToConst_obj]
  exact subsingleton_limOne_of_add_eq_id h (subsingleton_limOne_const (K.X n)) _ _ _ _
    (mappingCone.id_X _ n (n + 1) rfl)

variable {τ}

section Eval

variable {n : ℕ} {K X : CochainComplex (ModuleCat.{v} R) ℤ} {φ : X ⟶ K}
  (e : (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex _).obj
    ((G.mapHomologicalComplex (.up ℤ)).obj K) ≅ X)
  (comm : (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex _).map
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ≫ (constComplexEvalIso n K).hom = e.hom ≫ φ)

/-- The `n`-th level of the tower of mapping cones on `K` is the mapping cone of `φ : X ⟶ K`, given
an identification `e` of the `n`-th level of `G K` with `X` that identifies `τ` with `φ`. -/
def coneToConstEvalIso :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex _).obj
      ((coneToConst τ).obj K) ≅ mappingCone φ :=
  mappingCone.mapHomologicalComplexIso _ _ ≪≫
    mappingCone.mapIso e (constComplexEvalIso n K) comm

/-- In level `n`, the map from the constant tower on `K` to the tower of mapping cones is the
inclusion of `K` into the mapping cone of `φ`. -/
@[reassoc]
theorem map_coneToConstInr_app_comp_coneToConstEvalIso_hom :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)).mapHomologicalComplex _).map
      ((coneToConstInr τ).app K) ≫ (coneToConstEvalIso e comm).hom =
        (constComplexEvalIso n K).hom ≫ mappingCone.inr φ := by
  -- Write the complex of towers as a mapping cone (`coneToConst_obj`), so that the lemmas on
  -- mapping cones apply.
  dsimp only [coneToConst, NatTrans.mappingConeFunctor, coneToConstEvalIso]
  rw [coneToConstInr_app, Iso.trans_hom, ← Category.assoc, mappingCone.map_inr]
  exact (mappingCone.triangleMap _ _ _ _ comm).comm₂

/-- The transitions of the tower of mapping cones: if the transition `(G K)ₘ ⟶ (G K)ₙ` is identified
with `ρ : Y ⟶ X`, then the transition between the cones of `ψ : Y ⟶ K` and `φ : X ⟶ K` is the map of
mapping cones given by `ρ` on the source and the identity on the target. -/
theorem transition_comp_coneToConstEvalIso_hom {m : ℕ} {Y : CochainComplex (ModuleCat.{v} R) ℤ}
    {ψ : Y ⟶ K} (e' : (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op m)).mapHomologicalComplex _).obj
      ((G.mapHomologicalComplex (.up ℤ)).obj K) ≅ Y)
    (comm' : (((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op m)).mapHomologicalComplex _).map
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ≫ (constComplexEvalIso m K).hom =
        e'.hom ≫ ψ)
    (f : op m ⟶ op n) (ρ : Y ⟶ X)
    (hρ : (NatTrans.mapHomologicalComplex ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).map f) _).app
      ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫ e.hom = e'.hom ≫ ρ)
    (hψ : ψ ≫ 𝟙 K = ρ ≫ φ) :
    (NatTrans.mapHomologicalComplex ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).map f) _).app
        ((coneToConst τ).obj K) ≫ (coneToConstEvalIso e comm).hom =
      (coneToConstEvalIso e' comm').hom ≫ mappingCone.map ψ φ ρ (𝟙 K) hψ := by
  have hconst : (NatTrans.mapHomologicalComplex ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).map f) _).app
      (((Functor.const ℕᵒᵖ).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (constComplexEvalIso n K).hom = (constComplexEvalIso m K).hom ≫ 𝟙 K := by
    ext i : 1
    simp
  -- Write the complex of towers as a mapping cone (`coneToConst_obj`), so that the lemmas on
  -- mapping cones apply.
  dsimp only [coneToConst, NatTrans.mappingConeFunctor, coneToConstEvalIso]
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc,
    mappingCone.mapHomologicalComplexIso_hom_naturality_assoc]
  congr 1
  refine (mappingCone.map_comp _ _ _ _ _ _ _ _ comm).symm.trans
    (Eq.trans ?_ (mappingCone.map_comp _ _ _ _ _ comm' _ _ _))
  -- `congr 1` closes the goals on the source and on the target with `hρ` and `hconst`.
  congr 1

end Eval

section Lim

variable {F : ModuleCat.{v} R ⥤ ModuleCat.{v} R} [F.PreservesZeroMorphisms] {ε : F ⟶ 𝟭 _}
  (e : F ≅ G ⋙ limFunctor R)
  (he : ∀ Y, ε.app Y ≫ constLimIso.hom.app Y = e.hom.app Y ≫ (limFunctor R).map (τ.app Y))
  {K : CochainComplex (ModuleCat.{v} R) ℤ} (φ : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ K)
  (hφ : ∀ n, φ.f n = ε.app (K.X n))

/-- If `F` is the limit of `G`, then `F K` is the termwise limit of `G K`. -/
private def mapComplexIsoLim (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj K ≅
      (limComplexFunctor R).obj ((G.mapHomologicalComplex (.up ℤ)).obj K) :=
  ((Functor.mapHomologicalComplexCompIso e.symm _).app K).symm

include he hφ in
private theorem mapComplexIsoLim_comm : φ ≫ ((constLimComplexIso R).app K).hom =
    (mapComplexIsoLim e K).hom ≫
      (limComplexFunctor R).map ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) := by
  ext n : 1
  rw [HomologicalComplex.comp_f, hφ, Iso.app_hom, constLimComplexIso_hom_app_f]
  -- In degree `n`, `mapComplexIsoLim` is `e` for `K.X n`, by definition.
  exact he (K.X n)

/-- If `F Y` is the limit of the tower `G Y`, naturally in `Y` and compatibly with the maps to `Y`,
then the mapping cone of `F K ⟶ K` is the termwise limit of the tower of mapping cones on `K`. -/
def mappingConeIsoLimConeToConst :
    mappingCone φ ≅ (limComplexFunctor R).obj ((coneToConst τ).obj K) :=
  mappingCone.mapIso (mapComplexIsoLim e K) ((constLimComplexIso R).app K)
      (mapComplexIsoLim_comm e he φ hφ) ≪≫
    (mappingCone.mapHomologicalComplexIso _ _).symm

/-- Under `mappingConeIsoLimConeToConst`, the inclusion of `K` into the mapping cone is the limit of
the inclusions into the levels, applied to constant families. -/
@[reassoc]
theorem inr_comp_mappingConeIsoLimConeToConst_hom :
    mappingCone.inr φ ≫ (mappingConeIsoLimConeToConst e he φ hφ).hom =
      (constLimComplexIso R).hom.app K ≫
        (limComplexFunctor R).map ((coneToConstInr τ).app K) := by
  -- Write the complex of towers as a mapping cone (`coneToConst_obj`), so that the lemmas on
  -- mapping cones apply.
  dsimp only [coneToConst, NatTrans.mappingConeFunctor, mappingConeIsoLimConeToConst]
  rw [coneToConstInr_app, Iso.trans_hom, ← Category.assoc, Iso.symm_hom, Iso.comp_inv_eq,
    Category.assoc, mappingCone.map_inr]
  exact (mappingCone.triangleMap _ _ _ _ (mapComplexIsoLim_comm e he φ hφ)).comm₂

end Lim

end Complex

section Derived

variable {R : Type u} [Ring R] {G : ModuleCat.{u} R ⥤ ModuleTower.{u} R} [G.Additive]
  (τ : G ⟶ Functor.const ℕᵒᵖ)
  [HasDerivedCategory.{w} (ModuleTower.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- The tower of mapping cones on the functorial K-injective replacement inverts quasi-isomorphisms
after localization. -/
theorem quasiIso_isInvertedBy_injectiveReplacement_comp_coneToConst_comp_Q :
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)).IsInvertedBy
      ((injectiveReplacement _ ⋙ coneToConst τ) ⋙ Q) := fun _ _ f hf ↦ by
  have : QuasiIso ((injectiveReplacement (ModuleCat.{u} R)).map f) :=
    (quasiIso_injectiveReplacement_map_iff f).2 hf
  have := quasiIso_coneToConst_map_of_isKInjective τ ((injectiveReplacement _).map f)
  dsimp only [Functor.comp_map]
  infer_instance

/-- The functor from `D(R)` to the derived category of towers induced by the tower of mapping cones
of `τ : G J ⟶ J` on K-injective complexes `J` (`TauCeti.ModuleTower.derivedConeToConstObjIso`). -/
def derivedConeToConst :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleTower.{u} R) :=
  Localization.lift _ (quasiIso_isInvertedBy_injectiveReplacement_comp_coneToConst_comp_Q τ) Q

@[no_expose]
instance : Localization.Lifting Q (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    ((injectiveReplacement _ ⋙ coneToConst τ) ⋙ Q) (derivedConeToConst τ) :=
  Localization.liftingLift _
    (quasiIso_isInvertedBy_injectiveReplacement_comp_coneToConst_comp_Q τ) _

/-- On a complex, `derivedConeToConst τ` is the tower of mapping cones on its functorial K-injective
replacement. -/
def derivedConeToConstFactors : Q ⋙ derivedConeToConst τ ≅
    (injectiveReplacement _ ⋙ coneToConst τ) ⋙ Q :=
  Localization.Lifting.iso Q (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)) _ _

/-- The natural map from the constant tower on `M` to `derivedConeToConst τ M`, induced by the
inclusions into the mapping cones. -/
def constToDerivedConeToConst :
    (Functor.const ℕᵒᵖ : ModuleCat.{u} R ⥤ ModuleTower.{u} R).mapDerivedCategory ⟶
      derivedConeToConst τ :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    ((Functor.const ℕᵒᵖ).mapHomologicalComplex _ ⋙ Q)
    ((injectiveReplacement _ ⋙ coneToConst τ) ⋙ Q) _ _
    (Functor.whiskerRight (coneToConstInr τ ≫
      Functor.whiskerRight (ιInjectiveReplacement _) (coneToConst τ)) Q)

/-- On a complex `K`, the map from the constant tower is the inclusion into the mapping cones on
`K`, followed by the map induced by the K-injective replacement of `K`. -/
theorem constToDerivedConeToConst_app_Q_obj (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (constToDerivedConeToConst τ).app (Q.obj K) =
      (Functor.const ℕᵒᵖ).mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((coneToConstInr τ).app K ≫
          (coneToConst τ).map ((ιInjectiveReplacement _).app K)) ≫
            (derivedConeToConstFactors τ).inv.app K :=
  Localization.liftNatTrans_app ..

/-- On a K-injective complex `J`, `derivedConeToConst τ` is the tower of mapping cones on `J`. -/
def derivedConeToConstObjIso (J : CochainComplex (ModuleCat.{u} R) ℤ) [J.IsKInjective] :
    Q.obj ((coneToConst τ).obj J) ≅ (derivedConeToConst τ).obj (Q.obj J) :=
  have := quasiIso_coneToConst_map_of_isKInjective τ (K := J) ((ιInjectiveReplacement _).app J)
  asIso (Q.map ((coneToConst τ).map ((ιInjectiveReplacement _).app J))) ≪≫
    ((derivedConeToConstFactors τ).app J).symm

/-- On a K-injective complex `J`, the map from the constant tower on `J` is the inclusion into the
mapping cones on `J`. -/
@[reassoc]
theorem Q_map_coneToConstInr_app_comp_derivedConeToConstObjIso_hom
    (J : CochainComplex (ModuleCat.{u} R) ℤ) [J.IsKInjective] :
    Q.map ((coneToConstInr τ).app J) ≫ (derivedConeToConstObjIso τ J).hom =
      (Functor.const ℕᵒᵖ).mapDerivedCategoryFactors.inv.app J ≫
        (constToDerivedConeToConst τ).app (Q.obj J) := by
  rw [constToDerivedConeToConst_app_Q_obj, Iso.inv_hom_id_app_assoc, Functor.map_comp,
    Category.assoc]
  -- By definition, `derivedConeToConstObjIso` is the second factor followed by the third.
  rfl

/-- The natural map from `M` to the derived limit of `derivedConeToConst τ M`: the isomorphism from
`M` to the derived limit of the constant tower on `M`, followed by the derived limit of the
inclusions into the mapping cones. -/
def toDerivedLimitConeToConst :
    𝟭 (DerivedCategory (ModuleCat.{u} R)) ⟶ derivedConeToConst τ ⋙ derivedLimit R :=
  (constDerivedLimitIso R).hom ≫
    Functor.whiskerRight (constToDerivedConeToConst τ) (derivedLimit R)

/-- The map to the derived limit on a K-injective complex `J`, in terms of the homotopy limit of the
constant tower on `J` and the inclusions into the mapping cones on `J`. -/
theorem toDerivedLimitConeToConst_app_Q_obj (J : CochainComplex (ModuleCat.{u} R) ℤ)
    [J.IsKInjective] :
    (toDerivedLimitConeToConst τ).app (Q.obj J) =
      Q.map ((constLimComplexIso R).hom.app J ≫ homotopyLimitLift _) ≫
        (derivedLimitFactors R).inv.app _ ≫
          (derivedLimit R).map (Q.map ((coneToConstInr τ).app J)) ≫
            (derivedLimit R).map (derivedConeToConstObjIso τ J).hom := by
  rw [← (derivedLimit R).map_comp, Q_map_coneToConstInr_app_comp_derivedConeToConstObjIso_hom,
    (derivedLimit R).map_comp, toDerivedLimitConeToConst, NatTrans.comp_app,
    constDerivedLimitIso_hom_app_Q_obj]
  simp only [Category.assoc, Functor.whiskerRight_app]

variable {τ} {F : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [F.PreservesZeroMorphisms] {ε : F ⟶ 𝟭 _}
  {J : CochainComplex (ModuleCat.{u} R) ℤ} [J.IsKInjective]
  (φ : (F.mapHomologicalComplex (.up ℤ)).obj J ⟶ J) (hφ : ∀ n, φ.f n = ε.app (J.X n))

include hφ

/-- **The derived limit of the tower of mapping cones.** Let `J` be a K-injective complex such that
`lim¹` of the towers `G Jⁱ` vanishes. If `F Y` is the limit of the tower `G Y`, naturally in `Y` and
compatibly with the maps to `Y`, then the map from `J` to the derived limit of `derivedConeToConst
τ` is isomorphic to the inclusion of `J` into the mapping cone of `F J ⟶ J`. -/
theorem exists_Q_obj_mappingCone_iso_derivedLimit
    (hJ : ∀ i, Subsingleton (G.obj (J.X i)).limOne) (e : F ≅ G ⋙ limFunctor R)
    (he : ∀ Y, ε.app Y ≫ constLimIso.hom.app Y = e.hom.app Y ≫ (limFunctor R).map (τ.app Y)) :
    ∃ e' : Q.obj (mappingCone φ) ≅ (derivedConeToConst τ ⋙ derivedLimit R).obj (Q.obj J),
      Q.map (mappingCone.inr φ) ≫ e'.hom = (toDerivedLimitConeToConst τ).app (Q.obj J) := by
  refine ⟨Q.mapIso (mappingConeIsoLimConeToConst e he φ hφ) ≪≫
    (derivedLimitIsoLimComplex _ fun n ↦ subsingleton_limOne_coneToConst τ J n (hJ _)).symm ≪≫
      (derivedLimit R).mapIso (derivedConeToConstObjIso τ J), ?_⟩
  have h₁ : mappingCone.inr φ ≫ (mappingConeIsoLimConeToConst e he φ hφ).hom ≫ homotopyLimitLift _ =
      ((constLimComplexIso R).hom.app J ≫ homotopyLimitLift _) ≫
        (homotopyLimitFunctor R).map ((coneToConstInr τ).app J) := by
    rw [inr_comp_mappingConeIsoLimConeToConst_hom_assoc, Category.assoc,
      homotopyLimitLift_naturality]
  have h₂ : (derivedLimitFactors R).inv.app _ ≫
      (derivedLimit R).map (Q.map ((coneToConstInr τ).app J)) =
        Q.map ((homotopyLimitFunctor R).map ((coneToConstInr τ).app J)) ≫
          (derivedLimitFactors R).inv.app _ :=
    ((derivedLimitFactors R).inv.naturality _).symm
  rw [toDerivedLimitConeToConst_app_Q_obj, reassoc_of% h₂, ← Functor.map_comp_assoc, ← h₁]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, derivedLimitIsoLimComplex_inv,
    Functor.map_comp, Category.assoc]

/-- **The levels of the tower of mapping cones.** Let `J` be a K-injective complex. If `F Y` is the
`n`-th level of the tower `G Y`, naturally in `Y` and compatibly with the maps to `Y`, then the map
from `J` to the `n`-th level of `derivedConeToConst τ` is isomorphic to the inclusion of `J` into
the mapping cone of `F J ⟶ J`. -/
theorem exists_Q_obj_mappingCone_iso_eval {n : ℕ}
    (e : G ⋙ (evaluation ℕᵒᵖ (ModuleCat.{u} R)).obj (op n) ≅ F)
    (he : ∀ Y, (τ.app Y).app (op n) = e.hom.app Y ≫ ε.app Y) :
    ∃ e' : Q.obj (mappingCone φ) ≅ (derivedConeToConst τ ⋙
        ((evaluation ℕᵒᵖ (ModuleCat.{u} R)).obj (op n)).mapDerivedCategory).obj (Q.obj J),
      Q.map (mappingCone.inr φ) ≫ e'.hom =
        (toDerivedLimitConeToConst τ ≫ Functor.whiskerLeft _ (derivedLimitπNatTrans R n)).app
          (Q.obj J) := by
  let ev := (evaluation ℕᵒᵖ (ModuleCat.{u} R)).obj (op n)
  -- In each degree `eJ` is `e`.
  let eJ : (ev.mapHomologicalComplex _).obj ((G.mapHomologicalComplex (.up ℤ)).obj J) ≅
      (F.mapHomologicalComplex (.up ℤ)).obj J :=
    (Functor.mapHomologicalComplexCompIso e _).app J
  have comm : (ev.mapHomologicalComplex _).map
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app J) ≫ (constComplexEvalIso n J).hom =
        eJ.hom ≫ φ := by
    ext i : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hφ, constComplexEvalIso_hom_f]
    -- In degree `i` the left side is the `n`-th level of `τ` on `J.X i`, by definition of
    -- `Functor.mapHomologicalComplex`.
    exact (Category.comp_id _).trans (he (J.X i))
  refine ⟨Q.mapIso (coneToConstEvalIso eJ comm).symm ≪≫
    (ev.mapDerivedCategoryFactors.app _).symm ≪≫
      ev.mapDerivedCategory.mapIso (derivedConeToConstObjIso τ J), ?_⟩
  have h₁ : (constComplexEvalIso n J).inv ≫
      (ev.mapHomologicalComplex _).map ((coneToConstInr τ).app J) =
        mappingCone.inr φ ≫ (coneToConstEvalIso eJ comm).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      map_coneToConstInr_app_comp_coneToConstEvalIso_hom]
  have h₂ : ev.mapDerivedCategoryFactors.inv.app _ ≫
      ev.mapDerivedCategory.map (Q.map ((coneToConstInr τ).app J)) =
        Q.map ((ev.mapHomologicalComplex _).map ((coneToConstInr τ).app J)) ≫
          ev.mapDerivedCategoryFactors.inv.app _ :=
    (ev.mapDerivedCategoryFactors.inv.naturality _).symm
  have h₃ : (derivedLimit R).map ((constToDerivedConeToConst τ).app (Q.obj J)) ≫
      (derivedLimitπNatTrans R n).app _ = (derivedLimitπNatTrans R n).app _ ≫
        ev.mapDerivedCategory.map ((constToDerivedConeToConst τ).app (Q.obj J)) :=
    (derivedLimitπNatTrans R n).naturality _
  have h₄ := constDerivedLimitIso_hom_app_comp_derivedLimitπNatTrans_app_Q_obj J n
  rw [NatTrans.comp_app, toDerivedLimitConeToConst, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.assoc, h₃, reassoc_of% h₄, ← ev.mapDerivedCategory.map_comp,
    ← Q_map_coneToConstInr_app_comp_derivedConeToConstObjIso_hom, ev.mapDerivedCategory.map_comp,
    reassoc_of% h₂, ← Functor.map_comp_assoc, h₁]
  simp [ev]

end Derived

end TauCeti.ModuleTower
