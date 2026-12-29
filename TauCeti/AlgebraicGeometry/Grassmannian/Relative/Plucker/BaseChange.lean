/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker.ProjectiveBundle
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChangeOfIso
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence

/-!
# Base change of the Plücker embedding

Let `f : Y ⟶ X` be a morphism of schemes, `E` a quasi-coherent module on `X` and `k` a natural
number. This file proves that the Plücker embedding `G(k, E) ⟶ P(⋀ᵏ E)`
(`AlgebraicGeometry.Scheme.Modules.pluckerEmbedding`) and its identification of the pullback of
`𝒪(1)` with the determinant of the universal quotient
(`AlgebraicGeometry.Scheme.Modules.Hom.pluckerEmbeddingTwistIso`) commute with base change along
`f`.

The comparison of projective bundles is `P(⋀ᵏ f^* E) ⟶ P(⋀ᵏ E)`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomOfIso`) for the
identification `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`
(`AlgebraicGeometry.Scheme.Hom.pullbackExteriorPowerQuasicoherentIso`): the isomorphism
`P(⋀ᵏ f^* E) ≅ P(f^* ⋀ᵏ E)` it induces, followed by the base change `P(f^* ⋀ᵏ E) ⟶ P(⋀ᵏ E)` of the
projective bundle. It forms a cartesian square over `f`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isPullback_pullbackHomOfIso`), and it
comes with an identification of the pullback of `𝒪(1)` with `𝒪(1)`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomOfIsoTwistingSheafIso`).

The square of Plücker embeddings is reduced to three squares that are already known: the Plücker
morphism `G(k, E) ⟶ G(1, ⋀ᵏ E)` commutes with base change
(`AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_grassmannianPlucker`), and the
identification `G(1, F) ≅ P(F)` is natural in `F`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_grassmannianOneIso_hom`) and commutes with
base change (`AlgebraicGeometry.Scheme.Hom.grassmannianPullbackHom_grassmannianOneIso_hom`). The
comparison of `𝒪(1)` with the determinant is reduced in the same way to its naturality and base
change for rank-one quotients; what remains is that the two identifications of `(t ≫ f)^* ⋀ᵏ E`
with `⋀ᵏ t^* f^* E` agree (`TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.pullbackExteriorPowerQuasicoherentIso f E k`: the identification
  `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`, with the pullback of `⋀ᵏ E` taken as a quasi-coherent sheaf.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_pluckerEmbedding` and
  `AlgebraicGeometry.Scheme.Hom.isPullback_pluckerEmbedding_pullbackGrassmannianHom`: the Plücker
  embedding of `f^* E` is the base change of that of `E`.
* `Hom.grassmannianClassifyingHom_pluckerEmbedding_of_pullbackComp`, in the namespace
  `AlgebraicGeometry.Scheme.Modules`: the same square on points.
* `Hom.pluckerEmbeddingTwistIso_hom_of_pullbackComp`, in the same namespace: the identification of
  the pullback of `𝒪(1)` with the determinant of the classified quotient commutes with base
  change.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its Plücker embedding.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- The identification of the pullback of `⋀ᵏ E`, as a quasi-coherent sheaf, with `⋀ᵏ f^* E`: the
identification with the pullback of the underlying module, followed by `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`. -/
def pullbackExteriorPowerQuasicoherentIso :
    Iso (C := Y.Modules)
      ((QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩).obj
      ((exteriorPower k).obj ((Modules.pullback f).obj E)) :=
  ((QuasicoherentSheaf.pullbackCompιIso f).app ⟨(exteriorPower k).obj E, inferInstance⟩ :
      Iso (C := Y.Modules)
        ((QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩).obj
        ((Modules.pullback f).obj ((exteriorPower k).obj E))) ≪≫
    E.pullbackExteriorPowerIso f k

/-- The identification `f.pullbackExteriorPowerQuasicoherentIso E k` is the identification of the
underlying module of the quasi-coherent pullback followed by `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`. -/
theorem pullbackExteriorPowerQuasicoherentIso_hom :
    (f.pullbackExteriorPowerQuasicoherentIso E k).hom =
      (QuasicoherentSheaf.pullbackCompιIso f).hom.app ⟨(exteriorPower k).obj E, inferInstance⟩ ≫
        (E.pullbackExteriorPowerIso f k).hom :=
  (rfl)

/-- Read on the pullback of the underlying module, the identification
`f.pullbackExteriorPowerQuasicoherentIso E k` is `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`. -/
@[reassoc]
theorem pullbackCompιIso_inv_app_pullbackExteriorPowerQuasicoherentIso_hom :
    ((QuasicoherentSheaf.pullbackCompιIso f).inv.app ⟨(exteriorPower k).obj E, inferInstance⟩ :
        (Modules.pullback f).obj ((exteriorPower k).obj E) ⟶
          ((QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩).obj) ≫
        (f.pullbackExteriorPowerQuasicoherentIso E k).hom =
      (E.pullbackExteriorPowerIso f k).hom := by
  rw [pullbackExteriorPowerQuasicoherentIso_hom]
  -- `pullbackCompιIso` is an isomorphism of functors to `SheafOfModules Y.ringCatSheaf`, while the
  -- composite is formed in `Y.Modules`; the two categories agree only up to unfolding.
  erw [Iso.inv_hom_id_app_assoc]

/-- Equal epimorphisms induce equal morphisms of relative Grassmannians. The `Epi` arguments are
implicit rather than instance arguments, so that they are read off the goal: instance search does
not find them for composites whose objects are stated as sheaves of modules over
`Z.ringCatSheaf`. -/
private theorem grassmannianComap_congr {Z : Scheme.{u}} {M M' : Z.Modules} [M.IsQuasicoherent]
    [M'.IsQuasicoherent] {p p' : M' ⟶ M} {hp : Epi p} {hp' : Epi p'} (h : p = p') {n : ℕ} :
    Modules.Hom.grassmannianComap p n = Modules.Hom.grassmannianComap p' n := by
  subst h
  rfl

/-- **The Plücker embedding commutes with base change.** For `f : Y ⟶ X`, the comparisons
`G(k, f^* E) ⟶ G(k, E)` and `P(⋀ᵏ f^* E) ⟶ P(⋀ᵏ E)` intertwine the Plücker embeddings of `f^* E`
and `E`. -/
@[reassoc]
theorem pullbackGrassmannianHom_pluckerEmbedding :
    f.pullbackGrassmannianHom E k ≫ pluckerEmbedding E k =
      pluckerEmbedding ((Modules.pullback f).obj E) k ≫
        projectiveBundle.pullbackHomOfIso f ⟨(exteriorPower k).obj E, inferInstance⟩
          ⟨(exteriorPower k).obj ((Modules.pullback f).obj E), inferInstance⟩
          (f.pullbackExteriorPowerQuasicoherentIso E k) := by
  have h₁ := f.pullbackGrassmannianHom_grassmannianPlucker_assoc E k
    (grassmannianOneIso ((exteriorPower k).obj E)).hom
  -- Instance search does not find these: the source of the identification is stated as a sheaf
  -- of modules over `Y.ringCatSheaf`, which is `Y.Modules` only up to unfolding.
  have : IsIso (C := Y.Modules) (f.pullbackExteriorPowerQuasicoherentIso E k).hom :=
    Iso.isIso_hom (C := Y.Modules) _
  have : Epi (C := Y.Modules) (f.pullbackExteriorPowerQuasicoherentIso E k).hom :=
    IsIso.epi_of_iso (C := Y.Modules) _
  have h₂ :=
    f.grassmannianPullbackHom_grassmannianOneIso_hom ⟨(exteriorPower k).obj E, inferInstance⟩
  have h₃ := Modules.Hom.grassmannianComap_grassmannianOneIso_hom
    (f.pullbackExteriorPowerQuasicoherentIso E k).hom
  have h₄ : Modules.Hom.grassmannianComap (f.pullbackExteriorPowerQuasicoherentIso E k).hom 1 ≫
      Modules.Hom.grassmannianComap (E' := (Modules.pullback f).obj ((exteriorPower k).obj E))
        (E := ((QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩).obj)
        ((QuasicoherentSheaf.pullbackCompιIso f).app
          ⟨(exteriorPower k).obj E, inferInstance⟩).inv 1 =
      Modules.Hom.grassmannianComap (E.pullbackExteriorPowerIso f k).hom 1 := by
    -- The second factor is a component of `pullbackCompιIso`, a morphism of
    -- `SheafOfModules Y.ringCatSheaf`, while `grassmannianComap_comp` is stated in `Y.Modules`; the
    -- two categories agree only up to unfolding.
    erw [Modules.Hom.grassmannianComap_comp]
    exact grassmannianComap_congr (M' := (Modules.pullback f).obj ((exteriorPower k).obj E))
      (M := (exteriorPower k).obj ((Modules.pullback f).obj E))
      (f.pullbackCompιIso_inv_app_pullbackExteriorPowerQuasicoherentIso_hom E k)
  rw [pluckerEmbedding_def, pluckerEmbedding_def, Category.assoc, h₁,
    projectiveBundle.pullbackHomOfIso_def f ⟨(exteriorPower k).obj E, inferInstance⟩
      ⟨(exteriorPower k).obj ((Modules.pullback f).obj E), inferInstance⟩
      (f.pullbackExteriorPowerQuasicoherentIso E k)]
  refine congrArg (_ ≫ ·) ?_
  rw [← reassoc_of% h₃, ← h₂]
  -- `h₂` is about `grassmannianPullbackHom` of a component of `pullbackCompιIso`, a morphism of
  -- `SheafOfModules Y.ringCatSheaf`; unfolding it in `Y.Modules` crosses the same unfolding.
  erw [Modules.Hom.grassmannianPullbackHom_def]
  rw [← reassoc_of% h₄]
  simp only [Category.assoc]

/-- **The Plücker embedding of `f^* E` is the base change of that of `E`**: the comparisons
`G(k, f^* E) ⟶ G(k, E)` and `P(⋀ᵏ f^* E) ⟶ P(⋀ᵏ E)` and the two Plücker embeddings form a
cartesian square. -/
theorem isPullback_pluckerEmbedding_pullbackGrassmannianHom :
    IsPullback (f.pullbackGrassmannianHom E k) (pluckerEmbedding ((Modules.pullback f).obj E) k)
      (pluckerEmbedding E k)
      (projectiveBundle.pullbackHomOfIso f ⟨(exteriorPower k).obj E, inferInstance⟩
        ⟨(exteriorPower k).obj ((Modules.pullback f).obj E), inferInstance⟩
        (f.pullbackExteriorPowerQuasicoherentIso E k)) := by
  refine IsPullback.of_bot (h₃₁ := f)
    (v₂₁ := projectiveBundle.projection Y ((exteriorPower k).obj ((Modules.pullback f).obj E))) ?_
    (f.pullbackGrassmannianHom_pluckerEmbedding E k)
    (projectiveBundle.isPullback_pullbackHomOfIso f _ _ _).flip
  rw [pluckerEmbedding_projection, pluckerEmbedding_projection]
  exact (f.isPullback_pullbackGrassmannianHom E k).flip

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y T : Scheme.{u}} {f : Y ⟶ X} {E : X.Modules} [E.IsQuasicoherent] {k : ℕ}
  {t : T ⟶ Y} {Q : FiniteLocallyFreeSheaf T}
  (q : (pullback t).obj ((pullback f).obj E) ⟶ Q.obj) [Epi q]
  (q₀ : (pullback (t ≫ f)).obj E ⟶ Q.obj) [Epi q₀]
  (hq : (pullbackComp t f).inv.app E ≫ q = q₀) (hk : ∀ x, Q.rank x = k)

include hq in
/-- **The base change of the Plücker embedding on points.** For `t : T ⟶ Y`, let
`q : t^* f^* E ⟶ Q` be a quotient of rank `k` and `q₀` the same quotient of
`(t ≫ f)^* E ≅ t^* f^* E`. The point of `P(⋀ᵏ f^* E)` defined by `q`, followed by
`P(⋀ᵏ f^* E) ⟶ P(⋀ᵏ E)`, is the point of `P(⋀ᵏ E)` defined by `q₀`. -/
theorem Hom.grassmannianClassifyingHom_pluckerEmbedding_of_pullbackComp :
    q₀.grassmannianClassifyingHom hk ≫ pluckerEmbedding E k =
      (q.grassmannianClassifyingHom hk ≫ pluckerEmbedding ((pullback f).obj E) k) ≫
        projectiveBundle.pullbackHomOfIso f ⟨(exteriorPower k).obj E, inferInstance⟩
          ⟨(exteriorPower k).obj ((pullback f).obj E), inferInstance⟩
          (f.pullbackExteriorPowerQuasicoherentIso E k) := by
  subst hq
  rw [← Hom.grassmannianClassifyingHom_pullbackGrassmannianHom_assoc,
    f.pullbackGrassmannianHom_pluckerEmbedding, Category.assoc]

/-- The identification `a^* 𝒪(1) ≅ L` attached to an invertible quotient `p : g^* F ⟶ L` depends on
the morphism `a : T ⟶ P(F)` only through `pullbackCongr`. -/
private theorem projectiveBundleTwistIso_hom_eq_of_eq {g : T ⟶ X} {F : X.Modules}
    [F.IsQuasicoherent] {L : FiniteLocallyFreeSheaf T} (p : (pullback g).obj F ⟶ L.obj) [Epi p]
    (hp : ∀ x, L.rank x = 1) {a b : T ⟶ projectiveBundle X F} (e : a = b)
    (ha : a ≫ (grassmannianOneIso F).inv = p.grassmannianClassifyingHom hp) :
    (p.projectiveBundleTwistIso hp a ha).hom =
      (pullbackCongr e).hom.app _ ≫ (p.projectiveBundleTwistIso hp b (e ▸ ha)).hom := by
  subst e
  rw [pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

omit [Epi q] [Epi q₀] in
include hq in
/-- The two identifications of `(t ≫ f)^* ⋀ᵏ E` with `⋀ᵏ t^* f^* E` agree after composing with
`⋀ᵏ q : ⋀ᵏ t^* f^* E ⟶ ⋀ᵏ Q`: through `(t ≫ f)^* ≅ t^* f^*` and the quasi-coherent pullback, or
directly through `(t ≫ f)^* ⋀ᵏ E ≅ ⋀ᵏ (t ≫ f)^* E`. -/
private theorem pullbackComp_inv_app_comp_exteriorPowerFiniteLocallyFree :
    (pullbackComp t f).inv.app ((exteriorPower k).obj E) ≫
      (pullback t).map ((QuasicoherentSheaf.pullbackCompιIso f).inv.app
        ⟨(exteriorPower k).obj E, inferInstance⟩) ≫
      (pullback t).map (f.pullbackExteriorPowerQuasicoherentIso E k).hom ≫
        (pullbackExteriorPowerIso t k ((pullback f).obj E)).hom ≫
          q.exteriorPowerFiniteLocallyFree k =
      (E.pullbackExteriorPowerIso (t ≫ f) k).hom ≫ q₀.exteriorPowerFiniteLocallyFree k := by
  subst hq
  have hc : (E.pullbackExteriorPowerIso (t ≫ f) k).hom ≫
      (exteriorPower k).map ((pullbackComp t f).inv.app E) =
      (pullbackComp t f).inv.app ((exteriorPower k).obj E) ≫
        (pullback t).map (E.pullbackExteriorPowerIso f k).hom ≫
          (((pullback f).obj E).pullbackExteriorPowerIso t k).hom := by
    simpa only [pullbackExteriorPowerIso_hom] using pullbackExteriorPowerComparison_comp t f k E
  have hm : (pullback t).map ((QuasicoherentSheaf.pullbackCompιIso f).inv.app
      ⟨(exteriorPower k).obj E, inferInstance⟩) ≫
        (pullback t).map (f.pullbackExteriorPowerQuasicoherentIso E k).hom =
      (pullback t).map (E.pullbackExteriorPowerIso f k).hom :=
    ((pullback t).map_comp _ _).symm.trans (congrArg (pullback t).map
      (f.pullbackCompιIso_inv_app_pullbackExteriorPowerQuasicoherentIso_hom E k))
  rw [Hom.exteriorPowerFiniteLocallyFree_comp, reassoc_of% hc, reassoc_of% hm]

/-- **The identification of `𝒪(1)` with the determinant commutes with base change.** In the
situation of `Hom.grassmannianClassifyingHom_pluckerEmbedding_of_pullbackComp`, write `a` for the
point of `P(⋀ᵏ f^* E)` defined by `q` and `b` for `P(⋀ᵏ f^* E) ⟶ P(⋀ᵏ E)`. The identification of the
pullback of `𝒪(1)` along the point defined by `q₀` with `⋀ᵏ Q` is the identification of `a^* 𝒪(1)`
with `⋀ᵏ Q`, through `(a ≫ b)^* 𝒪(1) ≅ a^* b^* 𝒪(1)` and the comparison
`b^* 𝒪(1) ≅ 𝒪(1)` of twisting sheaves. -/
theorem Hom.pluckerEmbeddingTwistIso_hom_of_pullbackComp :
    (q₀.pluckerEmbeddingTwistIso hk).hom =
      (pullbackCongr
          (q.grassmannianClassifyingHom_pluckerEmbedding_of_pullbackComp q₀ hq hk)).hom.app _ ≫
        (pullbackComp (q.grassmannianClassifyingHom hk ≫ pluckerEmbedding ((pullback f).obj E) k)
          (projectiveBundle.pullbackHomOfIso f ⟨(exteriorPower k).obj E, inferInstance⟩
            ⟨(exteriorPower k).obj ((pullback f).obj E), inferInstance⟩
            (f.pullbackExteriorPowerQuasicoherentIso E k))).inv.app _ ≫
        (pullback _).map (projectiveBundle.pullbackHomOfIsoTwistingSheafIso f
          ⟨(exteriorPower k).obj E, inferInstance⟩
          ⟨(exteriorPower k).obj ((pullback f).obj E), inferInstance⟩
          (f.pullbackExteriorPowerQuasicoherentIso E k) 1).hom ≫
        (q.pluckerEmbeddingTwistIso hk).hom := by
  have hk₁ := FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one hk
  -- Instance search does not find these: the source of the identification is stated as a sheaf
  -- of modules over `Y.ringCatSheaf`, which is `Y.Modules` only up to unfolding.
  have : IsIso (C := Y.Modules) (f.pullbackExteriorPowerQuasicoherentIso E k).hom :=
    Iso.isIso_hom (C := Y.Modules) _
  have : Epi (C := Y.Modules) (f.pullbackExteriorPowerQuasicoherentIso E k).hom :=
    IsIso.epi_of_iso (C := Y.Modules) _
  have : IsIso (C := SheafOfModules Y.ringCatSheaf)
      (f.pullbackExteriorPowerQuasicoherentIso E k).hom :=
    Iso.isIso_hom (C := SheafOfModules Y.ringCatSheaf) _
  have : Epi (C := SheafOfModules Y.ringCatSheaf)
      (f.pullbackExteriorPowerQuasicoherentIso E k).hom :=
    IsIso.epi_of_iso (C := SheafOfModules Y.ringCatSheaf) _
  have ha := q.grassmannianClassifyingHom_pluckerEmbedding_grassmannianOneIso_inv hk
  have h₁ := Hom.comp_mapOfEpi_grassmannianOneIso_inv
    (f.pullbackExteriorPowerQuasicoherentIso E k).hom _ hk₁ _ ha
  have h₃ := Hom.projectiveBundleTwistIso_comp_mapOfEpi_hom
    (f.pullbackExteriorPowerQuasicoherentIso E k).hom _ hk₁ _ ha
  subst hq
  have hq' := pullbackComp_inv_app_comp_exteriorPowerFiniteLocallyFree (k := k) q _ rfl
  have : Epi ((pullback t).map (f.pullbackExteriorPowerQuasicoherentIso E k).hom ≫
      (pullbackExteriorPowerIso t k ((pullback f).obj E)).hom ≫
        q.exteriorPowerFiniteLocallyFree k) :=
    epi_comp' (Functor.map_epi _ _) inferInstance
  have h₂ := Hom.projectiveBundleTwistIso_comp_projectiveBundlePullbackHom_hom
    (F := ⟨(exteriorPower k).obj E, inferInstance⟩) _ _ hq' hk₁ _ h₁
  have H : ((pullbackComp t f).inv.app E ≫ q).grassmannianClassifyingHom hk ≫
      pluckerEmbedding E k =
      ((q.grassmannianClassifyingHom hk ≫ pluckerEmbedding ((pullback f).obj E) k) ≫
        projectiveBundle.mapOfEpi
          (F := (QuasicoherentSheaf.pullback f).obj ⟨(exteriorPower k).obj E, inferInstance⟩)
          (G := ⟨(exteriorPower k).obj ((Modules.pullback f).obj E), inferInstance⟩)
          (f.pullbackExteriorPowerQuasicoherentIso E k).hom) ≫
        projectiveBundle.pullbackHom f ⟨(exteriorPower k).obj E, inferInstance⟩ := by
    rw [q.grassmannianClassifyingHom_pluckerEmbedding_of_pullbackComp _ rfl hk,
      projectiveBundle.pullbackHomOfIso_def f ⟨(exteriorPower k).obj E, inferInstance⟩
        ⟨(exteriorPower k).obj ((pullback f).obj E), inferInstance⟩
        (f.pullbackExteriorPowerQuasicoherentIso E k)]
    simp only [Category.assoc]
  rw [Hom.pluckerEmbeddingTwistIso_def, projectiveBundleTwistIso_hom_eq_of_eq _ hk₁ H, h₂, h₃,
    ← Hom.pluckerEmbeddingTwistIso_def,
    projectiveBundle.pullbackHomOfIsoTwistingSheafIso_hom f
      ⟨(exteriorPower k).obj E, inferInstance⟩
      ⟨(exteriorPower k).obj ((pullback f).obj E), inferInstance⟩
      (f.pullbackExteriorPowerQuasicoherentIso E k)]
  exact pullbackCongr_hom_app_pullbackComp_inv_app_map_of_eq_assoc
    (projectiveBundle.pullbackHomOfIso_def f ⟨(exteriorPower k).obj E, inferInstance⟩
      ⟨(exteriorPower k).obj ((pullback f).obj E), inferInstance⟩
      (f.pullbackExteriorPowerQuasicoherentIso E k)) _ H _ _ _ _

end AlgebraicGeometry.Scheme.Modules
