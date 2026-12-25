/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne.Naturality
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.DegreeOne
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne

/-!
# The Plücker embedding into the projective bundle of the exterior power

Let `E` be a quasi-coherent module on a scheme `X` and `k` a natural number. The Plücker morphism
`G(k, E) ⟶ G(1, ⋀ᵏ E)` (`AlgebraicGeometry.Scheme.Modules.grassmannianPlucker`) followed by the
isomorphism `G(1, ⋀ᵏ E) ≅ P(⋀ᵏ E)` (`AlgebraicGeometry.Scheme.Modules.grassmannianOneIso`) is the
Plücker embedding `G(k, E) ⟶ P(⋀ᵏ E)`. It is a closed immersion over `X`, for every quasi-coherent
`E` on every scheme `X`.

The Plücker embedding pulls `𝒪(1)` back to the determinant `⋀ᵏ Q` of the universal quotient
`π^* E ⟶ Q` of rank `k`, and the tautological quotient `⋀ᵏ E ⟶ 𝒪(1)` on `P(⋀ᵏ E)` to
`π^* ⋀ᵏ E ≅ ⋀ᵏ π^* E ⟶ ⋀ᵏ Q`. More generally, let `q : g^* E ⟶ Q` be a quotient of rank `k` on a
scheme `T` over `X`. The point of `P(⋀ᵏ E)` defined by `q` pulls the tautological quotient back to
`g^* ⋀ᵏ E ≅ ⋀ᵏ g^* E ⟶ ⋀ᵏ Q`.

In the extreme degrees, the Plücker embedding for `k = 1` is the isomorphism `G(1, E) ≅ P(E)`
through `⋀¹ E ≅ E`, and for `k = 0` it is an isomorphism, both sides being `X`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pluckerEmbedding E k`: the Plücker embedding.
* `AlgebraicGeometry.Scheme.Modules.Hom.pluckerEmbeddingTwistIso` and
  `AlgebraicGeometry.Scheme.Modules.grassmannianPluckerEmbeddingTwistIso`: the pullback of `𝒪(1)`
  along the point defined by a quotient `g^* E ⟶ Q`, respectively along the Plücker embedding, is
  `⋀ᵏ Q`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isClosedImmersion_pluckerEmbedding`: it is a closed immersion.
* `AlgebraicGeometry.Scheme.Modules.Hom.quotientOfMap_pluckerEmbeddingTwistIso_hom` and
  `AlgebraicGeometry.Scheme.Modules.quotientOfMap_grassmannianPluckerEmbeddingTwistIso_hom`: the
  isomorphisms above are compatible with the quotient maps.
* `AlgebraicGeometry.Scheme.Modules.pluckerEmbedding_one`: the case `k = 1`.
* `AlgebraicGeometry.Scheme.Modules.isIso_pluckerEmbedding_zero`: the case `k = 0`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its Plücker embedding.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace AlgebraicGeometry.Scheme.Modules

section Embedding

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- **The Plücker embedding** `G(k, E) ⟶ P(⋀ᵏ E)` of a quasi-coherent module `E` on a scheme `X`:
the Plücker morphism `G(k, E) ⟶ G(1, ⋀ᵏ E)` followed by the isomorphism `G(1, ⋀ᵏ E) ≅ P(⋀ᵏ E)`. -/
def pluckerEmbedding : grassmannian E k ⟶ projectiveBundle X ((exteriorPower k).obj E) :=
  grassmannianPlucker E k ≫ (grassmannianOneIso ((exteriorPower k).obj E)).hom

/-- The Plücker embedding is the Plücker morphism followed by `G(1, ⋀ᵏ E) ≅ P(⋀ᵏ E)`. -/
theorem pluckerEmbedding_def :
    pluckerEmbedding E k =
      grassmannianPlucker E k ≫ (grassmannianOneIso ((exteriorPower k).obj E)).hom :=
  (rfl)

/-- The Plücker embedding, read in `G(1, ⋀ᵏ E)`, is the Plücker morphism. -/
@[reassoc (attr := simp)]
theorem pluckerEmbedding_grassmannianOneIso_inv :
    pluckerEmbedding E k ≫ (grassmannianOneIso ((exteriorPower k).obj E)).inv =
      grassmannianPlucker E k := by
  rw [pluckerEmbedding_def, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The Plücker embedding lies over `X`. -/
@[reassoc (attr := simp)]
theorem pluckerEmbedding_projection :
    pluckerEmbedding E k ≫ projectiveBundle.projection X ((exteriorPower k).obj E) =
      grassmannianToBase E k := by
  rw [pluckerEmbedding_def, Category.assoc, grassmannianOneIso_hom_projection,
    grassmannianPlucker_toBase]

/-- **The Plücker embedding is a closed immersion**, for every quasi-coherent `E` on every
scheme `X`. -/
instance isClosedImmersion_pluckerEmbedding : IsClosedImmersion (pluckerEmbedding E k) := by
  rw [pluckerEmbedding_def]
  infer_instance

end Embedding

section Points

variable {X T : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {k : ℕ} {g : T ⟶ X}
  {Q : FiniteLocallyFreeSheaf T} (q : (pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = k)

/-- **The Plücker embedding on points.** The Plücker embedding sends the point of `G(k, E)`
classifying a quotient `q : g^* E ⟶ Q` of rank `k` to the point of `P(⋀ᵏ E) ≅ G(1, ⋀ᵏ E)`
classifying `g^* ⋀ᵏ E ≅ ⋀ᵏ g^* E ⟶ ⋀ᵏ Q`. -/
theorem Hom.grassmannianClassifyingHom_pluckerEmbedding_grassmannianOneIso_inv :
    (q.grassmannianClassifyingHom hk ≫ pluckerEmbedding E k) ≫
        (grassmannianOneIso ((exteriorPower k).obj E)).inv =
      ((E.pullbackExteriorPowerIso g k).hom ≫
        q.exteriorPowerFiniteLocallyFree k).grassmannianClassifyingHom
          (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one hk) := by
  rw [Category.assoc, pluckerEmbedding_grassmannianOneIso_inv,
    Hom.grassmannianClassifyingHom_grassmannianPlucker]

/-- The point of `P(⋀ᵏ E)` defined by a quotient `q : g^* E ⟶ Q` of rank `k` lies over `g`. -/
@[reassoc]
theorem Hom.grassmannianClassifyingHom_pluckerEmbedding_projection :
    (q.grassmannianClassifyingHom hk ≫ pluckerEmbedding E k) ≫
      projectiveBundle.projection X ((exteriorPower k).obj E) = g := by
  rw [Category.assoc, pluckerEmbedding_projection, Hom.grassmannianClassifyingHom_toBase]

/-- **The Plücker embedding pulls `𝒪(1)` back to the determinant, on points.** The point of
`P(⋀ᵏ E)` defined by a quotient `q : g^* E ⟶ Q` of rank `k` pulls `𝒪(1)` back to `⋀ᵏ Q`. -/
def Hom.pluckerEmbeddingTwistIso :
    (pullback (q.grassmannianClassifyingHom hk ≫ pluckerEmbedding E k)).obj
        (projectiveBundle.twistingSheaf X ((exteriorPower k).obj E) 1).obj ≅
      ((FiniteLocallyFreeSheaf.exteriorPower T k).obj Q).obj :=
  Hom.projectiveBundleTwistIso _ _ _
    (q.grassmannianClassifyingHom_pluckerEmbedding_grassmannianOneIso_inv hk)

/-- The identification of the pullback of `𝒪(1)` with `⋀ᵏ Q` carries the pullback of the
tautological quotient of `P(⋀ᵏ E)` to `g^* ⋀ᵏ E ≅ ⋀ᵏ g^* E ⟶ ⋀ᵏ Q`. -/
@[reassoc (attr := simp)]
theorem Hom.quotientOfMap_pluckerEmbeddingTwistIso_hom :
    projectiveBundle.quotientOfMap ⟨(exteriorPower k).obj E, inferInstance⟩
        (q.grassmannianClassifyingHom_pluckerEmbedding_projection hk) ≫
        (q.pluckerEmbeddingTwistIso hk).hom =
      (E.pullbackExteriorPowerIso g k).hom ≫ q.exteriorPowerFiniteLocallyFree k :=
  Hom.quotientOfMap_projectiveBundleTwistIso_hom _ _ _
    (q.grassmannianClassifyingHom_pluckerEmbedding_grassmannianOneIso_inv hk)

end Points

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]

section Twist

variable (k : ℕ)

/-- **The Plücker embedding pulls `𝒪(1)` back to the determinant** `⋀ᵏ Q` of the universal quotient
`Q` of `G(k, E)`. -/
def grassmannianPluckerEmbeddingTwistIso :
    (pullback (pluckerEmbedding E k)).obj
        (projectiveBundle.twistingSheaf X ((exteriorPower k).obj E) 1).obj ≅
      ((FiniteLocallyFreeSheaf.exteriorPower _ k).obj (grassmannianUniversalQuotient E k)).obj :=
  Hom.projectiveBundleTwistIso _ _ _
    ((pluckerEmbedding_grassmannianOneIso_inv E k).trans
      (grassmannianPlucker_eq_grassmannianClassifyingHom E k))

/-- The identification of the pullback of `𝒪(1)` with `⋀ᵏ Q` carries the pullback of the
tautological quotient of `P(⋀ᵏ E)` to `π^* ⋀ᵏ E ≅ ⋀ᵏ π^* E ⟶ ⋀ᵏ Q`. -/
@[reassoc (attr := simp)]
theorem quotientOfMap_grassmannianPluckerEmbeddingTwistIso_hom :
    projectiveBundle.quotientOfMap ⟨(exteriorPower k).obj E, inferInstance⟩
        (pluckerEmbedding_projection E k) ≫ (grassmannianPluckerEmbeddingTwistIso E k).hom =
      (E.pullbackExteriorPowerIso (grassmannianToBase E k) k).hom ≫
        (grassmannianUniversalQuotientπ E k).exteriorPowerFiniteLocallyFree k :=
  Hom.quotientOfMap_projectiveBundleTwistIso_hom _ _ _
    ((pluckerEmbedding_grassmannianOneIso_inv E k).trans
      (grassmannianPlucker_eq_grassmannianClassifyingHom E k))

end Twist

/-! ### Extreme degrees -/

/-- **The Plücker embedding in degree zero is an isomorphism**: `G(0, E)` and `P(⋀⁰ E)` are both
`X`. -/
instance isIso_pluckerEmbedding_zero : IsIso (pluckerEmbedding E 0) := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ((exteriorPower 0).obj E) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
      ((SheafOfModules.exteriorPowerZeroIso X.sheaf).app E).symm
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit X)
  have : IsIso (pluckerEmbedding E 0 ≫
      projectiveBundle.projection X ((exteriorPower 0).obj E)) := by
    rw [pluckerEmbedding_projection]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (projectiveBundle.projection X ((exteriorPower 0).obj E))

/-- **The Plücker morphism in degree one** is the isomorphism `G(1, E) ⟶ G(1, ⋀¹ E)` induced by
`⋀¹ E ≅ E`. -/
theorem grassmannianPlucker_one :
    grassmannianPlucker E 1 = E.exteriorPowerOneIso.hom.grassmannianComap 1 := by
  let e := eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj 1
    (grassmannianUniversalQuotient E 1)) ≪≫
      (grassmannianUniversalQuotient E 1).obj.exteriorPowerOneIso
  have he : ((E.pullbackExteriorPowerIso (grassmannianToBase E 1) 1).hom ≫
      (grassmannianUniversalQuotientπ E 1).exteriorPowerFiniteLocallyFree 1) ≫ e.hom =
      (pullback (grassmannianToBase E 1)).map E.exteriorPowerOneIso.hom ≫
        grassmannianUniversalQuotientπ E 1 := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Hom.exteriorPowerFiniteLocallyFree_one_comp_exteriorPowerOneIso_hom _)).trans ?_)
    exact pullbackExteriorPowerIso_hom_comp_exteriorPowerOneIso_hom_assoc _ E _
  have h := Hom.grassmannianClassifyingHom_grassmannianComap E.exteriorPowerOneIso.hom
    (grassmannianUniversalQuotientπ E 1) (rank_grassmannianUniversalQuotient E 1)
  rw [grassmannianClassifyingHom_grassmannianUniversalQuotientπ, Category.id_comp] at h
  rw [grassmannianPlucker_eq_grassmannianClassifyingHom, h]
  simp only [← he, Hom.grassmannianClassifyingHom_def]
  exact congrArg (· ≫ _) (Hom.grassmannianSection_comp_iso _ _ e _).symm

/-- **The Plücker embedding in degree one is `G(1, E) ≅ P(E)`**, through the isomorphism
`P(E) ⟶ P(⋀¹ E)` induced by `⋀¹ E ≅ E`. -/
theorem pluckerEmbedding_one :
    haveI : Epi (C := SheafOfModules X.ringCatSheaf) E.exteriorPowerOneIso.hom :=
      inferInstanceAs (Epi (C := X.Modules) E.exteriorPowerOneIso.hom)
    pluckerEmbedding E 1 = (grassmannianOneIso E).hom ≫
      projectiveBundle.mapOfEpi (F := ⟨(exteriorPower 1).obj E, inferInstance⟩)
        (G := ⟨E, inferInstance⟩) E.exteriorPowerOneIso.hom := by
  rw [pluckerEmbedding_def, grassmannianPlucker_one]
  exact Hom.grassmannianComap_grassmannianOneIso_hom _

end AlgebraicGeometry.Scheme.Modules
