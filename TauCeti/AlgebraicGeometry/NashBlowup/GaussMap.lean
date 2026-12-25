/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Coordinates
public import TauCeti.AlgebraicGeometry.NashBlowup.Basic
public import TauCeti.AlgebraicGeometry.NashModification.GraphClosure

/-!
# The Nash blowup as the closure of the graph of the Gauss map

Let `X` be a scheme locally of finite presentation over `Spec R` and `x : ι → Γ(X, ⊤)` a finite
family of functions whose differentials generate `Ω_{X/R}`. The main case is an immersion
`X ⟶ 𝔸(ι; Spec R)`, for instance a closed subscheme of an open subscheme of affine `n`-space, with
`x` the coordinates; there the instance
`TauCeti.AlgebraicGeometry.epi_coordinateDifferentials_of_isImmersion` applies.

Over the smooth locus of dimension `d` the quotient `𝒪_X^ι ⟶ Ω_{X/R}`, `e_j ↦ dx_j`, has rank `d`,
so it is classified by the **Gauss map** `Φ` from the smooth locus to the Grassmannian of rank-`d`
quotients of the free sheaf on `Spec R` with basis `ι` (`TauCeti.AlgebraicGeometry.gaussMap`). Over
a field, `Φ` sends a point `p` to the quotient `k^ι ⟶ Ω_{X/k} ⊗ κ(p)`, which is dual to the
inclusion of the tangent space at `p`.

The Nash blowup of `X` is the closure of the graph of the Gauss map in the product of `X` with the
Grassmannian (`TauCeti.AlgebraicGeometry.nashBlowupIsoGraphClosure`), and the Nash cotangent bundle
is the pullback of the universal quotient
(`TauCeti.AlgebraicGeometry.pullbackUniversalQuotientIsoNashCotangent`). In particular the closure
of the graph does not depend on the functions `x`, up to isomorphism over `X`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Introduction.
* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §1.4.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι : Type u} [Finite ι] (x : ι → Γ(X, ⊤))

/-- The morphism `e_j ↦ dx_j` to `Ω_{X/R}` from the pullback to `X` of the free sheaf on `Spec R`
with basis `ι`. -/
def pullbackCoordinateDifferentials :
    (Scheme.Modules.pullback (X ↘ Spec (.of R))).obj
      (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj ⟶ X.relativeDifferentials R :=
  (SheafOfModules.pullbackObjFreeIso (X ↘ Spec (.of R)).toRingCatSheafHom ι).hom ≫
    coordinateDifferentials R x

theorem pullbackCoordinateDifferentials_def :
    pullbackCoordinateDifferentials R x =
      (SheafOfModules.pullbackObjFreeIso (X ↘ Spec (.of R)).toRingCatSheafHom ι).hom ≫
        coordinateDifferentials R x :=
  (rfl)

/-- If the differentials of the functions `x` generate `Ω_{X/R}`, then so do the images of the basis
of the pulled back free sheaf. -/
instance epi_pullbackCoordinateDifferentials [Epi (coordinateDifferentials R x)] :
    Epi (pullbackCoordinateDifferentials R x) :=
  let e : (Scheme.Modules.pullback (X ↘ Spec (.of R))).obj
      (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj ≅ (FiniteLocallyFreeSheaf.free X ι).obj :=
    SheafOfModules.pullbackObjFreeIso (X ↘ Spec (.of R)).toRingCatSheafHom ι
  inferInstanceAs (Epi (e.hom ≫ coordinateDifferentials R x))

variable [LocallyOfFinitePresentation (X ↘ Spec (.of R))] [Epi (coordinateDifferentials R x)]
  (d : ℕ)

/-- The **Gauss map** of a scheme `X` over `Spec R` with functions `x` whose differentials generate
`Ω_{X/R}`, for instance the coordinates of an immersion into affine space: the morphism from the
smooth locus of dimension `d` to the Grassmannian of rank-`d` quotients of the free sheaf on
`Spec R` with basis `ι` which classifies the quotient `e_j ↦ dx_j`. -/
def gaussMap : (smoothLocusOfDim R X d).toScheme ⟶
    Scheme.Modules.grassmannian (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj d :=
  (pullbackCoordinateDifferentials R x).nashGaussMap d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)

theorem gaussMap_def :
    gaussMap R x d =
      (pullbackCoordinateDifferentials R x).nashGaussMap d (smoothLocusOfDim R X d)
        (isFiniteLocallyFree_pullback_relativeDifferentials R _)
        (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _) :=
  (rfl)

/-- The Gauss map lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem gaussMap_toBase :
    gaussMap R x d ≫ Scheme.Modules.grassmannianToBase
        (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj d =
      (smoothLocusOfDim R X d).ι ≫ X ↘ Spec (.of R) :=
  Scheme.Modules.Hom.nashGaussMap_toBase _ _ _ _ _

/-- **Functoriality of the Gauss map.** Let `x` and `y` be two families of functions whose
differentials generate `Ω_{X/R}`, and `φ` an epimorphism of free sheaves on `Spec R` carrying
`e_j ↦ dx_j` to `e_k ↦ dy_k`, for instance a surjective linear change of coordinates. Then the
closed immersion of Grassmannians induced by `φ` carries the Gauss map of `y` to that of `x`. -/
@[reassoc]
theorem gaussMap_grassmannianComap {κ : Type u} [Finite κ] (y : κ → Γ(X, ⊤))
    [Epi (coordinateDifferentials R y)]
    (φ : (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj ⟶
      (FiniteLocallyFreeSheaf.free (Spec (.of R)) κ).obj) [Epi φ]
    (h : (Scheme.Modules.pullback (X ↘ Spec (.of R))).map φ ≫
      pullbackCoordinateDifferentials R y = pullbackCoordinateDifferentials R x) :
    gaussMap R y d ≫ φ.grassmannianComap d = gaussMap R x d := by
  rw [gaussMap_def, gaussMap_def]
  exact (pullbackCoordinateDifferentials R y).nashGaussMap_grassmannianComap d _ _ _ φ _ h

/-- **The Nash blowup is the closure of the graph of the Gauss map**: it is isomorphic to the
scheme-theoretic image of the graph of `Φ` in the product of `X` with the Grassmannian. -/
def nashBlowupIsoGraphClosure :
    nashBlowup R X d ≅ graphClosure (X ↘ Spec (.of R))
      (Scheme.Modules.grassmannianToBase (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj d)
      (smoothLocusOfDim R X d) (gaussMap R x d) (gaussMap_toBase R x d) :=
  (pullbackCoordinateDifferentials R x).nashModificationIsoGraphClosure d _ _ _

/-- The isomorphism of the Nash blowup with the closure of the graph lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashBlowupIsoGraphClosure_hom_graphClosureFst :
    (nashBlowupIsoGraphClosure R x d).hom ≫ graphClosureFst _ _ _ _ _ = nashBlowupHom R X d :=
  Scheme.Modules.Hom.nashModificationIsoGraphClosure_hom_graphClosureFst _ _ _ _ _

/-- Under the isomorphism with the closure of the graph, the projection to the Grassmannian of the
free sheaf is the inclusion of the Nash blowup into the Grassmannian of `Ω_{X/R}` followed by the
morphism induced by `e_j ↦ dx_j`. -/
@[reassoc (attr := simp)]
theorem nashBlowupIsoGraphClosure_hom_graphClosureSnd :
    (nashBlowupIsoGraphClosure R x d).hom ≫ graphClosureSnd _ _ _ _ _ =
      nashBlowupι R X d ≫ (pullbackCoordinateDifferentials R x).grassmannianPullbackHom d :=
  Scheme.Modules.Hom.nashModificationIsoGraphClosure_hom_graphClosureSnd _ _ _ _ _

/-- The isomorphism with the closure of the graph is compatible with the inclusions of the smooth
locus of dimension `d`. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashBlowupIsoGraphClosure_hom :
    Scheme.Modules.toNashModification (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
        (isFiniteLocallyFree_pullback_relativeDifferentials R _)
        (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _) ≫
      (nashBlowupIsoGraphClosure R x d).hom = toGraphClosure _ _ _ _ _ :=
  Scheme.Modules.Hom.toNashModification_nashModificationIsoGraphClosure_hom _ _ _ _ _

/-- The morphism from the Nash blowup to the Grassmannian through the closure of the graph lies over
`Spec R`. -/
theorem nashBlowupIsoGraphClosure_hom_graphClosureSnd_toBase :
    ((nashBlowupIsoGraphClosure R x d).hom ≫ graphClosureSnd _ _ _ _ _) ≫
        Scheme.Modules.grassmannianToBase (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj d =
      nashBlowupHom R X d ≫ X ↘ Spec (.of R) :=
  Scheme.Modules.Hom.nashModificationIsoGraphClosure_hom_graphClosureSnd_toBase _ _ _ _ _

/-- **The Nash cotangent bundle is the pullback of the universal quotient** of the Grassmannian
along the isomorphism with the closure of the graph of the Gauss map, compatibly with the
projections
(`pullback_map_grassmannianUniversalQuotientπ_pullbackUniversalQuotientIsoNashCotangent_hom`). -/
def pullbackUniversalQuotientIsoNashCotangent :
    (Scheme.Modules.pullback ((nashBlowupIsoGraphClosure R x d).hom ≫
        graphClosureSnd _ _ _ _ _)).obj
        (Scheme.Modules.grassmannianUniversalQuotient
          (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj d).obj ≅
      (nashCotangent R X d).obj :=
  (Scheme.Hom.grassmannianUniversalQuotientPullbackIso _
      (nashBlowupIsoGraphClosure_hom_graphClosureSnd_toBase R x d)).symm ≪≫
    Scheme.Modules.Hom.grassmannianClassifiedQuotientIsoOfEq
      ((Scheme.Modules.pullbackComp _ _).inv.app _ ≫
        (Scheme.Modules.pullback (nashBlowupHom R X d)).map
          (pullbackCoordinateDifferentials R x) ≫ nashCotangentπ R X d)
      (rank_nashCotangent R X d) _ _
      (by rw [← Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianPullbackHom,
        grassmannianClassifyingHom_nashCotangentπ, nashBlowupIsoGraphClosure_hom_graphClosureSnd])

/-- Under `pullbackUniversalQuotientIsoNashCotangent`, the pullback of the universal projection is
the composite of the pullback of `e_j ↦ dx_j` with the projection from `ν^* Ω_{X/R}` onto the Nash
cotangent bundle. -/
@[reassoc]
theorem pullback_map_grassmannianUniversalQuotientπ_pullbackUniversalQuotientIsoNashCotangent_hom :
    (Scheme.Modules.pullbackCongr
          (nashBlowupIsoGraphClosure_hom_graphClosureSnd_toBase R x d).symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp ((nashBlowupIsoGraphClosure R x d).hom ≫
          graphClosureSnd _ _ _ _ _) (Scheme.Modules.grassmannianToBase _ d)).inv.app _ ≫
        (Scheme.Modules.pullback ((nashBlowupIsoGraphClosure R x d).hom ≫
          graphClosureSnd _ _ _ _ _)).map (Scheme.Modules.grassmannianUniversalQuotientπ
            (FiniteLocallyFreeSheaf.free (Spec (.of R)) ι).obj d) ≫
        (pullbackUniversalQuotientIsoNashCotangent R x d).hom =
      (Scheme.Modules.pullbackComp (nashBlowupHom R X d) (X ↘ Spec (.of R))).inv.app _ ≫
        (Scheme.Modules.pullback (nashBlowupHom R X d)).map
          (pullbackCoordinateDifferentials R x) ≫ nashCotangentπ R X d := by
  have h := Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom
    _ (nashBlowupIsoGraphClosure_hom_graphClosureSnd_toBase R x d)
  rw [pullbackUniversalQuotientIsoNashCotangent, Iso.trans_hom, Iso.symm_hom, ← reassoc_of% h,
    Iso.hom_inv_id_assoc]
  exact Scheme.Modules.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom
    _ _ _ _ _

end

end TauCeti.AlgebraicGeometry
