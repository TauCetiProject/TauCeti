/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker
public import TauCeti.AlgebraicGeometry.NashModification.UniversalProperty
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Pullback

/-!
# The Plücker form of the Nash modification

Let `F` be a quasi-coherent sheaf on a scheme `X` which is finite locally free of constant rank `r`
over an open `U`. Then the top exterior power `⋀ʳ F` is invertible over `U`
(`AlgebraicGeometry.Scheme.Modules.rank_pullback_exteriorPower_eq_one`), so it has its own Nash
modification `N(X, ⋀ʳ F, 1, U)`, a closed subscheme of `G(1, ⋀ʳ F)`. This file proves that it is
the Nash modification `N(X, F, r, U)` of `F`, embedded by the Plücker closed immersion
`G(r, F) ⟶ G(1, ⋀ʳ F)` (`AlgebraicGeometry.Scheme.Modules.grassmannianPlucker`).

The Plücker morphism sends `σ_U`, the morphism `U ⟶ G(r, F)` classifying the identity quotient of
`F|_U`, to the morphism `U ⟶ G(1, ⋀ʳ F)` classifying the identity quotient of `⋀ʳ F|_U`, as both lie
over the inclusion of `U` (`AlgebraicGeometry.Scheme.Modules.eq_nashModificationSection`). A
closed immersion carries the scheme-theoretic image of `σ_U` isomorphically onto the
scheme-theoretic image of its composite with `σ_U`, which gives the isomorphism
`N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)` over `X`. No hypothesis on `X`, `F` or `U` beyond those of the
construction is needed. Under this isomorphism the rank-one quotient of the pullback of `⋀ʳ F` on
`N(X, ⋀ʳ F, 1, U)` is the top exterior power `⋀ʳ L` of the rank-`r` quotient `L` of the pullback of
`F` on `N(X, F, r, U)`.

So every Nash modification is the Nash modification of a sheaf that is invertible over the open;
in particular `N(X, F, r, U)` is a closed subscheme of `G(1, ⋀ʳ F)`, the scheme of rank-one
quotients of `⋀ʳ F`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerIso`: the isomorphism
  `N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)` over `X`, compatible with the Plücker morphism.
* `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerQuotientIso`: under it, the universal
  rank-one quotient on `N(X, ⋀ʳ F, 1, U)` pulls back to the top exterior power of the universal
  rank-`r` quotient on `N(X, F, r, U)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nashModificationSection_grassmannianPlucker`: the Plücker
  morphism sends `σ_U` for `F` to `σ_U` for `⋀ʳ F`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerIso_hom_nashModificationι`,
  `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerIso_hom_nashModificationToBase` and
  `AlgebraicGeometry.Scheme.Modules.toNashModification_nashModificationPluckerIso_hom`: the
  isomorphism is the restriction of the Plücker morphism, lies over `X`, and is the identity of `U`
  over `U`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerQuotientIso_hom`: the compatibility
  with the projections onto the universal quotients.

## References

* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §1.3.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 3.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r)

/-- **The Plücker morphism on `σ_U`.** The Plücker morphism `G(r, F) ⟶ G(1, ⋀ʳ F)` sends the
morphism `σ_U` classifying the identity quotient of `F|_U` to the morphism classifying the identity
quotient of `⋀ʳ F|_U`. -/
@[reassoc (attr := simp)]
theorem nashModificationSection_grassmannianPlucker :
    nashModificationSection F r U hF hr ≫ grassmannianPlucker F r =
      nashModificationSection ((exteriorPower r).obj F) 1 U
        (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
        (rank_pullback_exteriorPower_eq_one U.ι F hF hr) :=
  eq_nashModificationSection _ _ _ _ _ _ (by simp [grassmannianPlucker_toBase])

/-- The Nash modification `N(X, F, r, U)` followed by the Plücker morphism and the Nash
modification `N(X, ⋀ʳ F, 1, U)` are closed subschemes of `G(1, ⋀ʳ F)` with the same ideal. -/
private theorem ker_nashModificationι_exteriorPower :
    (nashModificationι ((exteriorPower r).obj F) 1 U
        (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
        (rank_pullback_exteriorPower_eq_one U.ι F hF hr)).ker =
      (nashModificationι F r U hF hr ≫ grassmannianPlucker F r).ker := by
  rw [Scheme.Hom.ker_imageι_comp, nashModificationSection_grassmannianPlucker,
    Scheme.IdealSheafData.ker_subschemeι]

/-- **The Plücker form of the Nash modification.** The Nash modification `N(X, F, r, U)` of `F` is
isomorphic over `X` to the Nash modification `N(X, ⋀ʳ F, 1, U)` of the top exterior power of `F`,
which is invertible over `U`. The isomorphism is the restriction of the Plücker closed immersion
`G(r, F) ⟶ G(1, ⋀ʳ F)` (`nashModificationPluckerIso_hom_nashModificationι`). -/
def nashModificationPluckerIso :
    nashModification F r U hF hr ≅
      nashModification ((exteriorPower r).obj F) 1 U
        (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
        (rank_pullback_exteriorPower_eq_one U.ι F hF hr) :=
  have := IsClosedImmersion.isIso_lift _ _ (ker_nashModificationι_exteriorPower F r U hF hr)
  asIso (IsClosedImmersion.lift _ _ (ker_nashModificationι_exteriorPower F r U hF hr).le)

/-- The isomorphism `N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)` is the restriction of the Plücker
morphism. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerIso_hom_nashModificationι :
    (nashModificationPluckerIso F r U hF hr).hom ≫
        nashModificationι ((exteriorPower r).obj F) 1 U
          (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
          (rank_pullback_exteriorPower_eq_one U.ι F hF hr) =
      nashModificationι F r U hF hr ≫ grassmannianPlucker F r :=
  IsClosedImmersion.lift_fac _ _ _

/-- The isomorphism `N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerIso_hom_nashModificationToBase :
    (nashModificationPluckerIso F r U hF hr).hom ≫
        nashModificationToBase ((exteriorPower r).obj F) 1 U
          (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
          (rank_pullback_exteriorPower_eq_one U.ι F hF hr) =
      nashModificationToBase F r U hF hr := by
  rw [← nashModificationι_grassmannianToBase,
    nashModificationPluckerIso_hom_nashModificationι_assoc, grassmannianPlucker_toBase,
    nashModificationι_grassmannianToBase]

/-- The inverse of `N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerIso_inv_nashModificationToBase :
    (nashModificationPluckerIso F r U hF hr).inv ≫ nashModificationToBase F r U hF hr =
      nashModificationToBase ((exteriorPower r).obj F) 1 U
        (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
        (rank_pullback_exteriorPower_eq_one U.ι F hF hr) := by
  rw [Iso.inv_comp_eq, nashModificationPluckerIso_hom_nashModificationToBase]

/-- Over `U`, the isomorphism `N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)` is the identity of `U`. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashModificationPluckerIso_hom :
    toNashModification F r U hF hr ≫ (nashModificationPluckerIso F r U hF hr).hom =
      toNashModification ((exteriorPower r).obj F) 1 U
        (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
        (rank_pullback_exteriorPower_eq_one U.ι F hF hr) := by
  rw [← cancel_mono (nashModificationι _ _ _ _ _), Category.assoc,
    nashModificationPluckerIso_hom_nashModificationι, Scheme.Hom.toImage_imageι_assoc,
    Scheme.Hom.toImage_imageι, nashModificationSection_grassmannianPlucker]

/-! ### Compatibility with the universal quotients -/

/-- The top exterior power of the universal rank-`r` quotient of the pullback of `F` to
`N(X, F, r, U)`, as a rank-one quotient of the pullback of `⋀ʳ F`. -/
private abbrev nashModificationExteriorPowerQuotientπ :
    (pullback (nashModificationToBase F r U hF hr)).obj ((exteriorPower r).obj F) ⟶
      ((FiniteLocallyFreeSheaf.exteriorPower _ r).obj (nashModificationQuotient F r U hF hr)).obj :=
  (F.pullbackExteriorPowerIso (nashModificationToBase F r U hF hr) r).hom ≫
    (nashModificationQuotientπ F r U hF hr).exteriorPowerFiniteLocallyFree r

/-- The top exterior power of the universal quotient is classified by the inclusion of
`N(X, F, r, U)` into `G(r, F)` followed by the Plücker morphism. -/
private theorem nashModificationι_grassmannianPlucker_eq_exteriorPower :
    nashModificationι F r U hF hr ≫ grassmannianPlucker F r =
      (nashModificationExteriorPowerQuotientπ F r U hF hr).grassmannianClassifyingHom
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one
          (rank_nashModificationQuotient F r U hF hr)) := by
  rw [← Hom.grassmannianClassifyingHom_grassmannianPlucker _
      (rank_nashModificationQuotient F r U hF hr),
    grassmannianClassifyingHom_nashModificationQuotientπ]

/-- The pullback along `N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)` of the universal rank-one quotient of
the pullback of `⋀ʳ F` to `N(X, ⋀ʳ F, 1, U)`. -/
private abbrev nashModificationPluckerPullbackQuotientπ :
    (pullback (nashModificationToBase F r U hF hr)).obj ((exteriorPower r).obj F) ⟶
      ((FiniteLocallyFreeSheaf.pullback (nashModificationPluckerIso F r U hF hr).hom).obj
        (nashModificationQuotient ((exteriorPower r).obj F) 1 U
          (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
          (rank_pullback_exteriorPower_eq_one U.ι F hF hr))).obj :=
  (pullbackCongr (nashModificationPluckerIso_hom_nashModificationToBase F r U hF hr).symm).hom.app
      ((exteriorPower r).obj F) ≫
    (pullbackComp (nashModificationPluckerIso F r U hF hr).hom
      (nashModificationToBase ((exteriorPower r).obj F) 1 U _ _)).inv.app
      ((exteriorPower r).obj F) ≫
    (pullback (nashModificationPluckerIso F r U hF hr).hom).map
      (nashModificationQuotientπ ((exteriorPower r).obj F) 1 U
        (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
        (rank_pullback_exteriorPower_eq_one U.ι F hF hr)) ≫
    ((FiniteLocallyFreeSheaf.pullbackCompιIso _).app _).inv

private instance : Epi (nashModificationPluckerPullbackQuotientπ F r U hF hr) := by
  have : (pullback (nashModificationPluckerIso F r U hF hr).hom).IsLeftAdjoint :=
    (pullbackPushforwardAdjunction _).isLeftAdjoint
  infer_instance

/-- The pulled-back universal rank-one quotient is classified by the inclusion of `N(X, F, r, U)`
into `G(r, F)` followed by the Plücker morphism. -/
private theorem nashModificationι_grassmannianPlucker_eq_pullback :
    nashModificationι F r U hF hr ≫ grassmannianPlucker F r =
      (nashModificationPluckerPullbackQuotientπ F r U hF hr).grassmannianClassifyingHom
        (fun _ ↦ by simp) := by
  rw [← nashModificationPluckerIso_hom_nashModificationι,
    ← grassmannianClassifyingHom_nashModificationQuotientπ]
  exact Hom.comp_grassmannianClassifyingHom _ _ _
    (nashModificationPluckerIso_hom_nashModificationToBase F r U hF hr) _ _
    ((FiniteLocallyFreeSheaf.pullbackCompιIso _).app _).symm (by simp)

/-- **The Plücker form on the universal quotients.** Under the isomorphism
`N(X, F, r, U) ≅ N(X, ⋀ʳ F, 1, U)`, the universal rank-one quotient of the pullback of `⋀ʳ F` on
`N(X, ⋀ʳ F, 1, U)` pulls back to the top exterior power `⋀ʳ L` of the universal rank-`r` quotient
`L` of the pullback of `F` on `N(X, F, r, U)`. The isomorphism respects the projections
(`nashModificationPluckerQuotientIso_hom`). -/
def nashModificationPluckerQuotientIso :
    ((FiniteLocallyFreeSheaf.exteriorPower _ r).obj (nashModificationQuotient F r U hF hr)).obj ≅
      (pullback (nashModificationPluckerIso F r U hF hr).hom).obj
        (nashModificationQuotient ((exteriorPower r).obj F) 1 U
          (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
          (rank_pullback_exteriorPower_eq_one U.ι F hF hr)).obj :=
  have hf : (nashModificationι F r U hF hr ≫ grassmannianPlucker F r) ≫
      grassmannianToBase ((exteriorPower r).obj F) 1 = nashModificationToBase F r U hF hr := by
    rw [Category.assoc, grassmannianPlucker_toBase, nashModificationι_grassmannianToBase]
  ((nashModificationExteriorPowerQuotientπ F r U hF hr).grassmannianClassifiedQuotientIsoOfEq _ _
      hf (nashModificationι_grassmannianPlucker_eq_exteriorPower F r U hF hr)).symm ≪≫
    (nashModificationPluckerPullbackQuotientπ F r U hF hr).grassmannianClassifiedQuotientIsoOfEq _
      _ hf (nashModificationι_grassmannianPlucker_eq_pullback F r U hF hr) ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompιIso _).app _

/-- `nashModificationPluckerQuotientIso_hom`, stated with the projection onto the top exterior power
of the universal quotient on `N(X, F, r, U)` that defines the isomorphism. -/
private theorem nashModificationExteriorPowerQuotientπ_nashModificationPluckerQuotientIso_hom :
    nashModificationExteriorPowerQuotientπ F r U hF hr ≫
        (nashModificationPluckerQuotientIso F r U hF hr).hom =
      (pullbackCongr
          (nashModificationPluckerIso_hom_nashModificationToBase F r U hF hr).symm).hom.app
          ((exteriorPower r).obj F) ≫
        (pullbackComp (nashModificationPluckerIso F r U hF hr).hom
          (nashModificationToBase ((exteriorPower r).obj F) 1 U _ _)).inv.app
          ((exteriorPower r).obj F) ≫
        (pullback (nashModificationPluckerIso F r U hF hr).hom).map
          (nashModificationQuotientπ ((exteriorPower r).obj F) 1 U
            (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
            (rank_pullback_exteriorPower_eq_one U.ι F hF hr)) := by
  rw [nashModificationPluckerQuotientIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, (Iso.comp_inv_eq _).mpr
      (Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom ..).symm,
    Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom_assoc]
  simp

/-- Under `nashModificationPluckerQuotientIso`, the top exterior power of the projection onto the
universal quotient on `N(X, F, r, U)`, read through `π_N^* ⋀ʳ F ≅ ⋀ʳ π_N^* F`, is the pullback of
the projection onto the universal quotient on `N(X, ⋀ʳ F, 1, U)`. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerQuotientIso_hom :
    (pullbackExteriorPowerComparison (nashModificationToBase F r U hF hr) r).app F ≫
        (nashModificationQuotientπ F r U hF hr).exteriorPowerFiniteLocallyFree r ≫
        (nashModificationPluckerQuotientIso F r U hF hr).hom =
      (pullbackCongr
          (nashModificationPluckerIso_hom_nashModificationToBase F r U hF hr).symm).hom.app
          ((exteriorPower r).obj F) ≫
        (pullbackComp (nashModificationPluckerIso F r U hF hr).hom
          (nashModificationToBase ((exteriorPower r).obj F) 1 U _ _)).inv.app
          ((exteriorPower r).obj F) ≫
        (pullback (nashModificationPluckerIso F r U hF hr).hom).map
          (nashModificationQuotientπ ((exteriorPower r).obj F) 1 U
            (isFiniteLocallyFree_pullback_exteriorPower U.ι F r hF)
            (rank_pullback_exteriorPower_eq_one U.ι F hF hr)) := by
  rw [← pullbackExteriorPowerIso_hom, ← Category.assoc]
  exact nashModificationExteriorPowerQuotientπ_nashModificationPluckerQuotientIso_hom F r U hF hr

end

end AlgebraicGeometry.Scheme.Modules
