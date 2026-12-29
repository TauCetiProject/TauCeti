/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Truncation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.ReducedLattice.Bundle
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.PerfectPoints
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Representable

/-!
# The Demazure tower as a tower of Grassmannian bundles

Let `p` be a prime, `k` a commutative ring, `μ : Fin n → ℕ` with all parts at most `m + 1`, and
suppose that a perfect scheme `X` over `k` represents the Demazure resolution `D_{min(μ, m)}` in the
Witt vector affine Grassmannian, on perfect `k`-algebras of characteristic `p`. The lattices at the
end of the universal chain on `X` have a vector bundle of reductions
(`TauCeti.AffineGrassmannian.reducedLatticeBundle`). This file proves that `D_μ` is represented by
the relative Grassmannian of rank `#{j | m < μ j}` quotients of this vector bundle, and that the
truncation `D_μ → D_{min(μ, m)}` is its projection to `X`.

## Main results

* `TauCeti.AffineGrassmannian.exists_iso_grassmannianOver_reducedLatticeBundle`: the truncation
  `D_μ → D_{min(μ, m)}` is a Grassmannian bundle.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat Finset TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints.Perfect TauCeti.ProjectiveLattice

namespace TauCeti.AffineGrassmannian

universe u

variable {p n m : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type u} [CommRing k]
  {X : Over (Spec (.of k))} [Scheme.IsPerfect X.left p]

/-- For a perfect scheme `X`, the Witt vectors `W(Γ(X, U))` embed in `W(Γ(X, U))[1/p]`. -/
private theorem faithfulSMul_away_sections (U : X.left.Opens) :
    FaithfulSMul (WittVector p Γ(X.left, U)) (Localization.Away (p : WittVector p Γ(X.left, U))) :=
  have : IsReduced X.left := Scheme.IsPerfect.isReduced (p := p)
  inferInstance

attribute [local instance] faithfulSMul_away_sections Over.sectionsAlgebra

section UniversalPoint

variable (e₀ : perfectAlgebraWittDemazureResolution p n μ k ≅ (perfectPointsFunctor p k).obj X)

/-- The restriction to an affine open `U` of the universal point of `D_μ` over a scheme `X` which
represents it: a chain of lattices over `W(Γ(X, U))`. -/
private noncomputable def universalPoint (U : X.left.affineOpens) :
    DemazureSublattice (Ideal.span {(p : WittVector p Γ(X.left, U.val))}) μ
      (standard (WittVector p Γ(X.left, U.val))
        (Localization.Away (p : WittVector p Γ(X.left, U.val))) (Fin n)) :=
  e₀.inv.app (X.perfectSectionsAlg U.val) (U.property.fromSpecOver (R := k))

private theorem map_universalPoint {U V : X.left.affineOpens} (h : V.val ≤ U.val) :
    (perfectAlgebraWittDemazureResolution p n μ k).map (X.perfectSectionsAlgMap h)
        (universalPoint e₀ U) = universalPoint e₀ V :=
  (NatTrans.naturality_apply e₀.inv _ _).symm.trans
    (congrArg _ (X.map_perfectSectionsAlgMap_fromSpecOver U.property V.property h))

private theorem lattice_universalPoint (U : X.left.affineOpens) :
    (universalPoint e₀ U).lattice =
      affineOpenLattice (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n μ k) U :=
  (perfectAlgebraWittDemazureResolutionToLattice_app_apply _).symm.trans <|
    (NatTrans.comp_app_apply ..).symm.trans (affineOpenLattice_def ..).symm

/-- The reduction map from the lattice of the universal point over `U` to the sections over `U` of
the bundle of reductions. -/
private noncomputable def universalReduction (U : X.left.affineOpens) :
    (universalPoint e₀ U).lattice.toSubmodule
      →ₛₗ[(WittVector.constantCoeff : WittVector p Γ(X.left, U.val) →+* Γ(X.left, U.val))]
        Γ((reducedLatticeBundle
          (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n μ k)).obj, U.val) :=
  affineOpenLatticeToBundle _ U ∘ₛₗ
    (LinearEquiv.ofEq _ _ (congrArg toSubmodule (lattice_universalPoint e₀ U))).toLinearMap

private theorem surjective_universalReduction (U : X.left.affineOpens) :
    Function.Surjective (universalReduction e₀ U) :=
  (surjective_affineOpenLatticeToBundle _ U).comp (LinearEquiv.surjective _)

private theorem ker_universalReduction_le (U : X.left.affineOpens) :
    LinearMap.ker (universalReduction e₀ U) ≤
      Ideal.span {(p : WittVector p Γ(X.left, U.val))} • ⊤ := by
  let L := LinearEquiv.ofEq _ _ (congrArg toSubmodule (lattice_universalPoint e₀ U))
  intro v hv
  -- By definition `universalReduction e₀ U` is `affineOpenLatticeToBundle _ U` after `L`.
  have hv' : L v ∈ LinearMap.ker (affineOpenLatticeToBundle
    (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n μ k) U) := hv
  rw [ker_affineOpenLatticeToBundle] at hv'
  have := Submodule.mem_map_of_mem (f := L.symm.toLinearMap) hv'
  rwa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, LinearEquiv.coe_toLinearMap,
    L.symm_apply_apply] at this

private theorem map_universalReduction {U V : X.left.affineOpens} (h : V.val ≤ U.val)
    (v : (universalPoint e₀ U).lattice.toSubmodule) :
    (reducedLatticeBundle
        (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n μ k)).obj.presheaf.map
          (homOfLE h).op (universalReduction e₀ U v) =
      universalReduction e₀ V (awayNatCastBaseChangeMap _
        (lattice_awayNatCastBaseChange_eq_of_map_eq (X.perfectSectionsAlgMap_hom_hom h)
          (map_universalPoint e₀ h)) v) := by
  -- By definition `universalReduction` is `affineOpenLatticeToBundle` after an identity map.
  refine (map_affineOpenLatticeToBundle _ h _).trans <|
    congrArg (affineOpenLatticeToBundle _ V) (Subtype.ext ?_)
  exact (coe_awayNatCastBaseChangeMap ..).trans <|
    (congrArg _ (LinearEquiv.coe_ofEq_apply ..)).trans <|
      (coe_awayNatCastBaseChangeMap ..).symm.trans (LinearEquiv.coe_ofEq_apply ..).symm

end UniversalPoint

section Step

variable (hμ : ∀ j, μ j ≤ m + 1)
  (e₀ : perfectAlgebraWittDemazureResolution p n (fun j ↦ min (μ j) m) k ≅
    (perfectPointsFunctor p k).obj X)

/-- The map to `D_μ` from the functor of quotients of the sections over `U` of the bundle of
reductions. -/
private noncomputable def universalFiberMap (U : X.left.affineOpens) :
    Grassmannian.perfectFunctor p Γ((reducedLatticeBundle
        (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)).obj, U.val)
          #{j | m < μ j} ⟶
      perfectRestrictScalars (algebraMap k (X.perfectSectionsAlg (p := p) U.val).obj) ⋙
        perfectAlgebraWittDemazureResolution p n μ k :=
  wittDemazureResolutionReductionFiberMap hμ (S := X.perfectSectionsAlg U.val)
    (universalPoint e₀ U) (surjective_universalReduction e₀ U) (ker_universalReduction_le e₀ U)

private theorem isFiber_universalFiberMap (U : X.left.affineOpens) :
    IsFiber (S := X.perfectSectionsAlg (p := p) U.val)
      (perfectAlgebraWittDemazureResolutionTruncation p n μ m k ≫ e₀.hom)
      (U.property.fromSpecOver (R := k)) (universalFiberMap hμ e₀ U) := by
  have hU : e₀.hom.app (X.perfectSectionsAlg U.val) (universalPoint e₀ U) =
      U.property.fromSpecOver (R := k) :=
    (e₀.app (X.perfectSectionsAlg U.val)).toEquiv.apply_symm_apply _
  exact hU ▸ (isFiber_wittDemazureResolutionReductionFiberMap hμ _ _ _).comp_iso e₀

include hμ in
/-- **The truncations of the Demazure tower are Grassmannian bundles.** Let all parts of `μ` be at
most `m + 1`, and let the perfect scheme `X` represent `D_{min(μ, m)}`. Then `D_μ` is represented by
the relative Grassmannian of rank `#{j | m < μ j}` quotients of the reduction of the universal
lattice on `X`, and the truncation `D_μ → D_{min(μ, m)}` corresponds to its projection to `X`. -/
theorem exists_iso_grassmannianOver_reducedLatticeBundle :
    letI E := (reducedLatticeBundle
      (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)).obj
    ∃ e : perfectAlgebraWittDemazureResolution p n μ k ≅
        (perfectPointsFunctor p k).obj (E.grassmannianOver X #{j | m < μ j}),
      e.hom ≫ (perfectPointsFunctor p k).map (E.grassmannianOverToBase X #{j | m < μ j}) =
        perfectAlgebraWittDemazureResolutionTruncation p n μ m k ≫ e₀.hom :=
  Scheme.Modules.exists_iso_perfectPointsFunctor_grassmannianOver _
    (isLocallyCorepresentable_perfectAlgebraWittDemazureResolution p n μ k).isSheaf _
    (universalFiberMap hμ e₀) (isFiber_universalFiberMap hμ e₀) fun {U V} h T φ hφ _ _ hN ↦
      map_wittDemazureResolutionReductionFiberMap_app hμ (S := X.perfectSectionsAlg U.val)
        (S' := X.perfectSectionsAlg V.val) (y := universalPoint e₀ U) (y' := universalPoint e₀ V)
        _ _ (X.perfectSectionsAlgMap_hom_hom h) _ _ (map_universalPoint e₀ h)
        (Scheme.Modules.sectionsRestrictionSemilinearMap _ h)
        (fun v ↦ (Scheme.Modules.sectionsRestrictionSemilinearMap_apply ..).trans
          (map_universalReduction e₀ h v)) T φ hφ hN

end Step

end TauCeti.AffineGrassmannian
