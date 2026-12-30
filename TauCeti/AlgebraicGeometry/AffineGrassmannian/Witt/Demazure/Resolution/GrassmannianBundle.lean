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

## Main definitions

* `TauCeti.AffineGrassmannian.affineOpenDemazureSublattice x U`: the chain of lattices over an
  affine open `U` given by a morphism `x` from a perfect scheme to `D_μ`.
* `TauCeti.AffineGrassmannian.affineOpenDemazureSublatticeToBundle x U`: the reduction map from its
  lattice to the sections over `U` of the bundle of reductions.
* `TauCeti.AffineGrassmannian.reducedLatticeBundleFiberMap hμ x U`: the map which extends the chain
  over `U` by the kernel of a quotient of the reduction.

## Main results

* `TauCeti.AffineGrassmannian.isFiber_reducedLatticeBundleFiberMap`: the fibres of the truncation
  `D_μ → D_{min(μ, m)}` over the affine opens of `X` are Grassmannians.
* `TauCeti.AffineGrassmannian.exists_iso_grassmannianOver_reducedLatticeBundle`: the truncation
  `D_μ → D_{min(μ, m)}` is a Grassmannian bundle, compatibly with these fibres.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open scoped WittVector
open CategoryTheory AlgebraicGeometry CommAlgCat Finset TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints.Perfect TauCeti.ProjectiveLattice

namespace TauCeti.AffineGrassmannian

universe u

variable {p n m : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type u} [CommRing k]
  {X : Over (Spec (.of k))} [Scheme.IsPerfect X.left p]

attribute [local instance] Over.sectionsAlgebra

section AffineOpen

variable (x : (perfectPointsFunctor p k).obj X ⟶ perfectAlgebraWittDemazureResolution p n μ k)

/-- The chain of lattices over `W(Γ(X, U))` given by a morphism `x` from a perfect scheme `X` to the
Demazure resolution `D_μ`, for an affine open `U` of `X`. Its last member is the lattice
`TauCeti.AffineGrassmannian.affineOpenLattice` of the composite of `x` with the map from `D_μ` to
the affine Grassmannian (`TauCeti.AffineGrassmannian.lattice_affineOpenDemazureSublattice`). -/
noncomputable def affineOpenDemazureSublattice (U : X.left.affineOpens) :
    DemazureSublattice (Ideal.span {(p : WittVector p Γ(X.left, U.val))}) μ
      (standard (WittVector p Γ(X.left, U.val))
        (Localization.Away (p : WittVector p Γ(X.left, U.val))) (Fin n)) :=
  -- By definition the points of `D_μ` are these chains, and `X.perfectSectionsAlg U` is `Γ(X, U)`.
  x.app (X.perfectSectionsAlg U.val) (U.property.fromSpecOver (R := k))

/-- The chain over an affine open `U` is the value of `x` at the point of `X` given by the inclusion
of `U`. -/
theorem affineOpenDemazureSublattice_def (U : X.left.affineOpens) :
    affineOpenDemazureSublattice x U =
      x.app (X.perfectSectionsAlg U.val) (U.property.fromSpecOver (R := k)) :=
  (rfl)

/-- Restriction of functions to `V ≤ U` sends the chain over `U` to the chain over `V`. -/
theorem map_affineOpenDemazureSublattice {U V : X.left.affineOpens} (h : V.val ≤ U.val) :
    (perfectAlgebraWittDemazureResolution p n μ k).map (X.perfectSectionsAlgMap h)
        (affineOpenDemazureSublattice x U) = affineOpenDemazureSublattice x V :=
  (NatTrans.naturality_apply x _ _).symm.trans
    (congrArg _ (X.map_perfectSectionsAlgMap_fromSpecOver U.property V.property h))

/-- The lattice of the chain over `U` is the lattice given by the composite of `x` with the map from
the Demazure resolution to the affine Grassmannian. -/
@[simp]
theorem lattice_affineOpenDemazureSublattice (U : X.left.affineOpens) :
    (affineOpenDemazureSublattice x U).lattice =
      affineOpenLattice (x ≫ perfectAlgebraWittDemazureResolutionToLattice p n μ k) U :=
  (perfectAlgebraWittDemazureResolutionToLattice_app_apply _).symm.trans <|
    (NatTrans.comp_app_apply ..).symm.trans (affineOpenLattice_def ..).symm

/-- The reduction map from the lattice of the chain over `U` to the sections over `U` of the bundle
of reductions. It is `TauCeti.AffineGrassmannian.affineOpenLatticeToBundle`, for the lattice written
as that of `TauCeti.AffineGrassmannian.affineOpenDemazureSublattice`. -/
noncomputable def affineOpenDemazureSublatticeToBundle (U : X.left.affineOpens) :
    (affineOpenDemazureSublattice x U).lattice.toSubmodule
      →ₛₗ[(WittVector.constantCoeff : WittVector p Γ(X.left, U.val) →+* Γ(X.left, U.val))]
        Γ((reducedLatticeBundle
          (x ≫ perfectAlgebraWittDemazureResolutionToLattice p n μ k)).obj, U.val) :=
  affineOpenLatticeToBundle _ U ∘ₛₗ
    (LinearEquiv.ofEq _ _
      (congrArg toSubmodule (lattice_affineOpenDemazureSublattice x U))).toLinearMap

/-- The section defined by an element `v` of the lattice of the chain over `U` is the one which
`TauCeti.AffineGrassmannian.affineOpenLatticeToBundle` attaches to `v`. -/
theorem affineOpenDemazureSublatticeToBundle_apply (U : X.left.affineOpens)
    (v : (affineOpenDemazureSublattice x U).lattice.toSubmodule) :
    affineOpenDemazureSublatticeToBundle x U v = affineOpenLatticeToBundle _ U
      ⟨v, (congrArg toSubmodule (lattice_affineOpenDemazureSublattice x U)).le v.property⟩ :=
  (LinearMap.comp_apply ..).trans
    (congrArg _ (Subtype.ext (LinearEquiv.coe_ofEq_apply ..)))

/-- Every section over `U` of the bundle of reductions is defined by an element of the lattice of
the chain over `U`. -/
theorem affineOpenDemazureSublatticeToBundle_surjective (U : X.left.affineOpens) :
    Function.Surjective (affineOpenDemazureSublatticeToBundle x U) :=
  (affineOpenLatticeToBundle_surjective _ U).comp (LinearEquiv.surjective _)

/-- An element of the lattice `Λ` of the chain over `U` defines the zero section of the bundle of
reductions exactly when it lies in `p Λ`. -/
theorem ker_affineOpenDemazureSublatticeToBundle (U : X.left.affineOpens) :
    LinearMap.ker (affineOpenDemazureSublatticeToBundle x U) =
      Ideal.span {(p : WittVector p Γ(X.left, U.val))} • ⊤ := by
  rw [affineOpenDemazureSublatticeToBundle, LinearMap.ker_comp, ker_affineOpenLatticeToBundle,
    Submodule.comap_equiv_eq_map_symm, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

/-- The reduction maps are compatible with restriction to affine opens `V ⊆ U`. -/
@[simp]
theorem map_affineOpenDemazureSublatticeToBundle {U V : X.left.affineOpens} (h : V.val ≤ U.val)
    (v : (affineOpenDemazureSublattice x U).lattice.toSubmodule) :
    (reducedLatticeBundle
        (x ≫ perfectAlgebraWittDemazureResolutionToLattice p n μ k)).obj.presheaf.map
          (homOfLE h).op (affineOpenDemazureSublatticeToBundle x U v) =
      affineOpenDemazureSublatticeToBundle x V (awayNatCastBaseChangeMap _
        (awayNatCastBaseChange_lattice_eq_of_map_eq (X.perfectSectionsAlgMap_hom_hom h)
          (map_affineOpenDemazureSublattice x h)) v) := by
  rw [affineOpenDemazureSublatticeToBundle_apply, affineOpenDemazureSublatticeToBundle_apply,
    map_affineOpenLatticeToBundle]
  refine congrArg (affineOpenLatticeToBundle _ V) (Subtype.ext ?_)
  simp only [coe_awayNatCastBaseChangeMap]

/-- Let all parts of `μ` be at most `m + 1`. For a morphism `x` from a perfect scheme `X` to
`D_{min(μ, m)}` and an affine open `U` of `X`, this is the map to `D_μ` from the functor of rank
`#{j | m < μ j}` quotients of the sections over `U` of the bundle of reductions. It extends the
chain of lattices over `U` by one step, the kernel of the quotient
(`TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionReductionFiberMap_iff`). -/
noncomputable def reducedLatticeBundleFiberMap {μ : Fin n → ℕ} (hμ : ∀ j, μ j ≤ m + 1)
    (x : (perfectPointsFunctor p k).obj X ⟶
      perfectAlgebraWittDemazureResolution p n (fun j ↦ min (μ j) m) k) (U : X.left.affineOpens) :
    Grassmannian.perfectFunctor p Γ((reducedLatticeBundle
        (x ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)).obj, U.val)
          #{j | m < μ j} ⟶
      perfectRestrictScalars (algebraMap k (X.perfectSectionsAlg (p := p) U.val).obj) ⋙
        perfectAlgebraWittDemazureResolution p n μ k :=
  wittDemazureResolutionReductionFiberMap hμ (S := X.perfectSectionsAlg U.val)
    (affineOpenDemazureSublattice x U) (affineOpenDemazureSublatticeToBundle_surjective x U)
    (ker_affineOpenDemazureSublatticeToBundle x U).le

/-- `reducedLatticeBundleFiberMap` is the map
`TauCeti.AffineGrassmannian.wittDemazureResolutionReductionFiberMap` for the chain over `U` and its
reduction map to the sections of the bundle of reductions. -/
theorem reducedLatticeBundleFiberMap_eq {μ : Fin n → ℕ} (hμ : ∀ j, μ j ≤ m + 1)
    (x : (perfectPointsFunctor p k).obj X ⟶
      perfectAlgebraWittDemazureResolution p n (fun j ↦ min (μ j) m) k) (U : X.left.affineOpens) :
    reducedLatticeBundleFiberMap hμ x U =
      wittDemazureResolutionReductionFiberMap hμ (S := X.perfectSectionsAlg U.val)
        (affineOpenDemazureSublattice x U) (affineOpenDemazureSublatticeToBundle_surjective x U)
        (ker_affineOpenDemazureSublatticeToBundle x U).le :=
  (rfl)

end AffineOpen

section Step

variable (hμ : ∀ j, μ j ≤ m + 1)
  (e₀ : perfectAlgebraWittDemazureResolution p n (fun j ↦ min (μ j) m) k ≅
    (perfectPointsFunctor p k).obj X)

/-- If `X` represents `D_{min(μ, m)}`, then `reducedLatticeBundleFiberMap` identifies the functor of
quotients of the sections over `U` of the bundle of reductions with the fibre over `U` of the
truncation `D_μ → D_{min(μ, m)}`. -/
theorem isFiber_reducedLatticeBundleFiberMap (U : X.left.affineOpens) :
    IsFiber (S := X.perfectSectionsAlg (p := p) U.val)
      (perfectAlgebraWittDemazureResolutionTruncation p n μ m k ≫ e₀.hom)
      (U.property.fromSpecOver (R := k)) (reducedLatticeBundleFiberMap hμ e₀.inv U) := by
  have hU : e₀.hom.app (X.perfectSectionsAlg U.val) (affineOpenDemazureSublattice e₀.inv U) =
      U.property.fromSpecOver (R := k) :=
    (congrArg _ (affineOpenDemazureSublattice_def ..)).trans (Iso.inv_hom_id_app_apply e₀ _ _)
  rw [reducedLatticeBundleFiberMap_eq]
  exact hU ▸ (isFiber_wittDemazureResolutionReductionFiberMap hμ _ _ _).comp_iso e₀

/-- **The truncations of the Demazure tower are Grassmannian bundles.** Let all parts of `μ` be at
most `m + 1`, and let the perfect scheme `X` represent `D_{min(μ, m)}`. Then `D_μ` is represented by
the relative Grassmannian of rank `#{j | m < μ j}` quotients of the reduction of the universal
lattice on `X`, and the truncation `D_μ → D_{min(μ, m)}` corresponds to its projection to `X`. Over
an affine open `U` of `X`, the point of the relative Grassmannian defined by a quotient of the
reduction corresponds to the chain which extends the universal chain by the kernel of this quotient
(`TauCeti.AffineGrassmannian.reducedLatticeBundleFiberMap`). -/
theorem exists_iso_grassmannianOver_reducedLatticeBundle :
    letI E := (reducedLatticeBundle
      (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)).obj
    ∃ e : perfectAlgebraWittDemazureResolution p n μ k ≅
        (perfectPointsFunctor p k).obj (E.grassmannianOver X #{j | m < μ j}),
      e.hom ≫ (perfectPointsFunctor p k).map (E.grassmannianOverToBase X #{j | m < μ j}) =
          perfectAlgebraWittDemazureResolutionTruncation p n μ m k ≫ e₀.hom ∧
        ∀ U, reducedLatticeBundleFiberMap hμ e₀.inv U ≫ Functor.whiskerLeft _ e.hom =
          E.grassmannianFiberMap X #{j | m < μ j} U := by
  refine Scheme.Modules.exists_iso_perfectPointsFunctor_grassmannianOver _
    (isLocallyCorepresentable_perfectAlgebraWittDemazureResolution p n μ k).isSheaf _
    (reducedLatticeBundleFiberMap hμ e₀.inv) (isFiber_reducedLatticeBundleFiberMap hμ e₀)
    fun {U V} h T φ hφ _ _ hN ↦ ?_
  let E := (reducedLatticeBundle
    (e₀.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)).obj
  rw [reducedLatticeBundleFiberMap_eq, reducedLatticeBundleFiberMap_eq]
  -- By definition `X.perfectSectionsAlg U` is the ring `Γ(X, U)`.
  exact map_wittDemazureResolutionReductionFiberMap_app hμ (S := X.perfectSectionsAlg U.val)
    (S' := X.perfectSectionsAlg V.val) (y := affineOpenDemazureSublattice e₀.inv U)
    (y' := affineOpenDemazureSublattice e₀.inv V) _ _ (X.perfectSectionsAlgMap_hom_hom h) _ _
    (map_affineOpenDemazureSublattice e₀.inv h) (E.val.restrictₛₗ (homOfLE h).op)
    (fun v ↦ (E.val.restrictₛₗ_apply (homOfLE h).op _).trans <|
      (E.val.presheaf_map_apply_coe (homOfLE h).op _).symm.trans
        (map_affineOpenDemazureSublatticeToBundle e₀.inv h v)) T φ hφ hN

end Step

end TauCeti.AffineGrassmannian
