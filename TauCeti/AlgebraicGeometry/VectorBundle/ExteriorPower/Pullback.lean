/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
-- Proof-only: identify the full-subcategory lifts with their underlying module functors.
import all TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import all TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Pullback of exterior powers of vector bundles

For any scheme morphism `f : X ⟶ Y`, the canonical comparison
`f^* (⋀ⁿ E) ⟶ ⋀ⁿ (f^* E)` is an isomorphism of finite locally free sheaves,
natural in `E`. Its underlying map is `Scheme.Modules.pullbackExteriorPowerComparison`,
which is invertible on every module sheaf. No choice of a local basis is involved, and no
flatness or constant-rank hypothesis is needed.

`pullbackExteriorPowerIso_hom_app_id` and `pullbackExteriorPowerIso_hom_app_comp` express
compatibility with the identity and composition isomorphisms of vector-bundle pullback. These
allow exterior powers to be used together with successive changes of base, and give the
compatibility with the comparisons of iterated pullbacks along a factorization
(`map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfEq`) and around a commutative square
(`map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfCommSq`).

For an `𝒪_Y`-module `M` whose pullback along `f` is finite locally free, for instance a sheaf that
is finite locally free over an open, the pullback of `⋀ⁿ M` is finite locally free of rank
`(rank f^* M).choose n`
(`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback_exteriorPower`,
`AlgebraicGeometry.Scheme.Modules.rank_pullback_exteriorPower_apply`); so the top exterior power
of a pullback of constant rank `k` has rank one
(`AlgebraicGeometry.Scheme.Modules.rank_pullback_exteriorPower_eq_one`), that is, it is invertible
(`AlgebraicGeometry.Scheme.Modules.isInvertible_pullback_exteriorPower_of_rank_eq`).

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- Pullback commutes naturally with the `n`-th exterior power of finite locally free sheaves.
The forward map is the canonical exterior-power comparison of module sheaves. -/
def pullbackExteriorPowerIso (f : X ⟶ Y) (n : ℕ) :
    exteriorPower Y n ⋙ pullback f ≅ pullback f ⋙ exteriorPower X n :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E.obj) :))
    -- On underlying modules both functors are the corresponding full-subcategory lifts.
    fun φ ↦ ObjectProperty.hom_ext _
      ((Scheme.Modules.pullbackExteriorPowerComparison f n).naturality φ.hom)

/-- The forward comparison on underlying modules is the canonical exterior-power comparison,
through the object identifications of pullback and exterior power. -/
@[simp]
theorem pullbackExteriorPowerIso_hom_app_hom (f : X ⟶ Y) (n : ℕ)
    (E : FiniteLocallyFreeSheaf Y) :
    ((pullbackExteriorPowerIso f n).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj, exteriorPower_obj_obj]; rfl) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f n).app E.obj ≫
        eqToHom (by
          simp only [Functor.comp_obj, exteriorPower_obj_obj, pullback_obj_obj]; rfl) :=
  -- The transports are identities because both functors are full-subcategory lifts.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The inverse comparison on underlying modules is the inverse of the canonical
exterior-power comparison. -/
@[simp]
theorem pullbackExteriorPowerIso_inv_app_hom (f : X ⟶ Y) (n : ℕ)
    (E : FiniteLocallyFreeSheaf Y) :
    ((pullbackExteriorPowerIso f n).inv.app E).hom =
      eqToHom (by
          simp only [Functor.comp_obj, exteriorPower_obj_obj, pullback_obj_obj]; rfl) ≫
        inv ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E.obj) ≫
        eqToHom (by
          simp only [Functor.comp_obj, pullback_obj_obj, exteriorPower_obj_obj]; rfl) :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The exterior-power pullback comparison along the identity agrees with the canonical
identity comparisons of vector-bundle pullback. -/
@[reassoc]
theorem pullbackExteriorPowerIso_hom_app_id (n : ℕ) (E : FiniteLocallyFreeSheaf X) :
    (pullbackExteriorPowerIso (𝟙 X) n).hom.app E ≫
        (exteriorPower X n).map ((pullbackId X).hom.app E) =
      (pullbackId X).hom.app ((exteriorPower X n).obj E) := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackExteriorPowerIso_hom_app_hom,
    exteriorPower_map_hom, pullbackId_app_hom_hom]
  -- The remaining object transports are identities, by the defining full-subcategory lifts.
  exact pullbackExteriorPowerComparison_id n E.obj

/-- The exterior-power comparison along `f ≫ g` is the composite of the comparisons along
`g` and `f`, through the canonical composition isomorphisms of vector-bundle pullback. -/
@[reassoc]
theorem pullbackExteriorPowerIso_hom_app_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (E : FiniteLocallyFreeSheaf Z) :
    (pullbackExteriorPowerIso (f ≫ g) n).hom.app E ≫
        (exteriorPower X n).map ((pullbackComp f g).inv.app E) =
      (pullbackComp f g).inv.app ((exteriorPower Z n).obj E) ≫
        (pullback f).map ((pullbackExteriorPowerIso g n).hom.app E) ≫
        (pullbackExteriorPowerIso f n).hom.app ((pullback g).obj E) := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackExteriorPowerIso_hom_app_hom,
    exteriorPower_map_hom, pullbackComp_inv_app_hom, pullback_map_hom]
  -- The full-subcategory transports are identities, leaving the ambient coherence equation.
  exact pullbackExteriorPowerComparison_comp f g n E.obj

/-- The exterior-power comparisons along `f` and `g` compose to the one along `h = f ≫ g`, through
the composition comparison `pullbackCompIsoOfEq`. -/
@[reassoc]
theorem map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfEq {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) (n : ℕ) (E : FiniteLocallyFreeSheaf Z) :
    (pullback f).map ((pullbackExteriorPowerIso g n).hom.app E) ≫
        (pullbackExteriorPowerIso f n).hom.app ((pullback g).obj E) ≫
        (exteriorPower X n).map ((pullbackCompIsoOfEq w).hom.app E) =
      (pullbackCompIsoOfEq w).hom.app ((exteriorPower Z n).obj E) ≫
        (pullbackExteriorPowerIso h n).hom.app E := by
  subst w
  rw [pullbackCompIsoOfEq_rfl, ← cancel_epi ((pullbackComp f g).inv.app _),
    ← pullbackExteriorPowerIso_hom_app_comp_assoc, ← Functor.map_comp]
  simp

/-- Around a commutative square, the exterior-power comparisons along the two sides agree, through
the comparison `pullbackCompIsoOfCommSq` of the iterated pullbacks. -/
@[reassoc]
theorem map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfCommSq {W : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l r b) (n : ℕ)
    (E : FiniteLocallyFreeSheaf Z) :
    (pullback t).map ((pullbackExteriorPowerIso r n).hom.app E) ≫
        (pullbackExteriorPowerIso t n).hom.app ((pullback r).obj E) ≫
        (exteriorPower X n).map ((pullbackCompIsoOfCommSq sq).hom.app E) =
      (pullbackCompIsoOfCommSq sq).hom.app ((exteriorPower Z n).obj E) ≫
        (pullback l).map ((pullbackExteriorPowerIso b n).hom.app E) ≫
        (pullbackExteriorPowerIso l n).hom.app ((pullback b).obj E) := by
  have h := map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfEq
    (rfl : l ≫ b = l ≫ b) n E
  rw [← Category.assoc, ← cancel_mono ((exteriorPower X n).map
    ((pullbackCompIsoOfEq (rfl : l ≫ b = l ≫ b)).hom.app E)), Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, h, ← Functor.map_comp, pullbackCompIsoOfCommSq_eq]
  simpa using map_pullbackExteriorPowerIso_hom_app_comp_pullbackCompIsoOfEq sq.w n E

/-- If the pullback of an `𝒪_Y`-module `M` along `f : X ⟶ Y` is finite locally free, so is the
pullback of its `n`-th exterior power, which is `⋀ⁿ (f^* M)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback_exteriorPower
    (f : X ⟶ Y) (M : Y.Modules) (n : ℕ)
    (hM : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback f).obj M)) :
    Scheme.Modules.isFiniteLocallyFree X
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.exteriorPower n).obj M)) :=
  (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso (M.pullbackExteriorPowerIso f n).symm
    ((exteriorPower X n).obj ⟨_, hM⟩).property

/-- The rank of the pullback of `⋀ⁿ M` along `f` at `x` is `r.choose n`, for `r` the rank of the
pullback of `M` at `x`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.rank_pullback_exteriorPower_apply
    (f : X ⟶ Y) (M : Y.Modules) (n : ℕ)
    (hM : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback f).obj M)) (x : X) :
    rank ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback_exteriorPower f M n hM⟩ x =
      (rank ⟨_, hM⟩ x).choose n := by
  rw [rank_eq_of_iso (F := (exteriorPower X n).obj ⟨_, hM⟩) (M.pullbackExteriorPowerIso f n),
    rank_exteriorPower_apply]

/-- If the pullback of `M` along `f` is finite locally free of constant rank `k`, the pullback of
its top exterior power `⋀ᵏ M` has rank one. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.rank_pullback_exteriorPower_eq_one
    (f : X ⟶ Y) (M : Y.Modules) {k : ℕ}
    (hM : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback f).obj M))
    (hk : ∀ x, rank ⟨_, hM⟩ x = k) (x : X) :
    rank ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback_exteriorPower f M k hM⟩ x = 1 := by
  rw [Scheme.Modules.rank_pullback_exteriorPower_apply f M k hM, hk, Nat.choose_self]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

universe u

/-- If the pullback of a module sheaf is finite locally free of rank `r`, the pullback of
its `r`-th exterior power is invertible. The original sheaf need not be locally free. -/
theorem isInvertible_pullback_exteriorPower_of_rank_eq {X Y : Scheme.{u}} (F : X.Modules)
    (f : Y ⟶ X) {r : ℕ} (hF : isFiniteLocallyFree Y ((pullback f).obj F))
    (hr : ∀ y, FiniteLocallyFreeSheaf.rank ⟨(pullback f).obj F, hF⟩ y = r) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
      ((pullback f).obj ((exteriorPower r).obj F)) :=
  (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
    ⟨_, isFiniteLocallyFree_pullback_exteriorPower f F r hF⟩).mpr
    (rank_pullback_exteriorPower_eq_one f F hF hr)

end AlgebraicGeometry.Scheme.Modules
