/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Bundle
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker.Ample
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Tilde

/-!
# Classified quotients on the absolute and the relative Grassmannian

Let `R` be a commutative ring and `M` an `R`-module. The Grassmannian scheme `G(k, M)` over
`Spec R` is the relative Grassmannian of the sheaf `M~`
(`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso`). Both classify quotients: a finite locally
free quotient `q : π^* M~ ⟶ Q` of rank `k` on a scheme `π : Y ⟶ Spec R` defines a morphism from `Y`
to the relative Grassmannian, and a morphism `f : Y ⟶ G(k, M)` over `Spec R` defines a quotient
`Q_f` of `π^* M~`. This file shows that the two agree under the isomorphism: the kernel classified
by the morphism of `q` is the kernel of `q`
(`Module.Grassmannian.classifiedSectionsKernel_grassmannianClassifyingHom`), and the morphism of the
quotient `Q_f` is `f` (`Module.Grassmannian.grassmannianClassifyingHom_classifiedQuotientπ`).

The ampleness of the determinant of the universal quotient, which is known on the relative
Grassmannian through the Plücker embedding, follows for `G(k, M)`: if `f` is affine and `Y` is
quasi-compact over `Spec R`, then `det Q_f` is relatively ample
(`Module.Grassmannian.isRelativelyAmple_det_classifiedQuotient`).

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian, its universal quotient and the Plücker embedding.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Module.Grassmannian

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {k : ℕ} {Y : Scheme.{u}} {π : Y ⟶ Spec R}

/-- The morphism to `G(k, M)` defined by a quotient of `π^* M~` lies over `Spec R`. -/
theorem grassmannianClassifyingHom_grassmannianTildeIso_hom_toSpec {Q : FiniteLocallyFreeSheaf Y}
    (q : (Scheme.Modules.pullback π).obj (tilde M) ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = k) :
    (q.grassmannianClassifyingHom hk ≫ (grassmannianTildeIso M k).hom) ≫ toSpec R M k = π := by
  rw [Category.assoc, grassmannianTildeIso_hom_toSpec, q.grassmannianClassifyingHom_toBase hk]

/-- **The kernel classified by the morphism of a quotient is the kernel of the quotient.** A finite
locally free quotient `q : π^* M~ ⟶ Q` of rank `k` defines a morphism `Y ⟶ G(k, M~) ≅ G(k, M)`. The
submodule of `Γ(π^* M~, V)` which it classifies over an affine open `V` is the kernel of `q`. -/
theorem classifiedSectionsKernel_grassmannianClassifyingHom {Q : FiniteLocallyFreeSheaf Y}
    (q : (Scheme.Modules.pullback π).obj (tilde M) ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = k)
    (V : Y.affineOpens) :
    classifiedSectionsKernel (q.grassmannianClassifyingHom hk ≫ (grassmannianTildeIso M k).hom)
        (grassmannianClassifyingHom_grassmannianTildeIso_hom_toSpec q hk) V =
      LinearMap.ker (q.appₗ V) := by
  let W : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hVW : V.val ≤ π ⁻¹ᵁ W.val := le_top
  let := π.sectionsAlgebra V
  let := (π.appLE W V hVW).hom.toAlgebra
  let := Module.compHom Γ((Scheme.Modules.pullback π).obj (tilde M), V) (π.appLE W V hVW).hom
  have := IsScalarTower.of_compHom Γ(Spec R, W) Γ(Y, V)
    Γ((Scheme.Modules.pullback π).obj (tilde M), V)
  have hV : IsAffineOpen V.val := V.property
  have : IsScalarTower R Γ(Spec R, W) Γ(Y, V) := .of_algebraMap_eq' <| by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_ :
      CommRingCat.ofHom (algebraMap R Γ(Y, V)) = CommRingCat.ofHom _)
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← π.fromSpec_toSpec hV,
      Spec_map_algebraMap_Spec_top, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom,
      IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top _) hV hVW]
  have hB := isBaseChange_tildeToTop M
  have hP := π.isBaseChange_pullbackSectionsLE_appLE (tilde M) W.property hV hVW
  -- The two identifications of the sections of `π^* M~` over `V` with `Γ(Y, V) ⊗[R] M` agree.
  have he (x : Γ(Y, V) ⊗[R] M) :
      hP.equiv ((hB.cancelBaseChange Γ(Y, V) Γ(Y, V)).symm x) =
        π.pullbackTildeSectionsEquiv M hV x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      rw [IsBaseChange.cancelBaseChange_symm_tmul, IsBaseChange.equiv_tmul,
        LinearMap.coe_toLinearMapOfCompHom]
      exact ((π.pullbackTildeSectionsEquiv_tmul M hV a m).trans
        (congrArg (a • ·) (π.pullbackTildeSections_apply M V m))).symm
  have hpt : sectionsPoint (q.grassmannianClassifyingHom hk ≫ (grassmannianTildeIso M k).hom)
      (grassmannianClassifyingHom_grassmannianTildeIso_hom_toSpec q hk) hV =
        hB.grassmannianEquiv Γ(Y, V) (hP.equiv.symm.grassmannianCongr
          (q.grassmannianQuotientPoint hk V)) := by
    refine toSchemeHom_injective ?_
    rw [toSchemeHom_sectionsPoint, ← Category.assoc,
      Scheme.Modules.Hom.fromSpec_grassmannianClassifyingHom q hk (W := W) hVW, Category.assoc,
      grassmannianι_grassmannianTildeIso_hom, IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom,
      IsBaseChange.grassmannianEquiv_self_baseChange]
  have hmap := classifiedSectionsKernel_map_symm _
    (grassmannianClassifyingHom_grassmannianTildeIso_hom_toSpec q hk) V
  refine Submodule.map_injective_of_injective (π.pullbackTildeSectionsEquiv M hV).symm.injective
    (hmap.trans ((congrArg toSubmodule hpt).trans ?_))
  rw [IsBaseChange.toSubmodule_grassmannianEquiv, LinearEquiv.toSubmodule_grassmannianCongr_apply,
    Hom.toSubmodule_grassmannianQuotientPoint, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun s ↦ ?_)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.eq_symm_apply, ← he, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

section Classified

variable (f : Y ⟶ scheme R M k) (hf : f ≫ toSpec R M k = π)

/-- The quotient of `π^* M~` classified by a morphism `f : Y ⟶ G(k, M)` over `Spec R`, as a finite
locally free sheaf. -/
abbrev classifiedQuotientBundle : FiniteLocallyFreeSheaf Y :=
  ⟨classifiedQuotient f hf, isFiniteLocallyFree_classifiedQuotient f hf⟩

/-- The quotient classified by a morphism to `G(k, M)` has rank `k`. -/
@[simp]
theorem rank_classifiedQuotientBundle (x : Y) : (classifiedQuotientBundle f hf).rank x = k :=
  ((classifiedQuotientBundle f hf).forall_rankAtStalk_sections_iff (P := (· = k))).1
    (rankAtStalk_sectionsClassifiedQuotient f hf) x

/-- **The morphism of a classified quotient.** Under the isomorphism `G(k, M~) ≅ G(k, M)` over
`Spec R`, the morphism to the relative Grassmannian defined by the quotient `Q_f` classified by
`f : Y ⟶ G(k, M)` is `f`. -/
theorem grassmannianClassifyingHom_classifiedQuotientπ :
    Hom.grassmannianClassifyingHom (Q := classifiedQuotientBundle f hf) (classifiedQuotientπ f hf)
        (rank_classifiedQuotientBundle f hf) = f ≫ (grassmannianTildeIso M k).inv := by
  rw [Iso.eq_comp_inv]
  refine eq_of_classifiedSectionsKernel_eq _
    (grassmannianClassifyingHom_grassmannianTildeIso_hom_toSpec _ _) hf fun V ↦ ?_
  rw [classifiedSectionsKernel_grassmannianClassifyingHom]
  ext s
  rw [LinearMap.mem_ker, Hom.appₗ_apply, classifiedQuotientπ_app_eq_zero_iff]

/-- **The determinant of a classified quotient is relatively ample.** Let `π : Y ⟶ Spec R` be
quasi-compact and let `f : Y ⟶ G(k, M)` be an affine morphism over `Spec R`, for instance a closed
immersion. Then the determinant of the quotient of `π^* M~` classified by `f` is relatively ample
over `Spec R`. -/
theorem isRelativelyAmple_det_classifiedQuotient [QuasiCompact π] [IsAffineHom f] :
    (LineBundleClass.mk (classifiedQuotientBundle f hf).det).IsRelativelyAmple π := by
  have : IsAffineHom (Hom.grassmannianClassifyingHom (Q := classifiedQuotientBundle f hf)
      (classifiedQuotientπ f hf) (rank_classifiedQuotientBundle f hf)) := by
    rw [grassmannianClassifyingHom_classifiedQuotientπ]
    infer_instance
  exact Hom.isRelativelyAmple_det (Q := classifiedQuotientBundle f hf) (classifiedQuotientπ f hf)
    (rank_classifiedQuotientBundle f hf)

end Classified

end Module.Grassmannian
