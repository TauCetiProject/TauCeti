/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne.UniversalQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Subbundle
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections

/-!
# The projective line as the Grassmannian of rank-one quotients of `R²`

Let `R` be a commutative ring, and let `G(1, R²)` be the relative Grassmannian over `Spec R` of
rank-one quotients of the free sheaf of rank two. It carries the universal exact sequence
`0 ⟶ S ⟶ 𝒪² ⟶ Q ⟶ 0`. This file identifies `G(1, R²)` with the projective line over `R`, in such a
way that `Q` becomes `𝒪(1)` and `S` becomes `𝒪(-1)`.

The statement about `Q` is the comparison of the Grassmannian of rank-one quotients of a sheaf with
its projective bundle. For `S`, the determinant of `𝒪²` is trivial, so `S`, which is a line bundle
because its rank is `2 - 1`, is the inverse of `Q`.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.exists_iso_grassmannian`: the projective line over `R`
  is the Grassmannian of rank-one quotients of `R²`, with universal quotient `𝒪(1)` and universal
  kernel `𝒪(-1)`.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Section 7
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open FiniteLocallyFreeSheaf

/-- A basis of `M` over `R` gives a basis of the global sections of `M~` over the global functions
on `Spec R`. -/
private noncomputable def tildeSectionsBasis {R : CommRingCat.{u}} {M : ModuleCat.{u} R}
    {ι : Type*} (b : Module.Basis ι R M) : Module.Basis ι Γ(Spec R, ⊤) Γ(tilde M, ⊤) :=
  (isBaseChange_tildeToTop M).basis b

variable (R : Type u) [CommRing R]

/-- The pullback of the free sheaf `R²~` along any morphism has trivial determinant. -/
private lemma mk_det_pullback_tilde_pi_two {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    (h : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback π).obj
      (tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R))))) :
    LineBundleClass.mk (det ⟨_, h⟩) = 1 := by
  rw [LineBundleClass.mk_det_of_iso_biproduct
    (fun _ : ULift.{u} (Fin 2) ↦ (InvertibleSheaf.toFiniteLocallyFree _).obj
      (InvertibleSheaf.trivial X))
    ((Scheme.Modules.pullback π).mapIso (tildePiIsoFree (.of R) 2) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π _).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso (pullbackFreeIso π (ULift.{u} (Fin 2))) ≪≫
      biproduct.uniqueUpToIso _ (isBilimitFreeBicone X (ULift.{u} (Fin 2))) ≪≫
      biproduct.mapIso fun _ ↦ (InvertibleSheaf.trivialObjIsoUnit _).symm)]
  simp only [LineBundleClass.mk_det_toFiniteLocallyFree, LineBundleClass.mk_trivial,
    Finset.prod_const_one]

/-- If a morphism to the Grassmannian of rank-one quotients of `R²` pulls the universal quotient
back to the line bundle `N`, then it pulls the universal kernel back to a line bundle inverse to
`N`. -/
private lemma exists_pullback_universalKernel_iso {X : Scheme.{u}}
    (v : X ⟶ Scheme.Modules.grassmannian
      (tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R))) 1)
    (N : InvertibleSheaf X)
    (q : (Scheme.Modules.pullback v).obj (Scheme.Modules.grassmannianUniversalQuotient
      (tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R))) 1).obj ≅ N.obj) :
    ∃ L : InvertibleSheaf X, LineBundleClass.mk L = (LineBundleClass.mk N)⁻¹ ∧
      Nonempty ((Scheme.Modules.pullback v).obj (Scheme.Modules.grassmannianUniversalKernel
        (tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R))) 1) ≅ L.obj) := by
  let π := v ≫ Scheme.Modules.grassmannianToBase
    (tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R))) 1
  let E : FiniteLocallyFreeSheaf (Spec (.of R)) :=
    ⟨tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R)), isFiniteLocallyFree_tilde _⟩
  let e : E ≅ free _ (ULift.{u} (Fin 2)) := ObjectProperty.isoMk _ (tildePiIsoFree (.of R) 2)
  let K := E.grassmannianClassifiedSubbundle π v rfl
  let L : InvertibleSheaf X :=
    ⟨K.obj, (isInvertible_iff_forall_rank_eq_one K).2 fun x ↦ by
      have h := E.rank_grassmannianClassifiedSubbundle_add π v rfl x
      rw [rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso e), rank_free_apply,
        Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin] at h
      exact Nat.succ_injective h⟩
  refine ⟨L, ?_, ⟨(Scheme.Hom.grassmannianUniversalKernelPullbackIso v rfl).symm⟩⟩
  have hK : LineBundleClass.mk (det K) = LineBundleClass.mk L := by
    rw [← LineBundleClass.mk_det_toFiniteLocallyFree L, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible _).ι.mapIso
      (detCongr (ObjectProperty.isoMk _ (Iso.refl K.obj)))⟩
  have hQ : LineBundleClass.mk (det (π.grassmannianClassifiedQuotient v rfl)) =
      LineBundleClass.mk N := by
    rw [← LineBundleClass.mk_det_toFiniteLocallyFree N, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible _).ι.mapIso (detCongr (ObjectProperty.isoMk _
      (Scheme.Hom.grassmannianUniversalQuotientPullbackIso v rfl ≪≫ q)))⟩
  have h := LineBundleClass.mk_det_of_shortExact (E := K)
    (F := ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback π E.property⟩)
    (π.shortExact_grassmannianClassifiedKernel v rfl)
  rw [mk_det_pullback_tilde_pi_two, hK, hQ] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- **The projective line is the Grassmannian of rank-one quotients of `R²`.** There is an
isomorphism over `Spec R` under which the universal quotient becomes `𝒪(1)` and the universal
kernel becomes `𝒪(-1)`. -/
theorem projectiveLine.exists_iso_grassmannian :
    ∃ v : projectiveLine R ≅ Scheme.Modules.grassmannian
        (tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R))) 1,
      v.hom ≫ Scheme.Modules.grassmannianToBase _ 1 = projectiveLine R ↘ Spec (.of R) ∧
      Nonempty ((Scheme.Modules.pullback v.hom).obj
          (Scheme.Modules.grassmannianUniversalQuotient _ 1).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 1) ∧
      Nonempty ((Scheme.Modules.pullback v.hom).obj
          (Scheme.Modules.grassmannianUniversalKernel _ 1) ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (-1)) := by
  let G := tilde (ModuleCat.of (CommRingCat.of R) (Fin 2 → R))
  obtain ⟨u, hu, htw⟩ := projectiveLine.exists_iso_projectiveBundle_of_basis G
    (tildeSectionsBasis (R := .of R) (M := ModuleCat.of _ (Fin 2 → R)) (Pi.basisFun R (Fin 2)))
  let v := u ≪≫ (Scheme.Modules.grassmannianOneIso G).symm
  let O (n : ℤ) : InvertibleSheaf (projectiveLine R) :=
    ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n, inferInstance⟩
  let q : (Scheme.Modules.pullback v.hom).obj
      (Scheme.Modules.grassmannianUniversalQuotient G 1).obj ≅ (O 1).obj :=
    (Scheme.Modules.pullback v.hom).mapIso (Scheme.Modules.grassmannianOneTwistIso G).symm ≪≫
      (Scheme.Modules.pullbackComp _ _).app _ ≪≫
        (Scheme.Modules.pullbackCongr (by simp [v])).app _ ≪≫ (htw 1).some
  obtain ⟨L, hL, ⟨l⟩⟩ := exists_pullback_universalKernel_iso R v.hom (O 1) q
  have hO : LineBundleClass.mk L = LineBundleClass.mk (O (-1)) :=
    hL.trans (((projectiveLine.lineBundleClass_twistingSheaf_eq_zpow R (-1)).trans
      (zpow_neg_one _)).symm)
  exact ⟨v, by simp [v, G, hu], ⟨q⟩, ⟨l ≪≫ (LineBundleClass.mk_eq_mk_iff.1 hO).some⟩⟩

end TauCeti.AlgebraicGeometry
