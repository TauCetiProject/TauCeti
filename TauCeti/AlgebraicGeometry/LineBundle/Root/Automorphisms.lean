/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.CategoryTheory.Aut.Conjugation
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Scalar automorphisms of roots of line bundles

The tensor-power functor sends scalar automorphisms of line bundles to the corresponding
powers of their scalars. Hence the automorphisms of a root identify with the roots of unity
among global units, by `CostructuredArrow.autMulEquivKer`. These identifications are compatible
with pullback, transport of the target line bundle and conjugation by an isomorphism of roots.

## References

* E. Andreini, Y. Jiang and H.-H. Tseng, *Gromov–Witten theory of root gerbes I:
  structure of genus 0 moduli spaces*, §2.2, Definition 2.2 and Remark 2.4.
-/

public section

open CategoryTheory MonoidalCategory
open _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

namespace LineBundle

namespace Root

variable {L : InvertibleSheaf X} {n : ℕ}

/-- Under the global-unit description, the kernel of the power functor is the roots of unity. -/
private lemma rootsOfUnity_map (R : Root L n) :
    (rootsOfUnity n Γ(X, ⊤)).map (↑R.lineBundle.unitsGlobalSectionsMulEquivCoreAut :
      Γ(X, ⊤)ˣ →* Aut R.left) =
      ((powerFunctor X n).mapAut R.left).ker := by
  ext a
  obtain ⟨v, rfl⟩ := R.lineBundle.unitsGlobalSectionsMulEquivCoreAut.surjective a
  refine (Subgroup.mem_map_equiv (f := R.lineBundle.unitsGlobalSectionsMulEquivCoreAut)).trans ?_
  rw [MulEquiv.symm_apply_apply, MonoidHom.mem_ker,
    powerFunctor_mapAut_unitsGlobalSectionsMulEquivCoreAut]
  exact (mem_rootsOfUnity n _).trans
    ((tensorPow R.lineBundle n).unitsGlobalSectionsMulEquivCoreAut.map_eq_one_iff).symm

/-- The automorphism group of a root is the group of roots of unity of global functions. -/
def rootsOfUnityMulEquivAut (R : Root L n) : rootsOfUnity n Γ(X, ⊤) ≃* Aut R :=
  (R.lineBundle.unitsGlobalSectionsMulEquivCoreAut.subgroupMap _).trans
    ((MulEquiv.subgroupCongr (rootsOfUnity_map R)).trans
      (CostructuredArrow.autMulEquivKer R).symm)

/-- The root automorphism attached to a root of unity acts by that scalar on its line bundle. -/
@[simp]
lemma rootsOfUnityMulEquivAut_apply_hom (R : Root L n) (a : rootsOfUnity n Γ(X, ⊤)) :
    (R.rootsOfUnityMulEquivAut a).asIso.hom.left.iso.hom.hom =
      R.lineBundle.obj.globalSectionsSmul (a : Γ(X, ⊤)ˣ) := by
  have h : (CostructuredArrow.autMulEquivKer R (R.rootsOfUnityMulEquivAut a) : Aut R.left) =
      R.lineBundle.unitsGlobalSectionsMulEquivCoreAut a := by
    unfold rootsOfUnityMulEquivAut
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
      MulEquiv.subgroupCongr_apply, MulEquiv.coe_subgroupMap_apply]
  rw [CostructuredArrow.coe_autMulEquivKer] at h
  simpa only [Functor.mapAut_apply_asIso, Functor.mapIso_hom, CostructuredArrow.proj_map,
    InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut_apply_hom] using
    congrArg (fun e : Aut R.left ↦ e.asIso.hom.iso.hom.hom) h

/-- The inverse of the root automorphism attached to a root of unity acts by the inverse scalar on
its line bundle. -/
@[simp]
lemma rootsOfUnityMulEquivAut_apply_inv (R : Root L n) (a : rootsOfUnity n Γ(X, ⊤)) :
    (R.rootsOfUnityMulEquivAut a).asIso.inv.left.iso.hom.hom =
      R.lineBundle.obj.globalSectionsSmul ↑(a : Γ(X, ⊤)ˣ)⁻¹ := by
  rw [← InvMemClass.coe_inv, ← rootsOfUnityMulEquivAut_apply_hom, map_inv, Aut.inv_asIso,
    Iso.symm_hom]

/-- An automorphism of a root is multiplication by the root of unity corresponding to it. -/
@[simp]
lemma globalSectionsSmul_rootsOfUnityMulEquivAut_symm (R : Root L n) (g : Aut R) :
    R.lineBundle.obj.globalSectionsSmul (R.rootsOfUnityMulEquivAut.symm g : Γ(X, ⊤)ˣ) =
      g.asIso.hom.left.iso.hom.hom := by
  rw [← rootsOfUnityMulEquivAut_apply_hom, MulEquiv.apply_symm_apply]

/-- Pullback of roots carries a scalar automorphism to multiplication by the pulled-back scalar. -/
@[simp]
lemma pullback_mapAut_rootsOfUnityMulEquivAut {Y : Scheme.{u}} (f : Y ⟶ X)
    (R : Root L n) (a : rootsOfUnity n Γ(X, ⊤)) :
    (pullback f L n).mapAut R (R.rootsOfUnityMulEquivAut a) =
      ((pullback f L n).obj R).rootsOfUnityMulEquivAut
        (restrictRootsOfUnity f.appTop.hom n a) := by
  apply Aut.ext
  apply Iso.ext
  apply hom_ext
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [Functor.mapAut_apply_asIso, Functor.mapIso_hom, pullback_map_left_iso,
    rootsOfUnityMulEquivAut_apply_hom, InvertibleSheaf.pullback_map]
  -- The underlying module of the pullback of an invertible sheaf is its module pullback.
  exact Scheme.Modules.pullback_map_globalSectionsSmul f R.lineBundle.obj (a : Γ(X, ⊤)ˣ)

/-- Transport of the target line bundle of a root leaves the scalar automorphism unchanged. -/
@[simp]
lemma mapIso_mapAut_rootsOfUnityMulEquivAut {K : InvertibleSheaf X} (e : L ≅ K)
    (R : Root L n) (a : rootsOfUnity n Γ(X, ⊤)) :
    (mapIso e n).functor.mapAut R (R.rootsOfUnityMulEquivAut a) =
      ((mapIso e n).functor.obj R).rootsOfUnityMulEquivAut a := by
  apply Aut.ext
  apply Iso.ext
  apply hom_ext
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp [Functor.mapAut_apply_asIso, Functor.mapIso_hom]

/-- Conjugating a root automorphism by an isomorphism of roots preserves its scalar. -/
@[simp]
lemma autMulEquivOfIso_rootsOfUnityMulEquivAut {R S : Root L n} (e : R ≅ S)
    (a : rootsOfUnity n Γ(X, ⊤)) :
    Aut.autMulEquivOfIso e (R.rootsOfUnityMulEquivAut a) = S.rootsOfUnityMulEquivAut a := by
  rw [Aut.autMulEquivOfIso_eq_iff]
  apply hom_ext
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [CostructuredArrow.comp_left, coreCategory_comp_iso, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, rootsOfUnityMulEquivAut_apply_hom]
  exact Scheme.Modules.globalSectionsSmul_naturality _ _

end Root

end LineBundle

end

end TauCeti.AlgebraicGeometry
