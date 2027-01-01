/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import TauCeti.Algebra.Category.ModuleCat.RTensor
public import TauCeti.LinearAlgebra.TensorProduct.KerLTensor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The coefficient functor of a two-term complex of flat modules

Let `d : P → Q` be a linear map of modules over a commutative ring `R`. The functor
`LinearMap.kerLTensorFunctor d` sends an `R`-module `B` to the kernel of `B ⊗ d : B ⊗ P → B ⊗ Q`.
If `P` and `Q` are flat it is left exact, and it always commutes with filtered colimits. These are
the properties of the functor of sections `B ↦ Γ(X, F ⊗ B)` of a flat quasi-coherent sheaf `F` on a
quasi-compact separated scheme `X` over `R`, which is of this form for the two-term complex of
sections of `F` over a finite affine cover and its overlaps.

Consequently a natural transformation from this functor to a functor preserving monomorphisms is
monic on all modules once it is monic on the quotients of `R` by its prime ideals, when `R` is
Noetherian: `CategoryTheory.NatTrans.mono_app_of_mono_primeQuotient`, in
`TauCeti.Algebra.Category.ModuleCat.Devissage`, applies to it.

The modules `P`, `Q` and `B` may lie in three different universes.

## Main definitions

* `LinearMap.kerLTensorFunctor`: the functor `B ↦ ker (B ⊗ d)`.
* `LinearMap.isLimitKerLTensorFork`: it is the kernel, in the category of functors, of the natural
  transformation `B ⊗ P → B ⊗ Q`.
* `LinearMap.tensorKerNatTrans`: the natural comparison map `B ⊗ ker d → ker (B ⊗ d)`.

## Main results

* `LinearMap.preservesFiniteLimits_kerLTensorFunctor`: if `P` and `Q` are flat, the functor is left
  exact.
* `LinearMap.preservesFilteredColimits_kerLTensorFunctor`: it preserves filtered colimits.
* `LinearMap.isIso_tensorKerNatTrans_app`: the comparison map is an isomorphism for flat `B`.
-/

public section

noncomputable section

open CategoryTheory Limits TensorProduct TauCeti.ModuleCat

universe u v w w₁ w₂

namespace LinearMap

variable {R : Type u} [CommRing R]

section Functor

variable {P : Type w₁} [AddCommGroup P] [Module R P] {Q : Type w₂} [AddCommGroup Q] [Module R Q]
  (d : P →ₗ[R] Q)

/-- The functor `B ↦ ker (B ⊗ d : B ⊗ P → B ⊗ Q)` of a linear map `d : P → Q`. For flat `P` and
`Q` it is the coefficient functor of the two-term complex `d`. -/
@[expose, simps obj]
def kerLTensorFunctor : ModuleCat.{v} R ⥤ ModuleCat.{max v w₁} R where
  obj B := ModuleCat.of R (ker (AlgebraTensorModule.lTensor R B d))
  map u := ModuleCat.ofHom (d.kerLTensorMap u.hom)
  map_id _ := ModuleCat.hom_ext d.kerLTensorMap_id
  map_comp u v := ModuleCat.hom_ext (d.kerLTensorMap_comp v.hom u.hom)

@[simp]
theorem kerLTensorFunctor_map_hom {B B' : ModuleCat.{v} R} (u : B ⟶ B') :
    (d.kerLTensorFunctor.map u).hom = d.kerLTensorMap u.hom :=
  rfl

instance : (kerLTensorFunctor.{u, v} d).Additive where
  map_add := ModuleCat.hom_ext (d.kerLTensorMap_add _ _)

instance : (kerLTensorFunctor.{u, v} d).Linear R where
  map_smul _ _ := ModuleCat.hom_ext (d.kerLTensorMap_smul _ _)

/-- **The coefficient functor of a two-term complex of flat modules is left exact.** -/
instance preservesFiniteLimits_kerLTensorFunctor [Module.Flat R P] [Module.Flat R Q] :
    PreservesFiniteLimits (kerLTensorFunctor.{u, v} d) := by
  have h := (kerLTensorFunctor.{u, v} d).preservesFiniteLimits_tfae.out 1 4
  refine h.mp fun S hS ↦ ⟨?_, ?_⟩
  · have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (d.exact_kerLTensorMap hS.moduleCat_injective_f hex)
  · exact (ModuleCat.mono_iff_injective _).mpr (d.kerLTensorMap_injective hS.moduleCat_injective_f)

/-- The inclusion `ker (B ⊗ d) → B ⊗ P`, natural in `B`. -/
def kerLTensorFunctorι : kerLTensorFunctor.{u, v} d ⟶ rTensorFunctor.{u, v, w₁} R P where
  app B := ModuleCat.ofHom (ker (AlgebraTensorModule.lTensor R B d)).subtype
  naturality _ _ u := ModuleCat.hom_ext (LinearMap.ext (d.coe_kerLTensorMap u.hom))

@[simp]
theorem kerLTensorFunctorι_app_hom (B : ModuleCat.{v} R) :
    (d.kerLTensorFunctorι.app B).hom = (ker (AlgebraTensorModule.lTensor R B d)).subtype :=
  (rfl)

/-- The natural comparison map `B ⊗ ker d → ker (B ⊗ d)`, given by `LinearMap.tensorKer`. -/
def tensorKerNatTrans : rTensorFunctor.{u, v, w₁} R (ker d) ⟶ kerLTensorFunctor.{u, v} d where
  app B := ModuleCat.ofHom (d.tensorKer R B)
  naturality _ _ u := ModuleCat.hom_ext (d.kerLTensorMap_comp_tensorKer u.hom).symm

@[simp]
theorem tensorKerNatTrans_app_hom (B : ModuleCat.{v} R) :
    (d.tensorKerNatTrans.app B).hom = d.tensorKer R B :=
  (rfl)

/-- For flat coefficients `B`, the comparison map `B ⊗ ker d → ker (B ⊗ d)` is an isomorphism. -/
instance isIso_tensorKerNatTrans_app (B : ModuleCat.{v} R) [Module.Flat R B] :
    IsIso (d.tensorKerNatTrans.app B) :=
  (d.tensorKerEquiv R B).toModuleIso.isIso_hom

section FilteredColimits

variable {J : Type v} [SmallCategory J] [IsFiltered J] {K : J ⥤ ModuleCat.{v} R}

/-- The forgetful functor preserves filtered colimits indexed in a universe smaller than that of
the modules. -/
private theorem preservesColimitsOfShape_forget :
    PreservesColimitsOfShape J (forget (ModuleCat.{max v w} R)) :=
  have := preservesFilteredColimitsOfSize_shrink.{v, max v w, v, max v w}
    (forget (ModuleCat.{max v w} R))
  PreservesFilteredColimitsOfSize.preserves_filtered_colimits J

/-- An element of `ker (c ⊗ d)` for a filtered colimit `c` lies in `c ⊗ P`, hence comes from a
stage; its image in `c ⊗ Q` vanishes, hence vanishes at a later stage. -/
private def isColimitMapCoconeKerLTensorFunctor {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((kerLTensorFunctor.{u, v} d).mapCocone c) := by
  have := preservesColimitsOfShape_forget.{u, v, w₁} (R := R) (J := J)
  have := preservesColimitsOfShape_forget.{u, v, w₂} (R := R) (J := J)
  have : Nonempty J := IsFiltered.nonempty
  have hP := isColimitOfPreserves (rTensorFunctor.{u, v, w₁} R P) hc
  have hQ := isColimitOfPreserves (rTensorFunctor.{u, v, w₂} R Q) hc
  refine isColimitOfJointlySurjective _ ?_ ?_
  · rintro ⟨x, hx⟩
    obtain ⟨i, y, rfl⟩ := hP.exists_ι_apply_eq_of_cocone_objs IsFilteredOrEmpty.cocone_objs x
    obtain ⟨j, f, hj⟩ := (hQ.ι_apply_eq_zero_iff (d.lTensor (K.obj i) y)).mp
      ((lTensor_rTensor_comm (c.ι.app i).hom d y).symm.trans hx)
    refine ⟨j, ⟨(K.map f).hom.rTensor P y, (lTensor_rTensor_comm _ d y).trans hj⟩, ?_⟩
    exact Subtype.ext ((d.coe_kerLTensorMap _ _).trans
      congr($(((rTensorFunctor.{u, v, w₁} R P).mapCocone c).w f).hom y))
  · rintro i j ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' := congrArg Subtype.val hxy
    obtain ⟨k, f, g, h⟩ := Concrete.isColimit_exists_of_rep_eq _ hP x y
      ((d.coe_kerLTensorMap _ _).symm.trans (hxy'.trans (d.coe_kerLTensorMap _ _)))
    exact ⟨k, f, g, Subtype.ext
      ((d.coe_kerLTensorMap _ _).trans (h.trans (d.coe_kerLTensorMap (K.map g).hom ⟨y, hy⟩).symm))⟩

/-- **The functor `B ↦ ker (B ⊗ d)` preserves filtered colimits.** No flatness is needed. -/
instance preservesFilteredColimits_kerLTensorFunctor :
    PreservesFilteredColimitsOfSize.{v, v} (kerLTensorFunctor.{u, v} d) where
  preserves_filtered_colimits _ :=
    { preservesColimit := { preserves hc := ⟨d.isColimitMapCoconeKerLTensorFunctor hc⟩ } }

end FilteredColimits

end Functor

section Kernel

variable {P Q : Type w} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (d : P →ₗ[R] Q)

@[reassoc (attr := simp)]
theorem kerLTensorFunctorι_comp_rTensorFunctorMap :
    kerLTensorFunctorι.{u, v} d ≫ rTensorFunctorMap d = 0 := by
  ext B x
  change ((rTensorFunctorMap d).app B).hom ((d.kerLTensorFunctorι.app B).hom x) = 0
  rw [rTensorFunctorMap_app_hom, kerLTensorFunctorι_app_hom]
  exact x.prop

/-- **The functor `B ↦ ker (B ⊗ d)` is the kernel** of the natural transformation
`B ⊗ P → B ⊗ Q`, in the category of functors from `R`-modules to `R`-modules. -/
def isLimitKerLTensorFork :
    IsLimit (KernelFork.ofι (kerLTensorFunctorι.{u, v} d)
      d.kerLTensorFunctorι_comp_rTensorFunctorMap) :=
  KernelFork.IsLimit.ofι _ _
    (fun {F} k hk ↦
      { app B := ModuleCat.ofHom <| (k.app B).hom.codRestrict _ fun x ↦ by
          have h : ((rTensorFunctorMap d).app B).hom ((k.app B).hom x) = 0 :=
            congr($(NatTrans.congr_app hk B).hom x)
          rwa [rTensorFunctorMap_app_hom] at h
        naturality B B' u := by
          ext x
          exact Subtype.ext (congr($(k.naturality u).hom x).trans
            (d.coe_kerLTensorMap u.hom ⟨(k.app B).hom x, _⟩).symm) })
    (fun k hk ↦ by ext B x; rfl)
    (fun k hk m hm ↦ by
      ext B x
      exact Subtype.ext congr($(NatTrans.congr_app hm B).hom x))

end Kernel

end LinearMap
