/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf
public import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic.OpenEmbedding
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Restricting a divisor sheaf to a summand

On a disjoint union of complex curves, restricting the divisor sheaf to a summand gives the
sheaf of the divisor obtained by reading the coefficients on that summand. The preferred chart
on each summand computes the same meromorphic order as the chart on the disjoint union.
-/

public noncomputable section

open CategoryTheory Filter Opposite TopologicalSpace Topology
open TauCeti.AlgebraicGeometry

namespace TauCeti.RiemannSurface

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] (D : WeilDivisor (Σ i, X i)) in
/-- A function satisfies the local divisor condition at a point of a summand if and only if
its restriction satisfies the condition for the pulled-back divisor there. -/
@[simp]
theorem isDivisorSectionAt_sigma_iff (f : (Σ i, X i) → ℂ) {i : ι} (x : X i) :
    IsDivisorSectionAt D f ⟨i, x⟩ ↔
      IsDivisorSectionAt (WeilDivisor.pullback sigma_mk_injective D) (f ∘ Sigma.mk i) x := by
  have hd : WeilDivisor.pullback sigma_mk_injective D x = D ⟨i, x⟩ := by
    rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback, WeilDivisor.coeff_eq_apply]
  have hc := ChartedSpace.sigma_chartAt (H := ℂ) (⟨i, x⟩ : Σ i, X i)
  have hm := IsOpenEmbedding.sigmaMk.meromorphicAt_iff_of_chartAt_eq_lift_openEmbedding
    (f := f) hc
  have ho := IsOpenEmbedding.sigmaMk.meromorphicOrderAt_eq_of_chartAt_eq_lift_openEmbedding
    (f := f) hc
  constructor
  · rintro ⟨hf, hord, hhol, hzero⟩
    exact ⟨hm.mp hf, by rwa [hd, ← ho], fun h ↦ contMDiffAt_sigma_iff.mp (hhol (hd ▸ h)),
      fun h ↦ hzero (hd ▸ h)⟩
  · rintro ⟨hf, hord, hhol, hzero⟩
    exact ⟨hm.mpr hf, by rwa [← hd, ho], fun h ↦ contMDiffAt_sigma_iff.mpr (hhol (hd ▸ h)),
      fun h ↦ hzero (hd ▸ h)⟩

universe u

variable {ι : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] (D : WeilDivisor (Σ i, X i))

private def sigmaRestrictDivisorSections (i : ι) (U : Opens (X i)) :
    divisorSections D
      ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).obj U) ≃ₗ[ℂ]
        divisorSections (WeilDivisor.pullback sigma_mk_injective D) U where
  toFun f := ⟨fun x ↦ f.val ⟨⟨i, x⟩, x, x.property, rfl⟩, by
    refine mem_divisorSections_iff.mpr fun x ↦ ?_
    refine ⟨Subtype.val.extend f.val 0 ∘ Sigma.mk i,
      (isDivisorSectionAt_sigma_iff D _ x.val).mp
        (isDivisorSectionAt_extend f.property ⟨⟨i, x⟩, x, x.property, rfl⟩), ?_⟩
    exact .of_forall fun y ↦ (Subtype.val_injective.extend_apply f.val 0
      ⟨⟨i, y⟩, y, y.property, rfl⟩).symm⟩
  invFun f := by
    let g := (Sigma.mk i).extend (Subtype.val.extend f.val 0) 0
    refine ⟨g ∘ Subtype.val, comp_val_mem_divisorSections ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    -- On the image of U the point is definitionally Sigma.mk i x, and g is the extension.
    refine (isDivisorSectionAt_sigma_iff D g x).mpr ?_
    rw [show g ∘ Sigma.mk i = Subtype.val.extend f.val 0 from
      funext (sigma_mk_injective.extend_apply _ _)]
    exact isDivisorSectionAt_extend f.property ⟨x, hx⟩
  left_inv f := by
    apply Subtype.ext
    funext ⟨_, x, hx, rfl⟩
    let a : U → ℂ := fun y ↦ f.val ⟨⟨i, y⟩, y, y.property, rfl⟩
    exact (sigma_mk_injective.extend_apply (Subtype.val.extend a 0) 0 x).trans
      (Subtype.val_injective.extend_apply a 0 ⟨x, hx⟩)
  right_inv f := by
    apply Subtype.ext
    funext x
    simp only [Function.comp_apply, sigma_mk_injective.extend_apply,
      Subtype.val_injective.extend_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem sigmaRestrictDivisorSections_apply (i : ι) (U : Opens (X i))
    (f : divisorSections D
      ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).obj U)) (x : U) :
    (sigmaRestrictDivisorSections D i U f).val x = f.val ⟨⟨i, x⟩, x, x.property, rfl⟩ :=
  rfl

private def sigmaRestrictIsoApp (i : ι) (U : Opens (X i)) :
    (divisorSheaf D).obj.obj (op
      ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).obj U)) ≅
      (divisorSheaf (WeilDivisor.pullback sigma_mk_injective D)).obj.obj (op U) :=
  ((divisorSheafSectionsEquiv D _).trans
    ((sigmaRestrictDivisorSections D i U).trans (divisorSheafSectionsEquiv _ _).symm)).toModuleIso

private theorem sigmaRestrictIsoApp_apply (i : ι) (U : Opens (X i))
    (f : (divisorSheaf D).obj.obj (op
      ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).obj U))) (x : U) :
    (divisorSheafSectionsEquiv _ U ((sigmaRestrictIsoApp D i U).hom f)).val x =
      (divisorSheafSectionsEquiv D _ f).val ⟨⟨i, x⟩, x, x.property, rfl⟩ := by
  let e := divisorSheafSectionsEquiv (WeilDivisor.pullback sigma_mk_injective D) U
  -- The hom of toModuleIso acts by the underlying linear equivalence on sections.
  change (e (((divisorSheafSectionsEquiv D _).trans
    ((sigmaRestrictDivisorSections D i U).trans e.symm)) f)).val x = _
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    sigmaRestrictDivisorSections_apply]

/-- Restriction along the inclusion of a summand identifies the divisor sheaf on the image
of each open set with the sheaf of the pulled-back divisor on that open set. -/
def divisorSheafSigmaRestrictIso (i : ι) :
    (IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
      IsOpenEmbedding.sigmaMk).op ⋙ (divisorSheaf D).obj ≅
        (divisorSheaf (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective D)).obj :=
  NatIso.ofComponents (fun U ↦ sigmaRestrictIsoApp D i U.unop) fun {U V} h ↦ by
    apply ConcreteCategory.hom_ext
    intro f
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    apply (divisorSheafSectionsEquiv _ V.unop).injective
    apply Subtype.ext
    funext x
    -- Both orders of restriction evaluate the original section at the same point.
    refine (sigmaRestrictIsoApp_apply D i V.unop _ x).trans ?_
    refine Eq.trans ?_ (congrFun (divisorSheafSectionsEquiv_map _ h.unop
      ((sigmaRestrictIsoApp D i U.unop).hom f)) x).symm
    exact (congrFun (divisorSheafSectionsEquiv_map D
      ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).map h.unop) f) ⟨⟨i, x⟩, x, x.property, rfl⟩).trans
      (sigmaRestrictIsoApp_apply D i U.unop f (Opens.inclusion h.unop.le x)).symm

/-- The restriction to a summand evaluates the original section at the included point. -/
@[simp]
theorem divisorSheafSigmaRestrictIso_hom_app_apply (i : ι) (U : Opens (X i))
    (f : (divisorSheaf D).obj.obj (op
      ((IsOpenEmbedding.functor (f := TopCat.ofHom ⟨Sigma.mk i, continuous_sigmaMk⟩)
        IsOpenEmbedding.sigmaMk).obj U))) (x : U) :
    (divisorSheafSectionsEquiv _ U ((divisorSheafSigmaRestrictIso D i).hom.app (op U) f)).val x =
      (divisorSheafSectionsEquiv D _ f).val ⟨⟨i, x⟩, x, x.property, rfl⟩ :=
  sigmaRestrictIsoApp_apply D i U f x

/-- Transferring a section to the image of an open set preserves the value at each point. -/
@[simp]
theorem divisorSheafSigmaRestrictIso_inv_app_apply (i : ι) (U : Opens (X i))
    (f : (divisorSheaf (WeilDivisor.pullback sigma_mk_injective D)).obj.obj (op U)) (x : U) :
    (divisorSheafSectionsEquiv D _ ((divisorSheafSigmaRestrictIso D i).inv.app (op U) f)).val
      ⟨⟨i, x⟩, x, x.property, rfl⟩ = (divisorSheafSectionsEquiv _ U f).val x := by
  rw [← divisorSheafSigmaRestrictIso_hom_app_apply, Iso.inv_hom_id_app_apply]

end TauCeti.RiemannSurface
