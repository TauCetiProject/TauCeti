/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory

import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Restriction of scalars for difference modules

An equivariant ring map between commutative rings with automorphisms induces
restriction of scalars on difference modules. The operator stays the same on elements,
and the equivariance of the ring map gives semilinearity for the restricted action.
Restriction is exact and preserves finite projectivity when the target ring is finite
projective over the source. Over fields, the restricted dimension is given by the tower law.

This construction applies to the restriction of local systems through ramification, for
example in Ramis, Sauloy and Zhang, *Local analytic classification of q-difference
equations*, §2.2.2, and van der Put and Reversat, *Galois theory of q-difference equations*,
§1.4.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section CommRing

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R ≃+* R} {τ : S ≃+* S}
  (f : R →+* S) (h : f.comp (σ : R →+* R) = (τ : S →+* S).comp f)

include h in
private def restrictScalarsFrobenius (M : FrobeniusModuleCat (τ : S →+* S)) :
    (ModuleCat.restrictScalars f).obj M.carrier ≃ₛₗ[(σ : R →+* R)]
      (ModuleCat.restrictScalars f).obj M.carrier where
  toEquiv := M.frobeniusEquiv.toEquiv
  map_add' := M.frobeniusEquiv.map_add
  map_smul' r m := by
    have hr : f (σ r) = τ (f r) := RingHom.congr_fun h r
    rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
    exact (M.frobeniusEquiv.map_smulₛₗ (f r) m).trans
      (congrArg (· • M.frobeniusEquiv m) hr.symm)

private theorem restrictScalarsFrobenius_apply (M : FrobeniusModuleCat (τ : S →+* S))
    (m : (ModuleCat.restrictScalars f).obj M.carrier) :
    (restrictScalarsFrobenius f h M).toLinearMap m = M.frobenius m :=
  M.frobeniusEquiv_apply m

include f h in
/-- Restrict a difference module and its horizontal maps along an equivariant ring map.
The semilinear automorphism acts by the original operator on the underlying additive group. -/
def restrictScalars : FrobeniusModuleCat (τ : S →+* S) ⥤ FrobeniusModuleCat (σ : R →+* R) where
  obj M := ofFrobenius (σ := (σ : R →+* R)) ((ModuleCat.restrictScalars f).obj M.carrier)
    (restrictScalarsFrobenius f h M).toLinearMap
  map {M N} g := homMkOfFrobenius ((ModuleCat.restrictScalars f).map g.hom.f)
    fun (m : (ModuleCat.restrictScalars f).obj M.carrier) ↦ by
      rw [frobenius_ofFrobenius, frobenius_ofFrobenius]
      -- The argument of the restricted operator and that of the original map have different
      -- bundled carriers, so match the application lemmas with semireducible transparency.
      erw [ModuleCat.restrictScalars.map_apply f g.hom.f m, ModuleCat.restrictScalars.map_apply f,
        restrictScalarsFrobenius_apply, restrictScalarsFrobenius_apply]
      exact map_frobenius g m
  map_id M := hom_ext (by
    erw [homMkOfFrobenius_hom_f, id_hom_f, id_hom_f]
    exact (ModuleCat.restrictScalars f).map_id M.carrier)
  map_comp g k := hom_ext (by
    erw [comp_hom_f (σ := (σ : R →+* R)), homMkOfFrobenius_hom_f, homMkOfFrobenius_hom_f,
      homMkOfFrobenius_hom_f, comp_hom_f]
    exact (ModuleCat.restrictScalars f).map_comp g.hom.f k.hom.f)

/-- The comparison with ordinary scalar restriction is the identity on the underlying module. -/
def restrictScalarsCompForgetIso :
    restrictScalars f h ⋙ forget (σ : R →+* R) ≅
      forget (τ : S →+* S) ⋙ ModuleCat.restrictScalars f :=
  NatIso.ofComponents (fun M ↦ Iso.refl ((ModuleCat.restrictScalars f).obj M.carrier))
    fun _ ↦ by
      dsimp only [Functor.comp_map, restrictScalars]
      erw [forget_map, forget_map, homMkOfFrobenius_hom_f, Iso.refl_hom, Iso.refl_hom,
        Category.comp_id]

private theorem restrictScalarsCompForgetIso_hom_app_apply
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : ((restrictScalars f h).obj M).carrier) :
    (restrictScalarsCompForgetIso f h).hom.app M m = m := by
  unfold restrictScalarsCompForgetIso
  erw [NatIso.ofComponents_hom_app (naturality := _), Iso.refl_hom]
  exact ModuleCat.id_apply _ _

private theorem restrictScalarsCompForgetIso_inv_app_apply
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : (ModuleCat.restrictScalars f).obj M.carrier) :
    (restrictScalarsCompForgetIso f h).inv.app M m = m := by
  unfold restrictScalarsCompForgetIso
  erw [NatIso.ofComponents_inv_app (naturality := _), Iso.refl_inv]
  exact ModuleCat.id_apply _ _

/-- Under the comparison of underlying modules, the restricted Frobenius is the original
Frobenius on elements. -/
@[simp]
theorem restrictScalarsCompForgetIso_hom_app_frobenius
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : ((restrictScalars f h).obj M).carrier) :
    let g : (forget (σ : R →+* R)).obj ((restrictScalars f h).obj M) ⟶
        (ModuleCat.restrictScalars f).obj ((forget (τ : S →+* S)).obj M) :=
      (restrictScalarsCompForgetIso f h).hom.app M
    g (frobenius (σ := (σ : R →+* R)) ((restrictScalars f h).obj M) m) = M.frobenius (g m) := by
  dsimp only
  rw [restrictScalarsCompForgetIso_hom_app_apply, restrictScalarsCompForgetIso_hom_app_apply]
  unfold restrictScalars
  rw [frobenius_ofFrobenius]
  exact restrictScalarsFrobenius_apply f h M m

/-- Viewing an original vector in the restricted module commutes with the Frobenius. -/
@[simp]
theorem restrictScalarsCompForgetIso_inv_app_frobenius
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : (ModuleCat.restrictScalars f).obj M.carrier) :
    let g : (ModuleCat.restrictScalars f).obj ((forget (τ : S →+* S)).obj M) ⟶
        (forget (σ : R →+* R)).obj ((restrictScalars f h).obj M) :=
      (restrictScalarsCompForgetIso f h).inv.app M
    frobenius (σ := (σ : R →+* R)) ((restrictScalars f h).obj M) (g m) = g (M.frobenius m) := by
  dsimp only
  rw [restrictScalarsCompForgetIso_inv_app_apply f h M (M.frobenius m),
    restrictScalarsCompForgetIso_inv_app_apply]
  unfold restrictScalars
  rw [frobenius_ofFrobenius]
  exact restrictScalarsFrobenius_apply f h M m

/-- Restriction of scalars is additive on horizontal maps. -/
instance : (restrictScalars f h).Additive := by
  have := Functor.additive_of_iso (restrictScalarsCompForgetIso f h).symm
  exact Functor.additive_of_comp_faithful _ (forget (σ : R →+* R))

/-- Restriction of scalars is faithful on horizontal maps. -/
instance : (restrictScalars f h).Faithful :=
  (restrictScalarsCompForgetIso f h).faithful_of_comp

/-- Restriction of scalars preserves finite limits, in particular kernels. -/
instance : PreservesFiniteLimits (restrictScalars f h) := by
  -- The equivalence instance for ordinary scalar extension is indexed by `RingEquiv.toRingHom`.
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (σ : R →+* R)) := by
    rw [← RingEquiv.toRingHom_eq_coe]
    infer_instance
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (τ : S →+* S)) := by
    rw [← RingEquiv.toRingHom_eq_coe]
    infer_instance
  have := preservesFiniteLimits_of_natIso (restrictScalarsCompForgetIso f h).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget (σ : R →+* R))

/-- Restriction of scalars preserves finite colimits, in particular cokernels. -/
instance : PreservesFiniteColimits (restrictScalars f h) := by
  have := preservesFiniteColimits_of_natIso (restrictScalarsCompForgetIso f h).symm
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget (σ : R →+* R))

/-- Restriction of scalars preserves finite projectivity when the target ring is a finite
projective module over the source ring. -/
theorem isFiniteProjective_restrictScalars
    (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S) :
    isFiniteProjective (τ : S →+* S) ≤
      (isFiniteProjective (σ : R →+* R)).inverseImage (restrictScalars f h) := by
  intro M hM
  obtain ⟨hMfin, hMproj⟩ := isFiniteProjective_iff.mp hM
  apply isFiniteProjective_iff.mpr
  exact ⟨(f.finite_restrictScalars_iff_of_finite hfin M.carrier).mpr hMfin,
    f.projective_restrictScalars_of_projective hproj M.carrier⟩

include h in
/-- Restriction between the full subcategories of finite projective difference modules. -/
abbrev restrictScalarsFiniteProjective (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S) :
    (isFiniteProjective (τ : S →+* S)).FullSubcategory ⥤
      (isFiniteProjective (σ : R →+* R)).FullSubcategory :=
  (isFiniteProjective (σ : R →+* R)).lift
    ((isFiniteProjective (τ : S →+* S)).ι ⋙ restrictScalars f h)
    fun M ↦ isFiniteProjective_restrictScalars f h hfin hproj M.obj M.property

end CommRing

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- The dimension of a restricted difference module is the field degree times its original
dimension. -/
theorem finrank_restrictScalars (M : FrobeniusModuleCat (τ : L →+* L)) :
    Module.finrank K ((restrictScalars (algebraMap K L) h).obj M).carrier =
      Module.finrank K L * Module.finrank L M.carrier := by
  -- The restricted scalar action is the action used in the ordinary module tower law.
  let : Module K M.carrier := Module.compHom M.carrier (algebraMap K L)
  have : IsScalarTower K L M.carrier := IsScalarTower.of_compHom K L M.carrier
  exact (Module.finrank_mul_finrank K L M.carrier).symm

end Field

end TauCeti.FrobeniusModuleCat
