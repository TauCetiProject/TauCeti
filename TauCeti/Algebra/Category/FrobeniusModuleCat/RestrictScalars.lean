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
      -- The restricted carrier and `M.carrier` are only definitionally equal, so chain the
      -- elementwise application lemmas with `Eq.trans`.
      exact (ModuleCat.restrictScalars.map_apply f g.hom.f _).trans <|
        (congrArg (fun x : M.carrier ↦ g.hom.f x)
          (restrictScalarsFrobenius_apply f h M m)).trans <|
          (map_frobenius g m).trans <|
            (restrictScalarsFrobenius_apply f h N (g.hom.f m)).symm.trans
              (congrArg (restrictScalarsFrobenius f h N).toLinearMap
                (ModuleCat.restrictScalars.map_apply f g.hom.f m).symm)
  -- The module maps of `homMkOfFrobenius` are typed by `ofFrobenius`, whose carrier is only
  -- definitionally `(ModuleCat.restrictScalars f).obj _`, so `simp`/`rw` cannot unfold
  -- `homMkOfFrobenius_hom_f` here and the functor laws are chained with `Eq.trans`.
  map_id M := hom_ext <|
    (homMkOfFrobenius_hom_f _ _).trans ((ModuleCat.restrictScalars f).map_id M.carrier)
  map_comp g k := hom_ext <|
    ((homMkOfFrobenius_hom_f _ _).trans
      ((ModuleCat.restrictScalars f).map_comp g.hom.f k.hom.f)).trans
      ((congrArg₂ (· ≫ ·) (homMkOfFrobenius_hom_f _ _).symm
        (homMkOfFrobenius_hom_f _ _).symm).trans (comp_hom_f _ _).symm)

-- Inside this module `restrictScalars` is transparent, so its morphism map agrees with
-- `ModuleCat.restrictScalars`; external callers use `restrictScalarsCompForgetIso`.
private theorem restrictScalars_map_hom_f {M N : FrobeniusModuleCat (τ : S →+* S)} (g : M ⟶ N) :
    ((restrictScalars f h).map g).hom.f = (ModuleCat.restrictScalars f).map g.hom.f :=
  homMkOfFrobenius_hom_f _ _

/-- The comparison with ordinary scalar restriction is the identity on the underlying module. -/
def restrictScalarsCompForgetIso :
    restrictScalars f h ⋙ forget (σ : R →+* R) ≅
      forget (τ : S →+* S) ⋙ ModuleCat.restrictScalars f :=
  NatIso.ofComponents (fun M ↦ Iso.refl ((ModuleCat.restrictScalars f).obj M.carrier))
    fun g ↦ (Category.comp_id _).trans
      ((restrictScalars_map_hom_f f h g).trans (Category.id_comp _).symm)

-- By definition of `restrictScalarsCompForgetIso` (and transparency of `restrictScalars` inside
-- this module), each component isomorphism is `Iso.refl`.
private theorem restrictScalarsCompForgetIso_app (M : FrobeniusModuleCat (τ : S →+* S)) :
    (restrictScalarsCompForgetIso f h).app M =
      Iso.refl ((ModuleCat.restrictScalars f).obj M.carrier) :=
  rfl

private theorem restrictScalarsCompForgetIso_hom_app_apply
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : ((restrictScalars f h).obj M).carrier) :
    (restrictScalarsCompForgetIso f h).hom.app M m = m := by
  rw [← Iso.app_hom, restrictScalarsCompForgetIso_app, Iso.refl_hom]
  exact ModuleCat.id_apply _ _

-- Inside this module, `((restrictScalars f h).obj M).frobenius` acts as `M.frobenius` on
-- elements. This stays private because `restrictScalars` is intentionally opaque outside this
-- module (so `((restrictScalars f h).obj M).carrier` and `M.carrier` are not publicly defeq);
-- external callers use the comparison lemmas below.
private theorem frobenius_restrictScalars_obj_apply
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : ((restrictScalars f h).obj M).carrier) :
    frobenius (σ := (σ : R →+* R)) ((restrictScalars f h).obj M) m = M.frobenius m :=
  (LinearMap.congr_fun (frobenius_ofFrobenius _ _) m).trans
    (restrictScalarsFrobenius_apply f h M m)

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
  exact frobenius_restrictScalars_obj_apply f h M m

/-- Viewing an original vector in the restricted module commutes with the Frobenius. -/
@[simp]
theorem restrictScalarsCompForgetIso_inv_app_frobenius
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : (ModuleCat.restrictScalars f).obj M.carrier) :
    let g : (ModuleCat.restrictScalars f).obj ((forget (τ : S →+* S)).obj M) ⟶
        (forget (σ : R →+* R)).obj ((restrictScalars f h).obj M) :=
      (restrictScalarsCompForgetIso f h).inv.app M
    frobenius (σ := (σ : R →+* R)) ((restrictScalars f h).obj M) (g m) = g (M.frobenius m) := by
  intro g
  let e := (restrictScalarsCompForgetIso f h).app M
  apply_fun e.hom using (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  exact (restrictScalarsCompForgetIso_hom_app_frobenius f h M (e.inv m)).trans
    ((congrArg (fun x : (ModuleCat.restrictScalars f).obj M.carrier ↦ M.frobenius x)
      (e.inv_hom_id_apply m)).trans (e.inv_hom_id_apply (M.frobenius m)).symm)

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
  let : Module K M.carrier := Module.compHom M.carrier (algebraMap K L)
  have : IsScalarTower K L M.carrier := IsScalarTower.of_compHom K L M.carrier
  let e : ((restrictScalars (algebraMap K L) h).obj M).carrier ≅ ModuleCat.of K M.carrier :=
    (restrictScalarsCompForgetIso (algebraMap K L) h).app M ≪≫
      ModuleCat.restrictScalarsAlgebraMapIso (R := K) (S := L) M.carrier
  rw [e.toLinearEquiv.finrank_eq]
  exact (Module.finrank_mul_finrank K L M.carrier).symm

end Field

end TauCeti.FrobeniusModuleCat
