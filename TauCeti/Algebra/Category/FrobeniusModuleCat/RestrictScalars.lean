/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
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
open scoped ChangeOfRings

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

private theorem restrictScalarsCompForgetIso_inv_app_apply
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : (ModuleCat.restrictScalars f).obj M.carrier) :
    (restrictScalarsCompForgetIso f h).inv.app M m = m := by
  rw [← Iso.app_inv, restrictScalarsCompForgetIso_app, Iso.refl_inv]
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

section Adjunction

open MonoidalCategory

private theorem extendScalarsRestrictScalarsAdj_invFun_frobenius
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (ψ : M ⟶ (restrictScalars f h).obj N) (m : ((extendScalars f h).obj M).carrier) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f
        (((extendScalars f h).obj M).frobenius m) =
      N.frobenius
        (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f m) := by
  let φ₀ := ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f
  have hφ (x : M.carrier) : φ₀ ((1 : S) ⊗ₜ[R, f] x) = ψ.hom.f x := by
    have heq : (ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ₀ = ψ.hom.f :=
      ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).apply_symm_apply _
    exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply φ₀ x).symm.trans
      (congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom heq)) x)
  exact map_extendScalars_frobenius f h _ (fun k ↦ (hφ (M.frobenius k)).trans <|
    Eq.trans ((map_frobenius ψ k).trans (frobenius_restrictScalars_obj_apply f h N (ψ.hom.f k)))
      (congrArg N.frobenius (hφ k)).symm) m

include h in
/-- Extension of scalars is left adjoint to restriction of scalars on difference modules. -/
def extendScalarsRestrictScalarsAdj : extendScalars f h ⊣ restrictScalars f h :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        { toFun := fun φ ↦ homMkOfFrobenius
            ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f)
            fun m ↦ by
              refine (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply
                (M := M.carrier) (N := N.carrier) φ.hom.f (M.frobenius m)).trans <| Eq.trans ?_
                  (congrArg ((restrictScalars f h).obj N).frobenius
                    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply
                      (M := M.carrier) (N := N.carrier) φ.hom.f m).symm)
              refine Eq.trans ?_ (frobenius_restrictScalars_obj_apply f h N _).symm
              have hf := map_frobenius φ ((1 : S) ⊗ₜ[R, f] m)
              rwa [extendScalars_frobenius_tmul, map_one] at hf
          invFun := fun ψ ↦ homMkOfFrobenius
            (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f)
            (extendScalarsRestrictScalarsAdj_invFun_frobenius f h M N ψ)
          left_inv := fun φ ↦ hom_ext <| (homMkOfFrobenius_hom_f _ _).trans <|
            (congrArg ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm
              (homMkOfFrobenius_hom_f _ _)).trans <|
              ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).left_inv _
          right_inv := fun ψ ↦ hom_ext <| (homMkOfFrobenius_hom_f _ _).trans <|
            (congrArg ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier)
              (homMkOfFrobenius_hom_f _ _)).trans <|
              ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).right_inv _ }
      homEquiv_naturality_left_symm := fun {M' M N} g ψ ↦ hom_ext <|
        (homMkOfFrobenius_hom_f _ _).trans <|
          ((ModuleCat.extendRestrictScalarsAdj f).homEquiv_naturality_left_symm g.hom.f
            ψ.hom.f).trans <| congrArg₂ (· ≫ ·) (extendScalars_map_hom_f f h g).symm
            (homMkOfFrobenius_hom_f (M := (extendScalars f h).obj M) (N := N)
              (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f)
              _).symm
      homEquiv_naturality_right := fun {M N N'} φ g ↦ hom_ext <|
        (homMkOfFrobenius_hom_f _ _).trans <|
          ((ModuleCat.extendRestrictScalarsAdj f).homEquiv_naturality_right φ.hom.f
            g.hom.f).trans <| congrArg₂ (· ≫ ·)
            (homMkOfFrobenius_hom_f (M := M) (N := (restrictScalars f h).obj N)
              ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f) _).symm
            (restrictScalars_map_hom_f f h g).symm }

private theorem extendScalarsRestrictScalarsAdj_homEquiv_hom_f
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (φ : (extendScalars f h).obj M ⟶ N) :
    ((extendScalarsRestrictScalarsAdj f h).homEquiv M N φ).hom.f =
      (ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f := by
  rw [extendScalarsRestrictScalarsAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact homMkOfFrobenius_hom_f (M := M) (N := (restrictScalars f h).obj N)
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f) _

/-- The adjunction equivalence evaluates a map out of an extended module at `1 ⊗ m`. -/
theorem extendScalarsRestrictScalarsAdj_homEquiv_apply
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (φ : (extendScalars f h).obj M ⟶ N) (m : M.carrier) :
    ((restrictScalarsCompForgetIso f h).hom.app N :
        ((forget (σ : R →+* R)).obj ((restrictScalars f h).obj N)).carrier → N.carrier)
        (((extendScalarsRestrictScalarsAdj f h).homEquiv M N φ).hom.f m) =
      φ.hom.f ((1 : S) ⊗ₜ[R, f] m) := by
  refine (restrictScalarsCompForgetIso_hom_app_apply f h N _).trans <| Eq.trans ?_
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (M := M.carrier) (N := N.carrier) φ.hom.f m)
  exact congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom
    (extendScalarsRestrictScalarsAdj_homEquiv_hom_f f h M N φ))) m

/-- The inverse adjunction equivalence sends `1 ⊗ m` to the value of the original map at `m`. -/
@[simp]
theorem extendScalarsRestrictScalarsAdj_homEquiv_symm_apply_one_tmul
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (ψ : M ⟶ (restrictScalars f h).obj N) (m : M.carrier) :
    (((extendScalarsRestrictScalarsAdj f h).homEquiv M N).symm ψ).hom.f ((1 : S) ⊗ₜ[R, f] m) =
      ((restrictScalarsCompForgetIso f h).hom.app N :
        ((forget (σ : R →+* R)).obj ((restrictScalars f h).obj N)).carrier → N.carrier)
        (ψ.hom.f m) := by
  have h1 := extendScalarsRestrictScalarsAdj_homEquiv_apply f h M N
    (((extendScalarsRestrictScalarsAdj f h).homEquiv M N).symm ψ) m
  rw [Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- **Projection formula for difference modules.** Restriction of scalars commutes with tensoring
against an extended module: `(restrictScalars N) ⊗ M ≅ restrictScalars (N ⊗ extendScalars M)`. -/
def restrictScalarsTensorIso (N : FrobeniusModuleCat (τ : S →+* S))
    (M : FrobeniusModuleCat (σ : R →+* R)) :
    (restrictScalars f h).obj N ⊗ M ≅
      (restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M) :=
  isoMk ((ModuleCat.extendScalarsCompTensorLeftIso f N.carrier).symm.app M.carrier) <| by
    refine (map_comp_linearization_hom_iff _).mpr fun x ↦ ?_
    -- Both carriers are the corresponding tensor products only after unfolding `restrictScalars`
    -- and `tensorObj`, so check Frobenius equivariance on pure tensors `n ⊗ₜ m`.
    let e := ((ModuleCat.extendScalarsCompTensorLeftIso f N.carrier).symm.app M.carrier)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (AddMonoidHom.eqLocusM
        (e.hom.hom.toAddMonoidHom.comp (((restrictScalars f h).obj N) ⊗ M).frobenius.toAddMonoidHom)
        (((restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M)).frobenius.toAddMonoidHom.comp
          e.hom.hom.toAddMonoidHom)).add_mem hx hy
    | tmul n m =>
      have hl : (((restrictScalars f h).obj N) ⊗ M).frobenius (n ⊗ₜ[R] m) =
          TensorProduct.tmul R (M := (ModuleCat.restrictScalars f).obj N.carrier) (N := M.carrier)
            (N.frobenius n) (M.frobenius m) := by
        refine (tensor_frobenius_tmul ((restrictScalars f h).obj N) M n m).trans ?_
        rw [frobenius_restrictScalars_obj_apply]; rfl
      have hr : ((restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M)).frobenius
          (TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
            n ((1 : S) ⊗ₜ[R, f] m)) =
          TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
            (N.frobenius n) ((1 : S) ⊗ₜ[R, f] M.frobenius m) := by
        refine (frobenius_restrictScalars_obj_apply f h _ _).trans <|
          (tensor_frobenius_tmul N ((extendScalars f h).obj M) n _).trans ?_
        rw [extendScalars_frobenius_tmul, map_one]; rfl
      have hinv (n' : (ModuleCat.restrictScalars f).obj N.carrier) (m' : M.carrier) :
          (ModuleCat.extendScalarsCompTensorLeftIso f N.carrier).inv.app M.carrier
            (TensorProduct.tmul R (M := (ModuleCat.restrictScalars f).obj N.carrier)
              (N := M.carrier) n' m') =
            TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
              n' ((1 : S) ⊗ₜ[R, f] m') :=
        ModuleCat.extendScalarsCompTensorLeftIso_inv_app_tmul f N.carrier M.carrier n' m'
      exact (congrArg _ hl).trans <| (hinv (N.frobenius n) (M.frobenius m)).trans <|
        hr.symm.trans (congrArg _ (hinv n m).symm)

/-- The forward projection formula map sends `n ⊗ m` to `n ⊗ (1 ⊗ m)`. -/
@[simp]
theorem restrictScalarsTensorIso_hom_apply_tmul (N : FrobeniusModuleCat (τ : S →+* S))
    (M : FrobeniusModuleCat (σ : R →+* R)) (n : ((restrictScalars f h).obj N).carrier)
    (m : M.carrier) :
    (restrictScalarsTensorIso f h N M).hom.hom.f (n ⊗ₜ[R] m) =
      ((restrictScalarsCompForgetIso f h).inv.app (N ⊗ (extendScalars f h).obj M))
        (TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
          ((restrictScalarsCompForgetIso f h).hom.app N n) ((1 : S) ⊗ₜ[R, f] m)) := by
  refine Eq.trans ?_ (restrictScalarsCompForgetIso_inv_app_apply f h _ _).symm
  refine Eq.trans ?_ (congrArg (fun x ↦
    TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
      x ((1 : S) ⊗ₜ[R, f] m)) (restrictScalarsCompForgetIso_hom_app_apply f h N n).symm)
  refine Eq.trans ?_
    (ModuleCat.extendScalarsCompTensorLeftIso_inv_app_tmul f N.carrier M.carrier n m)
  exact congrArg (fun g : ((restrictScalars f h).obj N ⊗ M).carrier ⟶
      ((restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M)).carrier ↦ g (n ⊗ₜ[R] m))
    (isoMk_hom_hom_f (M := (restrictScalars f h).obj N ⊗ M)
      (N := (restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M))
      ((ModuleCat.extendScalarsCompTensorLeftIso f N.carrier).symm.app M.carrier) _)

/-- The inverse projection formula map sends `n ⊗ (s ⊗ m)` to `(s • n) ⊗ m`. -/
theorem restrictScalarsTensorIso_inv_apply_tmul (N : FrobeniusModuleCat (τ : S →+* S))
    (M : FrobeniusModuleCat (σ : R →+* R)) (n : N.carrier) (s : S) (m : M.carrier) :
    (restrictScalarsTensorIso f h N M).inv.hom.f
        (((restrictScalarsCompForgetIso f h).inv.app (N ⊗ (extendScalars f h).obj M))
          (TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
            n (s ⊗ₜ[R, f] m))) =
      ((restrictScalarsCompForgetIso f h).inv.app N (s • n)) ⊗ₜ[R] m :=
  (congrArg (restrictScalarsTensorIso f h N M).inv.hom.f
    (restrictScalarsCompForgetIso_inv_app_apply f h _ _)).trans <| Eq.trans (congrArg (fun g :
      ((restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M)).carrier ⟶
      ((restrictScalars f h).obj N ⊗ M).carrier ↦ g (TensorProduct.tmul S (M := N.carrier)
        (N := ((extendScalars f h).obj M).carrier) n (s ⊗ₜ[R, f] m)))
    (isoMk_inv_hom_f (M := (restrictScalars f h).obj N ⊗ M)
      (N := (restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M))
      ((ModuleCat.extendScalarsCompTensorLeftIso f N.carrier).symm.app M.carrier) _)) <|
  (ModuleCat.extendScalarsCompTensorLeftIso_hom_app_tmul f N.carrier M.carrier n s m).trans
    (congrArg (· ⊗ₜ[R] m) (restrictScalarsCompForgetIso_inv_app_apply f h N (s • n)).symm)

end Adjunction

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
  rw [e.toLinearEquiv.finrank_eq]; exact (Module.finrank_mul_finrank K L M.carrier).symm

end Field

end TauCeti.FrobeniusModuleCat
