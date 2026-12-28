/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Transfer
public import TauCeti.Algebra.Module.Projective.RestrictScalars
public import TauCeti.RingTheory.Trace.Dual
public import TauCeti.RingTheory.Trace.RingHom

import TauCeti.CategoryTheory.Adjunction.Restrict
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
Extension of scalars is left adjoint to restriction (`extendRestrictScalarsAdj`), and
restriction satisfies the projection formula
`restrictScalars N ⊗ M ≅ restrictScalars (N ⊗ extendScalars M)` (`restrictScalarsTensorIso`).

Extension of scalars is also right adjoint to restriction when `S` is finite projective over `R`
and `t : S → R` is an `R`-linear functional with perfect multiplication pairing that intertwines
the automorphisms of `S` and `R` (`restrictExtendScalarsAdj`). The adjunction is that of modules:
its counit `s ⊗ m ↦ t s • m` commutes with the operators exactly because `t` does. For a finite
separable extension of fields the trace is such a functional, for any compatible automorphisms
(`restrictExtendScalarsTraceAdj`). The composite `M → S ⊗ M → M` of the unit of the first
adjunction and the counit of the second is then multiplication by the degree. It vanishes when the
characteristic divides the degree, but the second adjunction exists all the same, since only the
nondegeneracy of the trace form is used. Both adjunctions restrict to finite projective difference
modules, which over a field are the finite-dimensional ones.

Restriction of scalars describes the restriction of local systems through ramification, for
example in Ramis, Sauloy and Zhang, *Local analytic classification of q-difference
equations*, §2.2.2, and van der Put and Reversat, *Galois theory of q-difference equations*,
§1.4.

For isocrystals and an extension of coefficient fields whose Frobenius lifts are compatible, such as
a totally ramified one, restriction of scalars corresponds to the pushforward of vector bundles
along coverings of the curve used by Fargues and Fontaine, *Courbes et fibrés vectoriels en théorie
de Hodge p-adique*, Astérisque 406 (2018), §8.2.3. For an unramified extension the Frobenius of the
larger field is a power of that of the smaller one, and pushforward corresponds to cyclic induction
instead (`TauCeti.FiniteIsocrystal.ind`).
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

private theorem restrictScalarsCompForgetIso_hom_app (M : FrobeniusModuleCat (τ : S →+* S)) :
    (restrictScalarsCompForgetIso f h).hom.app M =
      𝟙 ((ModuleCat.restrictScalars f).obj M.carrier) := by
  rw [← Iso.app_hom, restrictScalarsCompForgetIso_app, Iso.refl_hom]

private theorem restrictScalarsCompForgetIso_inv_app (M : FrobeniusModuleCat (τ : S →+* S)) :
    (restrictScalarsCompForgetIso f h).inv.app M =
      𝟙 ((ModuleCat.restrictScalars f).obj M.carrier) := by
  rw [← Iso.app_inv, restrictScalarsCompForgetIso_app, Iso.refl_inv]

private theorem restrictScalarsCompForgetIso_hom_app_apply
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : ((restrictScalars f h).obj M).carrier) :
    (restrictScalarsCompForgetIso f h).hom.app M m = m := by
  rw [restrictScalarsCompForgetIso_hom_app]
  exact ModuleCat.id_apply _ _

private theorem restrictScalarsCompForgetIso_inv_app_apply
    (M : FrobeniusModuleCat (τ : S →+* S)) (m : (ModuleCat.restrictScalars f).obj M.carrier) :
    (restrictScalarsCompForgetIso f h).inv.app M m = m := by
  rw [restrictScalarsCompForgetIso_inv_app]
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

private theorem extendRestrictScalarsAdj_toFun_frobenius
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (φ : (extendScalars f h).obj M ⟶ N) (m : M.carrier) :
    (ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f
        (M.frobenius m) =
      ((restrictScalars f h).obj N).frobenius
        ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f m) := by
  have hmap := map_frobenius φ ((1 : S) ⊗ₜ[R, f] m)
  rw [extendScalars_frobenius_tmul, map_one] at hmap
  -- The restricted and extended carriers agree with the ordinary carriers after unfolding.
  erw [frobenius_restrictScalars_obj_apply, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  exact hmap

private theorem extendRestrictScalarsAdj_invFun_frobenius
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (ψ : M ⟶ (restrictScalars f h).obj N) (m : ((extendScalars f h).obj M).carrier) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f
        (((extendScalars f h).obj M).frobenius m) =
      N.frobenius
        (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f m) := by
  let e := (ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier
  let g : M.carrier ⟶ (ModuleCat.restrictScalars f).obj N.carrier := ψ.hom.f
  refine map_extendScalars_frobenius f h (e.symm g) (fun k ↦ ?_) m
  -- The ordinary restriction in `g` has the same underlying module as Frobenius restriction.
  erw [ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul]
  exact (map_frobenius ψ k).trans (frobenius_restrictScalars_obj_apply f h N (ψ.hom.f k))

-- The compatibilities required by `Adjunction.restrictFaithful`. The components `a` and `b` of the
-- comparisons of scalar change with the forgetful functors are identities.
private theorem forget_map_homMkOfFrobenius_eq_comp_right {A : Type u} [CommRing A]
    {X Y : ModuleCat A}
    {M N : FrobeniusModuleCat (σ : R →+* R)} (E : (X ⟶ Y) → (M.carrier ⟶ N.carrier)) (φ : X ⟶ Y)
    (hφ : ∀ m, E φ (M.frobenius m) = N.frobenius (E φ m)) {a : X ⟶ X} (ha : a = 𝟙 X)
    {b : N.carrier ⟶ N.carrier} (hb : b = 𝟙 N.carrier) :
    (forget (σ : R →+* R)).map (homMkOfFrobenius (E φ) hφ) = E (a ≫ φ) ≫ b := by
  rw [ha, hb, Category.id_comp, Category.comp_id, forget_map, homMkOfFrobenius_hom_f]

private theorem forget_map_homMkOfFrobenius_eq_comp_left {A : Type u} [CommRing A]
    {X Y : ModuleCat A}
    {M N : FrobeniusModuleCat (σ : R →+* R)} (E : (X ⟶ Y) → (M.carrier ⟶ N.carrier)) (ψ : X ⟶ Y)
    (hψ : ∀ m, E ψ (M.frobenius m) = N.frobenius (E ψ m)) {a : Y ⟶ Y} (ha : a = 𝟙 Y)
    {b : M.carrier ⟶ M.carrier} (hb : b = 𝟙 M.carrier) :
    (forget (σ : R →+* R)).map (homMkOfFrobenius (E ψ) hψ) = b ≫ E (ψ ≫ a) := by
  rw [ha, hb, Category.id_comp, Category.comp_id, forget_map, homMkOfFrobenius_hom_f]

include h in
/-- Extension of scalars is left adjoint to restriction of scalars on difference modules. -/
def extendRestrictScalarsAdj : extendScalars f h ⊣ restrictScalars f h :=
  (ModuleCat.extendRestrictScalarsAdj f).restrictFaithful
    (extendScalarsCompForgetIso f h).symm (restrictScalarsCompForgetIso f h).symm
    (fun M N φ ↦ homMkOfFrobenius
      ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f)
      (extendRestrictScalarsAdj_toFun_frobenius f h M N φ))
    (fun M N ψ ↦ homMkOfFrobenius
      (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier).symm ψ.hom.f)
      (extendRestrictScalarsAdj_invFun_frobenius f h M N ψ))
    (fun M N φ ↦ forget_map_homMkOfFrobenius_eq_comp_right _ φ.hom.f _
      (extendScalarsCompForgetIso_inv_app f h M) (restrictScalarsCompForgetIso_inv_app f h N))
    (fun M N ψ ↦ forget_map_homMkOfFrobenius_eq_comp_left _ ψ.hom.f _
      (restrictScalarsCompForgetIso_hom_app f h N) (extendScalarsCompForgetIso_hom_app f h M))

private theorem extendRestrictScalarsAdj_homEquiv_hom_f
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (φ : (extendScalars f h).obj M ⟶ N) :
    ((extendRestrictScalarsAdj f h).homEquiv M N φ).hom.f =
      (ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f := by
  rw [extendRestrictScalarsAdj]
  -- The type of `restrictFaithful_homEquiv_apply` mentions `(forget _).obj M` where the goal has
  -- `M.carrier`, and the carrier of `(restrictScalars f h).obj N` is that of the module restriction
  -- only after unfolding. So `rw` does not find the terms, and the equations are chained instead.
  refine (congrArg (fun g ↦ g.hom.f)
    (Adjunction.restrictFaithful_homEquiv_apply (iC := forget (σ : R →+* R))
      (iD := forget (τ : S →+* S)) _ _ _ _ _ _ _ φ)).trans ?_
  exact homMkOfFrobenius_hom_f (M := M) (N := (restrictScalars f h).obj N)
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M.carrier N.carrier φ.hom.f) _

/-- The adjunction equivalence evaluates a map out of an extended module at `1 ⊗ m`. -/
theorem extendRestrictScalarsAdj_homEquiv_apply
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (φ : (extendScalars f h).obj M ⟶ N) (m : M.carrier) :
    ((restrictScalarsCompForgetIso f h).hom.app N :
        ((forget (σ : R →+* R)).obj ((restrictScalars f h).obj N)).carrier → N.carrier)
        (((extendRestrictScalarsAdj f h).homEquiv M N φ).hom.f m) =
      φ.hom.f ((1 : S) ⊗ₜ[R, f] m) := by
  rw [restrictScalarsCompForgetIso_hom_app_apply, extendRestrictScalarsAdj_homEquiv_hom_f]
  exact ModuleCat.extendRestrictScalarsAdj_homEquiv_apply φ.hom.f m

/-- The inverse adjunction equivalence sends `1 ⊗ m` to the value of the original map at `m`. -/
@[simp]
theorem extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul
    (M : FrobeniusModuleCat (σ : R →+* R)) (N : FrobeniusModuleCat (τ : S →+* S))
    (ψ : M ⟶ (restrictScalars f h).obj N) (m : M.carrier) :
    (((extendRestrictScalarsAdj f h).homEquiv M N).symm ψ).hom.f ((1 : S) ⊗ₜ[R, f] m) =
      ((restrictScalarsCompForgetIso f h).hom.app N :
        ((forget (σ : R →+* R)).obj ((restrictScalars f h).obj N)).carrier → N.carrier)
        (ψ.hom.f m) := by
  have h1 := extendRestrictScalarsAdj_homEquiv_apply f h M N
    (((extendRestrictScalarsAdj f h).homEquiv M N).symm ψ) m
  rw [Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- **Projection formula for difference modules.** Restriction of scalars commutes with tensoring
against an extended module: `(restrictScalars N) ⊗ M ≅ restrictScalars (N ⊗ extendScalars M)`. -/
def restrictScalarsTensorIso (N : FrobeniusModuleCat (τ : S →+* S))
    (M : FrobeniusModuleCat (σ : R →+* R)) :
    (restrictScalars f h).obj N ⊗ M ≅
      (restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M) :=
  isoMk ((ModuleCat.extendScalarsCompTensorLeftIso f N.carrier).symm.app M.carrier) <| by
    let e := ((ModuleCat.extendScalarsCompTensorLeftIso f N.carrier).symm.app M.carrier)
    refine (map_comp_linearization_hom_iff _).mpr (map_tensor_frobenius
      (M := (restrictScalars f h).obj N) (N := M)
      (P := (restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M)) e.hom ?_)
    intro n m
    have hl : (((restrictScalars f h).obj N) ⊗ M).frobenius (n ⊗ₜ[R] m) =
        TensorProduct.tmul R (M := (ModuleCat.restrictScalars f).obj N.carrier) (N := M.carrier)
          (N.frobenius n) (M.frobenius m) := by
      refine (tensor_frobenius_tmul ((restrictScalars f h).obj N) M n m).trans ?_
      exact congrArg (· ⊗ₜ[R] M.frobenius m) (frobenius_restrictScalars_obj_apply f h N n)
    have hr : ((restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M)).frobenius
        (TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
          n ((1 : S) ⊗ₜ[R, f] m)) =
        TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
          (N.frobenius n) ((1 : S) ⊗ₜ[R, f] M.frobenius m) := by
      have hres := frobenius_restrictScalars_obj_apply f h (N ⊗ (extendScalars f h).obj M)
        (TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
          n ((1 : S) ⊗ₜ[R, f] m))
      have ht := tensor_frobenius_tmul N ((extendScalars f h).obj M)
        (n : N.carrier) ((1 : S) ⊗ₜ[R, f] m)
      have he : ((extendScalars f h).obj M).frobenius ((1 : S) ⊗ₜ[R, f] m) =
          (1 : S) ⊗ₜ[R, f] M.frobenius m := by
        rw [extendScalars_frobenius_tmul, map_one]
      exact hres.trans (ht.trans (congrArg (TensorProduct.tmul S (N.frobenius n)) he))
    have hinv (n' : (ModuleCat.restrictScalars f).obj N.carrier) (m' : M.carrier) :
        e.hom (TensorProduct.tmul R
            (M := (ModuleCat.restrictScalars f).obj N.carrier) (N := M.carrier) n' m') =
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
  -- The tensor carriers of the Frobenius and ordinary module isomorphisms are defeq.
  erw [restrictScalarsCompForgetIso_hom_app_apply f h N n,
    restrictScalarsCompForgetIso_inv_app_apply f h, restrictScalarsTensorIso, isoMk_hom_hom_f]
  exact ModuleCat.extendScalarsCompTensorLeftIso_inv_app_tmul f N.carrier M.carrier n m

/-- The inverse projection formula map sends `n ⊗ (s ⊗ m)` to `(s • n) ⊗ m`. -/
@[simp]
theorem restrictScalarsTensorIso_inv_apply_tmul (N : FrobeniusModuleCat (τ : S →+* S))
    (M : FrobeniusModuleCat (σ : R →+* R)) (n : N.carrier) (s : S) (m : M.carrier) :
    let g : (ModuleCat.restrictScalars f).obj
          ((forget (τ : S →+* S)).obj (N ⊗ (extendScalars f h).obj M)) ⟶
        (forget (σ : R →+* R)).obj ((restrictScalars f h).obj (N ⊗ (extendScalars f h).obj M)) :=
      (restrictScalarsCompForgetIso f h).inv.app (N ⊗ (extendScalars f h).obj M)
    (restrictScalarsTensorIso f h N M).inv.hom.f
        (g (TensorProduct.tmul S (M := N.carrier) (N := ((extendScalars f h).obj M).carrier)
          n (s ⊗ₜ[R, f] m))) =
      ((restrictScalarsCompForgetIso f h).inv.app N (s • n)) ⊗ₜ[R] m := by
  dsimp only
  -- The tensor carriers of the Frobenius and ordinary module isomorphisms are defeq.
  erw [restrictScalarsCompForgetIso_inv_app_apply, restrictScalarsCompForgetIso_inv_app_apply,
    restrictScalarsTensorIso, isoMk_inv_hom_f]
  exact ModuleCat.extendScalarsCompTensorLeftIso_hom_app_tmul f N.carrier M.carrier n s m

/-- Extension of scalars is left adjoint to restriction of scalars on finite projective difference
modules, when the target ring is a finite projective module over the source ring. -/
def extendRestrictScalarsFiniteProjectiveAdj
    (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S) :
    extendScalarsFiniteProjective f h ⊣ restrictScalarsFiniteProjective f h hfin hproj :=
  (extendRestrictScalarsAdj f h).fullSubcategory _ _

/-- The unit on finite projective difference modules is that of `extendRestrictScalarsAdj`. -/
@[simp]
theorem extendRestrictScalarsFiniteProjectiveAdj_unit_app_hom
    (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S)
    (M : (isFiniteProjective (σ : R →+* R)).FullSubcategory) :
    ((extendRestrictScalarsFiniteProjectiveAdj f h hfin hproj).unit.app M).hom =
      (extendRestrictScalarsAdj f h).unit.app M.obj := by
  rw [extendRestrictScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_unit_app_hom _ _ _ _

/-- The bijection on finite projective difference modules is that of `extendRestrictScalarsAdj`. -/
@[simp]
theorem extendRestrictScalarsFiniteProjectiveAdj_homEquiv_apply_hom
    (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S)
    {M : (isFiniteProjective (σ : R →+* R)).FullSubcategory}
    {N : (isFiniteProjective (τ : S →+* S)).FullSubcategory}
    (φ : (extendScalarsFiniteProjective f h).obj M ⟶ N) :
    ((extendRestrictScalarsFiniteProjectiveAdj f h hfin hproj).homEquiv M N φ).hom =
      (extendRestrictScalarsAdj f h).homEquiv M.obj N.obj φ.hom := by
  rw [extendRestrictScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_homEquiv_apply_hom _ _ _ _

/-- The inverse bijection on finite projective difference modules is that of
`extendRestrictScalarsAdj`. -/
@[simp]
theorem extendRestrictScalarsFiniteProjectiveAdj_homEquiv_symm_apply_hom
    (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S)
    {M : (isFiniteProjective (σ : R →+* R)).FullSubcategory}
    {N : (isFiniteProjective (τ : S →+* S)).FullSubcategory}
    (ψ : M ⟶ (restrictScalarsFiniteProjective f h hfin hproj).obj N) :
    (((extendRestrictScalarsFiniteProjectiveAdj f h hfin hproj).homEquiv M N).symm ψ).hom =
      ((extendRestrictScalarsAdj f h).homEquiv M.obj N.obj).symm ψ.hom := by
  rw [extendRestrictScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_homEquiv_symm_apply_hom _ _ _ _

/-- The counit on finite projective difference modules is that of `extendRestrictScalarsAdj`. -/
@[simp]
theorem extendRestrictScalarsFiniteProjectiveAdj_counit_app_hom
    (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S)
    (N : (isFiniteProjective (τ : S →+* S)).FullSubcategory) :
    ((extendRestrictScalarsFiniteProjectiveAdj f h hfin hproj).counit.app N).hom =
      (extendRestrictScalarsAdj f h).counit.app N.obj := by
  rw [extendRestrictScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_counit_app_hom _ _ _ _

section Transfer

variable [Algebra R S] (hστ : (algebraMap R S).comp (σ : R →+* R) =
    (τ : S →+* S).comp (algebraMap R S))
  (t : S →ₗ[R] R) [Module.Finite R S] [Module.Projective R S]
  [((LinearMap.mul R S).compr₂ t).IsPerfPair] (ht : ∀ s, t (τ s) = σ (t s))

-- In the next three lemmas the carrier of `(extendScalars _ hστ).obj M` is used as the module
-- `(ModuleCat.extendScalars _).obj M.carrier`, which it is by definition. The two types differ
-- syntactically, so `rw` does not find the terms, and the equations are chained with `Eq.trans`.
include ht in
/-- The contraction along a functional intertwining the ring automorphisms is horizontal. -/
private theorem restrictExtendScalarsAdj_counit_app_frobenius
    (M : FrobeniusModuleCat (σ : R →+* R))
    (x : ((extendScalars (algebraMap R S) hστ).obj M).carrier) :
    (ModuleCat.restrictExtendScalarsAdj t).counit.app M.carrier
        (((extendScalars (algebraMap R S) hστ).obj M).frobenius x) =
      M.frobenius ((ModuleCat.restrictExtendScalarsAdj t).counit.app M.carrier x) := by
  rw [ModuleCat.restrictExtendScalarsAdj_counit]
  -- Here and in the next step elements of `S` are regarded as elements of its restriction of
  -- scalars, which has the same elements by definition.
  have hc (s : S) : (t ∘ₗ (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) S).hom.hom) s =
      t s := congrArg t (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) S s)
  exact ModuleCat.extendScalarsContraction_app_changeOfRings _ _ (g := (σ : R →+* R))
    (g' := (τ : S →+* S)) (fun s ↦ (hc _).trans ((ht s).trans (congrArg σ (hc s).symm)))
    M.frobenius ((extendScalars (algebraMap R S) hστ).obj M).frobenius.toAddMonoidHom
    (extendScalars_frobenius_tmul (algebraMap R S) hστ M) x

include ht in
private theorem restrictExtendScalarsAdj_toFun_frobenius
    (N : FrobeniusModuleCat (τ : S →+* S)) (M : FrobeniusModuleCat (σ : R →+* R))
    (φ : (restrictScalars (algebraMap R S) hστ).obj N ⟶ M) (n : N.carrier) :
    (ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier φ.hom.f (N.frobenius n) =
      ((extendScalars (algebraMap R S) hστ).obj M).frobenius
        ((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier φ.hom.f n) := by
  refine ModuleCat.eq_of_forall_restrictExtendScalarsAdj_counit_app_smul_eq t fun s ↦ ?_
  obtain ⟨s, rfl⟩ := τ.surjective s
  -- Both sides are `φ (F (s • n))`, moved through the horizontal contraction on the right. The
  -- steps are chained with `Eq.trans` because the carrier of the restricted difference module is
  -- that of the restricted module only after unfolding, so `rw` does not see the terms.
  refine (ModuleCat.restrictExtendScalarsAdj_counit_app_smul_homEquiv t _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (map_smulₛₗ
    ((extendScalars (algebraMap R S) hστ).obj M).frobenius s _))
  refine Eq.trans ?_ (restrictExtendScalarsAdj_counit_app_frobenius hστ t ht M _).symm
  refine Eq.trans ?_ (congrArg M.frobenius
    (ModuleCat.restrictExtendScalarsAdj_counit_app_smul_homEquiv t φ.hom.f s n)).symm
  refine (congrArg φ.hom.f ((map_smulₛₗ N.frobenius s n).symm.trans
    (frobenius_restrictScalars_obj_apply _ hστ N _).symm)).trans (map_frobenius φ _)

include ht in
private theorem restrictExtendScalarsAdj_invFun_frobenius
    (N : FrobeniusModuleCat (τ : S →+* S)) (M : FrobeniusModuleCat (σ : R →+* R))
    (ψ : N ⟶ (extendScalars (algebraMap R S) hστ).obj M)
    (n : ((restrictScalars (algebraMap R S) hστ).obj N).carrier) :
    ((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier).symm ψ.hom.f
        (((restrictScalars (algebraMap R S) hστ).obj N).frobenius n) =
      M.frobenius
        (((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier).symm ψ.hom.f n) := by
  -- `ψ` on underlying modules, with the carrier of the extended difference module unfolded.
  let g : N.carrier ⟶ (ModuleCat.extendScalars (algebraMap R S)).obj M.carrier := ψ.hom.f
  have hg := ModuleCat.restrictExtendScalarsAdj_homEquiv_symm_apply t g
  -- `n` is regarded as an element of `N.carrier`, which has the same elements by definition.
  refine (hg _).trans (Eq.trans (congrArg _ ?_) ((restrictExtendScalarsAdj_counit_app_frobenius
    hστ t ht M (g n)).trans (congrArg M.frobenius (hg n).symm)))
  exact (congrArg g (frobenius_restrictScalars_obj_apply _ hστ N n)).trans (map_frobenius ψ n)

/-- Let `t : S → R` be an `R`-linear functional on a finite projective `R`-algebra whose
multiplication pairing `(a, b) ↦ t (a * b)` is perfect. If `t` intertwines the automorphisms `τ` of
`S` and `σ` of `R`, then extension of scalars is right adjoint to restriction of scalars on
difference modules, with counit `s ⊗ m ↦ t s • m`. -/
def restrictExtendScalarsAdj :
    restrictScalars (algebraMap R S) hστ ⊣ extendScalars (algebraMap R S) hστ :=
  (ModuleCat.restrictExtendScalarsAdj t).restrictFaithful
    (restrictScalarsCompForgetIso _ hστ).symm (extendScalarsCompForgetIso _ hστ).symm
    (fun N M φ ↦ homMkOfFrobenius
      ((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier φ.hom.f)
      (restrictExtendScalarsAdj_toFun_frobenius hστ t ht N M φ))
    (fun N M ψ ↦ homMkOfFrobenius
      (((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier).symm ψ.hom.f)
      (restrictExtendScalarsAdj_invFun_frobenius hστ t ht N M ψ))
    (fun N M φ ↦ forget_map_homMkOfFrobenius_eq_comp_right _ φ.hom.f _
      (restrictScalarsCompForgetIso_inv_app _ hστ N) (extendScalarsCompForgetIso_inv_app _ hστ M))
    (fun N M ψ ↦ forget_map_homMkOfFrobenius_eq_comp_left _ ψ.hom.f _
      (extendScalarsCompForgetIso_hom_app _ hστ M) (restrictScalarsCompForgetIso_hom_app _ hστ N))

-- Inside this module the carriers of the restricted difference module and of the restricted module
-- agree by definition, and `restrictScalarsCompForgetIso` is the identity. The public lemmas below
-- insert that comparison, since `restrictScalars` is opaque to importing modules.
private theorem restrictExtendScalarsAdj_homEquiv_symm_hom_f'
    (N : FrobeniusModuleCat (τ : S →+* S)) (M : FrobeniusModuleCat (σ : R →+* R))
    (ψ : N ⟶ (extendScalars (algebraMap R S) hστ).obj M) :
    (((restrictExtendScalarsAdj hστ t ht).homEquiv N M).symm ψ).hom.f =
      ((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier).symm ψ.hom.f := by
  rw [restrictExtendScalarsAdj]
  -- Chained instead of rewritten, as in `extendRestrictScalarsAdj_homEquiv_hom_f`.
  refine (congrArg (fun g ↦ g.hom.f)
    (Adjunction.restrictFaithful_homEquiv_symm_apply (iC := forget (τ : S →+* S))
      (iD := forget (σ : R →+* R)) _ _ _ _ _ _ _ ψ)).trans ?_
  exact homMkOfFrobenius_hom_f (M := (restrictScalars (algebraMap R S) hστ).obj N) (N := M) _ _

/-- On underlying modules, a map `N ⟶ S ⊗[R] M` of difference modules corresponds to the same map
of the restriction of `N` to `M` as under the adjunction of modules. -/
theorem restrictExtendScalarsAdj_homEquiv_symm_hom_f
    (N : FrobeniusModuleCat (τ : S →+* S)) (M : FrobeniusModuleCat (σ : R →+* R))
    (ψ : N ⟶ (extendScalars (algebraMap R S) hστ).obj M) :
    (((restrictExtendScalarsAdj hστ t ht).homEquiv N M).symm ψ).hom.f =
      (restrictScalarsCompForgetIso (algebraMap R S) hστ).hom.app N ≫
        ((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier).symm ψ.hom.f := by
  refine (restrictExtendScalarsAdj_homEquiv_symm_hom_f' hστ t ht N M ψ).trans ?_
  rw [restrictScalarsCompForgetIso_hom_app]
  exact (Category.id_comp _).symm

/-- On underlying modules, a map from the restriction of `N` to `M` of difference modules
corresponds to the same map `N ⟶ S ⊗[R] M` as under the adjunction of modules. -/
theorem restrictExtendScalarsAdj_homEquiv_hom_f
    (N : FrobeniusModuleCat (τ : S →+* S)) (M : FrobeniusModuleCat (σ : R →+* R))
    (φ : (restrictScalars (algebraMap R S) hστ).obj N ⟶ M) :
    ((restrictExtendScalarsAdj hστ t ht).homEquiv N M φ).hom.f =
      (ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier
        ((restrictScalarsCompForgetIso (algebraMap R S) hστ).inv.app N ≫ φ.hom.f) := by
  refine ((ModuleCat.restrictExtendScalarsAdj t).homEquiv N.carrier M.carrier).symm_apply_eq.mp ?_
  refine (restrictExtendScalarsAdj_homEquiv_symm_hom_f' hστ t ht N M _).symm.trans ?_
  rw [Equiv.symm_apply_apply, restrictScalarsCompForgetIso_inv_app]
  exact (Category.id_comp _).symm

private theorem restrictExtendScalarsAdj_counit_app_hom_f (M : FrobeniusModuleCat (σ : R →+* R)) :
    ((restrictExtendScalarsAdj hστ t ht).counit.app M).hom.f =
      (ModuleCat.restrictExtendScalarsAdj t).counit.app M.carrier := by
  rw [← Adjunction.homEquiv_symm_id, ← Adjunction.homEquiv_symm_id]
  refine (restrictExtendScalarsAdj_homEquiv_symm_hom_f' hστ t ht _ M _).trans ?_
  rw [id_hom_f]
  -- The carrier of `(extendScalars _ hστ).obj M` is `(ModuleCat.extendScalars _).obj M.carrier` by
  -- definition, so the two identities agree.
  rfl

/-- The counit of the adjunction along `t` sends `s ⊗ m` to `t s • m`. -/
@[simp]
theorem restrictExtendScalarsAdj_counit_app_apply_tmul (M : FrobeniusModuleCat (σ : R →+* R))
    (s : S) (m : M.carrier) :
    let g : (ModuleCat.restrictScalars (algebraMap R S)).obj
          ((forget (τ : S →+* S)).obj ((extendScalars (algebraMap R S) hστ).obj M)) ⟶
        (forget (σ : R →+* R)).obj ((restrictScalars (algebraMap R S) hστ).obj
          ((extendScalars (algebraMap R S) hστ).obj M)) :=
      (restrictScalarsCompForgetIso (algebraMap R S) hστ).inv.app
        ((extendScalars (algebraMap R S) hστ).obj M)
    let c : (restrictScalars (algebraMap R S) hστ).obj
        ((extendScalars (algebraMap R S) hστ).obj M) ⟶ M :=
      (restrictExtendScalarsAdj hστ t ht).counit.app M
    c.hom.f (g (s ⊗ₜ[R, algebraMap R S] m)) = t s • m := by
  dsimp only
  refine (congrArg _ (restrictScalarsCompForgetIso_inv_app_apply _ hστ _ _)).trans ?_
  exact congr($(restrictExtendScalarsAdj_counit_app_hom_f hστ t ht M)
    (s ⊗ₜ[R, algebraMap R S] m)).trans
    (ModuleCat.restrictExtendScalarsAdj_counit_app_apply_tmul t M.carrier s m)

/-- The map `N ⟶ S ⊗[R] M` corresponding to `φ`, in terms of finite families with
`∑ i, t (s * x i) • y i = s`, such as a basis `y` of `S` over `R` and its dual basis `x` for the
pairing of `t`. -/
theorem restrictExtendScalarsAdj_homEquiv_apply_eq_sum
    (N : FrobeniusModuleCat (τ : S →+* S)) (M : FrobeniusModuleCat (σ : R →+* R))
    (φ : (restrictScalars (algebraMap R S) hστ).obj N ⟶ M)
    {ι : Type*} [Fintype ι] (x y : ι → S) (hxy : ∀ s, ∑ i, t (s * x i) • y i = s) (n : N.carrier) :
    let g : (ModuleCat.restrictScalars (algebraMap R S)).obj ((forget (τ : S →+* S)).obj N) ⟶
        (forget (σ : R →+* R)).obj ((restrictScalars (algebraMap R S) hστ).obj N) :=
      (restrictScalarsCompForgetIso (algebraMap R S) hστ).inv.app N
    ((restrictExtendScalarsAdj hστ t ht).homEquiv N M φ).hom.f n =
      ∑ i, x i ⊗ₜ[R, algebraMap R S] φ.hom.f (g (y i • n)) := by
  intro g
  rw [restrictExtendScalarsAdj_homEquiv_hom_f]
  refine (ModuleCat.restrictExtendScalarsAdj_homEquiv_apply_eq_sum t _ x y hxy n).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i ⊗ₜ[R, algebraMap R S] ·)
    (ModuleCat.comp_apply g φ.hom.f (y i • n))

/-- The unit of the adjunction along `t` sends `n` to `∑ i, x i ⊗ y i • n`, for finite families `x`
and `y` as in `restrictExtendScalarsAdj_homEquiv_apply_eq_sum`. -/
theorem restrictExtendScalarsAdj_unit_app_apply_eq_sum (N : FrobeniusModuleCat (τ : S →+* S))
    {ι : Type*} [Fintype ι] (x y : ι → S) (hxy : ∀ s, ∑ i, t (s * x i) • y i = s) (n : N.carrier) :
    let g : (ModuleCat.restrictScalars (algebraMap R S)).obj ((forget (τ : S →+* S)).obj N) ⟶
        (forget (σ : R →+* R)).obj ((restrictScalars (algebraMap R S) hστ).obj N) :=
      (restrictScalarsCompForgetIso (algebraMap R S) hστ).inv.app N
    ((restrictExtendScalarsAdj hστ t ht).unit.app N).hom.f n =
      ∑ i, x i ⊗ₜ[R, algebraMap R S] g (y i • n) := by
  intro g
  rw [← Adjunction.homEquiv_id]
  refine (restrictExtendScalarsAdj_homEquiv_apply_eq_sum hστ t ht N _ (𝟙 _) x y hxy n).trans ?_
  rw [id_hom_f]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (x i ⊗ₜ[R, algebraMap R S] ·) (ModuleCat.id_apply _ (g (y i • n)))

/-- The unit `m ↦ 1 ⊗ m` of the adjunction `extendScalars ⊣ restrictScalars` followed by the counit
`s ⊗ m ↦ t s • m` of the adjunction along `t` is multiplication by `t 1`. -/
theorem extendRestrictScalarsAdj_unit_app_comp_restrictExtendScalarsAdj_counit_app_apply
    (M : FrobeniusModuleCat (σ : R →+* R)) (m : M.carrier) :
    ((extendRestrictScalarsAdj (algebraMap R S) hστ).unit.app M ≫
      (restrictExtendScalarsAdj hστ t ht).counit.app M).hom.f m = t 1 • m := by
  rw [comp_hom_f, ← Adjunction.homEquiv_id]
  have h := extendRestrictScalarsAdj_homEquiv_apply (algebraMap R S) hστ M _ (𝟙 _) m
  rw [restrictScalarsCompForgetIso_hom_app_apply, id_hom_f] at h
  -- `ModuleCat.id_apply` is chained because `1 ⊗ₜ m` lies in the extended module, which is the
  -- carrier of the extended difference module only after unfolding.
  replace h := h.trans (ModuleCat.id_apply ((extendScalars (algebraMap R S) hστ).obj M).carrier _)
  refine (ModuleCat.comp_apply _ _ m).trans ((congrArg _ h).trans ?_)
  exact congr($(restrictExtendScalarsAdj_counit_app_hom_f hστ t ht M)
    ((1 : S) ⊗ₜ[R, algebraMap R S] m)).trans
    (ModuleCat.restrictExtendScalarsAdj_counit_app_apply_tmul t M.carrier 1 m)

/-- Extension of scalars is right adjoint to restriction of scalars on finite projective difference
modules, along a functional `t` as in `restrictExtendScalarsAdj`. -/
def restrictExtendScalarsFiniteProjectiveAdj :
    restrictScalarsFiniteProjective (algebraMap R S) hστ
        (RingHom.finite_algebraMap.mpr inferInstance)
        (RingHom.projective_toModule_algebraMap R S) ⊣
      extendScalarsFiniteProjective (algebraMap R S) hστ :=
  (restrictExtendScalarsAdj hστ t ht).fullSubcategory _ _

/-- The unit on finite projective difference modules is that of `restrictExtendScalarsAdj`. -/
@[simp]
theorem restrictExtendScalarsFiniteProjectiveAdj_unit_app_hom
    (N : (isFiniteProjective (τ : S →+* S)).FullSubcategory) :
    ((restrictExtendScalarsFiniteProjectiveAdj hστ t ht).unit.app N).hom =
      (restrictExtendScalarsAdj hστ t ht).unit.app N.obj := by
  rw [restrictExtendScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_unit_app_hom _ _ _ _

/-- The bijection on finite projective difference modules is that of `restrictExtendScalarsAdj`. -/
@[simp]
theorem restrictExtendScalarsFiniteProjectiveAdj_homEquiv_apply_hom
    {N : (isFiniteProjective (τ : S →+* S)).FullSubcategory}
    {M : (isFiniteProjective (σ : R →+* R)).FullSubcategory}
    (φ : (restrictScalarsFiniteProjective (algebraMap R S) hστ
        (RingHom.finite_algebraMap.mpr inferInstance)
        (RingHom.projective_toModule_algebraMap R S)).obj N ⟶ M) :
    ((restrictExtendScalarsFiniteProjectiveAdj hστ t ht).homEquiv N M φ).hom =
      (restrictExtendScalarsAdj hστ t ht).homEquiv N.obj M.obj φ.hom := by
  rw [restrictExtendScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_homEquiv_apply_hom _ _ _ _

/-- The inverse bijection on finite projective difference modules is that of
`restrictExtendScalarsAdj`. -/
@[simp]
theorem restrictExtendScalarsFiniteProjectiveAdj_homEquiv_symm_apply_hom
    {N : (isFiniteProjective (τ : S →+* S)).FullSubcategory}
    {M : (isFiniteProjective (σ : R →+* R)).FullSubcategory}
    (ψ : N ⟶ (extendScalarsFiniteProjective (algebraMap R S) hστ).obj M) :
    (((restrictExtendScalarsFiniteProjectiveAdj hστ t ht).homEquiv N M).symm ψ).hom =
      ((restrictExtendScalarsAdj hστ t ht).homEquiv N.obj M.obj).symm ψ.hom := by
  rw [restrictExtendScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_homEquiv_symm_apply_hom _ _ _ _

/-- The counit on finite projective difference modules is that of `restrictExtendScalarsAdj`. -/
@[simp]
theorem restrictExtendScalarsFiniteProjectiveAdj_counit_app_hom
    (M : (isFiniteProjective (σ : R →+* R)).FullSubcategory) :
    ((restrictExtendScalarsFiniteProjectiveAdj hστ t ht).counit.app M).hom =
      (restrictExtendScalarsAdj hστ t ht).counit.app M.obj := by
  rw [restrictExtendScalarsFiniteProjectiveAdj]
  exact Adjunction.fullSubcategory_counit_app_hom _ _ _ _

end Transfer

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
  rw [e.toLinearEquiv.finrank_eq]
  exact (Module.finrank_mul_finrank K L M.carrier).symm

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Let `L / K` be a finite separable extension of fields with compatible automorphisms. Extension
of scalars is right adjoint to restriction of scalars on difference modules, with counit
`s ⊗ m ↦ Tr_{L/K} s • m`. The degree of `L / K` may be divisible by the characteristic. -/
def restrictExtendScalarsTraceAdj :
    restrictScalars (algebraMap K L) h ⊣ extendScalars (algebraMap K L) h :=
  restrictExtendScalarsAdj h (Algebra.trace K L) (Algebra.trace_apply_of_equiv_equiv σ τ h)

/-- The adjunction along the trace is `restrictExtendScalarsAdj` for the trace functional. -/
theorem restrictExtendScalarsTraceAdj_def :
    restrictExtendScalarsTraceAdj h = restrictExtendScalarsAdj h (Algebra.trace K L)
      (Algebra.trace_apply_of_equiv_equiv σ τ h) := by
  rw [restrictExtendScalarsTraceAdj]

/-- The counit of the adjunction along the trace sends `s ⊗ m` to `Tr_{L/K} s • m`. -/
@[simp]
theorem restrictExtendScalarsTraceAdj_counit_app_apply_tmul (M : FrobeniusModuleCat (σ : K →+* K))
    (s : L) (m : M.carrier) :
    let g : (ModuleCat.restrictScalars (algebraMap K L)).obj
          ((forget (τ : L →+* L)).obj ((extendScalars (algebraMap K L) h).obj M)) ⟶
        (forget (σ : K →+* K)).obj ((restrictScalars (algebraMap K L) h).obj
          ((extendScalars (algebraMap K L) h).obj M)) :=
      (restrictScalarsCompForgetIso (algebraMap K L) h).inv.app
        ((extendScalars (algebraMap K L) h).obj M)
    let c : (restrictScalars (algebraMap K L) h).obj
        ((extendScalars (algebraMap K L) h).obj M) ⟶ M :=
      (restrictExtendScalarsTraceAdj h).counit.app M
    c.hom.f (g (s ⊗ₜ[K, algebraMap K L] m)) = Algebra.trace K L s • m := by
  rw [restrictExtendScalarsTraceAdj]
  exact restrictExtendScalarsAdj_counit_app_apply_tmul h _ _ M s m

/-- The map `N ⟶ L ⊗[K] M` corresponding to `φ` sends `n` to `∑ i, b' i ⊗ φ (b i • n)`, for any
basis `b` of `L / K` with trace-dual basis `b'`. -/
theorem restrictExtendScalarsTraceAdj_homEquiv_apply
    (N : FrobeniusModuleCat (τ : L →+* L)) (M : FrobeniusModuleCat (σ : K →+* K))
    (φ : (restrictScalars (algebraMap K L) h).obj N ⟶ M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (n : N.carrier) :
    let g : (ModuleCat.restrictScalars (algebraMap K L)).obj ((forget (τ : L →+* L)).obj N) ⟶
        (forget (σ : K →+* K)).obj ((restrictScalars (algebraMap K L) h).obj N) :=
      (restrictScalarsCompForgetIso (algebraMap K L) h).inv.app N
    ((restrictExtendScalarsTraceAdj h).homEquiv N M φ).hom.f n =
      ∑ i, b.traceDual i ⊗ₜ[K, algebraMap K L] φ.hom.f (g (b i • n)) := by
  rw [restrictExtendScalarsTraceAdj]
  exact restrictExtendScalarsAdj_homEquiv_apply_eq_sum h _ _ N M φ _ _
    b.sum_trace_mul_traceDual_smul n

/-- The unit of the adjunction along the trace sends `n` to `∑ i, b' i ⊗ b i • n`, for any basis `b`
of `L / K` with trace-dual basis `b'`. -/
theorem restrictExtendScalarsTraceAdj_unit_app_apply (N : FrobeniusModuleCat (τ : L →+* L))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) (n : N.carrier) :
    let g : (ModuleCat.restrictScalars (algebraMap K L)).obj ((forget (τ : L →+* L)).obj N) ⟶
        (forget (σ : K →+* K)).obj ((restrictScalars (algebraMap K L) h).obj N) :=
      (restrictScalarsCompForgetIso (algebraMap K L) h).inv.app N
    ((restrictExtendScalarsTraceAdj h).unit.app N).hom.f n =
      ∑ i, b.traceDual i ⊗ₜ[K, algebraMap K L] g (b i • n) := by
  rw [restrictExtendScalarsTraceAdj]
  exact restrictExtendScalarsAdj_unit_app_apply_eq_sum h _ _ N _ _
    b.sum_trace_mul_traceDual_smul n

/-- The unit `M ⟶ L ⊗[K] M` of the adjunction `extendScalars ⊣ restrictScalars` followed by the
trace contraction `L ⊗[K] M ⟶ M` is multiplication by the degree of `L / K`. -/
theorem extendRestrictScalarsAdj_unit_app_comp_restrictExtendScalarsTraceAdj_counit_app
    (M : FrobeniusModuleCat (σ : K →+* K)) :
    (extendRestrictScalarsAdj (algebraMap K L) h).unit.app M ≫
      (restrictExtendScalarsTraceAdj h).counit.app M = Module.finrank K L • 𝟙 M := by
  refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_))
  rw [restrictExtendScalarsTraceAdj]
  refine (extendRestrictScalarsAdj_unit_app_comp_restrictExtendScalarsAdj_counit_app_apply
    h _ _ M m).trans ?_
  have h1 : Algebra.trace K L 1 = Module.finrank K L := by
    simpa using Algebra.trace_algebraMap (S := L) (1 : K)
  rw [h1, Nat.cast_smul_eq_nsmul, nsmul_hom_f, id_hom_f]
  exact (congrArg (Module.finrank K L • ·) (ModuleCat.id_apply M.carrier m)).symm

end Field

end TauCeti.FrobeniusModuleCat
