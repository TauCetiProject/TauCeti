/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.ExtendScalars
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.LinearAlgebra.Dual.Transfer
import TauCeti.RingTheory.Isocrystal.DecentBasis.BaseChange
import TauCeti.RingTheory.Trace.Dual
import TauCeti.RingTheory.Trace.RingHom

/-!
# Restriction of the coefficient field of finite isocrystals

Let `L'/L` be a finite field extension and let `σ'` be an automorphism of `L'` that restricts to the
automorphism `σ` of `L`. A finite isocrystal `(D', Φ')` over `(L', σ')` is also a finite isocrystal
over `(L, σ)`, with the same Frobenius. This file defines this functor, computes its effect on ranks
and Newton slopes, and proves that it is right adjoint to the extension of scalars
`D ↦ L' ⊗[L] D`, and also left adjoint to it if `L'/L` is separable.

The first adjunction sends a morphism `g : L' ⊗[L] D ⟶ D'` to `x ↦ g (1 ⊗ x)`. In the second one a
morphism `h : D' ⟶ L' ⊗[L] D` corresponds to its composite with the contraction
`a ⊗ x ↦ Tr a • x`. The contraction commutes with the Frobenii because the trace commutes with `σ'`
and `σ`, and the correspondence is bijective because the trace form is nondegenerate. The composite
`D ⟶ L' ⊗[L] D ⟶ D` of the unit of the first adjunction and the counit of the second is
multiplication by `[L' : L]`. It vanishes if the characteristic divides the degree, but the second
adjunction needs no division by the degree.

The motivating case is a totally ramified extension `E'/E` of nonarchimedean local fields, with
completed maximal unramified extensions `L'/L`. For an unramified extension the Frobenius of `E'` is
a power of that of `E`, and restriction of scalars is replaced by cyclic induction
(`TauCeti.FiniteIsocrystal.ind`). The general case combines the two, see
`TauCeti.Algebra.Category.FiniteIsocrystal.CoefficientExtension`.

The corresponding functors and adjunctions for modules with a bijective semilinear operator over
commutative rings are in `TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars`. There the
two rings and the modules lie in one universe. Here the adjunctions are built from the same linear
algebra, `LinearMap.liftBaseChangeEquiv` and `LinearMap.homTransferEquiv`, for the functor
`TauCeti.FiniteIsocrystal.extendScalars`, which allows different universes.

## Main definitions

* `TauCeti.FiniteIsocrystal.restrictScalars`: the functor that restricts the scalars from `L'`
  to `L`.
* `TauCeti.FiniteIsocrystal.extendRestrictScalarsAdj`: extension of scalars is left adjoint to
  restriction of scalars.
* `TauCeti.FiniteIsocrystal.restrictExtendScalarsTraceAdj`: for a finite separable extension,
  extension of scalars is right adjoint to restriction of scalars.

## Main results

* `TauCeti.FiniteIsocrystal.finrank_restrictScalars`: restriction of scalars multiplies the rank by
  `[L' : L]`.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_restrictScalars` and
  `TauCeti.FiniteIsocrystal.hasNewtonSlopes_restrictScalars_of_eq_mul_pow`: restriction of scalars
  repeats the Newton slopes with respect to `π ∈ L` `[L' : L]` times; for slopes with respect to `ϖ`
  with `π = u * ϖ ^ e` it also divides them by `e`.
* `TauCeti.FiniteIsocrystal.extendRestrictScalarsAdj_unit_app_comp_restrictExtendScalarsTraceAdj_counit_app`:
  the composite `D ⟶ L' ⊗[L] D ⟶ D` is multiplication by `[L' : L]`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, after Proposition 8.2.8.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), proof of Theorem 13.5.7.
-/

public noncomputable section

open CategoryTheory Function TensorProduct

universe u v w

namespace TauCeti.FiniteIsocrystal

variable {E E' L : Type*} {L' : Type v} [CommRing E] [CommRing E'] [Field L] [Field L']
  [Algebra E L] [Algebra E' L'] [Algebra L L'] {σ : L ≃ₐ[E] L} {σ' : L' ≃ₐ[E'] L'}
  (hσ : ∀ a, σ' (algebraMap L L' a) = algebraMap L L' (σ a))

/-! ### The functor -/

section Functor

open scoped ModuleCat.RestrictedAction

/-- The Frobenius of `D`, as a `σ`-semilinear map of the underlying `L`-vector space. -/
def restrictScalarsFrobenius (D : FiniteIsocrystal.{u} σ') :
    (ModuleCat.restrictScalars (algebraMap L L')).obj D.toModuleCat →ₛₗ[(σ : L →+* L)]
      (ModuleCat.restrictScalars (algebraMap L L')).obj D.toModuleCat where
  toFun := D.frobenius
  map_add' := map_add D.frobenius
  -- `a : L` acts on the restricted space as `algebraMap L L' a`, by definition.
  map_smul' a x := (map_smulₛₗ D.frobenius (algebraMap L L' a) x).trans
    (congrArg (· • D.frobenius x) (hσ a))

@[simp]
theorem restrictScalarsFrobenius_apply (D : FiniteIsocrystal.{u} σ')
    (x : (ModuleCat.restrictScalars (algebraMap L L')).obj D.toModuleCat) :
    restrictScalarsFrobenius hσ D x = D.frobenius x := (rfl)

theorem restrictScalarsFrobenius_bijective (D : FiniteIsocrystal.{u} σ') :
    Bijective (restrictScalarsFrobenius hσ D) :=
  D.frobenius_bijective

variable [FiniteDimensional L L']

instance (D : FiniteIsocrystal.{u} σ') :
    Module.Finite L ((ModuleCat.restrictScalars (algebraMap L L')).obj D.toModuleCat) :=
  ((algebraMap L L').finite_restrictScalars_iff_of_finite
    (RingHom.finite_algebraMap.2 inferInstance) _).2 D.finite

/-- **Restriction of scalars of finite isocrystals** along a finite field extension `L'/L` and an
automorphism `σ'` of `L'` that restricts to `σ`: the vector space is regarded as a vector space
over `L`, and the Frobenius does not change. -/
abbrev restrictScalars : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ where
  obj D := of σ ((ModuleCat.restrictScalars (algebraMap L L')).obj D.toModuleCat)
    (restrictScalarsFrobenius hσ D) (restrictScalarsFrobenius_bijective hσ D)
  map φ := ofHom ((ModuleCat.restrictScalars (algebraMap L L')).map (ModuleCat.ofHom φ.hom)).hom
    -- Both sides are those of `φ.hom_frobenius`, by definition.
    fun x => by exact φ.hom_frobenius x

/-- Restriction of scalars does not change the Frobenius. -/
theorem restrictScalars_obj_frobenius_apply (D : FiniteIsocrystal.{u} σ')
    (x : (restrictScalars hσ).obj D) :
    ((restrictScalars hσ).obj D).frobenius x = D.frobenius x := (rfl)

/-- Restriction of scalars does not change the map underlying a morphism. -/
theorem restrictScalars_map_hom_apply {D₁ D₂ : FiniteIsocrystal.{u} σ'} (φ : D₁ ⟶ D₂)
    (x : (restrictScalars hσ).obj D₁) : ((restrictScalars hσ).map φ).hom x = φ.hom x := (rfl)

instance : (restrictScalars hσ : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).Additive where
  map_add := (rfl)

instance : (restrictScalars hσ : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).Faithful where
  map_injective h := hom_ext <| LinearMap.ext fun x => LinearMap.congr_fun (congrArg Hom.hom h) x

/-- **Restriction of scalars multiplies the rank by the degree** `[L' : L]`. -/
theorem finrank_restrictScalars (D : FiniteIsocrystal.{u} σ') :
    Module.finrank L ((restrictScalars hσ).obj D) =
      Module.finrank L L' * Module.finrank L' D :=
  (Module.finrank_mul_finrank L L'
    ((ModuleCat.restrictScalars (algebraMap L L')).obj D.toModuleCat)).symm

/-! ### Newton slopes -/

variable {D : FiniteIsocrystal.{u} σ'} {ι : Type*} {π : L} {s : ι → ℚ}
  (hper : Submodule.span L (periodicPts σ') = ⊤)

include hper

/-- **Restriction of scalars divides Newton slopes by the ramification index** when the parameter
changes from `ϖ` to `π` with `π = u * ϖ ^ e`, and repeats each of them `[L' : L]` times. The
hypothesis `hu` says that the factor `u` can be removed by rescaling a basis, as in
`TauCeti.FiniteIsocrystal.hasNewtonSlopes_extendScalars_of_eq_mul_pow`. The hypothesis `hper` says
that `L'` is spanned over `L` by elements which are periodic under `σ'`. -/
theorem hasNewtonSlopes_restrictScalars_of_eq_mul_pow {u ϖ : L'} {e : ℕ}
    (h : D.frobenius.HasNewtonSlopes ϖ s) (hσϖ : σ' ϖ = ϖ) (he : e ≠ 0)
    (hπ : algebraMap L L' π = u * ϖ ^ e)
    (hu : ∀ n : ℕ, 0 < n → ∃ z : L', z ≠ 0 ∧ σ'^[n] z = u * z) :
    ((restrictScalars hσ).obj D).frobenius.HasNewtonSlopes π
      fun p : Fin (Module.finrank L L') × ι => s p.2 / e :=
  -- The restricted space with its original `L'`-action is `D`, by definition.
  LinearMap.HasNewtonSlopes.restrictScalars
    (W := (ModuleCat.restrictScalars (algebraMap L L')).obj D.toModuleCat) (Φ := D.frobenius)
    h (restrictScalars_obj_frobenius_apply hσ D) hper hσϖ he hπ hu

/-- **Restriction of scalars preserves Newton slopes** with respect to a parameter `π ∈ L` fixed by
`σ`, and repeats each of them `[L' : L]` times. The hypothesis `hper` says that `L'` is spanned over
`L` by elements which are periodic under `σ'`. -/
theorem hasNewtonSlopes_restrictScalars (hσπ : σ π = π)
    (h : D.frobenius.HasNewtonSlopes (algebraMap L L' π) s) :
    ((restrictScalars hσ).obj D).frobenius.HasNewtonSlopes π
      fun p : Fin (Module.finrank L L') × ι => s p.2 := by
  have h' := hasNewtonSlopes_restrictScalars_of_eq_mul_pow hσ hper (u := 1) (e := 1) h
    (by rw [hσ, hσπ]) one_ne_zero (by rw [one_mul, pow_one]) fun n _ =>
      ⟨1, one_ne_zero, by rw [iterate_map_one, one_mul]⟩
  simpa only [Nat.cast_one, div_one] using h'

end Functor

/-! ### Extension of scalars is left adjoint to restriction of scalars -/

section Adjunction

open scoped ModuleCat.RestrictedAction

variable [FiniteDimensional L L']

section ExtendRestrict

variable {D : FiniteIsocrystal.{max v w} σ} {D' : FiniteIsocrystal.{max v w} σ'}

/-- The `L`-linear map `x ↦ g (1 ⊗ x)` attached to a morphism `g : L' ⊗[L] D ⟶ D'`. -/
private def toRestrict (g : (extendScalars hσ).obj D ⟶ D') :
    D →ₗ[L] (restrictScalars hσ).obj D' :=
  (LinearMap.liftBaseChangeEquiv L'
    (N := (ModuleCat.restrictScalars (algebraMap L L')).obj D'.toModuleCat)).symm g.hom

private theorem toRestrict_apply (g : (extendScalars hσ).obj D ⟶ D') (x : D) :
    toRestrict hσ g x = g.hom (1 ⊗ₜ x) := (rfl)

/-- The `L'`-linear map `a ⊗ x ↦ a • h x` attached to a morphism `h` from `D` to the restriction of
scalars of `D'`. -/
private def fromExtend (h : D ⟶ (restrictScalars hσ).obj D') : L' ⊗[L] D →ₗ[L'] D' :=
  LinearMap.liftBaseChange L'
    (N := (ModuleCat.restrictScalars (algebraMap L L')).obj D'.toModuleCat) h.hom

private theorem fromExtend_tmul (h : D ⟶ (restrictScalars hσ).obj D') (a : L') (x : D) :
    fromExtend hσ h (a ⊗ₜ x) = a • (h.hom x : D') :=
  LinearMap.liftBaseChange_tmul (A := L')
    (N := (ModuleCat.restrictScalars (algebraMap L L')).obj D'.toModuleCat) h.hom a x

private theorem toRestrict_frobenius (g : (extendScalars hσ).obj D ⟶ D') (x : D) :
    toRestrict hσ g (D.frobenius x) = D'.frobenius (toRestrict hσ g x) := by
  rw [toRestrict_apply, toRestrict_apply, ← g.hom_frobenius, extendScalars_obj_frobenius_tmul,
    map_one]

private theorem fromExtend_frobenius (h : D ⟶ (restrictScalars hσ).obj D') (x : L' ⊗[L] D) :
    fromExtend hσ h (extendScalarsFrobenius hσ D x) = D'.frobenius (fromExtend hσ h x) := by
  induction x with
  | tmul a x =>
    rw [extendScalarsFrobenius_tmul, fromExtend_tmul, fromExtend_tmul]
    exact (congrArg (σ' a • ·) (h.hom_frobenius x)).trans (map_smulₛₗ D'.frobenius a _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end ExtendRestrict

/-- **Extension of scalars is left adjoint to restriction of scalars** on finite isocrystals: a
morphism `g : L' ⊗[L] D ⟶ D'` corresponds to `x ↦ g (1 ⊗ x)`. -/
def extendRestrictScalarsAdj :
    extendScalars.{v, max v w} hσ ⊣ restrictScalars.{max v w} hσ :=
  Adjunction.mkOfHomEquiv
    { homEquiv D D' :=
        { toFun g := ofHom (toRestrict hσ g) (toRestrict_frobenius hσ g)
          invFun h := ofHom (fromExtend hσ h) (fromExtend_frobenius hσ h)
          left_inv g := hom_ext <| (LinearMap.liftBaseChangeEquiv L'
            (N := (ModuleCat.restrictScalars (algebraMap L L')).obj
              D'.toModuleCat)).apply_symm_apply g.hom
          right_inv h := hom_ext <| (LinearMap.liftBaseChangeEquiv L'
            (N := (ModuleCat.restrictScalars (algebraMap L L')).obj
              D'.toModuleCat)).symm_apply_apply h.hom }
      homEquiv_naturality_left_symm f g := hom_ext <| LinearMap.ext fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul a x => exact (fromExtend_tmul hσ _ a x).trans (fromExtend_tmul hσ g a (f.hom x)).symm
        | add x y hx hy => simp only [map_add, hx, hy]
      homEquiv_naturality_right _ _ := (rfl) }

/-- The adjunction sends `g : L' ⊗[L] D ⟶ D'` to `x ↦ g (1 ⊗ x)`. -/
@[simp]
theorem extendRestrictScalarsAdj_homEquiv_apply_hom_apply {D : FiniteIsocrystal.{max v w} σ}
    {D' : FiniteIsocrystal.{max v w} σ'} (g : (extendScalars hσ).obj D ⟶ D') (x : D) :
    ((extendRestrictScalarsAdj.{v, w} hσ).homEquiv D D' g).hom x = g.hom (1 ⊗ₜ x) := (rfl)

/-- The inverse of the adjunction bijection sends `h : D ⟶ D'` to `a ⊗ x ↦ a • h x`. -/
@[simp]
theorem extendRestrictScalarsAdj_homEquiv_symm_apply_hom_tmul {D : FiniteIsocrystal.{max v w} σ}
    {D' : FiniteIsocrystal.{max v w} σ'} (h : D ⟶ (restrictScalars hσ).obj D') (a : L') (x : D) :
    (((extendRestrictScalarsAdj hσ).homEquiv D D').symm h).hom (a ⊗ₜ x) = a • (h.hom x : D') :=
  fromExtend_tmul hσ h a x

/-- The unit `D ⟶ L' ⊗[L] D` of the adjunction is `x ↦ 1 ⊗ x`. -/
theorem extendRestrictScalarsAdj_unit_app_hom_apply (D : FiniteIsocrystal.{max v w} σ) (x : D) :
    ((extendRestrictScalarsAdj hσ).unit.app D).hom x = (1 : L') ⊗ₜ[L] x := by
  rw [← Adjunction.homEquiv_id, extendRestrictScalarsAdj_homEquiv_apply_hom_apply]
  rfl

/-- The counit `L' ⊗[L] D' ⟶ D'` of the adjunction is `a ⊗ x ↦ a • x`. -/
theorem extendRestrictScalarsAdj_counit_app_hom_tmul (D' : FiniteIsocrystal.{max v w} σ') (a : L')
    (x : (restrictScalars hσ).obj D') :
    ((extendRestrictScalarsAdj hσ).counit.app D').hom (a ⊗ₜ x) = a • (x : D') := by
  rw [← Adjunction.homEquiv_symm_id]
  exact extendRestrictScalarsAdj_homEquiv_symm_apply_hom_tmul hσ (𝟙 _) a x

/-! ### Extension of scalars is right adjoint to restriction of scalars -/

section RestrictExtend

variable {D : FiniteIsocrystal.{max v w} σ} {D' : FiniteIsocrystal.{max v w} σ'}

variable (L L') in
/-- The contraction `L' ⊗[L] V → V`, `a ⊗ x ↦ Tr a • x`. -/
private def traceContraction (V : Type*) [AddCommGroup V] [Module L V] : L' ⊗[L] V →ₗ[L] V :=
  TensorProduct.lift ((LinearMap.lsmul L V).comp (Algebra.trace L L'))

omit [FiniteDimensional L L'] in
private theorem traceContraction_tmul {V : Type*} [AddCommGroup V] [Module L V] (a : L') (x : V) :
    traceContraction L L' V (a ⊗ₜ x) = Algebra.trace L L' a • x := (rfl)

omit [FiniteDimensional L L'] in
/-- The contraction is natural in the space over `L`. -/
private theorem traceContraction_baseChange {V W : Type*} [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] (g : V →ₗ[L] W) (z : L' ⊗[L] V) :
    traceContraction L L' W (g.baseChange L' z) = g (traceContraction L L' V z) := by
  induction z with
  | tmul a x => simp only [LinearMap.baseChange_tmul, traceContraction_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [FiniteDimensional L L'] in
include hσ in
/-- The trace commutes with the automorphisms, so the contraction commutes with the Frobenii. -/
private theorem traceContraction_frobenius (z : L' ⊗[L] D) :
    traceContraction L L' D (extendScalarsFrobenius hσ D z) =
      D.frobenius (traceContraction L L' D z) := by
  induction z with
  | tmul a x =>
    have h := Algebra.trace_apply_of_equiv_equiv σ.toRingEquiv σ'.toRingEquiv
      (RingHom.ext fun a => (hσ a).symm) a
    rw [extendScalarsFrobenius_tmul, traceContraction_tmul, traceContraction_tmul, map_smulₛₗ]
    exact congrArg (· • D.frobenius x) h
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Algebra.IsSeparable L L']

variable (L L') in
private theorem bijective_smulPairing_traceContraction (V : Type*) [AddCommGroup V] [Module L V] :
    Bijective ((traceContraction L L' V).smulPairing L') :=
  (Algebra.trace L L').bijective_smulPairing_lift_lsmul_comp
    (Algebra.trace L L').bijective_smulPairing_of_isPerfPair

variable (D D') in
/-- `L'`-linear maps `D' → L' ⊗[L] D` are the same as `L`-linear maps `D' → D`, by composition with
the contraction. -/
private def traceEquiv : (D' →ₗ[L'] L' ⊗[L] D) ≃ ((restrictScalars hσ).obj D' →ₗ[L] D) :=
  ((traceContraction L L' D).homTransferEquiv
    (M := (ModuleCat.restrictScalars (algebraMap L L')).obj D'.toModuleCat)
    (bijective_smulPairing_traceContraction L L' D)).toEquiv

private theorem traceEquiv_apply (h : D' →ₗ[L'] L' ⊗[L] D) (y : D') :
    traceEquiv hσ D D' h y = traceContraction L L' D (h y) :=
  (traceContraction L L' D).homTransferEquiv_apply
    (bijective_smulPairing_traceContraction L L' D)
    (show (ModuleCat.restrictScalars (algebraMap L L')).obj D'.toModuleCat →ₗ[L'] L' ⊗[L] D
      from h) y

private theorem traceContraction_smul_traceEquiv_symm (g : (restrictScalars hσ).obj D' →ₗ[L] D)
    (a : L') (y : D') :
    traceContraction L L' D (a • (traceEquiv hσ D D').symm g y) = g (a • y) :=
  (traceContraction L L' D).apply_smul_homTransferEquiv_symm_apply
    (M := (ModuleCat.restrictScalars (algebraMap L L')).obj D'.toModuleCat)
    (bijective_smulPairing_traceContraction L L' D) g y a

private theorem traceEquiv_symm_apply (g : (restrictScalars hσ).obj D' →ₗ[L] D) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι L L') (y : D') :
    (traceEquiv hσ D D').symm g y = ∑ i, b.traceDual i ⊗ₜ[L] g (b i • y) :=
  (Algebra.trace L L').homTransferEquiv_lift_lsmul_comp_symm_apply
    (M := (ModuleCat.restrictScalars (algebraMap L L')).obj D'.toModuleCat)
    (Algebra.trace L L').bijective_smulPairing_of_isPerfPair _ _
    b.sum_trace_mul_traceDual_smul g y

private theorem traceEquiv_frobenius (h : D' ⟶ (extendScalars hσ).obj D) (y : D') :
    traceEquiv hσ D D' h.hom (D'.frobenius y) = D.frobenius (traceEquiv hσ D D' h.hom y) := by
  rw [traceEquiv_apply, traceEquiv_apply, h.hom_frobenius]
  exact traceContraction_frobenius hσ _

private theorem traceEquiv_symm_frobenius (g : (restrictScalars hσ).obj D' ⟶ D) (y : D') :
    (traceEquiv hσ D D').symm g.hom (D'.frobenius y) =
      extendScalarsFrobenius hσ D ((traceEquiv hσ D D').symm g.hom y) := by
  -- Both sides have the same contractions after multiplication by any `σ' a`.
  refine (bijective_smulPairing_traceContraction L L' D).injective (LinearMap.ext fun a => ?_)
  obtain ⟨a, rfl⟩ := σ'.surjective a
  have hs (z : L' ⊗[L] D) :
      σ' a • extendScalarsFrobenius hσ D z = extendScalarsFrobenius hσ D (a • z) :=
    (map_smulₛₗ (extendScalarsFrobenius hσ D) a z).symm
  rw [LinearMap.smulPairing_apply, LinearMap.smulPairing_apply, hs, traceContraction_frobenius,
    traceContraction_smul_traceEquiv_symm, traceContraction_smul_traceEquiv_symm]
  exact (congrArg g.hom (map_smulₛₗ D'.frobenius a y).symm).trans (g.hom_frobenius _)

end RestrictExtend

variable [Algebra.IsSeparable L L']

/-- **Extension of scalars is right adjoint to restriction of scalars** on finite isocrystals, for a
finite separable extension `L'/L`: a morphism `h : D' ⟶ L' ⊗[L] D` corresponds to its composite with
the contraction `a ⊗ x ↦ Tr a • x`. The degree of `L'/L` may be divisible by the characteristic. -/
def restrictExtendScalarsTraceAdj :
    restrictScalars.{max v w} hσ ⊣ extendScalars.{v, max v w} hσ :=
  Adjunction.mkOfHomEquiv
    { homEquiv D' D :=
        { toFun g := ofHom ((traceEquiv hσ D D').symm g.hom) (traceEquiv_symm_frobenius hσ g)
          invFun h := ofHom (traceEquiv hσ D D' h.hom) (traceEquiv_frobenius hσ h)
          left_inv g := hom_ext ((traceEquiv hσ D D').apply_symm_apply g.hom)
          right_inv h := hom_ext ((traceEquiv hσ D D').symm_apply_apply h.hom) }
      homEquiv_naturality_left_symm f g := hom_ext <| LinearMap.ext fun y => by
        exact (traceEquiv_apply hσ _ y).trans (traceEquiv_apply hσ g.hom (f.hom y)).symm
      homEquiv_naturality_right {D' D₁ D₂} f g := hom_ext <| (traceEquiv hσ D₂ D').injective <|
        LinearMap.ext fun y => by
          refine (LinearMap.congr_fun
            ((traceEquiv hσ D₂ D').apply_symm_apply (f ≫ g).hom) y).trans ?_
          refine Eq.trans ?_ (traceEquiv_apply hσ _ y).symm
          refine Eq.trans ?_ (traceContraction_baseChange g.hom _).symm
          exact congrArg g.hom ((LinearMap.congr_fun
            ((traceEquiv hσ D₁ D').apply_symm_apply f.hom) y).symm.trans
              (traceEquiv_apply hσ _ y)) }

/-- The counit `L' ⊗[L] D ⟶ D` of the adjunction along the trace is `a ⊗ x ↦ Tr a • x`. -/
theorem restrictExtendScalarsTraceAdj_counit_app_hom_tmul (D : FiniteIsocrystal.{max v w} σ)
    (a : L') (x : D) :
    ((restrictExtendScalarsTraceAdj hσ).counit.app D).hom (a ⊗ₜ[L] x : L' ⊗[L] D) =
      Algebra.trace L L' a • x := by
  rw [← Adjunction.homEquiv_symm_id]
  exact (traceEquiv_apply hσ _ _).trans (traceContraction_tmul a x)

/-- The morphism `D' ⟶ L' ⊗[L] D` that corresponds to `g : D' ⟶ D` sends `y` to
`∑ i, b' i ⊗ g (b i • y)`, for any basis `b` of `L'/L` with trace-dual basis `b'`. -/
theorem restrictExtendScalarsTraceAdj_homEquiv_apply_hom_apply {D' : FiniteIsocrystal.{max v w} σ'}
    {D : FiniteIsocrystal.{max v w} σ} (g : (restrictScalars hσ).obj D' ⟶ D) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι L L') (y : D') :
    (((restrictExtendScalarsTraceAdj hσ).homEquiv D' D) g).hom y =
      ∑ i, b.traceDual i ⊗ₜ[L] g.hom (b i • y) := by
  rw [restrictExtendScalarsTraceAdj, Adjunction.mkOfHomEquiv, Adjunction.mk'_homEquiv]
  exact traceEquiv_symm_apply hσ g.hom b y

/-- The unit `D' ⟶ L' ⊗[L] D'` of the adjunction along the trace sends `y` to
`∑ i, b' i ⊗ b i • y`, for any basis `b` of `L'/L` with trace-dual basis `b'`. -/
theorem restrictExtendScalarsTraceAdj_unit_app_hom_apply (D' : FiniteIsocrystal.{max v w} σ')
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι L L') (y : D') :
    ((restrictExtendScalarsTraceAdj hσ).unit.app D').hom y =
      ∑ i, (b.traceDual i ⊗ₜ[L] (b i • y) : L' ⊗[L] (restrictScalars hσ).obj D') := by
  rw [← Adjunction.homEquiv_id]
  exact restrictExtendScalarsTraceAdj_homEquiv_apply_hom_apply hσ (𝟙 _) b y

/-- The unit `D ⟶ L' ⊗[L] D` of `extendRestrictScalarsAdj` followed by the trace contraction
`L' ⊗[L] D ⟶ D` is multiplication by the degree of `L'/L`. -/
theorem extendRestrictScalarsAdj_unit_app_comp_restrictExtendScalarsTraceAdj_counit_app
    (D : FiniteIsocrystal.{max v w} σ) :
    (extendRestrictScalarsAdj hσ).unit.app D ≫ (restrictExtendScalarsTraceAdj hσ).counit.app D =
      Module.finrank L L' • 𝟙 D := hom_ext <| LinearMap.ext fun x => by
  refine (congrArg ((restrictExtendScalarsTraceAdj hσ).counit.app D).hom
    (extendRestrictScalarsAdj_unit_app_hom_apply hσ D x)).trans ?_
  refine (restrictExtendScalarsTraceAdj_counit_app_hom_tmul hσ D 1 x).trans ?_
  rw [← map_one (algebraMap L L'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
    Nat.cast_smul_eq_nsmul]
  rfl

end Adjunction

end TauCeti.FiniteIsocrystal
