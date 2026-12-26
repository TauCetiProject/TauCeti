/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.Dual
public import TauCeti.Algebra.Category.FiniteIsocrystal.ExtendScalars
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Finite isocrystals along an isomorphism of fields

Let `σ` be an automorphism of a field `L`, let `σ'` be an automorphism of a field `L'`, and let
`e : L ≃ L'` be an isomorphism with `e ∘ σ = σ' ∘ e`. Then finite isocrystals over `(L, σ)` and over
`(L', σ')` are the same thing: an isocrystal over `(L', σ')` becomes one over `(L, σ)` when `a : L`
acts as `e a`, with the same Frobenius. This file constructs the resulting equivalence of categories
and shows that it respects ranks, tensor products, duals, standard blocks and slopes, and that it is
`E`-linear when `e` is an isomorphism of `E`-algebras.

Up to isomorphism this restriction of scalars is inverse to the extension of scalars
`TauCeti.FiniteIsocrystal.extendScalars` along `e`.

The equivalence is used to compare models of the completed maximal unramified extension of a
nonarchimedean local field, see `TauCeti.Algebra.Category.FiniteIsocrystal.StrictLift`.

## Main definitions

* `TauCeti.FiniteIsocrystal.restrictScalarsOfRingEquiv`: restriction of scalars along `e`, a functor
  from finite isocrystals over `(L', σ')` to finite isocrystals over `(L, σ)`.
* `TauCeti.FiniteIsocrystal.restrictScalarsOfRingEquivSemilinearEquiv`: the identity map from the
  restriction of scalars of `D` to `D`, as an `e`-semilinear equivalence.
* `TauCeti.FiniteIsocrystal.isoRestrictScalarsOfRingEquiv`: the isomorphism from `D` to the
  restriction of scalars of `D'` given by an `e`-semilinear equivalence `D ≃ D'` which intertwines
  the Frobenii.
* `TauCeti.FiniteIsocrystal.restrictScalarsEquivalenceOfRingEquiv`: restriction of scalars along `e`
  as an equivalence of categories, with inverse the restriction of scalars along `e⁻¹`.
* `TauCeti.FiniteIsocrystal.extendScalarsIsoRestrictScalarsOfRingEquiv`: extension of scalars along
  `e` is restriction of scalars along `e⁻¹`.
* The `Monoidal` and `Braided` instances on `restrictScalarsOfRingEquiv`, with structure
  isomorphisms `TauCeti.FiniteIsocrystal.restrictScalarsOfRingEquivTensorUnitIso` and
  `TauCeti.FiniteIsocrystal.restrictScalarsOfRingEquivTensorIso`, and the `IsMonoidal` instance on
  `restrictScalarsEquivalenceOfRingEquiv`.
* `TauCeti.FiniteIsocrystal.restrictScalarsOfRingEquivDualIso` and
  `TauCeti.FiniteIsocrystal.standardBlockIsoRestrictScalarsOfRingEquiv`: restriction of scalars
  commutes with duals and takes `D(s, r)` to `D(s, r)`.

## Main results

* `TauCeti.FiniteIsocrystal.finrank_restrictScalarsOfRingEquiv`: the rank does not change.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_restrictScalarsOfRingEquiv_iff` and
  `TauCeti.FiniteIsocrystal.hasBlockSlopes_restrictScalarsOfRingEquiv_iff`: the slopes do not
  change, when they are taken with respect to `π` on one side and `e π` on the other.

## Implementation notes

All statements about elements are phrased through `restrictScalarsOfRingEquivSemilinearEquiv`, so
that they never identify an element of `D` with an element of its restriction of scalars silently.

`simp` rewrites the ring isomorphism `e.symm.symm` in the type of the semilinear equivalence
`(restrictScalarsOfRingEquivSemilinearEquiv e.symm _ D).symm` to `e`, after which lemmas on
semilinear equivalences no longer apply to it. The proofs which compose the restrictions along `e`
and `e.symm` therefore use `simp [-RingEquiv.symm_symm]`.

The functor follows Mathlib's `ModuleCat.restrictScalarsEquivalenceOfRingEquiv`, the corresponding
equivalence for modules.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Definition 8.2.5 and Proposition 8.2.6.
-/

public section

open CategoryTheory Function TensorProduct
open scoped MonoidalCategory

universe v w u

namespace TauCeti.FiniteIsocrystal

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Functor

variable {E E' L : Type*} {L' : Type v} [CommRing E] [CommRing E'] [Field L] [Field L']
  [Algebra E L] [Algebra E' L'] {σ : L ≃ₐ[E] L} {σ' : L' ≃ₐ[E'] L'} (e : L ≃+* L')
  (he : ∀ a, e (σ a) = σ' (e a))

/-! ### The functor -/

/-- The Frobenius of `D`, as a `σ`-semilinear map of the restriction of scalars along `e`. -/
private noncomputable def restrictFrobenius (D : FiniteIsocrystal.{w} σ') :
    (ModuleCat.restrictScalars (e : L →+* L')).obj D.toModuleCat →ₛₗ[(σ : L →+* L)]
      (ModuleCat.restrictScalars (e : L →+* L')).obj D.toModuleCat where
  toFun x := (e.restrictScalarsSemilinearEquiv _).symm
    (D.frobenius (e.restrictScalarsSemilinearEquiv _ x))
  map_add' _ _ := by simp only [map_add]
  map_smul' a x := by
    rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ]
    congr 1
    simp [← he]

private theorem restrictScalarsSemilinearEquiv_restrictFrobenius (D : FiniteIsocrystal.{w} σ')
    (x : (ModuleCat.restrictScalars (e : L →+* L')).obj D.toModuleCat) :
    e.restrictScalarsSemilinearEquiv _ (restrictFrobenius e he D x) =
      D.frobenius (e.restrictScalarsSemilinearEquiv _ x) := by
  rw [restrictFrobenius, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]

private theorem map_restrictFrobenius {D₁ D₂ : FiniteIsocrystal.{w} σ'} (f : D₁ ⟶ D₂)
    (x : (ModuleCat.restrictScalars (e : L →+* L')).obj D₁.toModuleCat) :
    ((ModuleCat.restrictScalars (e : L →+* L')).map (ModuleCat.ofHom f.hom)).hom
        (restrictFrobenius e he D₁ x) =
      restrictFrobenius e he D₂
        (((ModuleCat.restrictScalars (e : L →+* L')).map (ModuleCat.ofHom f.hom)).hom x) :=
  (e.restrictScalarsSemilinearEquiv D₂.toModuleCat).injective <| by
    simp only [restrictScalarsSemilinearEquiv_restrictFrobenius,
      RingEquiv.restrictScalarsSemilinearEquiv_map, ModuleCat.of_coe, ModuleCat.hom_ofHom,
      Hom.hom_frobenius]

/-- **Restriction of scalars of finite isocrystals along an isomorphism of fields** `e : L ≃ L'`
with `e ∘ σ = σ' ∘ e`: the functor keeps the additive group and the Frobenius of an isocrystal over
`(L', σ')`, and lets `a : L` act as `e a`. The identity map is the semilinear equivalence
`restrictScalarsOfRingEquivSemilinearEquiv`. -/
noncomputable def restrictScalarsOfRingEquiv :
    FiniteIsocrystal.{w} σ' ⥤ FiniteIsocrystal.{w} σ where
  obj D :=
    { toModuleCat := (ModuleCat.restrictScalars (e : L →+* L')).obj D.toModuleCat
      finite :=
        ((e : L →+* L').finite_restrictScalars_iff e.surjective D.toModuleCat).2 inferInstance
      frobenius := restrictFrobenius e he D
      frobenius_bijective := (e.restrictScalarsSemilinearEquiv D.toModuleCat).symm.bijective.comp
        (D.frobenius_bijective.comp (e.restrictScalarsSemilinearEquiv D.toModuleCat).bijective) }
  map f := ofHom ((ModuleCat.restrictScalars (e : L →+* L')).map (ModuleCat.ofHom f.hom)).hom
    (map_restrictFrobenius e he f)
  -- The functor does not change the underlying maps.
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity map from the restriction of scalars of `D` along `e` to `D`, as an `e`-semilinear
equivalence. -/
noncomputable def restrictScalarsOfRingEquivSemilinearEquiv (D : FiniteIsocrystal.{w} σ') :
    (restrictScalarsOfRingEquiv e he).obj D ≃ₛₗ[(e : L →+* L')] D :=
  e.restrictScalarsSemilinearEquiv D.toModuleCat

/-- The Frobenius of the restriction of scalars of `D` is the Frobenius of `D`. -/
@[simp]
theorem restrictScalarsOfRingEquivSemilinearEquiv_frobenius (D : FiniteIsocrystal.{w} σ')
    (x : (restrictScalarsOfRingEquiv e he).obj D) :
    restrictScalarsOfRingEquivSemilinearEquiv e he D
        (((restrictScalarsOfRingEquiv e he).obj D).frobenius x) =
      D.frobenius (restrictScalarsOfRingEquivSemilinearEquiv e he D x) :=
  -- The Frobenius of the restriction of scalars is `restrictFrobenius` by definition.
  restrictScalarsSemilinearEquiv_restrictFrobenius e he D x

/-- The inverse form of `restrictScalarsOfRingEquivSemilinearEquiv_frobenius`. -/
@[simp]
theorem restrictScalarsOfRingEquivSemilinearEquiv_symm_frobenius (D : FiniteIsocrystal.{w} σ')
    (x : D) :
    (restrictScalarsOfRingEquivSemilinearEquiv e he D).symm (D.frobenius x) =
      ((restrictScalarsOfRingEquiv e he).obj D).frobenius
        ((restrictScalarsOfRingEquivSemilinearEquiv e he D).symm x) := by
  rw [LinearEquiv.symm_apply_eq, restrictScalarsOfRingEquivSemilinearEquiv_frobenius,
    LinearEquiv.apply_symm_apply]

/-- The restriction of scalars of a morphism is the same map. -/
@[simp]
theorem restrictScalarsOfRingEquivSemilinearEquiv_map {D₁ D₂ : FiniteIsocrystal.{w} σ'}
    (f : D₁ ⟶ D₂) (x : (restrictScalarsOfRingEquiv e he).obj D₁) :
    restrictScalarsOfRingEquivSemilinearEquiv e he D₂
        (((restrictScalarsOfRingEquiv e he).map f).hom x) =
      f.hom (restrictScalarsOfRingEquivSemilinearEquiv e he D₁ x) :=
  -- The restriction of scalars of `f` is that of its linear map by definition.
  e.restrictScalarsSemilinearEquiv_map (ModuleCat.ofHom f.hom) x

/-- The inverse form of `restrictScalarsOfRingEquivSemilinearEquiv_map`. -/
@[simp]
theorem restrictScalarsOfRingEquivSemilinearEquiv_symm_map {D₁ D₂ : FiniteIsocrystal.{w} σ'}
    (f : D₁ ⟶ D₂) (x : D₁) :
    (restrictScalarsOfRingEquivSemilinearEquiv e he D₂).symm (f.hom x) =
      ((restrictScalarsOfRingEquiv e he).map f).hom
        ((restrictScalarsOfRingEquivSemilinearEquiv e he D₁).symm x) := by
  rw [LinearEquiv.symm_apply_eq, restrictScalarsOfRingEquivSemilinearEquiv_map,
    LinearEquiv.apply_symm_apply]

instance : (restrictScalarsOfRingEquiv e he : FiniteIsocrystal.{w} σ' ⥤ _).Additive where

/-- If `e` is an isomorphism of `E`-algebras, restriction of scalars along `e` is `E`-linear. -/
theorem linear_restrictScalarsOfRingEquiv [Algebra E L'] {τ : L' ≃ₐ[E] L'} (e : L ≃ₐ[E] L')
    (he : ∀ a, e.toRingEquiv (σ a) = τ (e.toRingEquiv a)) :
    (restrictScalarsOfRingEquiv e.toRingEquiv he : FiniteIsocrystal.{w} τ ⥤ _).Linear E where
  map_smul {D₁ D₂} f c := hom_ext <| LinearMap.ext fun x =>
    (restrictScalarsOfRingEquivSemilinearEquiv _ he D₂).injective <| by
      simp only [restrictScalarsOfRingEquivSemilinearEquiv_map, hom_smul,
        LinearMap.smul_apply, map_smulₛₗ]
      simp

/-- Restriction of scalars along an isomorphism of fields preserves the rank. -/
@[simp]
theorem finrank_restrictScalarsOfRingEquiv (D : FiniteIsocrystal.{w} σ') :
    Module.finrank L ((restrictScalarsOfRingEquiv e he).obj D) = Module.finrank L' D :=
  (restrictScalarsOfRingEquivSemilinearEquiv e he D).finrank_eqₛₗ

/-! ### Isomorphisms from semilinear equivalences -/

variable {e he}

/-- Morphisms into a restriction of scalars agree once the maps to the original isocrystal do. -/
theorem hom_restrictScalarsOfRingEquiv_ext {D : FiniteIsocrystal.{w} σ}
    {D' : FiniteIsocrystal.{w} σ'} {f g : D ⟶ (restrictScalarsOfRingEquiv e he).obj D'}
    (h : ∀ x, restrictScalarsOfRingEquivSemilinearEquiv e he D' (f.hom x) =
      restrictScalarsOfRingEquivSemilinearEquiv e he D' (g.hom x)) : f = g :=
  hom_ext <| LinearMap.ext fun x =>
    (restrictScalarsOfRingEquivSemilinearEquiv e he D').injective (h x)

section

variable {e' : L' →+* L} [RingHomInvPair (e : L →+* L') e'] [RingHomInvPair e' (e : L →+* L')]
  {D : FiniteIsocrystal.{w} σ} {D' : FiniteIsocrystal.{w} σ'}

/-- An `e`-semilinear equivalence `D ≃ D'` which intertwines the Frobenii is an isomorphism from
`D` to the restriction of scalars of `D'` along `e`. The inverse of `e` which is part of the type of
the semilinear equivalence need not be written as `e.symm`. -/
noncomputable def isoRestrictScalarsOfRingEquiv (f : D ≃ₛₗ[(e : L →+* L')] D')
    (hf : ∀ x, f (D.frobenius x) = D'.frobenius (f x)) :
    D ≅ (restrictScalarsOfRingEquiv e he).obj D' :=
  isoMk (f.trans (restrictScalarsOfRingEquivSemilinearEquiv e he D').symm) fun x => by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hf,
      restrictScalarsOfRingEquivSemilinearEquiv_symm_frobenius]

/-- The isomorphism `isoRestrictScalarsOfRingEquiv` is given by the semilinear equivalence `f`. -/
@[simp]
theorem isoRestrictScalarsOfRingEquiv_hom_hom_apply (f : D ≃ₛₗ[(e : L →+* L')] D')
    (hf : ∀ x, f (D.frobenius x) = D'.frobenius (f x)) (x : D) :
    restrictScalarsOfRingEquivSemilinearEquiv e he D'
      ((isoRestrictScalarsOfRingEquiv f hf).hom.hom x) = f x := by
  rw [isoRestrictScalarsOfRingEquiv, isoMk_hom_hom]
  simp

/-- The inverse of `isoRestrictScalarsOfRingEquiv` is given by the inverse of `f`. -/
@[simp]
theorem isoRestrictScalarsOfRingEquiv_inv_hom_apply (f : D ≃ₛₗ[(e : L →+* L')] D')
    (hf : ∀ x, f (D.frobenius x) = D'.frobenius (f x))
    (x : (restrictScalarsOfRingEquiv e he).obj D') :
    (isoRestrictScalarsOfRingEquiv f hf).inv.hom x =
      f.symm (restrictScalarsOfRingEquivSemilinearEquiv e he D' x) := by
  rw [isoRestrictScalarsOfRingEquiv, isoMk_inv_hom]
  simp

end

/-- Finite isocrystals `D` over `(L, σ)` and `D'` over `(L', σ')` correspond to each other under
restriction of scalars along `e` exactly when an `e`-semilinear equivalence intertwines their
Frobenii. -/
theorem nonempty_iso_restrictScalarsOfRingEquiv_iff {D : FiniteIsocrystal.{w} σ}
    {D' : FiniteIsocrystal.{w} σ'} : Nonempty (D ≅ (restrictScalarsOfRingEquiv e he).obj D') ↔
      ∃ f : D ≃ₛₗ[(e : L →+* L')] D', ∀ x, f (D.frobenius x) = D'.frobenius (f x) := by
  refine ⟨fun ⟨i⟩ => ⟨(isoEquivLinearEquiv i).val.trans
    (restrictScalarsOfRingEquivSemilinearEquiv e he D'), fun x => ?_⟩,
    fun ⟨f, hf⟩ => ⟨isoRestrictScalarsOfRingEquiv f hf⟩⟩
  simp

/-! ### The equivalence of categories -/

variable (e he)

/-- Restricting scalars along `e` and then along `e⁻¹` changes nothing: the identity map is an
isomorphism from `D` to the isocrystal so obtained. -/
noncomputable def restrictScalarsOfRingEquivUnit (D : FiniteIsocrystal.{w} σ') :
    D ≅ (restrictScalarsOfRingEquiv e.symm
      (Semiconj.inverse_left he e.symm_apply_apply e.apply_symm_apply).eq).obj
      ((restrictScalarsOfRingEquiv e he).obj D) :=
  isoRestrictScalarsOfRingEquiv (restrictScalarsOfRingEquivSemilinearEquiv e he D).symm
    (restrictScalarsOfRingEquivSemilinearEquiv_symm_frobenius e he D)

/-- The isomorphism `restrictScalarsOfRingEquivUnit` is the identity map. -/
@[simp]
theorem restrictScalarsOfRingEquivUnit_hom_hom_apply (D : FiniteIsocrystal.{w} σ') (x : D) :
    (restrictScalarsOfRingEquivUnit e he D).hom.hom x =
      (restrictScalarsOfRingEquivSemilinearEquiv e.symm _ _).symm
        ((restrictScalarsOfRingEquivSemilinearEquiv e he D).symm x) := by
  rw [LinearEquiv.eq_symm_apply, restrictScalarsOfRingEquivUnit,
    isoRestrictScalarsOfRingEquiv_hom_hom_apply]

/-- The inverse of the isomorphism `restrictScalarsOfRingEquivUnit` is the identity map. -/
@[simp]
theorem restrictScalarsOfRingEquivUnit_inv_hom_apply (D : FiniteIsocrystal.{w} σ')
    (x : (restrictScalarsOfRingEquiv e.symm _).obj ((restrictScalarsOfRingEquiv e he).obj D)) :
    (restrictScalarsOfRingEquivUnit e he D).inv.hom x =
      restrictScalarsOfRingEquivSemilinearEquiv e he D
        (restrictScalarsOfRingEquivSemilinearEquiv e.symm
          (Semiconj.inverse_left he e.symm_apply_apply e.apply_symm_apply).eq _ x) := by
  rw [restrictScalarsOfRingEquivUnit, isoRestrictScalarsOfRingEquiv_inv_hom_apply,
    LinearEquiv.symm_symm]

/-- Restricting scalars along `e⁻¹` and then along `e` changes nothing: the identity map is an
isomorphism from the isocrystal so obtained to `D`. -/
noncomputable def restrictScalarsOfRingEquivCounit (D : FiniteIsocrystal.{w} σ) :
    (restrictScalarsOfRingEquiv e he).obj ((restrictScalarsOfRingEquiv e.symm
      (Semiconj.inverse_left he e.symm_apply_apply e.apply_symm_apply).eq).obj D) ≅ D :=
  -- The semilinear equivalence is given over `e.symm.symm`, which is `e` by definition.
  (isoRestrictScalarsOfRingEquiv (e := e)
    (restrictScalarsOfRingEquivSemilinearEquiv e.symm _ D).symm
    (restrictScalarsOfRingEquivSemilinearEquiv_symm_frobenius e.symm _ D)).symm

/-- The isomorphism `restrictScalarsOfRingEquivCounit` is the identity map. -/
@[simp]
theorem restrictScalarsOfRingEquivCounit_hom_hom_apply (D : FiniteIsocrystal.{w} σ)
    (x : (restrictScalarsOfRingEquiv e he).obj ((restrictScalarsOfRingEquiv e.symm _).obj D)) :
    (restrictScalarsOfRingEquivCounit e he D).hom.hom x =
      restrictScalarsOfRingEquivSemilinearEquiv e.symm
        (Semiconj.inverse_left he e.symm_apply_apply e.apply_symm_apply).eq D
        (restrictScalarsOfRingEquivSemilinearEquiv e he _ x) := by
  rw [restrictScalarsOfRingEquivCounit, Iso.symm_hom]
  -- `rw` does not identify `e.symm.symm` with `e`, although they are equal by definition.
  exact isoRestrictScalarsOfRingEquiv_inv_hom_apply _ _ x

/-- The inverse of the isomorphism `restrictScalarsOfRingEquivCounit` is the identity map. -/
@[simp]
theorem restrictScalarsOfRingEquivCounit_inv_hom_apply (D : FiniteIsocrystal.{w} σ) (x : D) :
    (restrictScalarsOfRingEquivCounit e he D).inv.hom x =
      (restrictScalarsOfRingEquivSemilinearEquiv e he _).symm
        ((restrictScalarsOfRingEquivSemilinearEquiv e.symm _ D).symm x) := by
  rw [LinearEquiv.eq_symm_apply, restrictScalarsOfRingEquivCounit, Iso.symm_inv]
  -- `rw` does not identify `e.symm.symm` with `e`, although they are equal by definition.
  exact isoRestrictScalarsOfRingEquiv_hom_hom_apply _ _ x

/-- **Restriction of scalars along an isomorphism of fields is an equivalence** of categories of
finite isocrystals; the inverse is restriction of scalars along `e⁻¹`. -/
noncomputable abbrev restrictScalarsEquivalenceOfRingEquiv :
    FiniteIsocrystal.{w} σ' ≌ FiniteIsocrystal.{w} σ where
  functor := restrictScalarsOfRingEquiv e he
  inverse := restrictScalarsOfRingEquiv e.symm
    (Semiconj.inverse_left he e.symm_apply_apply e.apply_symm_apply).eq
  unitIso := NatIso.ofComponents (restrictScalarsOfRingEquivUnit e he) fun f => by
    ext x
    simp [-RingEquiv.symm_symm]
  counitIso := NatIso.ofComponents (restrictScalarsOfRingEquivCounit e he) fun f => by
    ext x
    simp [-RingEquiv.symm_symm]
  functor_unitIso_comp D := by
    ext x
    simp [-RingEquiv.symm_symm]

instance : (restrictScalarsOfRingEquiv e he : FiniteIsocrystal.{w} σ' ⥤ _).IsEquivalence :=
  (restrictScalarsEquivalenceOfRingEquiv e he).isEquivalence_functor

/-! ### Extension of scalars -/

section ExtendScalars

variable [Algebra L L'] (hal : ∀ a, algebraMap L L' a = e a)

/-- The map `a ⊗ x ↦ e⁻¹ a • x` of `extendScalarsSemilinearEquiv`, as an `L`-linear equivalence. -/
private noncomputable def extendScalarsLinearEquiv (D : FiniteIsocrystal.{w} σ) :
    L' ⊗[L] D ≃ₗ[L] D :=
  (TensorProduct.congr (AlgEquiv.ofCommutes e fun a => (hal a).symm).symm.toLinearEquiv
    (.refl L D)).trans (TensorProduct.lid L D)

private theorem extendScalarsLinearEquiv_tmul (D : FiniteIsocrystal.{w} σ) (a : L') (x : D) :
    extendScalarsLinearEquiv e hal D (a ⊗ₜ x) = e.symm a • x := by
  simp only [extendScalarsLinearEquiv, LinearEquiv.trans_apply, congr_tmul, TensorProduct.lid_tmul,
    LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_apply]
  -- The inverse of `AlgEquiv.ofCommutes e _` is `e.symm` by definition.
  rfl

/-- If the algebra map `L → L'` is the isomorphism `e`, then `a ⊗ x ↦ e⁻¹ a • x` is an
`e⁻¹`-semilinear equivalence from `L' ⊗[L] D` to `D`. -/
noncomputable def extendScalarsSemilinearEquiv (D : FiniteIsocrystal.{w} σ) :
    L' ⊗[L] D ≃ₛₗ[(e.symm : L' →+* L)] D :=
  { extendScalarsLinearEquiv e hal D with
    map_smul' a x := by
      induction x with
      | tmul b x => simp [extendScalarsLinearEquiv_tmul, mul_smul, smul_tmul']
      | add x y hx hy => simp_all }

@[simp]
theorem extendScalarsSemilinearEquiv_tmul (D : FiniteIsocrystal.{w} σ) (a : L') (x : D) :
    extendScalarsSemilinearEquiv e hal D (a ⊗ₜ x) = e.symm a • x :=
  -- The underlying map is that of `extendScalarsLinearEquiv` by definition.
  extendScalarsLinearEquiv_tmul e hal D a x

@[simp]
theorem extendScalarsSemilinearEquiv_symm_apply (D : FiniteIsocrystal.{w} σ) (x : D) :
    (extendScalarsSemilinearEquiv e hal D).symm x = 1 ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, extendScalarsSemilinearEquiv_tmul, map_one, one_smul]

/-- `extendScalarsSemilinearEquiv` is natural. -/
theorem extendScalarsSemilinearEquiv_baseChange {D₁ D₂ : FiniteIsocrystal.{w} σ} (f : D₁ ⟶ D₂)
    (x : L' ⊗[L] D₁) : extendScalarsSemilinearEquiv e hal D₂ (f.hom.baseChange L' x) =
      f.hom (extendScalarsSemilinearEquiv e hal D₁ x) := by
  induction x with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (hσ : ∀ a, σ' (algebraMap L L' a) = algebraMap L L' (σ a))

/-- `extendScalarsSemilinearEquiv` intertwines the Frobenii. -/
theorem extendScalarsSemilinearEquiv_frobenius (D : FiniteIsocrystal.{w} σ) (x : L' ⊗[L] D) :
    extendScalarsSemilinearEquiv e hal D (extendScalarsFrobenius hσ D x) =
      D.frobenius (extendScalarsSemilinearEquiv e hal D x) := by
  induction x with
  | tmul a x =>
    have he : Semiconj e σ σ' := fun a => by rw [← hal, ← hσ, hal]
    simp [(he.inverse_left e.symm_apply_apply e.apply_symm_apply).eq]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The components of `extendScalarsIsoRestrictScalarsOfRingEquiv`. -/
private noncomputable def extendScalarsObjIso (D : FiniteIsocrystal.{max v w} σ) :
    (extendScalars hσ).obj D ≅ (restrictScalarsOfRingEquiv e.symm
      (Semiconj.inverse_left (fun a => by rw [← hal, ← hσ, hal]) e.symm_apply_apply
        e.apply_symm_apply).eq).obj D :=
  -- The extension of scalars of `D` is `L' ⊗[L] D` with `extendScalarsFrobenius` by definition.
  isoRestrictScalarsOfRingEquiv (extendScalarsSemilinearEquiv e hal D)
    (extendScalarsSemilinearEquiv_frobenius e hal hσ D)

private theorem extendScalarsObjIso_hom_hom_apply (D : FiniteIsocrystal.{max v w} σ)
    (x : (extendScalars hσ).obj D) :
    restrictScalarsOfRingEquivSemilinearEquiv e.symm _ D
        ((extendScalarsObjIso.{v, w} e hal hσ D).hom.hom x) =
      extendScalarsSemilinearEquiv e hal D x := by
  rw [extendScalarsObjIso, isoRestrictScalarsOfRingEquiv_hom_hom_apply]

private theorem extendScalarsObjIso_inv_hom_apply (D : FiniteIsocrystal.{max v w} σ)
    (x : (restrictScalarsOfRingEquiv e.symm _).obj D) :
    (extendScalarsObjIso.{v, w} e hal hσ D).inv.hom x =
      (extendScalarsSemilinearEquiv e hal D).symm (restrictScalarsOfRingEquivSemilinearEquiv e.symm
        (Semiconj.inverse_left (fun a => by rw [← hal, ← hσ, hal]) e.symm_apply_apply
          e.apply_symm_apply).eq D x) := by
  rw [extendScalarsObjIso, isoRestrictScalarsOfRingEquiv_inv_hom_apply]

/-- **Extension of scalars along an isomorphism of fields `e`** is isomorphic to restriction of
scalars along `e⁻¹`, through `a ⊗ x ↦ e⁻¹ a • x`. -/
noncomputable def extendScalarsIsoRestrictScalarsOfRingEquiv :
    (extendScalars hσ : FiniteIsocrystal.{max v w} σ ⥤ FiniteIsocrystal.{max v w} σ') ≅
      restrictScalarsOfRingEquiv e.symm
        (Semiconj.inverse_left (fun a => by rw [← hal, ← hσ, hal]) e.symm_apply_apply
          e.apply_symm_apply).eq :=
  NatIso.ofComponents (extendScalarsObjIso.{v, w} e hal hσ) fun f =>
    hom_restrictScalarsOfRingEquiv_ext fun x => by
      simp only [hom_comp, LinearMap.comp_apply, extendScalarsObjIso_hom_hom_apply.{v, w},
        restrictScalarsOfRingEquivSemilinearEquiv_map, extendScalarsSemilinearEquiv_baseChange]

/-- The isomorphism `extendScalarsIsoRestrictScalarsOfRingEquiv` sends `a ⊗ x` to `e⁻¹ a • x`. -/
@[simp]
theorem extendScalarsIsoRestrictScalarsOfRingEquiv_hom_app_hom_tmul
    (D : FiniteIsocrystal.{max v w} σ) (a : L') (x : D) :
    restrictScalarsOfRingEquivSemilinearEquiv e.symm _ D
      (((extendScalarsIsoRestrictScalarsOfRingEquiv.{v, w} e hal hσ).hom.app D).hom (a ⊗ₜ x)) =
        e.symm a • x := by
  rw [extendScalarsIsoRestrictScalarsOfRingEquiv]
  simp only [NatIso.ofComponents_hom_app, extendScalarsObjIso_hom_hom_apply.{v, w},
    extendScalarsSemilinearEquiv_tmul]

/-- The inverse of `extendScalarsIsoRestrictScalarsOfRingEquiv` sends `x` to `1 ⊗ x`. -/
@[simp]
theorem extendScalarsIsoRestrictScalarsOfRingEquiv_inv_app_hom_apply
    (D : FiniteIsocrystal.{max v w} σ) (x : (restrictScalarsOfRingEquiv e.symm _).obj D) :
    ((extendScalarsIsoRestrictScalarsOfRingEquiv.{v, w} e hal hσ).inv.app D).hom x =
      1 ⊗ₜ restrictScalarsOfRingEquivSemilinearEquiv e.symm
        (Semiconj.inverse_left (fun a => by rw [← hal, ← hσ, hal]) e.symm_apply_apply
          e.apply_symm_apply).eq D x := by
  rw [extendScalarsIsoRestrictScalarsOfRingEquiv]
  simp only [NatIso.ofComponents_inv_app, extendScalarsObjIso_inv_hom_apply.{v, w},
    extendScalarsSemilinearEquiv_symm_apply]

/-- Extension of scalars is an equivalence of categories if the algebra map `L → L'` is
bijective. -/
theorem isEquivalence_extendScalars (h : Bijective (algebraMap L L')) :
    (extendScalars hσ : FiniteIsocrystal.{max v w} σ ⥤ _).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (extendScalarsIsoRestrictScalarsOfRingEquiv.{v, w} (.ofBijective _ h) (fun _ => rfl) hσ).symm

end ExtendScalars

/-! ### Slopes -/

section Slopes

variable (D : FiniteIsocrystal.{w} σ') {ι : Type*} {π : L}

/-- Restriction of scalars along `e` has the same Newton slopes, with respect to `π` instead of
`e π`. -/
theorem hasNewtonSlopes_restrictScalarsOfRingEquiv_iff {s : ι → ℚ} :
    ((restrictScalarsOfRingEquiv e he).obj D).frobenius.HasNewtonSlopes π s ↔
      D.frobenius.HasNewtonSlopes (e π) s := by
  refine ⟨fun h => h.of_semilinearEquiv (restrictScalarsOfRingEquivSemilinearEquiv e he D)
    (restrictScalarsOfRingEquivSemilinearEquiv_frobenius e he D), fun h => ?_⟩
  simpa using h.of_semilinearEquiv (restrictScalarsOfRingEquivSemilinearEquiv e he D).symm
    (restrictScalarsOfRingEquivSemilinearEquiv_symm_frobenius e he D)

/-- Restriction of scalars along `e` has the same block slopes, with respect to `π` instead of
`e π`. -/
theorem hasBlockSlopes_restrictScalarsOfRingEquiv_iff {S : Multiset ℚ} :
    ((restrictScalarsOfRingEquiv e he).obj D).frobenius.HasBlockSlopes π S ↔
      D.frobenius.HasBlockSlopes (e π) S := by
  refine ⟨fun h => h.of_semilinearEquiv (restrictScalarsOfRingEquivSemilinearEquiv e he D)
    (restrictScalarsOfRingEquivSemilinearEquiv_frobenius e he D), fun h => ?_⟩
  simpa using h.of_semilinearEquiv (restrictScalarsOfRingEquivSemilinearEquiv e he D).symm
    (restrictScalarsOfRingEquivSemilinearEquiv_symm_frobenius e he D)

end Slopes

end Functor

section Monoidal

variable {E E' : Type*} {L L' : Type u} [CommRing E] [CommRing E'] [Field L] [Field L']
  [Algebra E L] [Algebra E' L'] {σ : L ≃ₐ[E] L} {σ' : L' ≃ₐ[E'] L'} (e : L ≃+* L')
  (he : ∀ a, e (σ a) = σ' (e a))

/-! ### Tensor products -/

/-- The restriction of scalars of the unit isocrystal `L'` is the unit isocrystal `L`, through
`e`. -/
noncomputable def restrictScalarsOfRingEquivTensorUnitIso :
    𝟙_ (FiniteIsocrystal.{u} σ) ≅
      (restrictScalarsOfRingEquiv e he).obj (𝟙_ (FiniteIsocrystal.{u} σ')) :=
  isoRestrictScalarsOfRingEquiv (D := 𝟙_ (FiniteIsocrystal.{u} σ))
    (D' := 𝟙_ (FiniteIsocrystal.{u} σ')) e.toSemilinearEquiv fun a => by simp [he]

private theorem congr_semilinearEquiv_frobenius (D₁ D₂ : FiniteIsocrystal.{u} σ')
    (x : (restrictScalarsOfRingEquiv e he).obj D₁ ⊗[L] (restrictScalarsOfRingEquiv e he).obj D₂) :
    TensorProduct.congr (restrictScalarsOfRingEquivSemilinearEquiv e he D₁)
        (restrictScalarsOfRingEquivSemilinearEquiv e he D₂)
        (TensorProduct.map ((restrictScalarsOfRingEquiv e he).obj D₁).frobenius
          ((restrictScalarsOfRingEquiv e he).obj D₂).frobenius x) =
      TensorProduct.map D₁.frobenius D₂.frobenius
        (TensorProduct.congr (restrictScalarsOfRingEquivSemilinearEquiv e he D₁)
          (restrictScalarsOfRingEquivSemilinearEquiv e he D₂) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp_all

/-- Restriction of scalars commutes with tensor products, through `x ⊗ y ↦ x ⊗ y`. -/
noncomputable def restrictScalarsOfRingEquivTensorIso (D₁ D₂ : FiniteIsocrystal.{u} σ') :
    (restrictScalarsOfRingEquiv e he).obj D₁ ⊗ (restrictScalarsOfRingEquiv e he).obj D₂ ≅
      (restrictScalarsOfRingEquiv e he).obj (D₁ ⊗ D₂) :=
  -- The Frobenius of a tensor product is the tensor product of the Frobenii by definition
  -- (`tensorObj_frobenius`).
  isoRestrictScalarsOfRingEquiv
    (D := (restrictScalarsOfRingEquiv e he).obj D₁ ⊗ (restrictScalarsOfRingEquiv e he).obj D₂)
    (D' := D₁ ⊗ D₂)
    (TensorProduct.congr (restrictScalarsOfRingEquivSemilinearEquiv e he D₁)
      (restrictScalarsOfRingEquivSemilinearEquiv e he D₂))
    (congr_semilinearEquiv_frobenius e he D₁ D₂)

/-- The isomorphism `restrictScalarsOfRingEquivTensorUnitIso` is `e`. -/
@[simp]
theorem restrictScalarsOfRingEquivTensorUnitIso_hom_hom_apply (a : L) :
    restrictScalarsOfRingEquivSemilinearEquiv e he _
      ((restrictScalarsOfRingEquivTensorUnitIso e he).hom.hom a) = e a := by
  rw [restrictScalarsOfRingEquivTensorUnitIso]
  -- The carriers of the unit isocrystals are `L` and `L'` by definition.
  exact isoRestrictScalarsOfRingEquiv_hom_hom_apply _ _ _

/-- The isomorphism `restrictScalarsOfRingEquivTensorIso` sends `x ⊗ y` to `x ⊗ y`. -/
@[simp]
theorem restrictScalarsOfRingEquivTensorIso_hom_hom_tmul (D₁ D₂ : FiniteIsocrystal.{u} σ')
    (x : (restrictScalarsOfRingEquiv e he).obj D₁) (y : (restrictScalarsOfRingEquiv e he).obj D₂) :
    restrictScalarsOfRingEquivSemilinearEquiv e he _
        ((restrictScalarsOfRingEquivTensorIso e he D₁ D₂).hom.hom (x ⊗ₜ y)) =
      restrictScalarsOfRingEquivSemilinearEquiv e he D₁ x ⊗ₜ[L']
        restrictScalarsOfRingEquivSemilinearEquiv e he D₂ y := by
  rw [restrictScalarsOfRingEquivTensorIso, isoRestrictScalarsOfRingEquiv_hom_hom_apply]
  -- The carrier of `D₁ ⊗ D₂` is the tensor product of the carriers by definition.
  exact TensorProduct.congr_tmul _ _ x y

/-- The inverse of `restrictScalarsOfRingEquivTensorUnitIso` is `e⁻¹`. -/
@[simp]
theorem restrictScalarsOfRingEquivTensorUnitIso_inv_hom_apply
    (a : (restrictScalarsOfRingEquiv e he).obj (𝟙_ (FiniteIsocrystal.{u} σ'))) :
    (restrictScalarsOfRingEquivTensorUnitIso e he).inv.hom a =
      e.symm (restrictScalarsOfRingEquivSemilinearEquiv e he (𝟙_ (FiniteIsocrystal.{u} σ')) a) := by
  rw [restrictScalarsOfRingEquivTensorUnitIso]
  -- The carriers of the unit isocrystals are `L` and `L'` by definition.
  exact isoRestrictScalarsOfRingEquiv_inv_hom_apply _ _ _

/-- The inverse of `restrictScalarsOfRingEquivTensorIso` sends `x ⊗ y` to `x ⊗ y`. -/
@[simp]
theorem restrictScalarsOfRingEquivTensorIso_inv_hom_tmul (D₁ D₂ : FiniteIsocrystal.{u} σ')
    (x : D₁) (y : D₂) :
    (restrictScalarsOfRingEquivTensorIso e he D₁ D₂).inv.hom
        ((restrictScalarsOfRingEquivSemilinearEquiv e he (D₁ ⊗ D₂)).symm (x ⊗ₜ y)) =
      (restrictScalarsOfRingEquivSemilinearEquiv e he D₁).symm x ⊗ₜ[L]
        (restrictScalarsOfRingEquivSemilinearEquiv e he D₂).symm y := by
  rw [restrictScalarsOfRingEquivTensorIso, isoRestrictScalarsOfRingEquiv_inv_hom_apply,
    LinearEquiv.apply_symm_apply]
  -- The carrier of `D₁ ⊗ D₂` is the tensor product of the carriers by definition.
  exact TensorProduct.congr_symm_tmul _ _ x y

private theorem tensorIso_natural_left {D₁ D₂ : FiniteIsocrystal.{u} σ'} (f : D₁ ⟶ D₂)
    (D : FiniteIsocrystal.{u} σ') :
    (restrictScalarsOfRingEquiv e he).map f ▷ (restrictScalarsOfRingEquiv e he).obj D ≫
        (restrictScalarsOfRingEquivTensorIso e he D₂ D).hom =
      (restrictScalarsOfRingEquivTensorIso e he D₁ D).hom ≫
        (restrictScalarsOfRingEquiv e he).map (f ▷ D) := by
  refine hom_tensorObj_ext fun x y =>
    (restrictScalarsOfRingEquivSemilinearEquiv e he _).injective ?_
  -- Both sides send `x ⊗ y` to `f x ⊗ y`.
  simp only [hom_comp, LinearMap.comp_apply, whiskerRight_hom_tmul,
    restrictScalarsOfRingEquivTensorIso_hom_hom_tmul, restrictScalarsOfRingEquivSemilinearEquiv_map]

private theorem tensorIso_natural_right (D : FiniteIsocrystal.{u} σ')
    {D₁ D₂ : FiniteIsocrystal.{u} σ'} (f : D₁ ⟶ D₂) :
    (restrictScalarsOfRingEquiv e he).obj D ◁ (restrictScalarsOfRingEquiv e he).map f ≫
        (restrictScalarsOfRingEquivTensorIso e he D D₂).hom =
      (restrictScalarsOfRingEquivTensorIso e he D D₁).hom ≫
        (restrictScalarsOfRingEquiv e he).map (D ◁ f) := by
  refine hom_tensorObj_ext fun x y =>
    (restrictScalarsOfRingEquivSemilinearEquiv e he _).injective ?_
  -- Both sides send `x ⊗ y` to `x ⊗ f y`.
  simp only [hom_comp, LinearMap.comp_apply, whiskerLeft_hom_tmul,
    restrictScalarsOfRingEquivTensorIso_hom_hom_tmul, restrictScalarsOfRingEquivSemilinearEquiv_map]

private theorem tensorIso_associativity (D₁ D₂ D₃ : FiniteIsocrystal.{u} σ') :
    (restrictScalarsOfRingEquivTensorIso e he D₁ D₂).hom ▷
          (restrictScalarsOfRingEquiv e he).obj D₃ ≫
        (restrictScalarsOfRingEquivTensorIso e he (D₁ ⊗ D₂) D₃).hom ≫
          (restrictScalarsOfRingEquiv e he).map (α_ D₁ D₂ D₃).hom =
      (α_ _ _ _).hom ≫
        (restrictScalarsOfRingEquiv e he).obj D₁ ◁
            (restrictScalarsOfRingEquivTensorIso e he D₂ D₃).hom ≫
          (restrictScalarsOfRingEquivTensorIso e he D₁ (D₂ ⊗ D₃)).hom := by
  refine hom_tensorObj_tensorObj_ext fun x y z =>
    (restrictScalarsOfRingEquivSemilinearEquiv e he _).injective ?_
  -- Both sides send `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`.
  simp only [hom_comp, LinearMap.comp_apply, whiskerRight_hom_tmul, whiskerLeft_hom_tmul,
    associator_hom_hom_tmul, restrictScalarsOfRingEquivTensorIso_hom_hom_tmul,
    restrictScalarsOfRingEquivSemilinearEquiv_map]

private theorem tensorUnitIso_left_unitality (D : FiniteIsocrystal.{u} σ') :
    (λ_ ((restrictScalarsOfRingEquiv e he).obj D)).hom =
      (restrictScalarsOfRingEquivTensorUnitIso e he).hom ▷
          (restrictScalarsOfRingEquiv e he).obj D ≫
        (restrictScalarsOfRingEquivTensorIso e he _ D).hom ≫
          (restrictScalarsOfRingEquiv e he).map (λ_ D).hom := by
  refine hom_tensorObj_ext fun a x =>
    (restrictScalarsOfRingEquivSemilinearEquiv e he _).injective ?_
  -- Both sides send `a ⊗ x` to `a • x`.
  simp only [hom_comp, LinearMap.comp_apply, whiskerRight_hom_tmul, leftUnitor_hom_hom_tmul,
    restrictScalarsOfRingEquivTensorIso_hom_hom_tmul, restrictScalarsOfRingEquivSemilinearEquiv_map,
    restrictScalarsOfRingEquivTensorUnitIso_hom_hom_apply, map_smulₛₗ, RingHom.coe_coe]

private theorem tensorUnitIso_right_unitality (D : FiniteIsocrystal.{u} σ') :
    (ρ_ ((restrictScalarsOfRingEquiv e he).obj D)).hom =
      (restrictScalarsOfRingEquiv e he).obj D ◁
          (restrictScalarsOfRingEquivTensorUnitIso e he).hom ≫
        (restrictScalarsOfRingEquivTensorIso e he D _).hom ≫
          (restrictScalarsOfRingEquiv e he).map (ρ_ D).hom := by
  refine hom_tensorObj_ext fun x a =>
    (restrictScalarsOfRingEquivSemilinearEquiv e he _).injective ?_
  -- Both sides send `x ⊗ a` to `a • x`.
  simp only [hom_comp, LinearMap.comp_apply, whiskerLeft_hom_tmul, rightUnitor_hom_hom_tmul,
    restrictScalarsOfRingEquivTensorIso_hom_hom_tmul, restrictScalarsOfRingEquivSemilinearEquiv_map,
    restrictScalarsOfRingEquivTensorUnitIso_hom_hom_apply, map_smulₛₗ, RingHom.coe_coe]

/-- The isomorphisms `restrictScalarsOfRingEquivTensorUnitIso` and
`restrictScalarsOfRingEquivTensorIso` make restriction of scalars along an isomorphism of fields a
monoidal functor. -/
noncomputable def restrictScalarsOfRingEquivCoreMonoidal :
    (restrictScalarsOfRingEquiv e he :
      FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).CoreMonoidal where
  εIso := restrictScalarsOfRingEquivTensorUnitIso e he
  μIso := restrictScalarsOfRingEquivTensorIso e he
  μIso_hom_natural_left := tensorIso_natural_left e he
  μIso_hom_natural_right D f := tensorIso_natural_right e he D f
  associativity := tensorIso_associativity e he
  left_unitality := tensorUnitIso_left_unitality e he
  right_unitality := tensorUnitIso_right_unitality e he

noncomputable instance :
    (restrictScalarsOfRingEquiv e he : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).Monoidal :=
  (restrictScalarsOfRingEquivCoreMonoidal e he).toMonoidal

-- The structure maps of `CoreMonoidal.toMonoidal` are `εIso` and `μIso` by definition, which proves
-- the next four lemmas.
@[simp]
theorem restrictScalarsOfRingEquiv_ε :
    Functor.LaxMonoidal.ε (restrictScalarsOfRingEquiv e he) =
      (restrictScalarsOfRingEquivTensorUnitIso e he).hom := (rfl)

@[simp]
theorem restrictScalarsOfRingEquiv_η :
    Functor.OplaxMonoidal.η (restrictScalarsOfRingEquiv e he) =
      (restrictScalarsOfRingEquivTensorUnitIso e he).inv := (rfl)

@[simp]
theorem restrictScalarsOfRingEquiv_μ (D₁ D₂ : FiniteIsocrystal.{u} σ') :
    Functor.LaxMonoidal.μ (restrictScalarsOfRingEquiv e he) D₁ D₂ =
      (restrictScalarsOfRingEquivTensorIso e he D₁ D₂).hom := (rfl)

@[simp]
theorem restrictScalarsOfRingEquiv_δ (D₁ D₂ : FiniteIsocrystal.{u} σ') :
    Functor.OplaxMonoidal.δ (restrictScalarsOfRingEquiv e he) D₁ D₂ =
      (restrictScalarsOfRingEquivTensorIso e he D₁ D₂).inv := (rfl)

/-- Restriction of scalars along an isomorphism of fields is a symmetric monoidal functor. -/
noncomputable instance :
    (restrictScalarsOfRingEquiv e he :
      FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).Braided where
  braided D₁ D₂ := by
    refine hom_tensorObj_ext fun x y =>
      (restrictScalarsOfRingEquivSemilinearEquiv e he _).injective ?_
    -- Both sides send `x ⊗ y` to `y ⊗ x`.
    simp only [restrictScalarsOfRingEquiv_μ, hom_comp, LinearMap.comp_apply, braiding_hom_hom_tmul,
      restrictScalarsOfRingEquivTensorIso_hom_hom_tmul,
      restrictScalarsOfRingEquivSemilinearEquiv_map]

/-- Restriction of scalars along an isomorphism of fields is a monoidal equivalence: the unit and
counit respect the tensor structures of the restrictions along `e` and `e⁻¹`. -/
instance : (restrictScalarsEquivalenceOfRingEquiv e he :
    FiniteIsocrystal.{u} σ' ≌ FiniteIsocrystal.{u} σ).IsMonoidal where
  leftAdjoint_ε := by
    refine hom_restrictScalarsOfRingEquiv_ext fun a => ?_
    simp [-RingEquiv.symm_symm]
  leftAdjoint_μ D₁ D₂ := by
    refine hom_tensorObj_ext fun x y =>
      (restrictScalarsOfRingEquivSemilinearEquiv e.symm _ _).injective ?_
    -- Both sides send `x ⊗ y` to `x ⊗ y`.
    simp [-RingEquiv.symm_symm, MonoidalCategory.tensorHom_def, whiskerLeft_hom_tmul,
      whiskerRight_hom_tmul, -hom_whiskerLeft, -hom_whiskerRight]

/-! ### Duals -/

private theorem arrowCongr_semilinearEquiv_dualFrobenius (D : FiniteIsocrystal.{u} σ')
    (ℓ : Module.Dual L ((restrictScalarsOfRingEquiv e he).obj D)) :
    (restrictScalarsOfRingEquivSemilinearEquiv e he D).arrowCongr e.toSemilinearEquiv
        (((restrictScalarsOfRingEquiv e he).obj D).dualFrobenius ℓ) =
      D.dualFrobenius
        ((restrictScalarsOfRingEquivSemilinearEquiv e he D).arrowCongr e.toSemilinearEquiv ℓ) := by
  rw [eq_dualFrobenius_iff]
  intro x
  simp [he]

/-- Restriction of scalars commutes with duals: a linear form `ℓ` on the restriction of scalars of
`D` corresponds to the linear form `e ∘ ℓ` on `D`. -/
noncomputable def restrictScalarsOfRingEquivDualIso (D : FiniteIsocrystal.{u} σ') :
    ((restrictScalarsOfRingEquiv e he).obj D).dual ≅
      (restrictScalarsOfRingEquiv e he).obj D.dual :=
  -- The Frobenius of the dual isocrystal is `dualFrobenius` by definition.
  isoRestrictScalarsOfRingEquiv (D := ((restrictScalarsOfRingEquiv e he).obj D).dual)
    (D' := D.dual)
    ((restrictScalarsOfRingEquivSemilinearEquiv e he D).arrowCongr e.toSemilinearEquiv)
    (arrowCongr_semilinearEquiv_dualFrobenius e he D)

/-- The isomorphism `restrictScalarsOfRingEquivDualIso` sends a linear form `ℓ` on the restriction
of scalars of `D` to `e ∘ ℓ`. -/
@[simp]
theorem restrictScalarsOfRingEquivDualIso_hom_hom_apply (D : FiniteIsocrystal.{u} σ')
    (ℓ : Module.Dual L ((restrictScalarsOfRingEquiv e he).obj D)) :
    restrictScalarsOfRingEquivSemilinearEquiv e he D.dual
        ((restrictScalarsOfRingEquivDualIso e he D).hom.hom ℓ) =
      (restrictScalarsOfRingEquivSemilinearEquiv e he D).arrowCongr e.toSemilinearEquiv ℓ := by
  rw [restrictScalarsOfRingEquivDualIso]
  -- The carrier of the dual isocrystal is the dual vector space by definition.
  exact isoRestrictScalarsOfRingEquiv_hom_hom_apply _ _ _

/-- The inverse of `restrictScalarsOfRingEquivDualIso` sends a linear form `ℓ` on `D` to
`e⁻¹ ∘ ℓ`. -/
@[simp]
theorem restrictScalarsOfRingEquivDualIso_inv_hom_apply (D : FiniteIsocrystal.{u} σ')
    (ℓ : (restrictScalarsOfRingEquiv e he).obj D.dual) :
    (restrictScalarsOfRingEquivDualIso e he D).inv.hom ℓ =
      ((restrictScalarsOfRingEquivSemilinearEquiv e he D).arrowCongr e.toSemilinearEquiv).symm
        (restrictScalarsOfRingEquivSemilinearEquiv e he D.dual ℓ) := by
  rw [restrictScalarsOfRingEquivDualIso]
  -- The carrier of the dual isocrystal is the dual vector space by definition.
  exact isoRestrictScalarsOfRingEquiv_inv_hom_apply _ _ _

/-! ### Standard blocks -/

variable {π : L} {π' : L'} (hπ : π ≠ 0) (hπ' : π' ≠ 0)

include he in
private theorem piCongrRight_standardBlockFrobenius (h : e π = π') (s : ℤ) (r : ℕ)
    (x : Fin r → L) :
    LinearEquiv.piCongrRightₛₗ (fun _ : Fin r => e.toSemilinearEquiv)
        (standardBlockFrobenius σ.toRingEquiv π s r x) =
      standardBlockFrobenius σ'.toRingEquiv π' s r
        (LinearEquiv.piCongrRightₛₗ (fun _ : Fin r => e.toSemilinearEquiv) x) := by
  ext i
  simp only [LinearEquiv.piCongrRightₛₗ_apply, standardBlockFrobenius_apply]
  split_ifs <;> simp [he, h]

/-- **Restriction of scalars along `e` takes standard blocks to standard blocks**: the block
`D(s, r)` over `(L, σ)`, for `π`, is the restriction of scalars of the block `D(s, r)` over
`(L', σ')`, for `e π`. The isomorphism applies `e` to each coordinate. -/
noncomputable def standardBlockIsoRestrictScalarsOfRingEquiv (h : e π = π') (s : ℤ) (r : ℕ) :
    standardBlock σ hπ s r ≅ (restrictScalarsOfRingEquiv e he).obj (standardBlock σ' hπ' s r) :=
  -- The Frobenius of a standard block is `standardBlockFrobenius` by definition.
  isoRestrictScalarsOfRingEquiv (D := standardBlock σ hπ s r) (D' := standardBlock σ' hπ' s r)
    (LinearEquiv.piCongrRightₛₗ fun _ => e.toSemilinearEquiv)
    (piCongrRight_standardBlockFrobenius e he h s r)

/-- The isomorphism `standardBlockIsoRestrictScalarsOfRingEquiv` applies `e` to each coordinate. -/
@[simp]
theorem standardBlockIsoRestrictScalarsOfRingEquiv_hom_hom_apply (h : e π = π') (s : ℤ) (r : ℕ)
    (x : Fin r → L) (i : Fin r) :
    restrictScalarsOfRingEquivSemilinearEquiv e he (standardBlock σ' hπ' s r)
      ((standardBlockIsoRestrictScalarsOfRingEquiv e he hπ hπ' h s r).hom.hom x) i = e (x i) := by
  rw [standardBlockIsoRestrictScalarsOfRingEquiv, isoRestrictScalarsOfRingEquiv_hom_hom_apply]
  -- The carrier of a standard block is `Fin r → _` by definition.
  exact LinearEquiv.piCongrRightₛₗ_apply _ x i

/-- The inverse of `standardBlockIsoRestrictScalarsOfRingEquiv` applies `e⁻¹` to each coordinate. -/
@[simp]
theorem standardBlockIsoRestrictScalarsOfRingEquiv_inv_hom_apply (h : e π = π') (s : ℤ) (r : ℕ)
    (x : (restrictScalarsOfRingEquiv e he).obj (standardBlock σ' hπ' s r)) (i : Fin r) :
    (standardBlockIsoRestrictScalarsOfRingEquiv e he hπ hπ' h s r).inv.hom x i =
      e.symm (restrictScalarsOfRingEquivSemilinearEquiv e he (standardBlock σ' hπ' s r) x i) := by
  rw [standardBlockIsoRestrictScalarsOfRingEquiv, isoRestrictScalarsOfRingEquiv_inv_hom_apply]
  -- The carrier of a standard block is `Fin r → _` by definition.
  exact LinearEquiv.piCongrRightₛₗ_symm_apply _ _ i

/-- An isocrystal is isomorphic to a direct sum of standard blocks exactly when its restriction of
scalars along `e` is isomorphic to the direct sum of the same standard blocks. -/
theorem nonempty_restrictScalarsOfRingEquiv_iso_standardBlockSum_iff (h : e π = π')
    {D : FiniteIsocrystal.{u} σ'} {S : Multiset ℚ} :
    Nonempty ((restrictScalarsOfRingEquiv e he).obj D ≅ standardBlockSum σ hπ S) ↔
      Nonempty (D ≅ standardBlockSum σ' hπ' S) := by
  rw [nonempty_iso_standardBlockSum_iff, nonempty_iso_standardBlockSum_iff,
    hasBlockSlopes_restrictScalarsOfRingEquiv_iff, h]

end Monoidal

end TauCeti.FiniteIsocrystal
