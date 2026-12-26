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
import TauCeti.Algebra.Module.Equiv.Basic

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

* `TauCeti.FiniteIsocrystal.restrictRingEquiv`: restriction of scalars along `e`, a functor from
  finite isocrystals over `(L', σ')` to finite isocrystals over `(L, σ)`.
* `TauCeti.FiniteIsocrystal.restrictRingEquivCarrier`: the identity map from the restriction of
  scalars of `D` to `D`, as an `e`-semilinear equivalence.
* `TauCeti.FiniteIsocrystal.isoRestrictRingEquiv`: the isomorphism from `D` to the restriction of
  scalars of `D'` given by an `e`-semilinear equivalence `D ≃ D'` which intertwines the Frobenii.
* `TauCeti.FiniteIsocrystal.restrictRingEquivEquivalence`: restriction of scalars along `e` as an
  equivalence of categories, with inverse the restriction of scalars along `e⁻¹`.
* `TauCeti.FiniteIsocrystal.extendScalarsIsoRestrictRingEquiv`: extension of scalars along `e` is
  restriction of scalars along `e⁻¹`.
* The `Monoidal` and `Braided` instances on `restrictRingEquiv`, with structure isomorphisms
  `TauCeti.FiniteIsocrystal.restrictRingEquivUnitIso` and
  `TauCeti.FiniteIsocrystal.restrictRingEquivTensorIso`.
* `TauCeti.FiniteIsocrystal.restrictRingEquivDualIso` and
  `TauCeti.FiniteIsocrystal.standardBlockIsoRestrictRingEquiv`: restriction of scalars commutes with
  duals and takes `D(s, r)` to `D(s, r)`.

## Main results

* `TauCeti.FiniteIsocrystal.finrank_restrictRingEquiv`: the rank does not change.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_restrictRingEquiv_iff` and
  `TauCeti.FiniteIsocrystal.hasBlockSlopes_restrictRingEquiv_iff`: the slopes do not change, when
  they are taken with respect to `π` on one side and `e π` on the other.

## Implementation notes

All statements about elements are phrased through `restrictRingEquivCarrier`, so that they never
identify an element of `D` with an element of its restriction of scalars silently.

`simp` rewrites the ring isomorphism `e.symm.symm` in the type of the semilinear equivalence
`(restrictRingEquivCarrier e.symm _ D).symm` to `e`, after which lemmas on semilinear equivalences
no longer apply to it. The proofs which compose the restrictions along `e` and `e.symm` therefore
use `simp [-RingEquiv.symm_symm]`.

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

/-- The identity map from the restriction of scalars of an `L'`-module `M` along `e` to `M`, as an
`e`-semilinear equivalence. -/
private noncomputable def restrictScalarsCarrier (M : ModuleCat.{w} L') :
    (ModuleCat.restrictScalars (e : L →+* L')).obj M ≃ₛₗ[(e : L →+* L')] M where
  -- The carrier of the restriction of scalars is `M`, on which `a : L` acts as `e a` by definition.
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Frobenius of `D`, as a `σ`-semilinear map of the restriction of scalars along `e`. -/
private noncomputable def restrictFrobenius (D : FiniteIsocrystal.{w} σ') :
    (ModuleCat.restrictScalars (e : L →+* L')).obj D.toModuleCat →ₛₗ[(σ : L →+* L)]
      (ModuleCat.restrictScalars (e : L →+* L')).obj D.toModuleCat where
  toFun x := (restrictScalarsCarrier e _).symm (D.frobenius (restrictScalarsCarrier e _ x))
  map_add' _ _ := by simp only [map_add]
  map_smul' a x := by
    rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ]
    congr 1
    simp [← he]

/-- **Restriction of scalars of finite isocrystals along an isomorphism of fields** `e : L ≃ L'`
with `e ∘ σ = σ' ∘ e`: the functor keeps the additive group and the Frobenius of an isocrystal over
`(L', σ')`, and lets `a : L` act as `e a`. The identity map is the semilinear equivalence
`restrictRingEquivCarrier`. -/
noncomputable def restrictRingEquiv : FiniteIsocrystal.{w} σ' ⥤ FiniteIsocrystal.{w} σ where
  obj D :=
    { toModuleCat := (ModuleCat.restrictScalars (e : L →+* L')).obj D.toModuleCat
      finite := .of_surjective (restrictScalarsCarrier e D.toModuleCat).symm.toLinearMap
        (LinearEquiv.surjective _)
      frobenius := restrictFrobenius e he D
      frobenius_bijective := (restrictScalarsCarrier e D.toModuleCat).symm.bijective.comp
        (D.frobenius_bijective.comp (restrictScalarsCarrier e D.toModuleCat).bijective) }
  map f := ofHom ((ModuleCat.restrictScalars (e : L →+* L')).map (ModuleCat.ofHom f.hom)).hom
    f.hom_frobenius
  -- The functor does not change the underlying maps.
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity map from the restriction of scalars of `D` along `e` to `D`, as an `e`-semilinear
equivalence. -/
noncomputable def restrictRingEquivCarrier (D : FiniteIsocrystal.{w} σ') :
    (restrictRingEquiv e he).obj D ≃ₛₗ[(e : L →+* L')] D :=
  restrictScalarsCarrier e D.toModuleCat

-- The next four lemmas hold by definition, since `restrictRingEquivCarrier` is the identity map and
-- `restrictRingEquiv` changes neither the Frobenius nor the underlying maps of morphisms.

/-- The Frobenius of the restriction of scalars of `D` is the Frobenius of `D`. -/
@[simp]
theorem restrictRingEquivCarrier_frobenius (D : FiniteIsocrystal.{w} σ')
    (x : (restrictRingEquiv e he).obj D) :
    restrictRingEquivCarrier e he D (((restrictRingEquiv e he).obj D).frobenius x) =
      D.frobenius (restrictRingEquivCarrier e he D x) :=
  (rfl)

/-- The inverse form of `restrictRingEquivCarrier_frobenius`. -/
@[simp]
theorem restrictRingEquivCarrier_symm_frobenius (D : FiniteIsocrystal.{w} σ') (x : D) :
    (restrictRingEquivCarrier e he D).symm (D.frobenius x) =
      ((restrictRingEquiv e he).obj D).frobenius ((restrictRingEquivCarrier e he D).symm x) :=
  (rfl)

/-- The restriction of scalars of a morphism is the same map. -/
@[simp]
theorem restrictRingEquivCarrier_map {D₁ D₂ : FiniteIsocrystal.{w} σ'} (f : D₁ ⟶ D₂)
    (x : (restrictRingEquiv e he).obj D₁) :
    restrictRingEquivCarrier e he D₂ (((restrictRingEquiv e he).map f).hom x) =
      f.hom (restrictRingEquivCarrier e he D₁ x) :=
  (rfl)

/-- The inverse form of `restrictRingEquivCarrier_map`. -/
@[simp]
theorem restrictRingEquivCarrier_symm_map {D₁ D₂ : FiniteIsocrystal.{w} σ'} (f : D₁ ⟶ D₂)
    (x : D₁) : (restrictRingEquivCarrier e he D₂).symm (f.hom x) =
      ((restrictRingEquiv e he).map f).hom ((restrictRingEquivCarrier e he D₁).symm x) :=
  (rfl)

instance : (restrictRingEquiv e he : FiniteIsocrystal.{w} σ' ⥤ _).Additive where

/-- If `e` is an isomorphism of `E`-algebras, restriction of scalars along `e` is `E`-linear. -/
theorem linear_restrictRingEquiv [Algebra E L'] {τ : L' ≃ₐ[E] L'} (e : L ≃ₐ[E] L')
    (he : ∀ a, e.toRingEquiv (σ a) = τ (e.toRingEquiv a)) :
    (restrictRingEquiv e.toRingEquiv he : FiniteIsocrystal.{w} τ ⥤ _).Linear E where
  map_smul {D₁ D₂} f c := hom_ext <| LinearMap.ext fun x =>
    (restrictRingEquivCarrier _ he D₂).injective <| by
      simp only [restrictRingEquivCarrier_map, hom_smul, LinearMap.smul_apply, map_smulₛₗ]
      simp

/-- Restriction of scalars along an isomorphism of fields preserves the rank. -/
@[simp]
theorem finrank_restrictRingEquiv (D : FiniteIsocrystal.{w} σ') :
    Module.finrank L ((restrictRingEquiv e he).obj D) = Module.finrank L' D := by
  have h := rank_eq_of_equiv_equiv e (restrictRingEquivCarrier e he D).toAddEquiv e.bijective
    (restrictRingEquivCarrier e he D).map_smulₛₗ
  exact congrArg Cardinal.toNat h

/-! ### Isomorphisms from semilinear equivalences -/

variable {e he}

/-- Morphisms into a restriction of scalars agree once the maps to the original isocrystal do. -/
theorem hom_restrictRingEquiv_ext {D : FiniteIsocrystal.{w} σ} {D' : FiniteIsocrystal.{w} σ'}
    {f g : D ⟶ (restrictRingEquiv e he).obj D'}
    (h : ∀ x, restrictRingEquivCarrier e he D' (f.hom x) =
      restrictRingEquivCarrier e he D' (g.hom x)) : f = g :=
  hom_ext <| LinearMap.ext fun x => (restrictRingEquivCarrier e he D').injective (h x)

/-- An `e`-semilinear equivalence `D ≃ D'` which intertwines the Frobenii is an isomorphism from
`D` to the restriction of scalars of `D'` along `e`. -/
noncomputable def isoRestrictRingEquiv {D : FiniteIsocrystal.{w} σ} {D' : FiniteIsocrystal.{w} σ'}
    (f : D ≃ₛₗ[(e : L →+* L')] D') (hf : ∀ x, f (D.frobenius x) = D'.frobenius (f x)) :
    D ≅ (restrictRingEquiv e he).obj D' :=
  isoMk (f.trans (restrictRingEquivCarrier e he D').symm) fun x => by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hf,
      restrictRingEquivCarrier_symm_frobenius]

@[simp]
theorem restrictRingEquivCarrier_isoRestrictRingEquiv_hom {D : FiniteIsocrystal.{w} σ}
    {D' : FiniteIsocrystal.{w} σ'} (f : D ≃ₛₗ[(e : L →+* L')] D')
    (hf : ∀ x, f (D.frobenius x) = D'.frobenius (f x)) (x : D) :
    restrictRingEquivCarrier e he D' ((isoRestrictRingEquiv f hf).hom.hom x) = f x := by
  rw [isoRestrictRingEquiv, isoMk_hom_hom]
  simp

@[simp]
theorem isoRestrictRingEquiv_inv_hom_apply {D : FiniteIsocrystal.{w} σ}
    {D' : FiniteIsocrystal.{w} σ'} (f : D ≃ₛₗ[(e : L →+* L')] D')
    (hf : ∀ x, f (D.frobenius x) = D'.frobenius (f x)) (x : (restrictRingEquiv e he).obj D') :
    (isoRestrictRingEquiv f hf).inv.hom x = f.symm (restrictRingEquivCarrier e he D' x) := by
  rw [isoRestrictRingEquiv, isoMk_inv_hom]
  simp

/-- Finite isocrystals `D` over `(L, σ)` and `D'` over `(L', σ')` correspond to each other under
restriction of scalars along `e` exactly when an `e`-semilinear equivalence intertwines their
Frobenii. -/
theorem nonempty_iso_restrictRingEquiv_iff {D : FiniteIsocrystal.{w} σ}
    {D' : FiniteIsocrystal.{w} σ'} : Nonempty (D ≅ (restrictRingEquiv e he).obj D') ↔
      ∃ f : D ≃ₛₗ[(e : L →+* L')] D', ∀ x, f (D.frobenius x) = D'.frobenius (f x) := by
  refine ⟨fun ⟨i⟩ => ⟨(isoEquivLinearEquiv i).val.trans (restrictRingEquivCarrier e he D'),
    fun x => ?_⟩, fun ⟨f, hf⟩ => ⟨isoRestrictRingEquiv f hf⟩⟩
  simp

/-! ### The equivalence of categories -/

variable (e he)

include he in
/-- If `e` intertwines `σ` and `σ'`, then `e⁻¹` intertwines `σ'` and `σ`. -/
theorem symm_apply_eq_of_apply_eq (a : L') : e.symm (σ' a) = σ (e.symm a) :=
  Semiconj.inverse_left he e.left_inv e.right_inv a

/-- Restricting scalars along `e` and then along `e⁻¹` changes nothing: the identity map is an
isomorphism from `D` to the isocrystal so obtained. -/
noncomputable def restrictRingEquivUnit (D : FiniteIsocrystal.{w} σ') :
    D ≅ (restrictRingEquiv e.symm (symm_apply_eq_of_apply_eq e he)).obj
      ((restrictRingEquiv e he).obj D) :=
  isoMk
    { toFun x :=
        (restrictRingEquivCarrier e.symm _ _).symm ((restrictRingEquivCarrier e he D).symm x)
      invFun x := restrictRingEquivCarrier e he D (restrictRingEquivCarrier e.symm _ _ x)
      map_add' _ _ := by simp [-RingEquiv.symm_symm]
      map_smul' a x := by
        rw [map_smulₛₗ, map_smulₛₗ]
        simp
      left_inv _ := by simp [-RingEquiv.symm_symm]
      right_inv _ := by simp [-RingEquiv.symm_symm] } fun x => by simp [-RingEquiv.symm_symm]

/-- The isomorphism `restrictRingEquivUnit` is the identity map. -/
@[simp]
theorem restrictRingEquivUnit_hom_hom_apply (D : FiniteIsocrystal.{w} σ') (x : D) :
    (restrictRingEquivUnit e he D).hom.hom x =
      (restrictRingEquivCarrier e.symm _ _).symm ((restrictRingEquivCarrier e he D).symm x) := by
  rw [restrictRingEquivUnit, isoMk_hom_hom]
  -- Both sides are the function in the definition of `restrictRingEquivUnit`.
  rfl

/-- The inverse of the isomorphism `restrictRingEquivUnit` is the identity map. -/
@[simp]
theorem restrictRingEquivUnit_inv_hom_apply (D : FiniteIsocrystal.{w} σ')
    (x : (restrictRingEquiv e.symm _).obj ((restrictRingEquiv e he).obj D)) :
    (restrictRingEquivUnit e he D).inv.hom x = restrictRingEquivCarrier e he D
      (restrictRingEquivCarrier e.symm (symm_apply_eq_of_apply_eq e he) _ x) := by
  rw [restrictRingEquivUnit, isoMk_inv_hom]
  -- Both sides are the inverse function in the definition of `restrictRingEquivUnit`.
  rfl

/-- Restricting scalars along `e⁻¹` and then along `e` changes nothing: the identity map is an
isomorphism from the isocrystal so obtained to `D`. -/
noncomputable def restrictRingEquivCounit (D : FiniteIsocrystal.{w} σ) :
    (restrictRingEquiv e he).obj
      ((restrictRingEquiv e.symm (symm_apply_eq_of_apply_eq e he)).obj D) ≅ D :=
  isoMk
    { toFun x := restrictRingEquivCarrier e.symm _ D (restrictRingEquivCarrier e he _ x)
      invFun x :=
        (restrictRingEquivCarrier e he _).symm ((restrictRingEquivCarrier e.symm _ D).symm x)
      map_add' _ _ := by simp [-RingEquiv.symm_symm]
      map_smul' a x := by
        rw [map_smulₛₗ, map_smulₛₗ]
        simp
      left_inv _ := by simp [-RingEquiv.symm_symm]
      right_inv _ := by simp [-RingEquiv.symm_symm] } fun x => by simp [-RingEquiv.symm_symm]

/-- The isomorphism `restrictRingEquivCounit` is the identity map. -/
@[simp]
theorem restrictRingEquivCounit_hom_hom_apply (D : FiniteIsocrystal.{w} σ)
    (x : (restrictRingEquiv e he).obj ((restrictRingEquiv e.symm _).obj D)) :
    (restrictRingEquivCounit e he D).hom.hom x = restrictRingEquivCarrier e.symm
      (symm_apply_eq_of_apply_eq e he) D (restrictRingEquivCarrier e he _ x) := by
  rw [restrictRingEquivCounit, isoMk_hom_hom]
  -- Both sides are the function in the definition of `restrictRingEquivCounit`.
  rfl

/-- The inverse of the isomorphism `restrictRingEquivCounit` is the identity map. -/
@[simp]
theorem restrictRingEquivCounit_inv_hom_apply (D : FiniteIsocrystal.{w} σ) (x : D) :
    (restrictRingEquivCounit e he D).inv.hom x =
      (restrictRingEquivCarrier e he _).symm ((restrictRingEquivCarrier e.symm _ D).symm x) := by
  rw [restrictRingEquivCounit, isoMk_inv_hom]
  -- Both sides are the inverse function in the definition of `restrictRingEquivCounit`.
  rfl

/-- **Restriction of scalars along an isomorphism of fields is an equivalence** of categories of
finite isocrystals; the inverse is restriction of scalars along `e⁻¹`. -/
noncomputable abbrev restrictRingEquivEquivalence :
    FiniteIsocrystal.{w} σ' ≌ FiniteIsocrystal.{w} σ where
  functor := restrictRingEquiv e he
  inverse := restrictRingEquiv e.symm (symm_apply_eq_of_apply_eq e he)
  unitIso := NatIso.ofComponents (restrictRingEquivUnit e he) fun f => by
    ext x
    simp [-RingEquiv.symm_symm]
  counitIso := NatIso.ofComponents (restrictRingEquivCounit e he) fun f => by
    ext x
    simp [-RingEquiv.symm_symm]
  functor_unitIso_comp D := by
    ext x
    simp [-RingEquiv.symm_symm]

instance : (restrictRingEquiv e he : FiniteIsocrystal.{w} σ' ⥤ _).IsEquivalence :=
  (restrictRingEquivEquivalence e he).isEquivalence_functor

/-! ### Extension of scalars -/

section ExtendScalars

variable [Algebra L L'] (hal : ∀ a, algebraMap L L' a = e a)

/-- If the algebra map `L → L'` is the isomorphism `e`, then `a ⊗ x ↦ e⁻¹ a • x` is an
`e⁻¹`-semilinear equivalence from `L' ⊗[L] D` to `D`. -/
noncomputable def extendScalarsSemilinearEquiv (D : FiniteIsocrystal.{w} σ) :
    L' ⊗[L] D ≃ₛₗ[(e.symm : L' →+* L)] D :=
  letI g : L ≃ₗ[L] L' := (AlgEquiv.ofCommutes e fun a => (hal a).symm).toLinearEquiv
  letI h : L' ⊗[L] D ≃ₗ[L] D := (TensorProduct.congr g.symm (.refl L D)).trans
    (TensorProduct.lid L D)
  have hg (a : L') (x : D) : h (a ⊗ₜ x) = e.symm a • x := by
    simp only [h, LinearEquiv.trans_apply, congr_tmul, TensorProduct.lid_tmul]
    -- `g.symm a` is `e.symm a` by definition.
    rfl
  { h with
    map_smul' a x := by
      induction x with
      | tmul b x => simp [hg, mul_smul, smul_tmul']
      | add x y hx hy => simp_all }

@[simp]
theorem extendScalarsSemilinearEquiv_tmul (D : FiniteIsocrystal.{w} σ) (a : L') (x : D) :
    extendScalarsSemilinearEquiv e hal D (a ⊗ₜ x) = e.symm a • x := (rfl)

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

include hal hσ in
/-- If `σ'` extends `σ` along the algebra map `L → L'`, and this map is the isomorphism `e`, then
`e⁻¹` intertwines `σ'` and `σ`. -/
theorem symm_apply_eq_of_algebraMap_eq (a : L') : e.symm (σ' a) = σ (e.symm a) :=
  symm_apply_eq_of_apply_eq e (fun b => by rw [← hal, ← hσ, hal]) a

/-- `extendScalarsSemilinearEquiv` intertwines the Frobenii. -/
theorem extendScalarsSemilinearEquiv_frobenius (D : FiniteIsocrystal.{w} σ) (x : L' ⊗[L] D) :
    extendScalarsSemilinearEquiv e hal D (extendScalarsFrobenius hσ D x) =
      D.frobenius (extendScalarsSemilinearEquiv e hal D x) := by
  induction x with
  | tmul a x => simp [symm_apply_eq_of_algebraMap_eq e hal hσ]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Extension of scalars along an isomorphism of fields `e`** is isomorphic to restriction of
scalars along `e⁻¹`, through `a ⊗ x ↦ e⁻¹ a • x`. -/
noncomputable def extendScalarsIsoRestrictRingEquiv :
    (extendScalars hσ : FiniteIsocrystal.{max v w} σ ⥤ FiniteIsocrystal.{max v w} σ') ≅
      restrictRingEquiv e.symm (symm_apply_eq_of_algebraMap_eq e hal hσ) :=
  NatIso.ofComponents (fun D => isoRestrictRingEquiv (extendScalarsSemilinearEquiv e hal D)
      (extendScalarsSemilinearEquiv_frobenius e hal hσ D))
    fun f => hom_restrictRingEquiv_ext fun x =>
      (restrictRingEquivCarrier_isoRestrictRingEquiv_hom _ _ _).trans <|
        (extendScalarsSemilinearEquiv_baseChange e hal f x).trans <|
          congrArg f.hom (restrictRingEquivCarrier_isoRestrictRingEquiv_hom _ _ x).symm

/-- The isomorphism `extendScalarsIsoRestrictRingEquiv` sends `a ⊗ x` to `e⁻¹ a • x`. -/
@[simp]
theorem extendScalarsIsoRestrictRingEquiv_hom_app (D : FiniteIsocrystal.{max v w} σ) (a : L')
    (x : D) :
    restrictRingEquivCarrier e.symm _ D
      (((extendScalarsIsoRestrictRingEquiv.{v, w} e hal hσ).hom.app D).hom (a ⊗ₜ x)) =
        e.symm a • x :=
  (restrictRingEquivCarrier_isoRestrictRingEquiv_hom _ _ _).trans
    (extendScalarsSemilinearEquiv_tmul e hal D a x)

/-- The inverse of `extendScalarsIsoRestrictRingEquiv` sends `x` to `1 ⊗ x`. -/
@[simp]
theorem extendScalarsIsoRestrictRingEquiv_inv_app (D : FiniteIsocrystal.{max v w} σ)
    (x : (restrictRingEquiv e.symm _).obj D) :
    ((extendScalarsIsoRestrictRingEquiv.{v, w} e hal hσ).inv.app D).hom x =
      1 ⊗ₜ restrictRingEquivCarrier e.symm (symm_apply_eq_of_algebraMap_eq e hal hσ) D x :=
  (isoRestrictRingEquiv_inv_hom_apply _ _ _).trans
    (extendScalarsSemilinearEquiv_symm_apply e hal D _)

/-- Extension of scalars is an equivalence of categories if the algebra map `L → L'` is
bijective. -/
theorem isEquivalence_extendScalars (h : Bijective (algebraMap L L')) :
    (extendScalars hσ : FiniteIsocrystal.{max v w} σ ⥤ _).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (extendScalarsIsoRestrictRingEquiv.{v, w} (.ofBijective _ h) (fun _ => rfl) hσ).symm

end ExtendScalars

/-! ### Slopes -/

section Slopes

variable (D : FiniteIsocrystal.{w} σ') {ι : Type*} {π : L}

/-- Restriction of scalars along `e` has the same Newton slopes, with respect to `π` instead of
`e π`. -/
theorem hasNewtonSlopes_restrictRingEquiv_iff {s : ι → ℚ} :
    ((restrictRingEquiv e he).obj D).frobenius.HasNewtonSlopes π s ↔
      D.frobenius.HasNewtonSlopes (e π) s := by
  refine ⟨fun h => h.of_semilinearEquiv (restrictRingEquivCarrier e he D)
    (restrictRingEquivCarrier_frobenius e he D), fun h => ?_⟩
  simpa using h.of_semilinearEquiv (restrictRingEquivCarrier e he D).symm
    (restrictRingEquivCarrier_symm_frobenius e he D)

/-- Restriction of scalars along `e` has the same block slopes, with respect to `π` instead of
`e π`. -/
theorem hasBlockSlopes_restrictRingEquiv_iff {S : Multiset ℚ} :
    ((restrictRingEquiv e he).obj D).frobenius.HasBlockSlopes π S ↔
      D.frobenius.HasBlockSlopes (e π) S := by
  refine ⟨fun h => h.of_semilinearEquiv (restrictRingEquivCarrier e he D)
    (restrictRingEquivCarrier_frobenius e he D), fun h => ?_⟩
  simpa using h.of_semilinearEquiv (restrictRingEquivCarrier e he D).symm
    (restrictRingEquivCarrier_symm_frobenius e he D)

end Slopes

end Functor

section Monoidal

variable {E E' : Type*} {L L' : Type u} [CommRing E] [CommRing E'] [Field L] [Field L']
  [Algebra E L] [Algebra E' L'] {σ : L ≃ₐ[E] L} {σ' : L' ≃ₐ[E'] L'} (e : L ≃+* L')
  (he : ∀ a, e (σ a) = σ' (e a))

/-! ### Tensor products -/

/-- The restriction of scalars of the unit isocrystal `L'` is the unit isocrystal `L`, through
`e`. -/
noncomputable def restrictRingEquivUnitIso :
    𝟙_ (FiniteIsocrystal.{u} σ) ≅ (restrictRingEquiv e he).obj (𝟙_ (FiniteIsocrystal.{u} σ')) :=
  isoRestrictRingEquiv (D := 𝟙_ (FiniteIsocrystal.{u} σ)) (D' := 𝟙_ (FiniteIsocrystal.{u} σ'))
    e.toSemilinearEquiv he

private theorem congr_restrictRingEquivCarrier_frobenius (D₁ D₂ : FiniteIsocrystal.{u} σ')
    (x : (restrictRingEquiv e he).obj D₁ ⊗[L] (restrictRingEquiv e he).obj D₂) :
    TensorProduct.congr (restrictRingEquivCarrier e he D₁) (restrictRingEquivCarrier e he D₂)
        (TensorProduct.map ((restrictRingEquiv e he).obj D₁).frobenius
          ((restrictRingEquiv e he).obj D₂).frobenius x) =
      TensorProduct.map D₁.frobenius D₂.frobenius (TensorProduct.congr
        (restrictRingEquivCarrier e he D₁) (restrictRingEquivCarrier e he D₂) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp_all

/-- Restriction of scalars commutes with tensor products, through `x ⊗ y ↦ x ⊗ y`. -/
noncomputable def restrictRingEquivTensorIso (D₁ D₂ : FiniteIsocrystal.{u} σ') :
    (restrictRingEquiv e he).obj D₁ ⊗ (restrictRingEquiv e he).obj D₂ ≅
      (restrictRingEquiv e he).obj (D₁ ⊗ D₂) :=
  isoRestrictRingEquiv (D := (restrictRingEquiv e he).obj D₁ ⊗ (restrictRingEquiv e he).obj D₂)
    (D' := D₁ ⊗ D₂)
    (TensorProduct.congr (restrictRingEquivCarrier e he D₁) (restrictRingEquivCarrier e he D₂))
    (congr_restrictRingEquivCarrier_frobenius e he D₁ D₂)

@[simp]
theorem restrictRingEquivCarrier_unitIso_hom (a : L) :
    restrictRingEquivCarrier e he _ ((restrictRingEquivUnitIso e he).hom.hom a) = e a :=
  restrictRingEquivCarrier_isoRestrictRingEquiv_hom _ _ _

@[simp]
theorem restrictRingEquivCarrier_tensorIso_hom_tmul (D₁ D₂ : FiniteIsocrystal.{u} σ')
    (x : (restrictRingEquiv e he).obj D₁) (y : (restrictRingEquiv e he).obj D₂) :
    restrictRingEquivCarrier e he _ ((restrictRingEquivTensorIso e he D₁ D₂).hom.hom (x ⊗ₜ y)) =
      restrictRingEquivCarrier e he D₁ x ⊗ₜ[L'] restrictRingEquivCarrier e he D₂ y :=
  restrictRingEquivCarrier_isoRestrictRingEquiv_hom _ _ _

@[simp]
theorem restrictRingEquivUnitIso_inv_hom_apply
    (a : (restrictRingEquiv e he).obj (𝟙_ (FiniteIsocrystal.{u} σ'))) :
    (restrictRingEquivUnitIso e he).inv.hom a =
      e.symm (restrictRingEquivCarrier e he (𝟙_ (FiniteIsocrystal.{u} σ')) a) :=
  isoRestrictRingEquiv_inv_hom_apply _ _ _

@[simp]
theorem restrictRingEquivTensorIso_inv_hom_tmul (D₁ D₂ : FiniteIsocrystal.{u} σ') (x : D₁)
    (y : D₂) :
    (restrictRingEquivTensorIso e he D₁ D₂).inv.hom
        ((restrictRingEquivCarrier e he (D₁ ⊗ D₂)).symm (x ⊗ₜ y)) =
      (restrictRingEquivCarrier e he D₁).symm x ⊗ₜ[L] (restrictRingEquivCarrier e he D₂).symm y :=
  (isoRestrictRingEquiv_inv_hom_apply _ _ _).trans <|
    (congrArg _ ((restrictRingEquivCarrier e he (D₁ ⊗ D₂)).apply_symm_apply (x ⊗ₜ y))).trans <|
      TensorProduct.congr_symm_tmul _ _ x y

private theorem tensorIso_natural_left {D₁ D₂ : FiniteIsocrystal.{u} σ'} (f : D₁ ⟶ D₂)
    (D : FiniteIsocrystal.{u} σ') :
    (restrictRingEquiv e he).map f ▷ (restrictRingEquiv e he).obj D ≫
        (restrictRingEquivTensorIso e he D₂ D).hom =
      (restrictRingEquivTensorIso e he D₁ D).hom ≫ (restrictRingEquiv e he).map (f ▷ D) := by
  refine hom_ext <| TensorProduct.ext' fun x y => (restrictRingEquivCarrier e he _).injective ?_
  -- Both sides send `x ⊗ y` to `f x ⊗ y`.
  exact (restrictRingEquivCarrier_tensorIso_hom_tmul e he D₂ D _ y).trans
    (congrArg (f ▷ D).hom (restrictRingEquivCarrier_tensorIso_hom_tmul e he D₁ D x y)).symm

private theorem tensorIso_natural_right (D : FiniteIsocrystal.{u} σ')
    {D₁ D₂ : FiniteIsocrystal.{u} σ'} (f : D₁ ⟶ D₂) :
    (restrictRingEquiv e he).obj D ◁ (restrictRingEquiv e he).map f ≫
        (restrictRingEquivTensorIso e he D D₂).hom =
      (restrictRingEquivTensorIso e he D D₁).hom ≫ (restrictRingEquiv e he).map (D ◁ f) := by
  refine hom_ext <| TensorProduct.ext' fun x y => (restrictRingEquivCarrier e he _).injective ?_
  -- Both sides send `x ⊗ y` to `x ⊗ f y`.
  exact (restrictRingEquivCarrier_tensorIso_hom_tmul e he D D₂ x _).trans
    (congrArg (D ◁ f).hom (restrictRingEquivCarrier_tensorIso_hom_tmul e he D D₁ x y)).symm

private theorem tensorIso_associativity (D₁ D₂ D₃ : FiniteIsocrystal.{u} σ') :
    (restrictRingEquivTensorIso e he D₁ D₂).hom ▷ (restrictRingEquiv e he).obj D₃ ≫
        (restrictRingEquivTensorIso e he (D₁ ⊗ D₂) D₃).hom ≫
          (restrictRingEquiv e he).map (α_ D₁ D₂ D₃).hom =
      (α_ _ _ _).hom ≫
        (restrictRingEquiv e he).obj D₁ ◁ (restrictRingEquivTensorIso e he D₂ D₃).hom ≫
        (restrictRingEquivTensorIso e he D₁ (D₂ ⊗ D₃)).hom := by
  refine hom_ext <| TensorProduct.ext_threefold fun x y z =>
    (restrictRingEquivCarrier e he _).injective ?_
  have h₁ := restrictRingEquivCarrier_tensorIso_hom_tmul e he D₁ D₂ x y
  have h₂ := restrictRingEquivCarrier_tensorIso_hom_tmul e he D₂ D₃ y z
  -- Both sides send `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`.
  refine (congrArg (α_ D₁ D₂ D₃).hom.hom
    ((restrictRingEquivCarrier_tensorIso_hom_tmul e he (D₁ ⊗ D₂) D₃ _ z).trans
      (congrArg (· ⊗ₜ[L'] restrictRingEquivCarrier e he D₃ z) h₁))).trans ?_
  refine (associator_hom_hom_tmul _ _ _).trans (Eq.symm ?_)
  refine (congrArg (fun t => restrictRingEquivCarrier e he _ ((restrictRingEquivTensorIso e he D₁
    (D₂ ⊗ D₃)).hom.hom (((restrictRingEquiv e he).obj D₁ ◁
      (restrictRingEquivTensorIso e he D₂ D₃).hom).hom t)))
        (associator_hom_hom_tmul x y z)).trans ?_
  exact (restrictRingEquivCarrier_tensorIso_hom_tmul e he D₁ (D₂ ⊗ D₃) x _).trans
    (congrArg (restrictRingEquivCarrier e he D₁ x ⊗ₜ[L'] ·) h₂)

private theorem unitIso_left_unitality (D : FiniteIsocrystal.{u} σ') :
    (λ_ ((restrictRingEquiv e he).obj D)).hom =
      (restrictRingEquivUnitIso e he).hom ▷ (restrictRingEquiv e he).obj D ≫
        (restrictRingEquivTensorIso e he _ D).hom ≫ (restrictRingEquiv e he).map (λ_ D).hom := by
  refine hom_ext <| TensorProduct.ext' fun a x => (restrictRingEquivCarrier e he _).injective ?_
  -- Both sides send `a ⊗ x` to `a • x`.
  refine (congrArg _ (leftUnitor_hom_hom_tmul a x)).trans ((map_smulₛₗ _ _ _).trans (Eq.symm ?_))
  exact (congrArg (λ_ D).hom.hom (restrictRingEquivCarrier_tensorIso_hom_tmul e he _ D _ x)).trans
    ((leftUnitor_hom_hom_tmul _ _).trans (congrArg (· • restrictRingEquivCarrier e he D x)
      (restrictRingEquivCarrier_unitIso_hom e he a)))

private theorem unitIso_right_unitality (D : FiniteIsocrystal.{u} σ') :
    (ρ_ ((restrictRingEquiv e he).obj D)).hom =
      (restrictRingEquiv e he).obj D ◁ (restrictRingEquivUnitIso e he).hom ≫
        (restrictRingEquivTensorIso e he D _).hom ≫ (restrictRingEquiv e he).map (ρ_ D).hom := by
  refine hom_ext <| TensorProduct.ext' fun x a => (restrictRingEquivCarrier e he _).injective ?_
  -- Both sides send `x ⊗ a` to `a • x`.
  refine (congrArg _ (rightUnitor_hom_hom_tmul x a)).trans ((map_smulₛₗ _ _ _).trans (Eq.symm ?_))
  exact (congrArg (ρ_ D).hom.hom (restrictRingEquivCarrier_tensorIso_hom_tmul e he D _ x _)).trans
    ((rightUnitor_hom_hom_tmul _ _).trans (congrArg (· • restrictRingEquivCarrier e he D x)
      (restrictRingEquivCarrier_unitIso_hom e he a)))

/-- The isomorphisms `restrictRingEquivUnitIso` and `restrictRingEquivTensorIso` make restriction of
scalars along an isomorphism of fields a monoidal functor. -/
noncomputable def restrictRingEquivCoreMonoidal :
    (restrictRingEquiv e he : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).CoreMonoidal where
  εIso := restrictRingEquivUnitIso e he
  μIso := restrictRingEquivTensorIso e he
  μIso_hom_natural_left := tensorIso_natural_left e he
  μIso_hom_natural_right D f := tensorIso_natural_right e he D f
  associativity := tensorIso_associativity e he
  left_unitality := unitIso_left_unitality e he
  right_unitality := unitIso_right_unitality e he

noncomputable instance :
    (restrictRingEquiv e he : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).Monoidal :=
  (restrictRingEquivCoreMonoidal e he).toMonoidal

@[simp]
theorem restrictRingEquiv_ε :
    Functor.LaxMonoidal.ε (restrictRingEquiv e he) = (restrictRingEquivUnitIso e he).hom := (rfl)

@[simp]
theorem restrictRingEquiv_η :
    Functor.OplaxMonoidal.η (restrictRingEquiv e he) = (restrictRingEquivUnitIso e he).inv := (rfl)

@[simp]
theorem restrictRingEquiv_μ (D₁ D₂ : FiniteIsocrystal.{u} σ') :
    Functor.LaxMonoidal.μ (restrictRingEquiv e he) D₁ D₂ =
      (restrictRingEquivTensorIso e he D₁ D₂).hom := (rfl)

@[simp]
theorem restrictRingEquiv_δ (D₁ D₂ : FiniteIsocrystal.{u} σ') :
    Functor.OplaxMonoidal.δ (restrictRingEquiv e he) D₁ D₂ =
      (restrictRingEquivTensorIso e he D₁ D₂).inv := (rfl)

/-- Restriction of scalars along an isomorphism of fields is a symmetric monoidal functor. -/
noncomputable instance :
    (restrictRingEquiv e he : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).Braided where
  braided D₁ D₂ := by
    refine hom_ext <| TensorProduct.ext' fun x y => (restrictRingEquivCarrier e he _).injective ?_
    rw [restrictRingEquiv_μ, restrictRingEquiv_μ]
    -- Both sides send `x ⊗ y` to `y ⊗ x`.
    exact (congrArg (β_ D₁ D₂).hom.hom
      (restrictRingEquivCarrier_tensorIso_hom_tmul e he D₁ D₂ x y)).trans <|
        (braiding_hom_hom_tmul _ _).trans <|
          (restrictRingEquivCarrier_tensorIso_hom_tmul e he D₂ D₁ y x).symm.trans <|
            congrArg (fun t => restrictRingEquivCarrier e he _
              ((restrictRingEquivTensorIso e he D₂ D₁).hom.hom t))
                (braiding_hom_hom_tmul x y).symm

/-! ### Duals -/

private theorem arrowCongr_restrictRingEquivCarrier_dualFrobenius (D : FiniteIsocrystal.{u} σ')
    (ℓ : Module.Dual L ((restrictRingEquiv e he).obj D)) :
    (restrictRingEquivCarrier e he D).arrowCongr e.toSemilinearEquiv
        (((restrictRingEquiv e he).obj D).dualFrobenius ℓ) =
      D.dualFrobenius ((restrictRingEquivCarrier e he D).arrowCongr e.toSemilinearEquiv ℓ) := by
  rw [eq_dualFrobenius_iff]
  intro x
  simp [he]

/-- Restriction of scalars commutes with duals: a linear form `ℓ` on the restriction of scalars of
`D` corresponds to the linear form `e ∘ ℓ` on `D`. -/
noncomputable def restrictRingEquivDualIso (D : FiniteIsocrystal.{u} σ') :
    ((restrictRingEquiv e he).obj D).dual ≅ (restrictRingEquiv e he).obj D.dual :=
  isoRestrictRingEquiv (D := ((restrictRingEquiv e he).obj D).dual) (D' := D.dual)
    ((restrictRingEquivCarrier e he D).arrowCongr e.toSemilinearEquiv)
    (arrowCongr_restrictRingEquivCarrier_dualFrobenius e he D)

@[simp]
theorem restrictRingEquivCarrier_dualIso_hom (D : FiniteIsocrystal.{u} σ')
    (ℓ : Module.Dual L ((restrictRingEquiv e he).obj D)) :
    restrictRingEquivCarrier e he D.dual ((restrictRingEquivDualIso e he D).hom.hom ℓ) =
      (restrictRingEquivCarrier e he D).arrowCongr e.toSemilinearEquiv ℓ :=
  restrictRingEquivCarrier_isoRestrictRingEquiv_hom (D := ((restrictRingEquiv e he).obj D).dual)
    (D' := D.dual) _ (arrowCongr_restrictRingEquivCarrier_dualFrobenius e he D) ℓ

/-- The inverse of `restrictRingEquivDualIso` sends a linear form `ℓ` on `D` to `e⁻¹ ∘ ℓ`. -/
@[simp]
theorem restrictRingEquivDualIso_inv_hom_apply (D : FiniteIsocrystal.{u} σ')
    (ℓ : (restrictRingEquiv e he).obj D.dual) :
    (restrictRingEquivDualIso e he D).inv.hom ℓ =
      ((restrictRingEquivCarrier e he D).arrowCongr e.toSemilinearEquiv).symm
        (restrictRingEquivCarrier e he D.dual ℓ) :=
  isoRestrictRingEquiv_inv_hom_apply (D := ((restrictRingEquiv e he).obj D).dual)
    (D' := D.dual) _ (arrowCongr_restrictRingEquivCarrier_dualFrobenius e he D) ℓ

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
noncomputable def standardBlockIsoRestrictRingEquiv (h : e π = π') (s : ℤ) (r : ℕ) :
    standardBlock σ hπ s r ≅ (restrictRingEquiv e he).obj (standardBlock σ' hπ' s r) :=
  isoRestrictRingEquiv (D := standardBlock σ hπ s r) (D' := standardBlock σ' hπ' s r)
    (LinearEquiv.piCongrRightₛₗ fun _ => e.toSemilinearEquiv)
    (piCongrRight_standardBlockFrobenius e he h s r)

/-- The isomorphism `standardBlockIsoRestrictRingEquiv` applies `e` to each coordinate. -/
@[simp]
theorem restrictRingEquivCarrier_standardBlockIso_hom (h : e π = π') (s : ℤ) (r : ℕ)
    (x : Fin r → L) (i : Fin r) :
    restrictRingEquivCarrier e he (standardBlock σ' hπ' s r)
      ((standardBlockIsoRestrictRingEquiv e he hπ hπ' h s r).hom.hom x) i = e (x i) :=
  (congrFun (restrictRingEquivCarrier_isoRestrictRingEquiv_hom (D := standardBlock σ hπ s r)
    (D' := standardBlock σ' hπ' s r) _ (piCongrRight_standardBlockFrobenius e he h s r) x) i).trans
      (LinearEquiv.piCongrRightₛₗ_apply _ x i)

/-- The inverse of `standardBlockIsoRestrictRingEquiv` applies `e⁻¹` to each coordinate. -/
@[simp]
theorem standardBlockIsoRestrictRingEquiv_inv_hom_apply (h : e π = π') (s : ℤ) (r : ℕ)
    (x : (restrictRingEquiv e he).obj (standardBlock σ' hπ' s r)) (i : Fin r) :
    (standardBlockIsoRestrictRingEquiv e he hπ hπ' h s r).inv.hom x i =
      e.symm (restrictRingEquivCarrier e he (standardBlock σ' hπ' s r) x i) :=
  (congrFun (isoRestrictRingEquiv_inv_hom_apply (D := standardBlock σ hπ s r)
    (D' := standardBlock σ' hπ' s r) _ (piCongrRight_standardBlockFrobenius e he h s r) x) i).trans
      (LinearEquiv.piCongrRightₛₗ_symm_apply _ _ i)

/-- An isocrystal is isomorphic to a direct sum of standard blocks exactly when its restriction of
scalars along `e` is isomorphic to the direct sum of the same standard blocks. -/
theorem nonempty_restrictRingEquiv_iso_standardBlockSum_iff (h : e π = π')
    {D : FiniteIsocrystal.{u} σ'} {S : Multiset ℚ} :
    Nonempty ((restrictRingEquiv e he).obj D ≅ standardBlockSum σ hπ S) ↔
      Nonempty (D ≅ standardBlockSum σ' hπ' S) := by
  rw [nonempty_iso_standardBlockSum_iff, nonempty_iso_standardBlockSum_iff,
    hasBlockSlopes_restrictRingEquiv_iff, h]

end Monoidal

end TauCeti.FiniteIsocrystal
