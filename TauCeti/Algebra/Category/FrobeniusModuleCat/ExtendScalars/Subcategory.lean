/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory

/-!
# Scalar extension on full subcategories of linearized Frobenius modules

Scalar extension restricts to braided monoidal functors on the finitely generated,
finite projective and finite free full subcategories.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FrobeniusModuleCat

section Subcategories

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f)

/-- Scalar extension preserves finitely generated linearized Frobenius modules. -/
theorem isFG_extendScalars :
    isFG σ ≤ (isFG τ).inverseImage (extendScalars f h) := fun M hM ↦ by
  have : Module.Finite R M.carrier := isFG_iff.mp hM
  exact isFG_iff.mpr inferInstance

/-- Scalar extension preserves finite projective linearized Frobenius modules. -/
theorem isFiniteProjective_extendScalars :
    isFiniteProjective σ ≤ (isFiniteProjective τ).inverseImage (extendScalars f h) :=
  fun M hM ↦ by
    have : Module.Finite R M.carrier := (isFiniteProjective_iff.mp hM).1
    have : Module.Projective R M.carrier := (isFiniteProjective_iff.mp hM).2
    exact isFiniteProjective_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Scalar extension preserves finite free linearized Frobenius modules. -/
theorem isFiniteFree_extendScalars :
    isFiniteFree σ ≤ (isFiniteFree τ).inverseImage (extendScalars f h) := fun M hM ↦ by
  have : Module.Finite R M.carrier := (isFiniteFree_iff.mp hM).1
  have : Module.Free R M.carrier := (isFiniteFree_iff.mp hM).2
  exact isFiniteFree_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Scalar extension restricted to finitely generated linearized Frobenius modules. -/
noncomputable abbrev extendScalarsFG :
    (isFG σ).FullSubcategory ⥤ (isFG τ).FullSubcategory :=
  (isFG τ).lift ((isFG σ).ι ⋙ extendScalars f h) fun M ↦
    isFG_extendScalars f h M.obj M.property

/-- Scalar extension restricted to finite projective linearized Frobenius modules. It is braided
monoidal. -/
noncomputable abbrev extendScalarsFiniteProjective :
    (isFiniteProjective σ).FullSubcategory ⥤ (isFiniteProjective τ).FullSubcategory :=
  (isFiniteProjective τ).lift ((isFiniteProjective σ).ι ⋙ extendScalars f h) fun M ↦
    isFiniteProjective_extendScalars f h M.obj M.property

/-- The underlying morphism of restricted scalar extension is the scalar extension of the
underlying morphism. -/
@[simp]
theorem extendScalarsFiniteProjective_map_hom {M N : (isFiniteProjective σ).FullSubcategory}
    (a : M ⟶ N) :
    ((extendScalarsFiniteProjective f h).map a).hom = (extendScalars f h).map a.hom := by
  simpa only [ObjectProperty.ι_map, Functor.comp_map] using
    (isFiniteProjective τ).ι_obj_lift_map ((isFiniteProjective σ).ι ⋙ extendScalars f h)
      (fun M ↦ isFiniteProjective_extendScalars f h M.obj M.property) a

/-- Scalar extension restricted to finite free linearized Frobenius modules. It is braided
monoidal. -/
noncomputable abbrev extendScalarsFiniteFree :
    (isFiniteFree σ).FullSubcategory ⥤ (isFiniteFree τ).FullSubcategory :=
  (isFiniteFree τ).lift ((isFiniteFree σ).ι ⋙ extendScalars f h) fun M ↦
    isFiniteFree_extendScalars f h M.obj M.property

/-- The restriction of scalar extension to finitely generated objects is braided monoidal. -/
noncomputable instance : (extendScalarsFG f h).Braided :=
  ObjectProperty.braidedLift (isFG τ) ((isFG σ).ι ⋙ extendScalars f h) _

/-- The restriction of scalar extension to finite projective objects is braided monoidal. -/
noncomputable instance : (extendScalarsFiniteProjective f h).Braided :=
  ObjectProperty.braidedLift (isFiniteProjective τ)
    ((isFiniteProjective σ).ι ⋙ extendScalars f h) _

/-- The restriction of scalar extension to finite free objects is braided monoidal. -/
noncomputable instance : (extendScalarsFiniteFree f h).Braided :=
  ObjectProperty.braidedLift (isFiniteFree τ) ((isFiniteFree σ).ι ⋙ extendScalars f h) _

end Subcategories

section Square

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {σ : R →+* R} {τ : S →+* S} {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f : R →+* S} {hf : f.comp σ = τ.comp f}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

/-- The square comparison restricted to finite projective linearized Frobenius modules. -/
@[simps! hom_app_hom inv_app_hom]
noncomputable def extendScalarsFiniteProjectiveSquareIso (hsq : f'.comp i = j.comp f) :
    extendScalarsFiniteProjective i hi ⋙ extendScalarsFiniteProjective f' hf' ≅
      extendScalarsFiniteProjective f hf ⋙ extendScalarsFiniteProjective j hj :=
  let e := extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
  NatIso.ofComponents (fun M ↦ (isFiniteProjective τ').isoMk (e.app M.obj))
    (fun a ↦ ObjectProperty.hom_ext _ (e.hom.naturality a.hom))

end Square

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- If `e : R ≃+* S` intertwines `σ` and `τ`, then `e.symm` intertwines `τ` and `σ`. -/
theorem ringEquiv_symm_intertwines (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    e.symm.toRingHom.comp τ = σ.comp e.symm.toRingHom := by
  ext s
  apply e.injective
  have hs := RingHom.congr_fun h (e.symm s)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply] at hs ⊢
  exact hs.symm

/-- Scalar extension along an intertwining ring isomorphism is an equivalence of categories of
linearized Frobenius modules. -/
noncomputable def extendScalarsEquivalence (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    FrobeniusModuleCat σ ≌ FrobeniusModuleCat τ :=
  let h' := ringEquiv_symm_intertwines e h
  let hc₁ : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; simp
  let hc₂ : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by ext x; simp
  CategoryTheory.Equivalence.mk (extendScalars e.toRingHom h) (extendScalars e.symm.toRingHom h')
    ((extendScalarsId (σ := σ) rfl).symm ≪≫
      eqToIso (extendScalars_congr (f := RingHom.id R) (σ := σ) (σ' := σ)
        (hf := rfl) (hg := RingHom.comp_intertwines h h') hc₁.symm) ≪≫
      extendScalarsComp e.toRingHom h e.symm.toRingHom h' (RingHom.comp_intertwines h h'))
    ((extendScalarsComp e.symm.toRingHom h' e.toRingHom h
        (RingHom.comp_intertwines h' h)).symm ≪≫
      eqToIso (extendScalars_congr (g := RingHom.id S) (σ := τ) (σ' := τ)
        (hf := RingHom.comp_intertwines h' h) (hg := rfl) hc₂) ≪≫
      extendScalarsId (σ := τ) rfl)

/-- The forward functor of `extendScalarsEquivalence` is scalar extension along `e`. -/
@[simp]
theorem extendScalarsEquivalence_functor (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (extendScalarsEquivalence e h).functor = extendScalars e.toRingHom h :=
  (rfl)

/-- The inverse functor of `extendScalarsEquivalence` is scalar extension along `e.symm`. -/
@[simp]
theorem extendScalarsEquivalence_inverse (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (extendScalarsEquivalence e h).inverse =
      extendScalars e.symm.toRingHom (ringEquiv_symm_intertwines e h) :=
  (rfl)

/-- Scalar extension along an intertwining ring isomorphism restricts to an equivalence on the
finite projective subcategories. -/
noncomputable def extendScalarsFiniteProjectiveEquivalence (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (isFiniteProjective σ).FullSubcategory ≌ (isFiniteProjective τ).FullSubcategory :=
  let eqv := extendScalarsEquivalence e h
  CategoryTheory.Equivalence.mk
    (extendScalarsFiniteProjective e.toRingHom h)
    (extendScalarsFiniteProjective e.symm.toRingHom (ringEquiv_symm_intertwines e h))
    (NatIso.ofComponents (fun M ↦ (isFiniteProjective σ).isoMk (eqv.unitIso.app M.obj))
      fun a ↦ ObjectProperty.hom_ext _ (eqv.unitIso.hom.naturality a.hom))
    (NatIso.ofComponents (fun M ↦ (isFiniteProjective τ).isoMk (eqv.counitIso.app M.obj))
      fun a ↦ ObjectProperty.hom_ext _ (eqv.counitIso.hom.naturality a.hom))

/-- The forward functor of `extendScalarsFiniteProjectiveEquivalence` is restricted scalar
extension along `e`. -/
@[simp]
theorem extendScalarsFiniteProjectiveEquivalence_functor (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (extendScalarsFiniteProjectiveEquivalence e h).functor =
      extendScalarsFiniteProjective e.toRingHom h :=
  (rfl)

/-- The inverse functor of `extendScalarsFiniteProjectiveEquivalence` is restricted scalar
extension along `e.symm`. -/
@[simp]
theorem extendScalarsFiniteProjectiveEquivalence_inverse (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (extendScalarsFiniteProjectiveEquivalence e h).inverse =
      extendScalarsFiniteProjective e.symm.toRingHom (ringEquiv_symm_intertwines e h) :=
  (rfl)

end RingEquiv

end TauCeti.FrobeniusModuleCat
