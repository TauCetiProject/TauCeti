/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Coherence
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Scalar extension on full subcategories of linearized Frobenius modules

Scalar extension restricts to braided monoidal functors on the finitely generated,
finite projective and finite free full subcategories. Along a faithfully flat morphism it also
reflects finite generation (`isFG_extendScalars_obj_iff`). On finite projective objects it is
compatible with composition of ring maps (`extendScalarsFiniteProjectiveComp'`).
Both this comparison and the square comparison `extendScalarsFiniteProjectiveSquareIso` are
monoidal.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

public section

open CategoryTheory MonoidalCategory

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

/-- Along a faithfully flat morphism, a linearized Frobenius module is finitely generated exactly
when its scalar extension is. -/
theorem isFG_extendScalars_obj_iff (hf : f.FaithfullyFlat) (M : FrobeniusModuleCat σ) :
    isFG τ ((extendScalars f h).obj M) ↔ isFG σ M := by
  refine ⟨fun hM ↦ isFG_iff.mpr ?_, isFG_extendScalars f h M⟩
  rw [isFG_iff, extendScalars_obj_carrier] at hM
  algebraize [f]
  -- `algebraMap R S` is `f` by definition, so `extendScalarsAlgebraMapIso` identifies the scalar
  -- extension along `f` with the tensor product `S ⊗[R] M` for this algebra structure.
  have : Module.Finite S (TensorProduct R S M.carrier) :=
    Module.Finite.equiv
      (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M.carrier).toLinearEquiv
  exact .of_finite_tensorProduct_of_faithfullyFlat S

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

/-- Scalar extension is fully faithful on finite projective linearized Frobenius modules when it is
bijective on the horizontal maps between them. -/
noncomputable def fullyFaithfulExtendScalarsFiniteProjective
    (hbij : ∀ M N : (isFiniteProjective σ).FullSubcategory,
      Function.Bijective ((extendScalars f h).map : (M.obj ⟶ N.obj) → _)) :
    (extendScalarsFiniteProjective f h).FullyFaithful :=
  have hF := (Functor.FullyFaithful.nonempty_iff_map_bijective
    ((isFiniteProjective σ).ι ⋙ extendScalars f h)).mpr fun M N ↦
      (hbij M N).comp ((isFiniteProjective σ).fullyFaithfulι.map_bijective M N)
  .ofCompFaithful (G := (isFiniteProjective τ).ι) hF.some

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

section NamedComposite

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* R} {τ : S →+* S} {υ : T →+* T}

/-- Scalar extension of finite projective linearized Frobenius modules along a ring map equal to a
composite is successive scalar extension along the two factors. -/
noncomputable def extendScalarsFiniteProjectiveComp' (f : R →+* S) (h : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g) (fg : R →+* T) (hfg : fg = g.comp f) :
    extendScalarsFiniteProjective fg (hfg ▸ RingHom.comp_intertwines h hg) ≅
      extendScalarsFiniteProjective f h ⋙ extendScalarsFiniteProjective g hg :=
  let e := extendScalarsComp' f h g hg fg hfg (hfg ▸ RingHom.comp_intertwines h hg)
  NatIso.ofComponents (fun M ↦ (isFiniteProjective υ).isoMk (e.app M.obj))
    (fun a ↦ ObjectProperty.hom_ext _ (e.hom.naturality a.hom))

/-- The components of `extendScalarsFiniteProjectiveComp'` are those of `extendScalarsComp'`. -/
@[simp]
theorem extendScalarsFiniteProjectiveComp'_hom_app_hom (f : R →+* S) (h : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g) (fg : R →+* T) (hfg : fg = g.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) :
    ((extendScalarsFiniteProjectiveComp' f h g hg fg hfg).hom.app M).hom =
      (extendScalarsComp' f h g hg fg hfg (hfg ▸ RingHom.comp_intertwines h hg)).hom.app M.obj :=
  (rfl)

/-- The inverse components of `extendScalarsFiniteProjectiveComp'` are those of
`extendScalarsComp'`. -/
@[simp]
theorem extendScalarsFiniteProjectiveComp'_inv_app_hom (f : R →+* S) (h : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g) (fg : R →+* T) (hfg : fg = g.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) :
    ((extendScalarsFiniteProjectiveComp' f h g hg fg hfg).inv.app M).hom =
      (extendScalarsComp' f h g hg fg hfg (hfg ▸ RingHom.comp_intertwines h hg)).inv.app M.obj :=
  (rfl)

end NamedComposite

section Square

open ModuleCat.ExtendScalars (oneTmul)

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {σ : R →+* R} {τ : S →+* S} {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f : R →+* S} {hf : f.comp σ = τ.comp f}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

/-- The square comparison restricted to finite projective linearized Frobenius modules. -/
noncomputable def extendScalarsFiniteProjectiveSquareIso (hsq : f'.comp i = j.comp f) :
    extendScalarsFiniteProjective i hi ⋙ extendScalarsFiniteProjective f' hf' ≅
      extendScalarsFiniteProjective f hf ⋙ extendScalarsFiniteProjective j hj :=
  let e := extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
  NatIso.ofComponents (fun M ↦ (isFiniteProjective τ').isoMk (e.app M.obj))
    (fun a ↦ ObjectProperty.hom_ext _ (e.hom.naturality a.hom))

/-- The square comparison of finite projective modules is that of the underlying modules. -/
@[simp]
theorem extendScalarsFiniteProjectiveSquareIso_hom_app_hom (hsq : f'.comp i = j.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) :
    ((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M).hom =
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M.obj :=
  (rfl)

/-- The inverse square comparison of finite projective modules is that of the underlying modules. -/
@[simp]
theorem extendScalarsFiniteProjectiveSquareIso_inv_app_hom (hsq : f'.comp i = j.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) :
    ((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app M).hom =
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app M.obj :=
  (rfl)

-- `simp↓`: `extendScalarsSquareIso_hom_app` would otherwise expand the comparison first.
/-- The underlying module map of the square comparison of finite projective modules is that of
`ModuleCat.extendScalarsSquareIso`. -/
@[simp↓]
theorem extendScalarsFiniteProjectiveSquareIso_hom_app_hom_hom_f (hsq : f'.comp i = j.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) :
    ((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M).hom.hom.f =
      (ModuleCat.extendScalarsSquareIso i f' f j hsq).hom.app M.obj.carrier := by
  rw [extendScalarsFiniteProjectiveSquareIso_hom_app_hom, extendScalarsSquareIso_hom_app_hom_f]

-- `simp↓`: `extendScalarsSquareIso_inv_app` would otherwise expand the comparison first.
/-- The underlying module map of the inverse square comparison of finite projective modules is that
of `ModuleCat.extendScalarsSquareIso`. -/
@[simp↓]
theorem extendScalarsFiniteProjectiveSquareIso_inv_app_hom_hom_f (hsq : f'.comp i = j.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) :
    ((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app M).hom.hom.f =
      (ModuleCat.extendScalarsSquareIso i f' f j hsq).inv.app M.obj.carrier := by
  rw [extendScalarsFiniteProjectiveSquareIso_inv_app_hom, extendScalarsSquareIso_inv_app_hom_f]

-- `simp↓`: `extendScalarsSquareIso_hom_app` would otherwise expand the comparison first.
/-- The square comparison of finite projective modules sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
@[simp↓]
theorem extendScalarsFiniteProjectiveSquareIso_hom_app_oneTmul_oneTmul (hsq : f'.comp i = j.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) (m : M.obj.carrier) :
    ((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M).hom.hom.f.hom
          (oneTmul f' _ (oneTmul i M.obj.carrier m)) =
      oneTmul j _ (oneTmul f M.obj.carrier m) := by
  rw [extendScalarsFiniteProjectiveSquareIso_hom_app_hom]
  exact extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M.obj m

-- `simp↓`: `extendScalarsSquareIso_inv_app` would otherwise expand the comparison first.
/-- The inverse square comparison of finite projective modules sends `1 ⊗ (1 ⊗ m)` to
`1 ⊗ (1 ⊗ m)`. -/
@[simp↓]
theorem extendScalarsFiniteProjectiveSquareIso_inv_app_oneTmul_oneTmul (hsq : f'.comp i = j.comp f)
    (M : (isFiniteProjective σ).FullSubcategory) (m : M.obj.carrier) :
    ((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app M).hom.hom.f.hom
          (oneTmul j _ (oneTmul f M.obj.carrier m)) =
      oneTmul f' _ (oneTmul i M.obj.carrier m) := by
  rw [extendScalarsFiniteProjectiveSquareIso_inv_app_hom]
  exact extendScalarsSquareIso_inv_app_oneTmul_oneTmul hsq M.obj m

end Square

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- Scalar extension along an intertwining ring isomorphism restricts to an equivalence on the
finite projective subcategories. -/
noncomputable def extendScalarsFiniteProjectiveEquivalence (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (isFiniteProjective σ).FullSubcategory ≌ (isFiniteProjective τ).FullSubcategory :=
  let eqv := extendScalarsEquivalence e h
  let h' := (RingHom.comp_symm_eq_symm_comp (f := σ) (g := τ) (σ := e) (τ := e) h.symm).symm
  eqv.congrFullSubcategory (P := isFiniteProjective σ) (Q := isFiniteProjective τ) <|
    le_antisymm
      (fun M hM ↦ (isFiniteProjective σ).prop_of_iso (eqv.unitIso.app M).symm
        (isFiniteProjective_extendScalars e.symm.toRingHom h' _ hM))
      (isFiniteProjective_extendScalars e.toRingHom h)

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
      extendScalarsFiniteProjective e.symm.toRingHom
        (RingHom.comp_symm_eq_symm_comp (f := σ) (g := τ) (σ := e) (τ := e) h.symm).symm :=
  (rfl)

end RingEquiv

section SquareMonoidal

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {σ : R →+* R} {τ : S →+* S} {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f : R →+* S} {hf : f.comp σ = τ.comp f}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

/-- The tensor comparison of `extendScalarsFiniteProjective g hg` has underlying morphism
the tensor comparison of `extendScalars g hg`. -/
@[simp] theorem extendScalarsFiniteProjective_μ_hom {A B : Type u} [CommRing A] [CommRing B]
    {α : A →+* A} {β : B →+* B} (g : A →+* B) (hg : g.comp α = β.comp g)
    (X Y : (isFiniteProjective α).FullSubcategory) :
    (Functor.LaxMonoidal.μ (extendScalarsFiniteProjective g hg) X Y).hom =
      Functor.LaxMonoidal.μ (extendScalars g hg) X.obj Y.obj := by
  have h := ObjectProperty.lift_μ_hom (isFiniteProjective β)
    ((isFiniteProjective α).ι ⋙ extendScalars g hg)
    (fun M ↦ isFiniteProjective_extendScalars g hg M.obj M.property) X Y
  rw [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id,
    Category.comp_id] at h
  exact h

/-- The square comparison isomorphism restricted to finite projective modules is monoidal. -/
instance isMonoidal_extendScalarsFiniteProjectiveSquareIso (hsq : f'.comp i = j.comp f) :
    NatTrans.IsMonoidal
      (extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun M N ↦ ObjectProperty.hom_ext _ <| by
    have h := NatTrans.IsMonoidal.tensor
      (τ := (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom)
      M.obj N.obj
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.FullSubcategory.comp_hom,
      extendScalarsFiniteProjective_map_hom, extendScalarsFiniteProjectiveSquareIso_hom_app_hom,
      extendScalarsFiniteProjective_μ_hom, Category.assoc]
    have ht : (((extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M ⊗ₘ
      (extendScalarsFiniteProjectiveSquareIso
        (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app N).hom) =
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M.obj ⊗ₘ
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app N.obj := by
      exact congrArg₂ (· ⊗ₘ ·)
        (extendScalarsFiniteProjectiveSquareIso_hom_app_hom hsq M)
        (extendScalarsFiniteProjectiveSquareIso_hom_app_hom hsq N)
    rw [ht]
    exact h

end SquareMonoidal

section NamedCompositeMonoidal

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* R} {τ : S →+* S} {υ : T →+* T}

/-- The composition comparison restricted to finite projective modules is monoidal. -/
instance isMonoidal_extendScalarsFiniteProjectiveComp' (f : R →+* S) (h : f.comp σ = τ.comp f)
    (g : S →+* T) (hg : g.comp τ = υ.comp g) (fg : R →+* T) (hfg : fg = g.comp f) :
    NatTrans.IsMonoidal (extendScalarsFiniteProjectiveComp' f h g hg fg hfg).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun M N ↦ ObjectProperty.hom_ext _ <| by
    have hfgσ : fg.comp σ = υ.comp fg := hfg ▸ RingHom.comp_intertwines h hg
    have ht := NatTrans.IsMonoidal.tensor
      (τ := (extendScalarsComp' f h g hg fg hfg hfgσ).hom) M.obj N.obj
    simp only [Functor.LaxMonoidal.comp_μ] at ht
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.FullSubcategory.comp_hom,
      extendScalarsFiniteProjective_map_hom, extendScalarsFiniteProjectiveComp'_hom_app_hom,
      extendScalarsFiniteProjective_μ_hom]
    refine ht.trans (congrArg (· ≫ _) ?_)
    exact congrArg₂ (· ⊗ₘ ·) (extendScalarsFiniteProjectiveComp'_hom_app_hom f h g hg fg hfg M).symm
      (extendScalarsFiniteProjectiveComp'_hom_app_hom f h g hg fg hfg N).symm

end NamedCompositeMonoidal

end TauCeti.FrobeniusModuleCat
