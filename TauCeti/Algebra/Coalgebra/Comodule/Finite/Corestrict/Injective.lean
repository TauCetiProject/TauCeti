/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.EssImage
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.CategoryTheory.Functor.EpiMono
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Surjective
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Transport

/-!
# Detecting coalgebra inclusions by corestriction

A coalgebra map is injective exactly when corestriction on finite comodules is full
and every subobject of a corestricted object lifts over that object; equivalently, when
corestriction is full and its essential image is closed under subobjects. This is the
coalgebra version of Deligne–Milne, *Tannakian categories*, Proposition 2.21(a).

In fact the lifting condition alone implies injectivity. If a matrix coefficient maps
to zero, its vector lies in the kernel of the corresponding coefficient map after
corestriction. On a lift of this kernel the functional vanishes by the counit identity,
so the original coefficient was already zero.
-/

public section

open CategoryTheory TauCeti TauCeti.FGComoduleCat

universe u v w x

namespace CoalgHom

variable {k : Type u} [Field k] {C : Type v} {D : Type w}
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup D] [Module k D] [Coalgebra k D]

/-- If every subobject of a corestricted finite comodule lifts as a subobject, then
the coalgebra map is injective. No fullness hypothesis is needed in this direction. -/
theorem injective_of_subobject_closed (f : C →ₗc[k] D)
    (h : ∀ (X : FGComoduleCat.{u, v, max u x} k C) (Y : FGComoduleCat.{u, w, max u x} k D)
      (i : Y ⟶ (corestrict f).obj X), Mono i →
        ∃ (Z : FGComoduleCat.{u, v, max u x} k C) (j : Z ⟶ X) (_ : Mono j)
          (e : (corestrict f).obj Z ≅ Y), e.hom ≫ i = (corestrict f).map j) :
    Function.Injective f := by
  -- Work in the specified universe of finite comodules, independently of the size of C.
  apply (injective_iff_map_eq_zero f).2
  intro c hc
  obtain ⟨M, hM⟩ := exists_matrixCoefficient_eq (K := k) c
  let a : M ≃ₗ[k] ULift.{x} (Fin (Module.finrank k M) → k) :=
    (Module.finBasis k M).equivFun.trans ULift.moduleEquiv.symm
  let _ := Comodule.Transport (C := C) a
  let X := of (R := k) (C := C) (ULift.{x} (Fin (Module.finrank k M) → k))
  have hcM : c ∈ Comodule.matrixCoefficientSet (R := k) (M := M) :=
    (Comodule.mem_matrixCoefficientSet_iff c).2 hM
  rw [← Comodule.matrixCoefficientSet_transport a] at hcM
  obtain ⟨φ, m, rfl⟩ := (Comodule.mem_matrixCoefficientSet_iff c).1 hcM
  -- Lift the kernel of the coefficient map on the corestricted comodule.
  let _ : Comodule k D X := Comodule.Corestrict f
  let p := Comodule.matrixCoefficientHom (C := D) (M := X) φ
  have hp : p m = 0 := by
    rw [Comodule.matrixCoefficientHom_apply, f.matrixCoefficient_corestrict, hc]
  have : Module.Finite k p.ker := p.ker.finite
  let Y := of (R := k) (C := D) p.ker
  let i : Y ⟶ (corestrict f).obj X := ObjectProperty.homMk p.ker.subtype
  obtain ⟨Z, j, _, e, he⟩ := h X Y i (ConcreteCategory.mono_of_injective i p.ker.subtype_injective)
  have hj (z : (corestrict f).obj Z) : p.ker.subtype (e.hom z) = j z :=
    (ConcreteCategory.congr_hom he z).trans (corestrict_map_apply f j z)
  have hz : φ ∘ₗ j.hom.toLinearMap = 0 := by
    ext z
    have hzero : p (j z) = 0 := by
      rw [← hj z, Subcomodule.subtype_apply]
      exact Comodule.Hom.mem_ker.mp (e.hom z : p.ker).property
    rw [Comodule.matrixCoefficientHom_apply] at hzero
    exact (Comodule.counit_matrixCoefficient (C := D) φ (j z)).symm.trans
      ((congrArg (Coalgebra.counit (R := k) (A := D)) hzero).trans (map_zero _))
  let y : p.ker := ⟨m, Comodule.Hom.mem_ker.mpr hp⟩
  have hy : j (e.inv y) = m := by
    rw [← hj, ← ConcreteCategory.comp_apply, e.inv_hom_id, ConcreteCategory.id_apply]
    exact p.ker.subtype_apply y
  rw [← hy]
  exact (Comodule.matrixCoefficient_map j.hom φ (e.inv y)).trans (by rw [hz]; simp)

/-- **Injectivity criterion, essential-image form.** A coalgebra map is injective exactly when
corestriction on finite comodules is full and its essential image is closed under subobjects. -/
theorem injective_iff_full_and_isClosedUnderSubobjects_essImage (f : C →ₗc[k] D) :
    Function.Injective f ↔ (corestrict.{u, v, w, max u x} f).Full ∧
      (corestrict.{u, v, w, max u x} f).essImage.IsClosedUnderSubobjects := by
  refine ⟨fun hf ↦ ⟨f.full_corestrict_of_injective hf,
    f.isClosedUnderSubobjects_essImage_corestrict hf⟩, fun ⟨_, _⟩ ↦ ?_⟩
  exact f.injective_of_subobject_closed fun X _ i _ ↦ (corestrict f).exists_mono_of_mem_essImage i
    ((corestrict f).essImage.prop_of_mono i ((corestrict f).obj_mem_essImage X))

/-- **Injectivity criterion for coalgebra maps.** Corestriction is full and lifts
every subobject over its ambient object exactly for injective coalgebra maps. -/
theorem injective_iff_full_and_subobject_closed (f : C →ₗc[k] D) :
    Function.Injective f ↔ (corestrict.{u, v, w, max u x} f).Full ∧
      ∀ (X : FGComoduleCat.{u, v, max u x} k C) (Y : FGComoduleCat.{u, w, max u x} k D)
        (i : Y ⟶ (corestrict f).obj X), Mono i →
          ∃ (Z : FGComoduleCat.{u, v, max u x} k C) (j : Z ⟶ X) (_ : Mono j)
            (e : (corestrict f).obj Z ≅ Y), e.hom ≫ i = (corestrict f).map j := by
  refine ⟨fun hf ↦ ?_, fun h ↦ f.injective_of_subobject_closed h.2⟩
  obtain ⟨_, _⟩ := (injective_iff_full_and_isClosedUnderSubobjects_essImage.{u, v, w, x} f).1 hf
  exact ⟨inferInstance, fun X _ i _ ↦ (corestrict f).exists_mono_of_mem_essImage i
    ((corestrict f).essImage.prop_of_mono i ((corestrict f).obj_mem_essImage X))⟩

/-- A coalgebra map is bijective exactly when corestriction on finite comodules is
an equivalence of categories. -/
theorem bijective_iff_corestrict_isEquivalence (f : C →ₗc[k] D) :
    Function.Bijective f ↔ (corestrict.{u, v, w, max u x} f).IsEquivalence := by
  let F := corestrict.{u, v, w, max u x} f
  constructor
  · rintro ⟨hi, hs⟩
    have : F.Full := f.full_corestrict_of_injective hi
    have : F.EssSurj := ⟨fun M ↦ (f.essImage_corestrict_iff hi M).2 (by
      rw [LinearMap.range_eq_top.mpr hs]
      exact le_top)⟩
    exact { }
  · intro h
    constructor
    · apply injective_of_subobject_closed.{u, v, w, x} f
      exact fun _ Y i _ ↦ F.exists_mono_of_mem_essImage i (Functor.EssSurj.mem_essImage F Y)
    · apply surjective_of_forall_exists_mono_epi.{u, v, w, x} f
      intro M
      exact ⟨F.objPreimage M, M, (F.objObjPreimageIso M).inv, 𝟙 M,
        inferInstance, inferInstance⟩

end CoalgHom
