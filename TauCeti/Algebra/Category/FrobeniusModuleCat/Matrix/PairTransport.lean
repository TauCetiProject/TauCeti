/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Codiscrete
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Reversal.Basic
import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Bitorsor
import TauCeti.Data.Matrix.Basic

/-!
# Pair-groupoid transport from a trivialized family of difference systems

Given a family of matrix difference systems `A : S → GL (Fin n) R` over a ring endomorphism `σ`
and a trivialization `B : S → GL (Fin n) R` normalized at a base point `s₀` (`B s₀ = 1`) solving
`A(s) * B(s) = σ(B(s)) * A(s₀)`, the matrices `B s' / B s` define a
functor from the pair groupoid `Codiscrete S` to `MatrixDifferenceSystem σ`
(`IsPairTrivialized.toFunctor`).

This file establishes the compatibility of
`IsPairTrivialized` and its functor with changing the base point, pulling back along a map of
parameter types, time-dependent gauge transformations, and spatial reversal
`A(s) ↦ σ⁻¹(A s)⁻¹`.

The functor is constant at the base system `A s₀` with objects transported along the gauge
isomorphisms `B s`. The gauge at `s₀` induces `IsPairTrivialized.gaugeNatIso`. The corresponding
construction for monoid actions is in `Matrix.TimeTransport`.
-/

public section

noncomputable section

open CategoryTheory Matrix

universe u

namespace TauCeti.MatrixDifferenceSystem

variable {R : Type u} [Semiring R]

section Trivialized

variable {S S' : Type*} {n : ℕ}

/-- A matrix family `B` algebraically trivializes a difference system family `A` at base point
`s₀` when `B s₀ = 1` and `A(s) * B(s) = σ(B(s)) * A(s₀)` for all `s`.
Regularity of the families is imposed separately. -/
structure IsPairTrivialized (σ : R →+* R) (A B : S → GL (Fin n) R) (s₀ : S) : Prop where
  /-- Normalization at the base point. -/
  init : B s₀ = 1
  /-- Horizontal intertwining equation relating `A s` to `A s₀`. -/
  horizontal : ∀ s, (A s).val * (B s).val = (B s).val.map σ * (A s₀).val

/-- The transport matrix `B s' / B s` satisfies the horizontal equation from `A s` to
`A s'`. -/
theorem IsPairTrivialized.horizontal_div {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (s' s : S) :
    (B s' / B s).val.map σ * (A s).val = (A s').val * (B s' / B s).val := by
  simpa only [div_eq_mul_inv, Units.val_mul] using
    Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq σ
      (Matrix.map_inv_mul_eq_mul_inv σ (h.horizontal s).symm) (h.horizontal s').symm

private def IsPairTrivialized.toFunctorObjIso {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀) (a : Codiscrete S) :
    (⟨n, A s₀⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, A a.as⟩ :=
  horizontalIsosEquivIso (A s₀) (A a.as)
    ⟨B a.as, mem_horizontalIsos.mpr (h.horizontal a.as).symm⟩

/-- The functor from the pair groupoid `Codiscrete S` to `MatrixDifferenceSystem σ` defined by a
trivialized family. -/
def IsPairTrivialized.toFunctor {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) : Codiscrete S ⥤ MatrixDifferenceSystem σ :=
  ((Functor.const (Codiscrete S)).obj (⟨n, A s₀⟩ : MatrixDifferenceSystem σ)).copyObj
    (fun a ↦ ⟨n, A a.as⟩) h.toFunctorObjIso

private def IsPairTrivialized.toFunctorIso {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀) :
    (Functor.const (Codiscrete S)).obj (⟨n, A s₀⟩ : MatrixDifferenceSystem σ) ≅ h.toFunctor :=
  ((Functor.const (Codiscrete S)).obj (⟨n, A s₀⟩ : MatrixDifferenceSystem σ)).isoCopyObj
    (fun a ↦ ⟨n, A a.as⟩) h.toFunctorObjIso

/-- The object image of `IsPairTrivialized.toFunctor`. -/
@[simp]
theorem IsPairTrivialized.toFunctor_obj {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (a : Codiscrete S) :
    h.toFunctor.obj a = ⟨n, A a.as⟩ :=
  (rfl)

/-- The matrix of a morphism under `IsPairTrivialized.toFunctor` is `B b.as / B a.as`. -/
private theorem IsPairTrivialized.toFunctor_map_val {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) {a b : Codiscrete S} (f : a ⟶ b) :
    (h.toFunctor.map f).val = (B b.as / B a.as).val := by
  have hmap : h.toFunctor.map f =
      (h.toFunctorObjIso a).inv ≫ 𝟙 _ ≫ (h.toFunctorObjIso b).hom := by
    simp only [toFunctor, Functor.copyObj, Functor.const_obj_map]
  rw [hmap]
  simp only [Category.id_comp, comp_val, toFunctorObjIso, horizontalIsosEquivIso_hom_val,
    horizontalIsosEquivIso_inv_val,
    div_eq_mul_inv, Units.val_mul]
  -- The source and target of the copied arrow both have size `n`.
  rfl

/-- After identifying the endpoints, the arrow `a ⟶ b` has matrix `B b.as / B a.as`. -/
@[simp↓] theorem IsPairTrivialized.eqToHom_comp_toFunctor_map_comp_eqToHom_val
    {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    {a b : Codiscrete S} (f : a ⟶ b) :
    (eqToHom (h.toFunctor_obj a).symm ≫ h.toFunctor.map f ≫ eqToHom (h.toFunctor_obj b)).val =
      (B b.as / B a.as).val := by
  -- Both functor objects reduce via `copyObj` to the systems ⟨n, A a.as⟩ and ⟨n, A b.as⟩.
  exact (eqToHom_comp_comp_eqToHom_val (h.toFunctor_obj a).symm (h.toFunctor.map f)
    (h.toFunctor_obj b)).trans (h.toFunctor_map_val f)

/-- Re-normalizing the trivialization at a new base point `s₁` preserves `IsPairTrivialized`. -/
theorem IsPairTrivialized.changeBasePoint {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (s₁ : S) :
    IsPairTrivialized σ A (fun s ↦ B s / B s₁) s₁ where
  init := div_self' (B s₁)
  horizontal s := by
    have ht := h.horizontal_div s s₁
    exact ht.symm

/-- Changing the base point produces the exact same pair-groupoid functor. -/
theorem IsPairTrivialized.toFunctor_changeBasePoint {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (s₁ : S) :
    (h.changeBasePoint s₁).toFunctor = h.toFunctor := by
  refine functor_ext_of_eqToHom_comp_map_comp_eqToHom_val
    (h.changeBasePoint s₁).toFunctor_obj h.toFunctor_obj fun {_ _} f ↦ ?_
  simp only [eqToHom_comp_toFunctor_map_comp_eqToHom_val, div_div_div_cancel_right]

/-- Pulling back a trivialized family along a map sending `u₀` to `s₀` yields a trivialized
family at `u₀`. -/
theorem IsPairTrivialized.comp {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (φ : S' → S) {u₀ : S'} (hφ : φ u₀ = s₀) :
    IsPairTrivialized σ (A ∘ φ) (B ∘ φ) u₀ where
  init := by simpa [hφ] using h.init
  horizontal u := by simpa [hφ] using h.horizontal (φ u)

/-- Pulling back along `φ` corresponds to precomposing `toFunctor` with the induced functor on
`Codiscrete` groupoids. -/
theorem IsPairTrivialized.toFunctor_comp {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (φ : S' → S) {u₀ : S'} (hφ : φ u₀ = s₀) :
    Codiscrete.functorOfFun φ ⋙ h.toFunctor = (h.comp φ hφ).toFunctor := by
  have hobj (a : Codiscrete S') :
      (Codiscrete.functorOfFun φ ⋙ h.toFunctor).obj a = (h.comp φ hφ).toFunctor.obj a := by
    simp only [Functor.comp_obj, Codiscrete.functorOfFun_obj, toFunctor_obj, Function.comp_apply]
  refine functor_ext hobj fun {a b} f ↦ ?_
  simp only [Functor.comp_map, toFunctor_map_val, Codiscrete.functorOfFun_obj, Function.comp_apply]
  -- Both matrices have size `n × n` after unfolding the pulled-back systems.
  rfl

/-- A time-dependent gauge transformation `G` sends a trivialized family `(A, B)` to
`(gaugeFamily σ G A, fun s ↦ G s * B s * (G s₀)⁻¹)`. -/
theorem IsPairTrivialized.gauge {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) :
    IsPairTrivialized σ (gaugeFamily σ G A) (fun s ↦ G s * B s * (G s₀)⁻¹) s₀ where
  init := by simp [h.init]
  horizontal s := by
    simpa only [Units.val_mul] using (gaugeFamily_horizontal σ G A (h.horizontal s).symm).symm

/-- Natural isomorphism `h.toFunctor ≅ (h.gauge G).toFunctor` induced by a time-dependent gauge. -/
def IsPairTrivialized.gaugeNatIso {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) :
    h.toFunctor ≅ (h.gauge G).toFunctor :=
  h.toFunctorIso.symm ≪≫ (Functor.const (Codiscrete S)).mapIso (gaugeFamilyIso σ G A s₀) ≪≫
    (h.gauge G).toFunctorIso

/-- The forward component of `IsPairTrivialized.gaugeNatIso` at `a` is `G a.as`. -/
private theorem IsPairTrivialized.gaugeNatIso_hom_app_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).hom.app a).val = (G a.as).val := by
  have happ : (h.gaugeNatIso G).hom.app a =
      (h.toFunctorObjIso a).inv ≫ (gaugeFamilyIso σ G A s₀).hom ≫
        ((h.gauge G).toFunctorObjIso a).hom := by
    unfold gaugeNatIso
    rw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
    rw [Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom, Functor.const_map_app]
    rw [toFunctorIso, toFunctorIso, Functor.isoCopyObj_hom_app, Functor.isoCopyObj_inv_app]
    -- The copied functors' object images reduce to the corresponding rank-`n` systems.
    rfl
  rw [happ]
  simp only [comp_val, toFunctorObjIso, horizontalIsosEquivIso_inv_val, gaugeFamilyIso_hom_val,
    horizontalIsosEquivIso_hom_val]
  have he : (G a.as * B a.as * (G s₀)⁻¹) * G s₀ * (B a.as)⁻¹ = G a.as := by
    simp [mul_assoc]
  simpa only [Units.val_mul, Matrix.mul_assoc] using! congrArg Units.val he

/-- The inverse component of `IsPairTrivialized.gaugeNatIso` at `a` is `(G a.as)⁻¹`. -/
private theorem IsPairTrivialized.gaugeNatIso_inv_app_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).inv.app a).val = ((G a.as)⁻¹).val := by
  have he := congrArg Subtype.val ((h.gaugeNatIso G).hom_inv_id_app a)
  simp only [comp_val, id_val, gaugeNatIso_hom_app_val] at he
  -- Via `copyObj`, `h.toFunctor.obj a` reduces to ⟨n, A a.as⟩, so the product is indexed by Fin n.
  exact (Units.inv_eq_of_mul_eq_one_left (u := G a.as) he).symm

/-- After identifying the endpoints, the forward component at `a` has matrix `G a.as`. -/
@[simp↓] theorem IsPairTrivialized.eqToHom_comp_gaugeNatIso_hom_app_comp_eqToHom_val
    {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (eqToHom (h.toFunctor_obj a).symm ≫ (h.gaugeNatIso G).hom.app a ≫
      eqToHom ((h.gauge G).toFunctor_obj a)).val = (G a.as).val := by
  -- The source reduces via `copyObj` to ⟨n, A a.as⟩ and the target to its gauged system.
  exact (eqToHom_comp_comp_eqToHom_val (h.toFunctor_obj a).symm ((h.gaugeNatIso G).hom.app a)
    ((h.gauge G).toFunctor_obj a)).trans (h.gaugeNatIso_hom_app_val G a)

/-- After identifying the endpoints, the inverse component at `a` has matrix `(G a.as)⁻¹`. -/
@[simp↓] theorem IsPairTrivialized.eqToHom_comp_gaugeNatIso_inv_app_comp_eqToHom_val
    {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (eqToHom ((h.gauge G).toFunctor_obj a).symm ≫ (h.gaugeNatIso G).inv.app a ≫
      eqToHom (h.toFunctor_obj a)).val = ((G a.as)⁻¹).val := by
  -- The target reduces via `copyObj` to ⟨n, A a.as⟩ and the source to its gauged system.
  exact (eqToHom_comp_comp_eqToHom_val ((h.gauge G).toFunctor_obj a).symm
    ((h.gaugeNatIso G).inv.app a) (h.toFunctor_obj a)).trans (h.gaugeNatIso_inv_app_val G a)

/-- Spatial reversal preserves `IsPairTrivialized` with the exact same trivialization `B`. -/
@[simp] theorem isPairTrivialized_reverseFamily_iff (σ : R ≃+* R)
    (A B : S → GL (Fin n) R) (s₀ : S) :
    IsPairTrivialized (σ.symm : R →+* R) (reverseFamily σ A) B s₀ ↔
      IsPairTrivialized (σ : R →+* R) A B s₀ :=
  ⟨fun h ↦ ⟨h.init, fun s ↦ Eq.symm <|
      (map_symm_mul_reverseMatrix_eq_mul_iff σ (A s₀) (A s) (B s).val).mp
        (by simpa only [reverseFamily_apply, eq_comm] using h.horizontal s)⟩,
   fun h ↦ ⟨h.init, fun s ↦ Eq.symm <| by
      simpa only [reverseFamily_apply] using
        (map_symm_mul_reverseMatrix_eq_mul_iff σ (A s₀) (A s) (B s).val).mpr
          (h.horizontal s).symm⟩⟩

/-- Post-composing `IsPairTrivialized.toFunctor` with spatial reversal recovers the functor of
the reversed family. -/
theorem IsPairTrivialized.toFunctor_reverse (σ : R ≃+* R) {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized (σ : R →+* R) A B s₀) :
    h.toFunctor ⋙ reverse σ = ((isPairTrivialized_reverseFamily_iff σ A B s₀).mpr h).toFunctor := by
  have hobj (a : Codiscrete S) :
      (h.toFunctor ⋙ reverse σ).obj a =
        ((isPairTrivialized_reverseFamily_iff σ A B s₀).mpr h).toFunctor.obj a := by
    simp only [Functor.comp_obj, toFunctor_obj, reverse_obj_eq, reverseFamily_apply]
  refine functor_ext hobj fun {a b} f ↦ ?_
  simp only [Functor.comp_map, reverse_map_val, toFunctor_map_val]
  -- Reversal leaves the matrix size and the trivializing family unchanged.
  rfl

end Trivialized

end TauCeti.MatrixDifferenceSystem
