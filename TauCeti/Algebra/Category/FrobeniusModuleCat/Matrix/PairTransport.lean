/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Codiscrete
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Reversal.Basic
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

The functor, gauge and reversal constructions adapt `IsTimeTransport.toFunctor`,
`IsTimeTransport.gauge`, `IsTimeTransport.gaugeNatIso` and `IsTimeTransport.toFunctor_reverse`
from `Matrix.TimeTransport` to the pair groupoid, where every pair has a unique arrow.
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

/-- The trivialization gauges the base system to the system at each point. -/
theorem IsPairTrivialized.gauge_eq {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (s : S) :
    (⟨n, A s₀⟩ : MatrixDifferenceSystem σ).gauge (B s) = ⟨n, A s⟩ := by
  refine MatrixDifferenceSystem.ext (gauge_size _ _) (heq_of_eq ?_)
  rw [gauge_matrix]
  -- Use the stated common rank before rewriting the multiplication of units.
  change Units.map (RingHom.mapMatrix (m := Fin n) σ : Matrix _ _ R →* Matrix _ _ R)
    (B s) * A s₀ * (B s)⁻¹ = A s
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply] using
    (h.horizontal s).symm

/-- The functor from the pair groupoid `Codiscrete S` to `MatrixDifferenceSystem σ` defined by a
trivialized family. -/
def IsPairTrivialized.toFunctor {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) : Codiscrete S ⥤ MatrixDifferenceSystem σ :=
  ((Functor.const (Codiscrete S)).obj (⟨n, A s₀⟩ : MatrixDifferenceSystem σ)).copyObj
    (fun a ↦ ⟨n, A a.as⟩)
    (fun a ↦ (⟨n, A s₀⟩ : MatrixDifferenceSystem σ).gaugeIso (B a.as) ≪≫
      eqToIso (h.gauge_eq a.as))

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
  let ia := (⟨n, A s₀⟩ : MatrixDifferenceSystem σ).gaugeIso (B a.as)
  let ib := (⟨n, A s₀⟩ : MatrixDifferenceSystem σ).gaugeIso (B b.as)
  simp only [toFunctor, Functor.copyObj, Functor.const_obj_map]
  -- The identity of the constant functor is at the base system.
  change ((ia ≪≫ eqToIso (h.gauge_eq a.as)).inv ≫ 𝟙 _ ≫
    (ib ≪≫ eqToIso (h.gauge_eq b.as)).hom).val = _
  simp only [Category.id_comp, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
    Category.assoc]
  rw [← Category.assoc ia.inv ib.hom]
  refine (eqToHom_comp_comp_eqToHom_val (h.gauge_eq a.as).symm (ia.inv ≫ ib.hom)
    (h.gauge_eq b.as)).trans ?_
  refine (comp_val ia.inv ib.hom).trans ?_
  -- Gauging preserves the rank of the base system.
  simpa only [div_eq_mul_inv, Units.val_mul] using!
    congrArg₂ (· * ·) (gaugeIso_hom_val ⟨n, A s₀⟩ (B b.as))
      (gaugeIso_inv_val ⟨n, A s₀⟩ (B a.as))

/-- The arrow matrix in the coordinates of the original family. -/
@[simp↓] theorem IsPairTrivialized.eqToHom_comp_toFunctor_map_comp_eqToHom_val
    {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    {a b : Codiscrete S} (f : a ⟶ b) :
    (eqToHom (h.toFunctor_obj a).symm ≫ h.toFunctor.map f ≫ eqToHom (h.toFunctor_obj b)).val =
      (B b.as / B a.as).val := by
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
    (h.changeBasePoint s₁).toFunctor = h.toFunctor :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun {_ _} _ ↦ heq_of_eq <| hom_ext <| by
    simp only [toFunctor_map_val, div_div_div_cancel_right]
    -- Evaluating the functors on objects gives the common matrix size `n`.
    rfl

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

private def IsPairTrivialized.gaugeComponent {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    h.toFunctor.obj a ≅ (h.gauge G).toFunctor.obj a :=
  eqToIso (h.toFunctor_obj a) ≪≫ gaugeFamilyIso σ G A a.as ≪≫
    eqToIso ((h.gauge G).toFunctor_obj a).symm

private theorem IsPairTrivialized.gaugeComponent_hom_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (h.gaugeComponent G a).hom.val = (G a.as).val := by
  simp only [gaugeComponent, Iso.trans_hom, eqToIso.hom]
  exact (eqToHom_comp_comp_eqToHom_val _ _ _).trans (gaugeFamilyIso_hom_val σ G A a.as)

private theorem IsPairTrivialized.gaugeComponent_inv_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (h.gaugeComponent G a).inv.val = ((G a.as)⁻¹).val := by
  simp only [gaugeComponent, Iso.trans_inv, eqToIso.inv, Category.assoc]
  exact (eqToHom_comp_comp_eqToHom_val _ _ _).trans (gaugeFamilyIso_inv_val σ G A a.as)

/-- Natural isomorphism `h.toFunctor ≅ (h.gauge G).toFunctor` induced by a time-dependent gauge. -/
def IsPairTrivialized.gaugeNatIso {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) :
    h.toFunctor ≅ (h.gauge G).toFunctor :=
  NatIso.ofComponents (h.gaugeComponent G) fun {a b} _ ↦ hom_ext <| by
      simp only [comp_val, toFunctor_map_val, gaugeComponent_hom_val]
      have hunit : G b.as * (B b.as / B a.as) =
          (G b.as * B b.as * (G s₀)⁻¹) / (G a.as * B a.as * (G s₀)⁻¹) * G a.as := by
        rw [mul_div_mul_right_eq_div]
        simp [div_eq_mul_inv, mul_assoc]
      -- Both functor objects have size n definitionally.
      simpa only [Units.val_mul] using! congrArg Units.val hunit

/-- The forward component of `IsPairTrivialized.gaugeNatIso` at `a` is `G a.as`. -/
private theorem IsPairTrivialized.gaugeNatIso_hom_app_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).hom.app a).val = (G a.as).val := by
  simpa only [gaugeNatIso, NatIso.ofComponents_hom_app] using h.gaugeComponent_hom_val G a

/-- The inverse component of `IsPairTrivialized.gaugeNatIso` at `a` is `(G a.as)⁻¹`. -/
private theorem IsPairTrivialized.gaugeNatIso_inv_app_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).inv.app a).val = ((G a.as)⁻¹).val := by
  simpa only [gaugeNatIso, NatIso.ofComponents_inv_app] using h.gaugeComponent_inv_val G a

/-- The hom component after identifying the endpoints with the given system families. -/
@[simp↓] theorem IsPairTrivialized.eqToHom_comp_gaugeNatIso_hom_app_comp_eqToHom_val
    {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (eqToHom (h.toFunctor_obj a).symm ≫ (h.gaugeNatIso G).hom.app a ≫
      eqToHom ((h.gauge G).toFunctor_obj a)).val = (G a.as).val := by
  exact (eqToHom_comp_comp_eqToHom_val (h.toFunctor_obj a).symm ((h.gaugeNatIso G).hom.app a)
    ((h.gauge G).toFunctor_obj a)).trans (h.gaugeNatIso_hom_app_val G a)

/-- The inv component after identifying the endpoints with the given system families. -/
@[simp↓] theorem IsPairTrivialized.eqToHom_comp_gaugeNatIso_inv_app_comp_eqToHom_val
    {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (eqToHom ((h.gauge G).toFunctor_obj a).symm ≫ (h.gaugeNatIso G).inv.app a ≫
      eqToHom (h.toFunctor_obj a)).val = ((G a.as)⁻¹).val := by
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
