/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Codiscrete
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Reversal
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
  suffices Units.map (RingHom.mapMatrix (m := Fin n) σ :
      Matrix _ _ R →* Matrix _ _ R) (B s) * A s₀ * (B s)⁻¹ = A s by
    exact congrArg (MatrixDifferenceSystem.mk n) this
  rw [mul_inv_eq_iff_eq_mul]
  exact Units.ext (h.horizontal s).symm

/-- The functor from the pair groupoid `Codiscrete S` to `MatrixDifferenceSystem σ` defined by a
trivialized family. -/
def IsPairTrivialized.toFunctor {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) : Codiscrete S ⥤ MatrixDifferenceSystem σ where
  obj a := ⟨n, A a.as⟩
  map {a b} _ := homMk (B b.as / B a.as).val (h.horizontal_div _ _)
  map_id a := hom_ext <| by
    rw [homMk_val, id_val, div_self']
    rfl
  map_comp {a b c} _ _ := hom_ext <| by
    rw [comp_val, homMk_val, homMk_val, homMk_val, ← Units.val_mul, div_mul_div_cancel]

/-- The object image of `IsPairTrivialized.toFunctor`. -/
@[simp]
theorem IsPairTrivialized.toFunctor_obj {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (a : Codiscrete S) :
    h.toFunctor.obj a = ⟨n, A a.as⟩ :=
  (rfl)

/-- The matrix of a morphism under `IsPairTrivialized.toFunctor` is `B b.as / B a.as`. -/
@[simp]
private theorem IsPairTrivialized.toFunctor_map_val {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) {a b : Codiscrete S} (f : a ⟶ b) :
    (h.toFunctor.map f).val = (B b.as / B a.as).val := by
  simp only [toFunctor, homMk_val]

/-- The arrow matrix in the coordinates of the original family. -/
theorem IsPairTrivialized.toFunctor_map_matrix {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    {a b : Codiscrete S} (f : a ⟶ b) :
    (eqToHom (h.toFunctor_obj a).symm ≫ h.toFunctor.map f ≫ eqToHom (h.toFunctor_obj b)).val =
      (B b.as / B a.as).val := by
  rw [comp_val, comp_val, toFunctor_map_val]
  change (1 : Matrix (Fin n) (Fin n) R) * (B b.as / B a.as).val * (1 : Matrix (Fin n) (Fin n) R) = _
  rw [Matrix.one_mul, Matrix.mul_one]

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
  refine CategoryTheory.Functor.hext hobj fun a b f ↦ (Subtype.heq_iff_coe_heq ?_ ?_).2 ?_
  · simp only [hobj]
  · have ha := hobj a
    have hb := hobj b
    generalize (Codiscrete.functorOfFun φ ⋙ h.toFunctor).obj a = X at ha ⊢
    generalize (Codiscrete.functorOfFun φ ⋙ h.toFunctor).obj b = Y at hb ⊢
    subst X Y
    rfl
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
    simpa only [Units.val_mul] using (σ.gaugeFamily_horizontal G A (h.horizontal s).symm).symm

/-- Natural isomorphism `h.toFunctor ≅ (h.gauge G).toFunctor` induced by a time-dependent gauge. -/
def IsPairTrivialized.gaugeNatIso {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) :
    h.toFunctor ≅ (h.gauge G).toFunctor :=
  NatIso.ofComponents
    (fun a ↦ gaugeFamilyIso σ G A a.as)
    fun {a b} _ ↦ hom_ext <| by
      rw [comp_val, comp_val, toFunctor_map_val, toFunctor_map_val,
        gaugeFamilyIso_hom_val, gaugeFamilyIso_hom_val]
      have hunit : G b.as * (B b.as / B a.as) =
          (G b.as * B b.as * (G s₀)⁻¹) / (G a.as * B a.as * (G s₀)⁻¹) * G a.as := by
        rw [mul_div_mul_right_eq_div]
        simp [div_eq_mul_inv, mul_assoc]
      -- Both functor objects have size n definitionally.
      simpa only [Units.val_mul] using! congrArg Units.val hunit

/-- The forward component of `IsPairTrivialized.gaugeNatIso` at `a` is `G a.as`. -/
@[simp]
private theorem IsPairTrivialized.gaugeNatIso_hom_app_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).hom.app a).val = (G a.as).val :=
  gaugeFamilyIso_hom_val σ G A a.as

/-- The hom component after identifying the endpoints with the given system families. -/
theorem IsPairTrivialized.gaugeNatIso_hom_app_matrix {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (eqToHom (h.toFunctor_obj a).symm ≫ (h.gaugeNatIso G).hom.app a ≫
      eqToHom ((h.gauge G).toFunctor_obj a)).val = (G a.as).val := by
  rw [comp_val, comp_val, gaugeNatIso_hom_app_val]
  change (1 : Matrix (Fin n) (Fin n) R) * (G a.as).val * (1 : Matrix (Fin n) (Fin n) R) = _
  rw [Matrix.one_mul, Matrix.mul_one]

/-- The inverse component of `IsPairTrivialized.gaugeNatIso` at `a` is `(G a.as)⁻¹`. -/
@[simp]
private theorem IsPairTrivialized.gaugeNatIso_inv_app_val {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).inv.app a).val = ((G a.as)⁻¹).val :=
  gaugeFamilyIso_inv_val σ G A a.as

/-- The inv component after identifying the endpoints with the given system families. -/
theorem IsPairTrivialized.gaugeNatIso_inv_app_matrix {σ : R →+* R}
    {A B : S → GL (Fin n) R} {s₀ : S} (h : IsPairTrivialized σ A B s₀)
    (G : S → GL (Fin n) R) (a : Codiscrete S) :
    (eqToHom ((h.gauge G).toFunctor_obj a).symm ≫ (h.gaugeNatIso G).inv.app a ≫
      eqToHom (h.toFunctor_obj a)).val = ((G a.as)⁻¹).val := by
  rw [comp_val, comp_val, gaugeNatIso_inv_app_val]
  change (1 : Matrix (Fin n) (Fin n) R) * ((G a.as)⁻¹).val * (1 : Matrix (Fin n) (Fin n) R) = _
  rw [Matrix.one_mul, Matrix.mul_one]

/-- Spatial reversal preserves `IsPairTrivialized` with the exact same trivialization `B`. -/
@[simp] theorem _root_.RingEquiv.isPairTrivialized_reverseFamily_iff (σ : R ≃+* R)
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
    h.toFunctor ⋙ reverse σ = ((σ.isPairTrivialized_reverseFamily_iff A B s₀).mpr h).toFunctor := by
  have hobj (a : Codiscrete S) :
      (h.toFunctor ⋙ reverse σ).obj a =
        ((σ.isPairTrivialized_reverseFamily_iff A B s₀).mpr h).toFunctor.obj a := by
    simp only [Functor.comp_obj, toFunctor_obj, reverse_obj_eq, reverseFamily_apply]
  refine CategoryTheory.Functor.hext hobj fun a b f ↦ (Subtype.heq_iff_coe_heq ?_ ?_).2 ?_
  · simp only [hobj]
  · have ha := hobj a
    have hb := hobj b
    generalize (h.toFunctor ⋙ reverse σ).obj a = X at ha ⊢
    generalize (h.toFunctor ⋙ reverse σ).obj b = Y at hb ⊢
    subst X Y
    rfl
  simp only [Functor.comp_map, reverse_map_val, toFunctor_map_val]
  -- Reversal leaves the matrix size and the trivializing family unchanged.
  rfl

end Trivialized

end TauCeti.MatrixDifferenceSystem
