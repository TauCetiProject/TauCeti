/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.TimeTransport

/-!
# Pair-groupoid transport from a trivialized family of difference systems

Given a family of matrix difference systems `A : S → GL (Fin n) R` over a ring endomorphism `σ`
and a trivialization `B : S → GL (Fin n) R` normalized at a base point `s₀` (`B s₀ = 1`) solving
`A(s) * B(s) = σ(B(s)) * A(s₀)`, the matrices `pairTransport B s' s = B s' * (B s)⁻¹` define a
functor from the pair groupoid `Codiscrete S` to `MatrixDifferenceSystem σ`
(`IsPairTrivialized.toFunctor`).

This file establishes the algebraic laws for `pairTransport` and the compatibility of
`IsPairTrivialized` and its functor with changing the base point, pulling back along a map of
parameter types, time-dependent gauge transformations, and spatial reversal
`A(s) ↦ σ⁻¹(A s)⁻¹`.
-/

public section

noncomputable section

open CategoryTheory Matrix

universe u

namespace TauCeti.MatrixDifferenceSystem

variable {R : Type u} [Semiring R]

section PairTransport

variable {S S' : Type*} {n : ℕ}

/-- The pair-groupoid transport matrix `B s' * (B s)⁻¹` associated with a matrix family `B`. -/
def pairTransport (B : S → GL (Fin n) R) (s' s : S) : GL (Fin n) R :=
  B s' * (B s)⁻¹

/-- Definition of `pairTransport`. -/
theorem pairTransport_def (B : S → GL (Fin n) R) (s' s : S) :
    pairTransport B s' s = B s' * (B s)⁻¹ :=
  (rfl)

/-- Transport from a point to itself is the identity matrix. -/
@[simp]
theorem pairTransport_self (B : S → GL (Fin n) R) (s : S) :
    pairTransport B s s = 1 := by
  simp [pairTransport]

/-- Transport matrices satisfy the cocycle law along composable pairs. -/
@[simp]
theorem pairTransport_mul (B : S → GL (Fin n) R) (s'' s' s : S) :
    pairTransport B s'' s' * pairTransport B s' s = pairTransport B s'' s := by
  simp [pairTransport, mul_assoc]

/-- Reversing the endpoints inverts the transport matrix. -/
@[simp]
theorem pairTransport_inv (B : S → GL (Fin n) R) (s' s : S) :
    (pairTransport B s' s)⁻¹ = pairTransport B s s' := by
  simp [pairTransport, _root_.mul_inv_rev]

/-- Right-multiplying the trivialization by a constant invertible matrix leaves `pairTransport`
unchanged. -/
@[simp]
theorem pairTransport_mul_const (B : S → GL (Fin n) R) (C : GL (Fin n) R) (s' s : S) :
    pairTransport (fun t ↦ B t * C) s' s = pairTransport B s' s := by
  simp [pairTransport, mul_assoc]

/-- Pulling back a trivialization commutes with forming `pairTransport`. -/
theorem pairTransport_comp (B : S → GL (Fin n) R) (φ : S' → S) (u' u : S') :
    pairTransport (B ∘ φ) u' u = pairTransport B (φ u') (φ u) :=
  (rfl)

/-- Left-multiplying the trivialization by a time-dependent matrix family conjugates
`pairTransport`. -/
theorem pairTransport_left_mul (G B : S → GL (Fin n) R) (s' s : S) :
    pairTransport (fun t ↦ G t * B t) s' s = G s' * pairTransport B s' s * (G s)⁻¹ := by
  simp [pairTransport, _root_.mul_inv_rev, mul_assoc]

end PairTransport

section Trivialized

variable {S S' : Type*} {n : ℕ}

/-- A matrix family `B` analytically trivializes a difference system family `A` at base point
`s₀` when `B s₀ = 1` and `A(s) * B(s) = σ(B(s)) * A(s₀)` for all `s`. -/
structure IsPairTrivialized (σ : R →+* R) (A B : S → GL (Fin n) R) (s₀ : S) : Prop where
  /-- Normalization at the base point. -/
  init : B s₀ = 1
  /-- Horizontal intertwining equation relating `A s` to `A s₀`. -/
  horizontal : ∀ s, (A s).val * (B s).val = (B s).val.map σ * (A s₀).val

/-- The transport matrix `B s' * (B s)⁻¹` satisfies the horizontal equation from `A s` to
`A s'`. -/
theorem IsPairTrivialized.horizontal_pairTransport {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (s' s : S) :
    (pairTransport B s' s).val.map σ * (A s).val = (A s').val * (pairTransport B s' s).val := by
  have hs := h.horizontal s
  have hs' := h.horizontal s'
  have hinv : (B s)⁻¹.val.map σ * (A s).val = (A s₀).val * (B s)⁻¹.val := by
    have hunit' : (B s)⁻¹.val.map σ * (B s).val.map σ = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    calc (B s)⁻¹.val.map σ * (A s).val
        = (B s)⁻¹.val.map σ * ((A s).val * (B s).val) * (B s)⁻¹.val := by
          simp [Matrix.mul_assoc]
      _ = (B s)⁻¹.val.map σ * ((B s).val.map σ * (A s₀).val) * (B s)⁻¹.val := by rw [hs]
      _ = ((B s)⁻¹.val.map σ * (B s).val.map σ) * (A s₀).val * (B s)⁻¹.val := by
          simp [Matrix.mul_assoc]
      _ = (A s₀).val * (B s)⁻¹.val := by rw [hunit', Matrix.one_mul]
  calc (pairTransport B s' s).val.map σ * (A s).val
      = (B s').val.map σ * ((B s)⁻¹.val.map σ * (A s).val) := by
        rw [pairTransport_def, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
    _ = ((B s').val.map σ * (A s₀).val) * (B s)⁻¹.val := by rw [hinv, Matrix.mul_assoc]
    _ = (A s').val * (pairTransport B s' s).val := by
        rw [← hs', pairTransport_def, Units.val_mul, Matrix.mul_assoc]

/-- The functor from the pair groupoid `Codiscrete S` to `MatrixDifferenceSystem σ` defined by a
trivialized family. Exposed so that `toFunctor.obj a` computes definitionally to `⟨n, A a.as⟩`. -/
@[expose] def IsPairTrivialized.toFunctor {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) : Codiscrete S ⥤ MatrixDifferenceSystem σ where
  obj a := ⟨n, A a.as⟩
  map {a b} _ := homMk (pairTransport B b.as a.as).val (h.horizontal_pairTransport b.as a.as)
  map_id a := hom_ext <| by
    simp only [id_val, homMk_val, pairTransport_self, Units.val_one]
  map_comp {a b c} _ _ := hom_ext <| by
    simp only [comp_val, homMk_val, ← Units.val_mul, pairTransport_mul]

/-- The object image of `IsPairTrivialized.toFunctor`. -/
@[simp]
theorem IsPairTrivialized.toFunctor_obj {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (a : Codiscrete S) :
    h.toFunctor.obj a = ⟨n, A a.as⟩ :=
  (rfl)

/-- The matrix of a morphism under `IsPairTrivialized.toFunctor` is `pairTransport`. -/
@[simp]
theorem IsPairTrivialized.toFunctor_map_val {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) {a b : Codiscrete S} (f : a ⟶ b) :
    (h.toFunctor.map f).val = (pairTransport B b.as a.as).val := by
  simp [IsPairTrivialized.toFunctor]

/-- Re-normalizing the trivialization at a new base point `s₁` preserves `IsPairTrivialized`. -/
theorem IsPairTrivialized.changeBasePoint {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (s₁ : S) :
    IsPairTrivialized σ A (fun s ↦ B s * (B s₁)⁻¹) s₁ where
  init := mul_inv_cancel (B s₁)
  horizontal s := by
    have ht := h.horizontal_pairTransport s s₁
    simpa only [pairTransport_def, eq_comm] using ht

/-- Changing the base point produces the exact same pair-groupoid functor. -/
theorem IsPairTrivialized.toFunctor_changeBasePoint {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (s₁ : S) :
    (h.changeBasePoint s₁).toFunctor = h.toFunctor :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun {_ _} _ ↦ heq_of_eq <| hom_ext <| by
    simp only [toFunctor_map_val, pairTransport_mul_const]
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
    Codiscrete.functor (fun x : Codiscrete S' ↦ φ x.as) ⋙ h.toFunctor = (h.comp φ hφ).toFunctor :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun {_ _} _ ↦ heq_of_eq <| hom_ext <| by
    simp only [Functor.comp_map, toFunctor_map_val]
    rfl

/-- A time-dependent gauge transformation `G` sends a trivialized family `(A, B)` to
`(gaugeFamily σ G A, fun s ↦ G s * B s * (G s₀)⁻¹)`. -/
theorem IsPairTrivialized.gauge {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) :
    IsPairTrivialized σ (gaugeFamily σ G A) (fun s ↦ G s * B s * (G s₀)⁻¹) s₀ where
  init := by simp [h.init]
  horizontal s := by
    have hinv₀ : (G s₀)⁻¹.val * (G s₀).val = 1 := Units.inv_mul (G s₀)
    have hinv₀σ : (G s₀)⁻¹.val.map σ * (G s₀).val.map σ = 1 := by
      rw [← Matrix.map_mul, hinv₀, Matrix.map_one _ (map_zero _) (map_one _)]
    simp only [gaugeFamily_apply, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.mapMatrix_apply, Matrix.map_mul]
    calc (G s).val.map σ * (A s).val * (G s)⁻¹.val * ((G s).val * (B s).val * (G s₀)⁻¹.val)
        = (G s).val.map σ * (A s).val * ((G s)⁻¹.val * (G s).val) * (B s).val * (G s₀)⁻¹.val := by
          simp [Matrix.mul_assoc]
      _ = (G s).val.map σ * ((A s).val * (B s).val) * (G s₀)⁻¹.val := by
          rw [Units.inv_mul, Matrix.mul_one]
          simp [Matrix.mul_assoc]
      _ = (G s).val.map σ * (B s).val.map σ * (A s₀).val * (G s₀)⁻¹.val := by
          rw [h.horizontal s]
          simp [Matrix.mul_assoc]
      _ = (G s).val.map σ * (B s).val.map σ * ((G s₀)⁻¹.val.map σ * (G s₀).val.map σ) *
            (A s₀).val * (G s₀)⁻¹.val := by
          rw [hinv₀σ, Matrix.mul_one]
      _ = (G s).val.map σ * (B s).val.map σ * (G s₀)⁻¹.val.map σ *
            ((G s₀).val.map σ * (A s₀).val * (G s₀)⁻¹.val) := by
          simp [Matrix.mul_assoc]

private def gaugeObjIso {σ : R →+* R} {n : ℕ} (A₁ A₂ g : GL (Fin n) R)
    (hg : A₂.val = g.val.map σ * A₁.val * g⁻¹.val) :
    (⟨n, A₁⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, A₂⟩ where
  hom := homMk g.val (by simp [hg, Matrix.mul_assoc])
  inv := homMk g⁻¹.val (by
    have hinvσ : g⁻¹.val.map σ * g.val.map σ = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hg]
    calc g⁻¹.val.map σ * (g.val.map σ * A₁.val * g⁻¹.val)
        = (g⁻¹.val.map σ * g.val.map σ) * A₁.val * g⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = A₁.val * g⁻¹.val := by rw [hinvσ, Matrix.one_mul])
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

private lemma gaugeObjIso_hom_val {σ : R →+* R} {n : ℕ} (A₁ A₂ g : GL (Fin n) R)
    {hg : A₂.val = g.val.map σ * A₁.val * g⁻¹.val} :
    (gaugeObjIso (σ := σ) A₁ A₂ g hg).hom.val = g.val := homMk_val _ _

private lemma gaugeObjIso_inv_val {σ : R →+* R} {n : ℕ} (A₁ A₂ g : GL (Fin n) R)
    {hg : A₂.val = g.val.map σ * A₁.val * g⁻¹.val} :
    (gaugeObjIso (σ := σ) A₁ A₂ g hg).inv.val = g⁻¹.val := homMk_val _ _

/-- Natural isomorphism `h.toFunctor ≅ (h.gauge G).toFunctor` induced by a time-dependent gauge. -/
def IsPairTrivialized.gaugeNatIso {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) :
    h.toFunctor ≅ (h.gauge G).toFunctor :=
  NatIso.ofComponents
    (fun a ↦ gaugeObjIso (A a.as) (gaugeFamily σ G A a.as) (G a.as) (by
      simp [gaugeFamily_apply]))
    fun {a b} _ ↦ hom_ext <| by
      rw [comp_val, comp_val, toFunctor_map_val, toFunctor_map_val,
        gaugeObjIso_hom_val, gaugeObjIso_hom_val]
      have hunit : G b.as * pairTransport B b.as a.as =
          pairTransport (fun s ↦ G s * B s * (G s₀)⁻¹) b.as a.as * G a.as := by
        rw [pairTransport_mul_const, pairTransport_left_mul, mul_assoc, inv_mul_cancel, mul_one]
      exact congrArg Units.val hunit

/-- The forward component of `IsPairTrivialized.gaugeNatIso` at `a` is `G a.as`. -/
@[simp]
theorem IsPairTrivialized.gaugeNatIso_hom_app_val {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).hom.app a).val = (G a.as).val :=
  gaugeObjIso_hom_val _ _ _ (hg := by simp [gaugeFamily_apply])

/-- The inverse component of `IsPairTrivialized.gaugeNatIso` at `a` is `(G a.as)⁻¹`. -/
@[simp]
theorem IsPairTrivialized.gaugeNatIso_inv_app_val {σ : R →+* R} {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized σ A B s₀) (G : S → GL (Fin n) R) (a : Codiscrete S) :
    ((h.gaugeNatIso G).inv.app a).val = ((G a.as)⁻¹).val :=
  gaugeObjIso_inv_val _ _ _ (hg := by simp [gaugeFamily_apply])

/-- Spatial reversal preserves `IsPairTrivialized` with the exact same trivialization `B`. -/
theorem isPairTrivialized_reverseFamily_iff (σ : R ≃+* R) (A B : S → GL (Fin n) R) (s₀ : S) :
    IsPairTrivialized (σ.symm : R →+* R) (reverseFamily σ A) B s₀ ↔
      IsPairTrivialized (σ : R →+* R) A B s₀ :=
  ⟨fun h ↦ ⟨h.init, fun s ↦ Eq.symm <|
      (map_symm_mul_reverseMatrix_eq_mul_iff σ (A s₀) (A s) (B s).val).mp
        (by simpa only [reverseFamily_apply, eq_comm] using h.horizontal s)⟩,
   fun h ↦ ⟨h.init, fun s ↦ Eq.symm <| by
      simpa only [reverseFamily_apply] using
        (map_symm_mul_reverseMatrix_eq_mul_iff σ (A s₀) (A s) (B s).val).mpr
          (h.horizontal s).symm⟩⟩

private theorem hom_heq_of_val_heq {σ : R →+* R} {X₁ X₂ Y₁ Y₂ : MatrixDifferenceSystem σ}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (hv : f.val ≍ g.val) : f ≍ g := by
  subst hX
  subst hY
  exact heq_of_eq (hom_ext (eq_of_heq hv))

/-- Post-composing `IsPairTrivialized.toFunctor` with spatial reversal recovers the functor of
the reversed family. -/
theorem IsPairTrivialized.toFunctor_reverse (σ : R ≃+* R) {A B : S → GL (Fin n) R} {s₀ : S}
    (h : IsPairTrivialized (σ : R →+* R) A B s₀) :
    h.toFunctor ⋙ reverse σ = ((isPairTrivialized_reverseFamily_iff σ A B s₀).mpr h).toFunctor :=
  CategoryTheory.Functor.hext
    (fun a ↦ by simp only [Functor.comp_obj, toFunctor_obj, reverse_obj_eq, reverseFamily_apply])
    fun {_ _} f ↦ hom_heq_of_val_heq
      (by simp only [Functor.comp_obj, toFunctor_obj, reverse_obj_eq, reverseFamily_apply])
      (by simp only [Functor.comp_obj, toFunctor_obj, reverse_obj_eq, reverseFamily_apply])
      (by simp only [Functor.comp_map, reverse_map_val, toFunctor_map_val]; rfl)

end Trivialized

end TauCeti.MatrixDifferenceSystem
