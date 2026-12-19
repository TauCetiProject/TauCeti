/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.Embedding
public import TauCeti.NumberTheory.ModularForms.FiniteDimensional

/-!
# The holomorphic weight-zero bounded-pole carrier

With pole cutoff zero, every cleared coordinate is a scalar modular form of weight zero and is
therefore constant.  Evaluation identifies the vector-valued carrier with the subspace fixed by
the representation.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti.BoundedPoleFiniteDimensional

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [Finite ι]

/-- The vectors fixed by every element of the representation. -/
def invariantSubmodule (ρ : Representation V) : Submodule ℂ V where
  carrier := {v | ∀ γ, (ρ γ : V →ₗ[ℂ] V) v = v}
  zero_mem' := by intro γ; simp
  add_mem' hx hy := by intro γ; simp [hx γ, hy γ]
  smul_mem' c v hv := by intro γ; simp [hv γ]

omit [Finite ι] in
/-- A holomorphic weight-zero vector-valued form with no cusp poles is constant. -/
theorem boundedPoleSubmodule_eq_const_of_weight_zero (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range]
    (F : boundedPoleSubmodule b ρ 0 0) : F.val = fun _ ↦ F.val UpperHalfPlane.I := by
  funext τ
  apply b.repr.injective
  ext i
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero
    (clearedCoordinateAt b ρ 0 0 0 le_rfl F i)
  have hτ := congrFun hc τ
  have hI := congrFun hc UpperHalfPlane.I
  calc
    b.repr (F.val τ) i = clearedCoordinateAt b ρ 0 0 0 le_rfl F i τ := by
      rw [congrFun (clearedCoordinateAt_coe b ρ 0 0 0 le_rfl F i) τ]
      simp [coordinate]
    _ = clearedCoordinateAt b ρ 0 0 0 le_rfl F i UpperHalfPlane.I := hτ.trans hI.symm
    _ = b.repr (F.val UpperHalfPlane.I) i := by
      rw [congrFun (clearedCoordinateAt_coe b ρ 0 0 0 le_rfl F i) UpperHalfPlane.I]
      simp [coordinate]

omit [Finite ι] in
/-- The value of a holomorphic weight-zero form lies in the invariant subspace. -/
theorem boundedPoleSubmodule_value_mem_invariant (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range]
    (F : boundedPoleSubmodule b ρ 0 0) (τ : ℍ) : F.val τ ∈ invariantSubmodule ρ := by
  intro γ
  have hconst := boundedPoleSubmodule_eq_const_of_weight_zero b ρ F
  have hcov := (mem_boundedPoleSubmodule.mp F.property).1.2
  change ∀ (γ : SL(2, ℤ)) (τ : ℍ), _ at hcov
  have hcovγ := hcov γ τ
  rw [congrFun hconst (γ • τ), congrFun hconst τ] at hcovγ
  rw [congrFun hconst τ]
  simpa using hcovγ.symm

/-- Evaluation of a weight-zero, pole-free form in the invariant subspace. -/
def weightZeroEvaluation (b : Module.Basis ι ℂ V) (ρ : Representation V) [Finite ρ.range] :
    boundedPoleSubmodule b ρ 0 0 →ₗ[ℂ] invariantSubmodule ρ where
  toFun F := ⟨F.val UpperHalfPlane.I,
    boundedPoleSubmodule_value_mem_invariant b ρ F UpperHalfPlane.I⟩
  map_add' F G := by ext; rfl
  map_smul' c F := by ext; rfl

omit [FiniteDimensional ℂ V] [Finite ι] in
/-- Constant functions valued in the invariant subspace belong to the weight-zero carrier. -/
theorem const_mem_boundedPoleSubmodule_weight_zero (b : Module.Basis ι ℂ V)
    (ρ : Representation V) (v : invariantSubmodule ρ) :
    (fun _ : ℍ ↦ (v : V)) ∈ boundedPoleSubmodule b ρ 0 0 := by
  rw [mem_boundedPoleSubmodule]
  refine ⟨⟨mdifferentiable_const, ?_⟩, ?_⟩
  · change IsCovariant ρ 0 (fun _ : ℍ ↦ (v : V))
    intro γ τ
    simpa using (v.property γ).symm
  · change IsUniformlyPoleBounded b ρ 0 0 (fun _ : ℍ ↦ (v : V))
    intro i γ
    rw [scalarAtCusp, TauCeti.ModularForm.SL_slash_zero]
    simpa [coordinate] using hasPoleBound_const (cuspWidth ρ γ : ℝ) 0 (b.repr v i)

omit [Finite ι] in
/-- Evaluation is injective because every form in this carrier is constant. -/
theorem weightZeroEvaluation_injective (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] :
    Function.Injective (weightZeroEvaluation b ρ) := by
  intro F G hFG
  apply Subtype.ext
  funext τ
  rw [congrFun (boundedPoleSubmodule_eq_const_of_weight_zero b ρ F) τ,
    congrFun (boundedPoleSubmodule_eq_const_of_weight_zero b ρ G) τ]
  simpa [weightZeroEvaluation] using congrArg Subtype.val hFG

omit [Finite ι] in
/-- Evaluation is surjective: an invariant vector defines the corresponding constant form. -/
theorem weightZeroEvaluation_surjective (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] :
    Function.Surjective (weightZeroEvaluation b ρ) := by
  intro v
  let F : boundedPoleSubmodule b ρ 0 0 :=
    ⟨fun _ ↦ (v : V), const_mem_boundedPoleSubmodule_weight_zero b ρ v⟩
  exact ⟨F, by ext; rfl⟩

/-- Weight-zero holomorphic bounded-pole forms with cutoff zero are exactly invariant vectors. -/
def weightZeroEquivInvariant (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] :
    boundedPoleSubmodule b ρ 0 0 ≃ₗ[ℂ] invariantSubmodule ρ :=
  LinearEquiv.ofBijective (weightZeroEvaluation b ρ)
    ⟨weightZeroEvaluation_injective b ρ, weightZeroEvaluation_surjective b ρ⟩

/-- For the trivial representation, every vector is invariant. -/
def invariantTrivialEquiv : invariantSubmodule (1 : Representation V) ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (invariantSubmodule (1 : Representation V)).subtype
    ⟨fun _ _ h ↦ Subtype.ext h, fun v ↦ ⟨⟨v, by intro γ; simp⟩, rfl⟩⟩

/-- Pole-free weight-zero forms for the trivial representation are exactly constant vectors. -/
def weightZeroTrivialEquiv (b : Module.Basis ι ℂ V) :
    boundedPoleSubmodule b (1 : Representation V) 0 0 ≃ₗ[ℂ] V :=
  (weightZeroEquivInvariant b 1).trans invariantTrivialEquiv

omit [Finite ι] in
/-- In particular, the trivial pole-free weight-zero carrier has dimension `dim V`. -/
theorem finrank_boundedPoleSubmodule_trivial_zero_zero (b : Module.Basis ι ℂ V) :
    Module.finrank ℂ (boundedPoleSubmodule b (1 : Representation V) 0 0) =
      Module.finrank ℂ V :=
  LinearEquiv.finrank_eq (weightZeroTrivialEquiv b)

end TauCeti.BoundedPoleFiniteDimensional
