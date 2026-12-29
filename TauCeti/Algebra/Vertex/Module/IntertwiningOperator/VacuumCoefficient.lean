/-
Copyright (c) 2026 The Tau Ceti contributors and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Module.IntertwiningOperator
public import TauCeti.Algebra.Vertex.Module.Pullback

/-!
# Vacuum coefficients of adjoint-input intertwining operators

The coefficient at index −1 identifies these operators with the linear subspace
of maps intertwining all state modes. The inverse postcomposes the actual module
field. The identification respects both module variables and restriction along
surjective state morphisms.

The vacuum argument follows Fedor K. Popov and Leonardo Rastelli's Lean_VOA,
particularly `FusionProductBasic.lean` and `FusionUnit.lean` at
72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1 (Apache 2.0, source aided by Claude).
Huang–Lepowsky–Zhang VIII, Section 12, uses this module field as the left-unit
intertwiner.
-/

public section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

namespace IntertwiningOperator

variable {K V M N M' N' : Type*} [Field K] [CharZero K] [AddCommGroup V] [HasUniqueDiv V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
  {A : VertexOperatorAlgebraAxioms K V}
  {B : A.WeakModule M} {C : A.WeakModule N} {B' : A.WeakModule M'} {C' : A.WeakModule N'}

/-- Postcompose the source module field by an all-mode module morphism. -/
noncomputable def ofVacuumModeHom (f : Hom B C) : IntertwiningOperator A.adjointWeakModule B C :=
  B.toIntertwiningOperator.map (Hom.id _) (Hom.id _) f

/-- Evaluation of the postcomposed module field recovers the given morphism. -/
@[simp] theorem vacuumModeHom_ofVacuumModeHom (f : Hom B C) :
    (ofVacuumModeHom f).vacuumModeHom = f := by
  apply Hom.ext
  intro x
  simp [ofVacuumModeHom]

/-- The original intertwiner is the module field postcomposed with its vacuum coefficient. -/
@[simp] theorem ofVacuumModeHom_vacuumModeHom (Y : IntertwiningOperator A.adjointWeakModule B C) :
    ofVacuumModeHom Y.vacuumModeHom = Y :=
  vacuumModeHom_injective (vacuumModeHom_ofVacuumModeHom _)

/-- The linear map taking the vacuum coefficient at index −1. -/
def vacuumCoefficient : IntertwiningOperator A.adjointWeakModule B C →ₗ[K] (M →ₗ[K] N) where
  toFun Y := Y.vacuumModeHom.toLinearMap
  map_add' Y Z := by simp
  map_smul' c Y := by simp

/-- Vacuum evaluation determines the full adjoint-input intertwiner. -/
theorem vacuumCoefficient_injective :
    Function.Injective (vacuumCoefficient : IntertwiningOperator A.adjointWeakModule B C →ₗ[K]
      (M →ₗ[K] N)) := fun _ _ h =>
  vacuumModeHom_injective (Hom.toLinearMap_injective h)

/-- A map is a vacuum coefficient exactly when it commutes with each mode of each state. -/
theorem mem_range_vacuumCoefficient_iff (f : M →ₗ[K] N) :
    f ∈ (vacuumCoefficient (A := A) (B := B) (C := C)).range ↔
      ∀ a n x, f (((B.field a)[[n]]) x) = ((C.field a)[[n]]) (f x) := by
  constructor
  · rintro ⟨Y, rfl⟩
    exact Y.vacuumModeHom.map_ncoeff_field_apply
  · intro h
    let g : Hom B C := ⟨f, h⟩
    exact ⟨ofVacuumModeHom g, congrArg Hom.toLinearMap (vacuumModeHom_ofVacuumModeHom g)⟩

/-- The actual range of evaluation consists of the underlying maps of the native bundled
all-mode morphisms. Both directions preserve the underlying linear map. -/
def vacuumCoefficientRangeEquivHom :
    (vacuumCoefficient (A := A) (B := B) (C := C)).range ≃ Hom B C where
  toFun f := ⟨f.val, (mem_range_vacuumCoefficient_iff f.val).1 f.property⟩
  invFun f := ⟨f.toLinearMap,
    (mem_range_vacuumCoefficient_iff f.toLinearMap).2 f.map_ncoeff_field_apply⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Hom.toLinearMap_injective rfl

/-- Bundling a map from the range preserves its underlying map. -/
@[simp]
theorem toLinearMap_vacuumCoefficientRangeEquivHom
    (f : (vacuumCoefficient (A := A) (B := B) (C := C)).range) :
    (vacuumCoefficientRangeEquivHom f).toLinearMap = f.val := by
  unfold vacuumCoefficientRangeEquivHom
  rfl

/-- The canonical linear equivalence with the subspace of all mode-preserving maps. -/
noncomputable def vacuumCoefficientLinearEquiv :
    IntertwiningOperator A.adjointWeakModule B C ≃ₗ[K]
      (vacuumCoefficient (A := A) (B := B) (C := C)).range :=
  LinearEquiv.ofInjective vacuumCoefficient vacuumCoefficient_injective

/-- The forward map of the linear equivalence is actual evaluation at the vacuum. -/
@[simp] theorem vacuumCoefficientLinearEquiv_apply
    (Y : IntertwiningOperator A.adjointWeakModule B C) :
    (vacuumCoefficientLinearEquiv Y : M →ₗ[K] N) = Y.vacuumModeHom.toLinearMap := by
  rw [vacuumCoefficientLinearEquiv, LinearEquiv.ofInjective_apply]
  rfl

/-- The inverse of the linear equivalence applies the native all-mode map to the module field. -/
theorem vacuumCoefficientLinearEquiv_symm_apply (f : Hom B C) :
    vacuumCoefficientLinearEquiv.symm
      ⟨f.toLinearMap, (mem_range_vacuumCoefficient_iff f.toLinearMap).2
        f.map_ncoeff_field_apply⟩ = ofVacuumModeHom f := by
  apply vacuumCoefficientLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [vacuumCoefficientLinearEquiv_apply, vacuumModeHom_ofVacuumModeHom]

/-- Vacuum evaluation as an equivalence with native bundled all-mode maps. -/
noncomputable def vacuumModeEquiv : IntertwiningOperator A.adjointWeakModule B C ≃ Hom B C where
  toFun := vacuumModeHom
  invFun := ofVacuumModeHom
  left_inv := ofVacuumModeHom_vacuumModeHom
  right_inv := vacuumModeHom_ofVacuumModeHom

/-- Bundled evaluation agrees with the linear range comparison followed by bundling. -/
theorem vacuumCoefficientRangeEquivHom_apply_vacuumCoefficientLinearEquiv
    (Y : IntertwiningOperator A.adjointWeakModule B C) :
    vacuumCoefficientRangeEquivHom (vacuumCoefficientLinearEquiv Y) = Y.vacuumModeHom := by
  apply Hom.toLinearMap_injective
  rw [toLinearMap_vacuumCoefficientRangeEquivHom, vacuumCoefficientLinearEquiv_apply]

/-- The inverse at an integer index is postcomposition of the corresponding module mode. -/
@[simp] theorem ofVacuumModeHom_mode_intCast (f : Hom B C) (n : ℤ) (u : V) (x : M) :
    (ofVacuumModeHom f).mode (n : K) u x = f (((B.field u)[[n]]) x) := by
  simp only [ofVacuumModeHom, mode_map_apply, Hom.id_apply, toIntertwiningOperator_mode_intCast]

/-- The inverse vanishes at indices outside the integer casts. -/
theorem ofVacuumModeHom_mode_eq_zero (f : Hom B C) {r : K} (hr : ¬ ∃ n : ℤ, (n : K) = r) :
    (ofVacuumModeHom f).mode r = 0 := by
  ext u x
  simp [ofVacuumModeHom, B.toIntertwiningOperator_mode_eq_zero hr]

/-- Evaluation respects precomposition in the module input and postcomposition in the output. -/
@[simp] theorem vacuumModeHom_map (Y : IntertwiningOperator A.adjointWeakModule B C)
    (g : Hom B' B) (h : Hom C C') :
    (Y.map (Hom.id _) g h).vacuumModeHom = h.comp (Y.vacuumModeHom.comp g) := by
  apply Hom.ext
  intro x
  simp

/-- The inverse respects the same precomposition and postcomposition operations. -/
theorem ofVacuumModeHom_comp (f : Hom B C) (g : Hom B' B) (h : Hom C C') :
    ofVacuumModeHom (h.comp (f.comp g)) = (ofVacuumModeHom f).map (Hom.id _) g h := by
  apply vacuumModeHom_injective
  simp

/-- The module field represents every adjoint-input intertwiner through a unique all-mode map. -/
theorem existsUnique_postcompose_moduleField
    (Y : IntertwiningOperator A.adjointWeakModule B C) :
    ∃! f : Hom B C, B.toIntertwiningOperator.map (Hom.id _) (Hom.id _) f = Y :=
  ⟨Y.vacuumModeHom, ofVacuumModeHom_vacuumModeHom Y, fun f hf =>
    (vacuumModeHom_ofVacuumModeHom f).symm.trans (congrArg vacuumModeHom hf)⟩

section Pullback

variable {W : Type*} [AddCommGroup W] [HasUniqueDiv W] [Module K W]
  {A' : VertexOperatorAlgebraAxioms K W} {D : A'.WeakModule M} {E : A'.WeakModule N}

/-- Restrict an adjoint-input intertwiner along every coefficient of a state morphism. -/
noncomputable def pullbackVacuum (Y : IntertwiningOperator A'.adjointWeakModule D E)
    (f : A.Hom A'.toFormalVertexAxioms) :
    IntertwiningOperator A.adjointWeakModule (D.pullback f) (E.pullback f) :=
  ofVacuumModeHom (Y.vacuumModeHom.pullback f)

/-- Evaluation of a restricted intertwiner is restriction of the evaluated module morphism. -/
@[simp] theorem vacuumModeHom_pullbackVacuum (Y : IntertwiningOperator A'.adjointWeakModule D E)
    (f : A.Hom A'.toFormalVertexAxioms) :
    (Y.pullbackVacuum f).vacuumModeHom = Y.vacuumModeHom.pullback f :=
  vacuumModeHom_ofVacuumModeHom _

/-- At every coefficient, restriction precomposes the adjoint input by the state morphism. -/
theorem pullbackVacuum_mode (Y : IntertwiningOperator A'.adjointWeakModule D E)
    (f : A.Hom A'.toFormalVertexAxioms) (r : K) (u : V) (x : M) :
    (Y.pullbackVacuum f).mode r u x = Y.mode r (f u) x := by
  have hy := ofVacuumModeHom_vacuumModeHom Y
  by_cases hr : ∃ n : ℤ, (n : K) = r
  · obtain ⟨n, rfl⟩ := hr
    rw [pullbackVacuum, ← hy, ofVacuumModeHom_mode_intCast,
      ofVacuumModeHom_mode_intCast, vacuumModeHom_ofVacuumModeHom]
    simp only [Hom.coe_pullback, pullback_field, LinearMap.comp_apply,
      FormalVertexAxioms.Hom.coe_toLinearMap]
  · calc
      (Y.pullbackVacuum f).mode r u x = 0 := by
        rw [pullbackVacuum, ofVacuumModeHom_mode_eq_zero _ hr]
        rfl
      _ = Y.mode r (f u) x := by
        rw [← hy, ofVacuumModeHom_mode_eq_zero _ hr]
        rfl

/-- Surjective state maps give a linear equivalence by restriction of the adjoint input.
This includes restriction along underlying morphisms of conformal VOA isomorphisms. -/
noncomputable def pullbackVacuumLinearEquiv (f : A.Hom A'.toFormalVertexAxioms)
    (hf : Function.Surjective f) :
    IntertwiningOperator A'.adjointWeakModule D E ≃ₗ[K]
      IntertwiningOperator A.adjointWeakModule (D.pullback f) (E.pullback f) where
  toFun Y := Y.pullbackVacuum f
  invFun Y := ofVacuumModeHom (Hom.ofPullback f hf Y.vacuumModeHom)
  left_inv Y := by
    apply vacuumModeHom_injective
    simp only [vacuumModeHom_ofVacuumModeHom, vacuumModeHom_pullbackVacuum]
    apply Hom.toLinearMap_injective
    simp only [Hom.toLinearMap_ofPullback, Hom.toLinearMap_pullback]
  right_inv Y := by
    apply vacuumModeHom_injective
    simp only [vacuumModeHom_pullbackVacuum, vacuumModeHom_ofVacuumModeHom]
    apply Hom.toLinearMap_injective
    simp only [Hom.toLinearMap_ofPullback, Hom.toLinearMap_pullback]
  map_add' Y Z := by
    apply mode_injective
    exact funext fun r => LinearMap.ext fun u => LinearMap.ext fun x => by
      change ((Y + Z).pullbackVacuum f).mode r u x =
        (Y.pullbackVacuum f + Z.pullbackVacuum f).mode r u x
      simp only [pullbackVacuum_mode, mode_add, Pi.add_apply, LinearMap.add_apply]
  map_smul' c Y := by
    apply mode_injective
    exact funext fun r => LinearMap.ext fun u => LinearMap.ext fun x => by
      change ((c • Y).pullbackVacuum f).mode r u x =
        (c • Y.pullbackVacuum f).mode r u x
      simp only [pullbackVacuum_mode, mode_smul, Pi.smul_apply, LinearMap.smul_apply]

/-- The linear equivalence along a surjective morphism acts by coefficient restriction. -/
@[simp] theorem pullbackVacuumLinearEquiv_apply
    (f : A.Hom A'.toFormalVertexAxioms) (hf : Function.Surjective f)
    (Y : IntertwiningOperator A'.adjointWeakModule D E) :
    pullbackVacuumLinearEquiv f hf Y = Y.pullbackVacuum f := by
  unfold pullbackVacuumLinearEquiv
  rfl

/-- Coefficient restriction commutes with the all-mode maps in both module variables. -/
theorem pullbackVacuum_map {D' : A'.WeakModule M'} {E' : A'.WeakModule N'}
    (Y : IntertwiningOperator A'.adjointWeakModule D E)
    (f : A.Hom A'.toFormalVertexAxioms) (g : Hom D' D) (h : Hom E E') :
    (Y.map (Hom.id _) g h).pullbackVacuum f =
      (Y.pullbackVacuum f).map (Hom.id _) (g.pullback f) (h.pullback f) := by
  apply mode_injective
  exact funext fun r => LinearMap.ext fun u => LinearMap.ext fun x => by simp [pullbackVacuum_mode]

end Pullback

end IntertwiningOperator
end TauCeti.FormalVertexAxioms.WeakModule
