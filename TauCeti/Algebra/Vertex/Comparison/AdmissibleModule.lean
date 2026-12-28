/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Admissible-level transport for weak modules

For a fixed complex graded vertex operator algebra, this file restricts the full
exponent/native weak-module comparison to modules with a specified internal level
decomposition.  Negative levels vanish, but the level-zero piece need not be nonzero
and the pieces need not be finite-dimensional.  A coefficient of exponent `j` shifts
level `k` to `k + (d + j)` for a state of weight `d`; under `j = -n-1` this is exactly
the native mode shift `k + (d - n - 1)`.

Morphisms retain their underlying linear maps and explicitly preserve every level.
The canonical finite-support direct-sum projections are natural for these morphisms
and satisfy the shifted mode square at every integer level, including negative ones.

The definitions and projection argument are adapted from Fedor K. Popov and Leonardo
Rastelli's maintained Lean VOA development, revision `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`,
and from _Vertex Operator Algebras in Lean_, v1.1, with Claude (Anthropic), Definition
12.4, printed pages 572--573.  Integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open DirectSum
open scoped VertexOperator

universe u v w

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
variable {M : Type v} [AddCommGroup M] [Module ℂ M]
variable {N : Type w} [AddCommGroup N] [Module ℂ N]

/-- Complete exponent weak-module data together with a specified admissible level family. -/
structure ExponentAdmissibleModule (A : VertexOperatorAlgebraAxioms ℂ V) (M : Type v)
    [AddCommGroup M] [Module ℂ M] where
  /-- The complete exponent-indexed state coefficients. -/
  coefficients : StateCoefficients ℂ V M
  /-- Every coefficient family is lower truncated. -/
  regular : IsRegular coefficients
  /-- The vacuum has its exact exponent coefficients. -/
  vacuum : HasExponentVacuum A.toFormalVertexAxioms coefficients
  /-- The complete exponent Jacobi identity. -/
  jacobi : HasExponentJacobi A.toFormalVertexAxioms coefficients
  /-- The specified module levels. -/
  level : ℤ → Submodule ℂ M
  /-- Negative module levels vanish. -/
  level_eq_bot_of_neg : ∀ k : ℤ, k < 0 → level k = ⊥
  /-- Every vector has a unique finite decomposition into levels. -/
  isInternal_level : DirectSum.IsInternal level
  /-- A weight-`d`, exponent-`j` coefficient shifts level `k` to `k + d + j`. -/
  coefficients_mem_level : ∀ {d j k : ℤ} {a : V}, a ∈ A.grading d →
    ∀ {x : M}, x ∈ level k → coefficients a j x ∈ level (k + (d + j))

/-- Native weak-module data together with the same specified admissible level family. -/
structure NativeAdmissibleModule (A : VertexOperatorAlgebraAxioms ℂ V) (M : Type v)
    [AddCommGroup M] [Module ℂ M] where
  /-- The native weak module. -/
  toWeakModule : A.toFormalVertexAxioms.WeakModule M
  /-- The specified module levels. -/
  level : ℤ → Submodule ℂ M
  /-- Negative module levels vanish. -/
  level_eq_bot_of_neg : ∀ k : ℤ, k < 0 → level k = ⊥
  /-- Every vector has a unique finite decomposition into levels. -/
  isInternal_level : DirectSum.IsInternal level
  /-- A weight-`d`, mode-`n` coefficient shifts level `k` to `k + d - n - 1`. -/
  ncoeff_mem_level : ∀ {d n k : ℤ} {a : V}, a ∈ A.grading d →
    ∀ {x : M}, x ∈ level k →
      ((toWeakModule.field a)[[n]]) x ∈ level (k + (d - n - 1))

namespace ExponentAdmissibleModule

variable {A : VertexOperatorAlgebraAxioms ℂ V}

/-- Exponent admissible modules are determined by their coefficients and levels. -/
@[ext]
theorem ext {B C : ExponentAdmissibleModule A M}
    (hY : B.coefficients = C.coefficients) (hlevel : B.level = C.level) : B = C := by
  cases B
  cases C
  simp_all

end ExponentAdmissibleModule

namespace NativeAdmissibleModule

variable {A : VertexOperatorAlgebraAxioms ℂ V}

/-- Native admissible modules are determined by their weak modules and levels. -/
@[ext]
theorem ext {B C : NativeAdmissibleModule A M}
    (hB : B.toWeakModule = C.toWeakModule) (hlevel : B.level = C.level) : B = C := by
  cases B
  cases C
  simp_all

end NativeAdmissibleModule

/-- Transport complete exponent admissible data to the native mode convention. -/
def ExponentAdmissibleModule.toNative {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : ExponentAdmissibleModule A M) : NativeAdmissibleModule A M where
  toWeakModule := toNativeWeakModule A.toFormalVertexAxioms B.coefficients
    B.regular B.vacuum B.jacobi
  level := B.level
  level_eq_bot_of_neg := B.level_eq_bot_of_neg
  isInternal_level := B.isInternal_level
  ncoeff_mem_level := by
    intro d n k a ha x hx
    have h := B.coefficients_mem_level (j := -n - 1) ha hx
    rw [show k + (d + (-n - 1)) = k + (d - n - 1) by ring] at h
    simpa only [toNativeWeakModule_field, ncoeff_toNativeFields] using h

/-- Transport native admissible data to the complete exponent convention. -/
def NativeAdmissibleModule.toExponent {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : NativeAdmissibleModule A M) : ExponentAdmissibleModule A M where
  coefficients := B.toWeakModule.field.toVertexExponentCoefficients
  regular := B.toWeakModule.field.toVertexExponentCoefficients_isRegular
  vacuum := B.toWeakModule.toVertexExponentCoefficients_vacuum
  jacobi := B.toWeakModule.toVertexExponentCoefficients_jacobi
  level := B.level
  level_eq_bot_of_neg := B.level_eq_bot_of_neg
  isInternal_level := B.isInternal_level
  coefficients_mem_level := by
    intro d j k a ha x hx
    have h := B.ncoeff_mem_level (n := -j - 1) ha hx
    rw [show k + (d - (-j - 1) - 1) = k + (d + j) by ring] at h
    rw [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff]
    exact h

/-- Native transport retains the specified level family definitionally. -/
@[simp]
theorem ExponentAdmissibleModule.toNative_level {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : ExponentAdmissibleModule A M) : B.toNative.level = B.level := by
  unfold toNative
  rfl

/-- Native transport followed by exponent extraction retains every coefficient. -/
@[simp]
theorem ExponentAdmissibleModule.toNative_toVertexExponentCoefficients
    {A : VertexOperatorAlgebraAxioms ℂ V} (B : ExponentAdmissibleModule A M) :
    B.toNative.toWeakModule.field.toVertexExponentCoefficients = B.coefficients := by
  unfold toNative
  rw [toNativeWeakModule_field]
  exact LinearMap.toVertexExponentCoefficients_toNativeFields B.coefficients B.regular

/-- Exponent extraction retains the specified native level family definitionally. -/
@[simp]
theorem NativeAdmissibleModule.toExponent_level {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : NativeAdmissibleModule A M) : B.toExponent.level = B.level := by
  unfold toExponent
  rfl

/-- Exponent extraction followed by native transport retains the weak-module field. -/
@[simp]
theorem NativeAdmissibleModule.toExponent_toNative_field
    {A : VertexOperatorAlgebraAxioms ℂ V} (B : NativeAdmissibleModule A M) :
    B.toExponent.toNative.toWeakModule.field = B.toWeakModule.field := by
  unfold ExponentAdmissibleModule.toNative toExponent
  rw [toNativeWeakModule_field]
  exact LinearMap.toNativeFields_toVertexExponentCoefficients B.toWeakModule.field

/-- Specified admissible level families are unchanged by the complete object comparison. -/
def exponentAdmissibleEquivNative (A : VertexOperatorAlgebraAxioms ℂ V) :
    ExponentAdmissibleModule A M ≃ NativeAdmissibleModule A M where
  toFun := ExponentAdmissibleModule.toNative
  invFun := NativeAdmissibleModule.toExponent
  left_inv B := by
    apply ExponentAdmissibleModule.ext
    · exact B.toNative_toVertexExponentCoefficients
    · exact B.toNative_level
  right_inv B := by
    apply NativeAdmissibleModule.ext
    · apply FormalVertexAxioms.WeakModule.ext
      exact B.toExponent_toNative_field
    · exact B.toExponent_level

/-! ## Level-preserving morphisms -/

/-- Exponent-intertwining linear maps that preserve every specified level. -/
structure ExponentAdmissibleHom {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : ExponentAdmissibleModule A M) (C : ExponentAdmissibleModule A N)
    extends M →ₗ[ℂ] N where
  /-- The map intertwines every exponent coefficient. -/
  map_coefficients' : ∀ (a : V) (j : ℤ) (x : M),
    toLinearMap (B.coefficients a j x) = C.coefficients a j (toLinearMap x)
  /-- The map preserves each specified level. -/
  map_level' : ∀ (k : ℤ) {x : M}, x ∈ B.level k → toLinearMap x ∈ C.level k

/-- Native weak-module morphisms that preserve every specified level. -/
structure NativeAdmissibleHom {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : NativeAdmissibleModule A M) (C : NativeAdmissibleModule A N)
    extends toWeakModuleHom : FormalVertexAxioms.WeakModule.Hom B.toWeakModule C.toWeakModule where
  /-- The map preserves each specified level. -/
  map_level' : ∀ (k : ℤ) {x : M}, x ∈ B.level k → toWeakModuleHom x ∈ C.level k

namespace ExponentAdmissibleHom

variable {A : VertexOperatorAlgebraAxioms ℂ V}
variable {B : ExponentAdmissibleModule A M} {C : ExponentAdmissibleModule A N}

/-- Exponent admissible morphisms are determined by their underlying linear maps. -/
@[ext]
theorem ext {f g : ExponentAdmissibleHom B C} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f
  cases g
  simp_all

/-- The identity exponent admissible morphism. -/
protected def id (B : ExponentAdmissibleModule A M) : ExponentAdmissibleHom B B where
  toLinearMap := LinearMap.id
  map_coefficients' _ _ _ := rfl
  map_level' := by
    intro k x hx
    exact hx

/-- Composition of exponent admissible morphisms. -/
def comp {P : Type*} [AddCommGroup P] [Module ℂ P]
    {D : ExponentAdmissibleModule A P} (g : ExponentAdmissibleHom C D)
    (f : ExponentAdmissibleHom B C) : ExponentAdmissibleHom B D where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_coefficients' a j x := by
    simp only [LinearMap.comp_apply, f.map_coefficients', g.map_coefficients']
  map_level' := by
    intro k x hx
    exact g.map_level' k (f.map_level' k hx)

end ExponentAdmissibleHom

namespace NativeAdmissibleHom

variable {A : VertexOperatorAlgebraAxioms ℂ V}
variable {B : NativeAdmissibleModule A M} {C : NativeAdmissibleModule A N}

/-- Native admissible morphisms are determined by their underlying linear maps. -/
@[ext]
theorem ext {f g : NativeAdmissibleHom B C}
    (h : f.toWeakModuleHom.toLinearMap = g.toWeakModuleHom.toLinearMap) : f = g := by
  have hfg : f.toWeakModuleHom = g.toWeakModuleHom :=
    FormalVertexAxioms.WeakModule.Hom.toLinearMap_injective h
  cases f
  cases g
  simp_all

/-- The identity native admissible morphism. -/
protected def id (B : NativeAdmissibleModule A M) : NativeAdmissibleHom B B where
  toWeakModuleHom := FormalVertexAxioms.WeakModule.Hom.id B.toWeakModule
  map_level' := by
    intro k x hx
    simpa only [FormalVertexAxioms.WeakModule.Hom.id_apply] using hx

/-- Composition of native admissible morphisms. -/
def comp {P : Type*} [AddCommGroup P] [Module ℂ P]
    {D : NativeAdmissibleModule A P} (g : NativeAdmissibleHom C D)
    (f : NativeAdmissibleHom B C) : NativeAdmissibleHom B D where
  toWeakModuleHom := g.toWeakModuleHom.comp f.toWeakModuleHom
  map_level' := by
    intro k x hx
    simpa only [FormalVertexAxioms.WeakModule.Hom.comp_apply] using
      g.map_level' k (f.map_level' k hx)

end NativeAdmissibleHom

/-- The landed weak-module Hom dictionary restricted to level-preserving maps. -/
def exponentAdmissibleHomEquivNative {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : ExponentAdmissibleModule A M) (C : ExponentAdmissibleModule A N) :
    ExponentAdmissibleHom B C ≃ NativeAdmissibleHom B.toNative C.toNative where
  toFun f :=
    { toWeakModuleHom := exponentHomEquivNative A.toFormalVertexAxioms
        B.toNative.toWeakModule C.toNative.toWeakModule
        ⟨f.toLinearMap, by
          simpa only [B.toNative_toVertexExponentCoefficients,
            C.toNative_toVertexExponentCoefficients] using f.map_coefficients'⟩
      map_level' := by
        intro k x hx
        rw [B.toNative_level] at hx
        change ((exponentHomEquivNative A.toFormalVertexAxioms
          B.toNative.toWeakModule C.toNative.toWeakModule _).toLinearMap x) ∈
            C.toNative.level k
        rw [exponentHomEquivNative_apply_toLinearMap, C.toNative_level]
        exact f.map_level' k hx }
  invFun f :=
    { toLinearMap := ((exponentHomEquivNative A.toFormalVertexAxioms
        B.toNative.toWeakModule C.toNative.toWeakModule).symm f.toWeakModuleHom).val
      map_coefficients' := by
        simpa only [B.toNative_toVertexExponentCoefficients,
          C.toNative_toVertexExponentCoefficients] using
            ((exponentHomEquivNative A.toFormalVertexAxioms
              B.toNative.toWeakModule C.toNative.toWeakModule).symm f.toWeakModuleHom).property
      map_level' := by
        intro k x hx
        rw [exponentHomEquivNative_symm_apply_val]
        exact f.map_level' k hx }
  left_inv f := by
    apply ExponentAdmissibleHom.ext
    simp only [exponentHomEquivNative_symm_apply_val,
      exponentHomEquivNative_apply_toLinearMap]
  right_inv f := by
    apply NativeAdmissibleHom.ext
    simp only [exponentHomEquivNative_apply_toLinearMap,
      exponentHomEquivNative_symm_apply_val]

/-- The restricted Hom comparison preserves the underlying linear map. -/
@[simp]
theorem exponentAdmissibleHomEquivNative_toLinearMap
    {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : ExponentAdmissibleModule A M) (C : ExponentAdmissibleModule A N)
    (f : ExponentAdmissibleHom B C) :
    (exponentAdmissibleHomEquivNative B C f).toWeakModuleHom.toLinearMap = f.toLinearMap := by
  unfold exponentAdmissibleHomEquivNative
  exact exponentHomEquivNative_apply_toLinearMap A.toFormalVertexAxioms
    B.toNative.toWeakModule C.toNative.toWeakModule _

/-- The restricted Hom comparison preserves identity exactly. -/
@[simp]
theorem exponentAdmissibleHomEquivNative_id {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : ExponentAdmissibleModule A M) :
    exponentAdmissibleHomEquivNative B B (ExponentAdmissibleHom.id B) =
      NativeAdmissibleHom.id B.toNative := by
  apply NativeAdmissibleHom.ext
  rw [exponentAdmissibleHomEquivNative_toLinearMap]
  unfold ExponentAdmissibleHom.id NativeAdmissibleHom.id
  change (LinearMap.id : M →ₗ[ℂ] M) =
    (FormalVertexAxioms.WeakModule.Hom.id B.toNative.toWeakModule).toLinearMap
  exact (FormalVertexAxioms.WeakModule.Hom.toLinearMap_id _).symm

/-- The restricted Hom comparison preserves composition exactly. -/
@[simp]
theorem exponentAdmissibleHomEquivNative_comp {P : Type*} [AddCommGroup P] [Module ℂ P]
    {A : VertexOperatorAlgebraAxioms ℂ V}
    {B : ExponentAdmissibleModule A M} {C : ExponentAdmissibleModule A N}
    {D : ExponentAdmissibleModule A P} (g : ExponentAdmissibleHom C D)
    (f : ExponentAdmissibleHom B C) :
    exponentAdmissibleHomEquivNative B D (g.comp f) =
      (exponentAdmissibleHomEquivNative C D g).comp
        (exponentAdmissibleHomEquivNative B C f) := by
  apply NativeAdmissibleHom.ext
  rw [exponentAdmissibleHomEquivNative_toLinearMap]
  unfold ExponentAdmissibleHom.comp NativeAdmissibleHom.comp
  rw [FormalVertexAxioms.WeakModule.Hom.toLinearMap_comp,
    exponentAdmissibleHomEquivNative_toLinearMap,
    exponentAdmissibleHomEquivNative_toLinearMap]

/-! ## Canonical level projections -/

namespace NativeAdmissibleModule

variable {A : VertexOperatorAlgebraAxioms ℂ V}

/-- The chosen finite-support direct-sum decomposition of the specified levels. -/
@[reducible]
noncomputable def levelDecomposition (B : NativeAdmissibleModule A M) :
    DirectSum.Decomposition B.level := B.isInternal_level.chooseDecomposition

/-- The canonical projection onto a specified level. -/
noncomputable def levelProj (B : NativeAdmissibleModule A M) (k : ℤ) : M →ₗ[ℂ] M :=
  letI := B.levelDecomposition
  (B.level k).subtype ∘ₗ (DirectSum.component ℂ ℤ (fun i => B.level i) k) ∘ₗ
    (DirectSum.decomposeLinearEquiv B.level).toLinearMap

/-- The level projection is the component of the finite direct-sum decomposition. -/
theorem levelProj_apply (B : NativeAdmissibleModule A M) (k : ℤ) (x : M) :
    B.levelProj k x =
      (letI := B.levelDecomposition; (DirectSum.decompose B.level x k : M)) := by
  unfold levelProj
  rfl

/-- Projection fixes a vector already in the selected level. -/
theorem levelProj_of_mem_same (B : NativeAdmissibleModule A M)
    {k : ℤ} {x : M} (hx : x ∈ B.level k) : B.levelProj k x = x := by
  let _ := B.levelDecomposition
  rw [levelProj_apply]
  exact DirectSum.decompose_of_mem_same B.level hx

/-- Projection kills a vector in a different level. -/
theorem levelProj_of_mem_ne (B : NativeAdmissibleModule A M)
    {j k : ℤ} {x : M} (hx : x ∈ B.level j) (hjk : j ≠ k) : B.levelProj k x = 0 := by
  let _ := B.levelDecomposition
  rw [levelProj_apply]
  exact DirectSum.decompose_of_mem_ne B.level hx hjk

/-- A projected vector belongs to the selected level. -/
theorem levelProj_mem (B : NativeAdmissibleModule A M) (k : ℤ) (x : M) :
    B.levelProj k x ∈ B.level k := by
  let _ := B.levelDecomposition
  rw [levelProj_apply]
  exact (DirectSum.decompose B.level x k).property

/-- Every negative-level projection vanishes, even when the requested level is absent. -/
theorem levelProj_eq_zero_of_neg (B : NativeAdmissibleModule A M)
    {k : ℤ} (hk : k < 0) (x : M) : B.levelProj k x = 0 := by
  have h := B.levelProj_mem k x
  rw [B.level_eq_bot_of_neg k hk] at h
  simpa using h

/-- Linear induction over the finite level decomposition. -/
theorem level_induction (B : NativeAdmissibleModule A M) {p : M → Prop} (x : M)
    (hlevel : ∀ k, ∀ y ∈ B.level k, p y) (h0 : p 0)
    (hadd : ∀ y z, p y → p z → p (y + z)) : p x := by
  have hx : x ∈ ⨆ k, B.level k := by
    rw [B.isInternal_level.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem k y hy => exact hlevel k y hy
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz

/-- Level projection is natural for every level-preserving native module morphism. -/
theorem levelProj_naturality {B : NativeAdmissibleModule A M}
    {C : NativeAdmissibleModule A N} (f : NativeAdmissibleHom B C)
    (k : ℤ) (x : M) :
    C.levelProj k (f.toWeakModuleHom x) = f.toWeakModuleHom (B.levelProj k x) := by
  refine B.level_induction (p := fun y =>
    C.levelProj k (f.toWeakModuleHom y) = f.toWeakModuleHom (B.levelProj k y))
    x ?_ (by simp only [map_zero]) (fun y z hy hz => by
    simp only [map_add]
    rw [hy, hz])
  intro j y hy
  have hfy := f.map_level' j hy
  by_cases hjk : j = k
  · subst hjk
    rw [B.levelProj_of_mem_same hy, C.levelProj_of_mem_same hfy]
  · rw [B.levelProj_of_mem_ne hy hjk, C.levelProj_of_mem_ne hfy hjk, map_zero]

/-- A homogeneous mode intertwines the source and shifted target level projections. -/
theorem levelProj_ncoeff (B : NativeAdmissibleModule A M)
    {d : ℤ} {a : V} (ha : a ∈ A.grading d) (n k : ℤ) (x : M) :
    B.levelProj (k + (d - n - 1)) (((B.toWeakModule.field a)[[n]]) x) =
      ((B.toWeakModule.field a)[[n]]) (B.levelProj k x) := by
  refine B.level_induction (p := fun y =>
    B.levelProj (k + (d - n - 1)) (((B.toWeakModule.field a)[[n]]) y) =
      ((B.toWeakModule.field a)[[n]]) (B.levelProj k y)) x ?_
    (by simp only [map_zero]) (fun y z hy hz => by
    simp only [map_add]
    rw [hy, hz])
  intro j y hy
  have hmode := B.ncoeff_mem_level (n := n) ha hy
  by_cases hjk : j = k
  · subst hjk
    rw [B.levelProj_of_mem_same hmode, B.levelProj_of_mem_same hy]
  · rw [B.levelProj_of_mem_ne hmode (by omega), B.levelProj_of_mem_ne hy hjk, map_zero]

end NativeAdmissibleModule

namespace ExponentAdmissibleModule

variable {A : VertexOperatorAlgebraAxioms ℂ V}

/-- Exponent data use the same canonical level projection as their native transport. -/
noncomputable def levelProj (B : ExponentAdmissibleModule A M) (k : ℤ) : M →ₗ[ℂ] M :=
  B.toNative.levelProj k

/-- Exponent coefficients satisfy the shifted projection square at every integer level. -/
theorem levelProj_coefficients (B : ExponentAdmissibleModule A M)
    {d : ℤ} {a : V} (ha : a ∈ A.grading d) (j k : ℤ) (x : M) :
    B.levelProj (k + (d + j)) (B.coefficients a j x) =
      B.coefficients a j (B.levelProj k x) := by
  have h := B.toNative.levelProj_ncoeff ha (-j - 1) k x
  rw [show k + (d - (-j - 1) - 1) = k + (d + j) by ring] at h
  rw [← VertexOperator.coeff_eq_ncoeff,
    ← LinearMap.toVertexExponentCoefficients_apply,
    B.toNative_toVertexExponentCoefficients] at h
  exact h

/-- Exponent level projections are natural for every level-preserving coefficient morphism. -/
theorem levelProj_naturality {B : ExponentAdmissibleModule A M}
    {C : ExponentAdmissibleModule A N} (f : ExponentAdmissibleHom B C)
    (k : ℤ) (x : M) :
    C.levelProj k (f.toLinearMap x) = f.toLinearMap (B.levelProj k x) := by
  have h := NativeAdmissibleModule.levelProj_naturality
    (exponentAdmissibleHomEquivNative B C f) k x
  change C.toNative.levelProj k
      ((exponentAdmissibleHomEquivNative B C f).toWeakModuleHom.toLinearMap x) =
    (exponentAdmissibleHomEquivNative B C f).toWeakModuleHom.toLinearMap
      (B.toNative.levelProj k x) at h
  rw [exponentAdmissibleHomEquivNative_toLinearMap] at h
  exact h

end ExponentAdmissibleModule

end TauCeti.VertexCoefficientComparison
