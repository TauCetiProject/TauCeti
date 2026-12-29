/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Restriction of smooth functions and extension by a cutoff

Restriction to an open set is an algebra homomorphism. Extension after multiplication
by a cutoff is additive and commutes with multiplication by ambient functions.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContMDiffMap

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} (U : TopologicalSpace.Opens M)

/-- The smooth inclusion of an open source into its ambient manifold. -/
def subtypeVal : C^n⟮I, U; I, M⟯ :=
  ⟨Subtype.val, contMDiff_subtypeVal⟩

@[simp] theorem subtypeVal_apply (x : U) : subtypeVal (I := I) (n := n) U x = x :=
  (rfl)

section Restriction

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [ContMDiffRing 𝓘(𝕜, A) n A]

/-- Restriction of algebra-valued smooth functions to an open source. -/
def restrictAlgHom : C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮I, U; 𝓘(𝕜, A), A⟯ :=
  compRightAlgHom 𝕜 A (subtypeVal U)

@[simp] theorem restrictAlgHom_apply (f : C^n⟮I, M; 𝓘(𝕜, A), A⟯) :
    restrictAlgHom U f = f.restrict U := by
  rw [restrictAlgHom, compRightAlgHom_apply, restrict_eq_comp]
  rfl

end Restriction

local notation "A" => C^n⟮I, M; 𝓘(𝕜), 𝕜⟯
local notation "B" => C^n⟮I, U; 𝓘(𝕜), 𝕜⟯

variable {U} (σ : C^n⟮I, M; 𝓘(𝕜), 𝕜⟯) (hσ : tsupport (⇑σ) ⊆ U)

/-- Extend by zero after multiplying by a cutoff with support in the open set. -/
def cutoffExtendAddHom : B →+ A where
  toFun := cutoffExtend σ.contMDiff.contMDiffOn hσ
  map_zero' := by
    ext x
    by_cases hx : x ∈ U
    · obtain ⟨x, rfl⟩ : ∃ y : U, (y : M) = x := ⟨⟨x, hx⟩, rfl⟩
      simp
    · simp [cutoffExtend_apply_of_notMem _ _ _ hx]
  map_add' f g := by
    ext x
    by_cases hx : x ∈ U
    · obtain ⟨x, rfl⟩ : ∃ y : U, (y : M) = x := ⟨⟨x, hx⟩, rfl⟩
      simp [mul_add]
    · simp [cutoffExtend_apply_of_notMem _ _ _ hx]

@[simp] theorem cutoffExtendAddHom_apply_val (f : B) (x : U) :
    cutoffExtendAddHom σ hσ f x = σ x * f x :=
  cutoffExtend_apply_val _ _ _ _

@[simp] theorem cutoffExtendAddHom_apply_of_notMem (f : B) {x : M} (hx : x ∉ U) :
    cutoffExtendAddHom σ hσ f x = 0 :=
  cutoffExtend_apply_of_notMem _ _ _ hx

/-- Multiplication by an ambient function passes through cutoff extension. -/
theorem cutoffExtendAddHom_restrictAlgHom_mul (a : A) (f : B) :
    cutoffExtendAddHom σ hσ (restrictAlgHom U a * f) = a * cutoffExtendAddHom σ hσ f := by
  ext x
  by_cases hx : x ∈ U
  · obtain ⟨x, rfl⟩ : ∃ y : U, (y : M) = x := ⟨⟨x, hx⟩, rfl⟩
    simp [mul_left_comm]
  · simp [hx]

/-- Restriction after extension multiplies the function by the restricted cutoff. -/
theorem restrictAlgHom_cutoffExtendAddHom (f : B) :
    restrictAlgHom U (cutoffExtendAddHom σ hσ f) = restrictAlgHom U σ * f := by
  ext x
  simp

open Filter Topology in
/-- A smooth multiplier on a normed space equal to one near a point, with topological
support in a prescribed neighbourhood. -/
theorem exists_eq_one_near_tsupport_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [HasContDiffBump F] {x : F} {s : Set F} (hs : s ∈ 𝓝 x) :
    ∃ σ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯, (∀ᶠ y in 𝓝 x, σ y = 1) ∧ tsupport (⇑σ) ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨⟨b, b.contDiff.contMDiff⟩, b.eventuallyEq_one, b.tsupport_eq.subset.trans hsub⟩

end ContMDiffMap
