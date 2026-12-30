/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section

/-!
# Complex conjugation of operators between sections of complexified bundles

Let `V` and `W` be real vector bundles over a manifold. Fibrewise conjugation
`ContMDiffSection.conjEquiv` acts on the sections of the complexified bundles `ℂ ⊗ V` and `ℂ ⊗ W`.
For a complex-linear operator `P : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)`, conjugating the input and the output gives
the complex-linear operator

`Pᶜ s = conj (P (conj s))`

(`ContMDiffSection.intrinsicConj`). The assignment `P ↦ Pᶜ` is a conjugate-linear involution
compatible with composition. Its fixed points are exactly the complexifications of real-linear
operators `Γ(V) → Γ(W)` (`ContMDiffSection.intrinsicConj_eq_self_iff`), so an operator between
complexified bundles is real exactly when it commutes with conjugation. The real and imaginary parts
`u ↦ Re (P (1 ⊗ u))` and `u ↦ Im (P (1 ⊗ u))` of an operator on real sections have the
complexifications `(P + Pᶜ) / 2` and `(P - Pᶜ) / (2 i)`, so `P = A + i B` with `A` and `B` real.

This is the bundle version of `ContMDiffMap.intrinsicConj`.

## Main definitions

* `ContMDiffSection.intrinsicConj`: the conjugate operator `Pᶜ`, as a conjugate-linear
  equivalence.

## Main results

* `ContMDiffSection.intrinsicConj_comp`: `(Q ∘ P)ᶜ = Qᶜ ∘ Pᶜ`.
* `ContMDiffSection.intrinsicConj_eq_self_iff`: `Pᶜ = P` exactly when `P` is the complexification of
  a real-linear operator.
* `ContMDiffSection.complexifyLinearMap_realPartLinearMap_comp`,
  `ContMDiffSection.complexifyLinearMap_imaginaryPartLinearMap_comp`: the complexifications of the
  real and imaginary parts of an operator.
* `ContMDiffSection.complexifyLinearMap_add_I_smul_complexifyLinearMap_eq`: an operator is the sum
  `A + i B` of its real and imaginary parts.
-/

public noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold TensorProduct

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {r r' r'' : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]

local notation "Γℂ⟮" A ", " U "; " n "⟯" => Cₛ^n⟮I; Complexification A, fun x ↦ ℂ ⊗[ℝ] U x⟯

/-- The **complex conjugate** `s ↦ conj (P (conj s))` of a complex-linear operator `P` between the
sections of complexified bundles, again complex-linear. Conjugation of operators is a
conjugate-linear involution, whose fixed points are exactly the complexifications of real-linear
operators (`ContMDiffSection.intrinsicConj_eq_self_iff`). -/
def intrinsicConj :
    (Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) ≃ₗ⋆[ℂ] (Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) :=
  (conjEquiv I F r V).arrowCongr (conjEquiv I G r' W)

@[simp]
theorem intrinsicConj_apply (P : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) (s : Γℂ⟮F, V; r⟯) :
    intrinsicConj P s = conjEquiv I G r' W (P (conjEquiv I F r V s)) := by
  simp [intrinsicConj]

/-- Fibrewise conjugation of sections is an involution. -/
@[simp]
theorem conjEquiv_conjEquiv (s : Γℂ⟮F, V; r⟯) :
    conjEquiv I F r V (conjEquiv I F r V s) = s :=
  ext fun x ↦ by simp

@[simp]
theorem intrinsicConj_intrinsicConj (P : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) :
    intrinsicConj (intrinsicConj P) = P :=
  LinearMap.ext fun s ↦ by simp

@[simp]
theorem intrinsicConj_symm :
    (intrinsicConj (I := I) (r := r) (r' := r') (F := F) (V := V) (G := G) (W := W)).symm =
      intrinsicConj :=
  LinearEquiv.ext fun P ↦ by rw [LinearEquiv.symm_apply_eq, intrinsicConj_intrinsicConj]

@[simp]
theorem intrinsicConj_id :
    intrinsicConj (LinearMap.id : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮F, V; r⟯) = LinearMap.id :=
  LinearMap.ext fun s ↦ by simp

/-- Conjugation of operators respects composition. -/
theorem intrinsicConj_comp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace K U)]
    [FiberBundle K U] [VectorBundle ℝ K U]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
    (Q : Γℂ⟮G, W; r'⟯ →ₗ[ℂ] Γℂ⟮K, U; r''⟯) (P : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) :
    intrinsicConj (Q ∘ₗ P) = intrinsicConj Q ∘ₗ intrinsicConj P :=
  LinearMap.ext fun s ↦ by simp

/-- The complexification of a real-linear operator commutes with conjugation. -/
@[simp]
theorem intrinsicConj_complexifyLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯) :
    intrinsicConj (complexifyLinearMap D) = complexifyLinearMap D :=
  LinearMap.ext fun s ↦ by rw [intrinsicConj_apply, complexifyLinearMap_conjEquiv,
    conjEquiv_conjEquiv]

/-! ### Real and imaginary parts -/

/-- **The real part of an operator.** The complexification of `u ↦ Re (P (1 ⊗ u))` is
`(P + Pᶜ) / 2`. -/
theorem complexifyLinearMap_realPartLinearMap_comp (P : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) :
    complexifyLinearMap
        (realPartLinearMap I G r' W ∘ₗ P.restrictScalars ℝ ∘ₗ oneTmulLinearMap I F r V) =
      (2⁻¹ : ℂ) • (P + intrinsicConj P) := by
  refine (eq_complexifyLinearMap_iff.2 fun u ↦ ext fun x ↦ ?_).symm
  apply complexification_ext <;> simp [realPart_smul, imaginaryPart_smul, ← two_smul ℝ, smul_smul]

/-- **The imaginary part of an operator.** The complexification of `u ↦ Im (P (1 ⊗ u))` is
`(P - Pᶜ) / (2 i)`. -/
theorem complexifyLinearMap_imaginaryPartLinearMap_comp (P : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) :
    complexifyLinearMap
        (imaginaryPartLinearMap I G r' W ∘ₗ P.restrictScalars ℝ ∘ₗ oneTmulLinearMap I F r V) =
      (2 * Complex.I)⁻¹ • (P - intrinsicConj P) := by
  refine (eq_complexifyLinearMap_iff.2 fun u ↦ ext fun x ↦ ?_).symm
  apply complexification_ext <;> simp [realPart_smul, imaginaryPart_smul, ← two_smul ℝ, smul_smul]

/-- **Real and imaginary parts of an operator.** Every complex-linear operator `P` between the
sections of complexified bundles is `A + i B` for the complexifications of the real-linear operators
`A u = Re (P (1 ⊗ u))` and `B u = Im (P (1 ⊗ u))`. -/
theorem complexifyLinearMap_add_I_smul_complexifyLinearMap_eq
    (P : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) :
    complexifyLinearMap
        (realPartLinearMap I G r' W ∘ₗ P.restrictScalars ℝ ∘ₗ oneTmulLinearMap I F r V) +
      Complex.I • complexifyLinearMap
        (imaginaryPartLinearMap I G r' W ∘ₗ P.restrictScalars ℝ ∘ₗ oneTmulLinearMap I F r V) =
      P := by
  have hI : Complex.I * (2 * Complex.I)⁻¹ = 2⁻¹ := by field_simp
  rw [complexifyLinearMap_realPartLinearMap_comp, complexifyLinearMap_imaginaryPartLinearMap_comp,
    smul_smul, hI]
  module

/-- **Real operators.** A complex-linear operator between the sections of complexified bundles
commutes with conjugation exactly when it is the complexification of a real-linear operator between
the sections of the real bundles, namely of `u ↦ Re (P (1 ⊗ u))`. -/
theorem intrinsicConj_eq_self_iff {P : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯} :
    intrinsicConj P = P ↔
      ∃ D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯, complexifyLinearMap D = P := by
  refine ⟨fun hP ↦ ⟨_, (complexifyLinearMap_realPartLinearMap_comp P).trans ?_⟩, ?_⟩
  · rw [hP]
    module
  · rintro ⟨D, rfl⟩
    exact intrinsicConj_complexifyLinearMap D

end ContMDiffSection
