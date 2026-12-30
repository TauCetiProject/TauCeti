/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Differential operators between direct sums of vector bundles

Let `E₁`, `E₂`, `Z₁`, `Z₂` be smooth real vector bundles over a manifold `M`. An operator
`Γ(E₁ ⊕ E₂) → Γ(Z₁ ⊕ Z₂)` is a `2 × 2` matrix of operators `Pᵢⱼ : Γ(Eⱼ) → Γ(Zᵢ)`
(`ContMDiffSection.blockLinearMap`). This file proves that it is a differential operator of order at
most `m` exactly when its four entries are, for operators on `C^n` sections with any `n`. For smooth
sections it proves that its principal symbol is the matrix of the principal symbols of the entries,
and that a diagonal operator `[[P, 0], [0, Q]]` is elliptic exactly when `P` and `Q` are.

The corresponding statements for classical pseudodifferential operators between complex bundles are
in `TauCeti/Analysis/Pseudodifferential/Manifold/VectorBundle/DirectSum.lean`.

## Main results

* `TauCeti.blockLinearMap_mem_differentialOperators_iff`: a block operator has order at most `m`
  exactly when its entries do.
* `TauCeti.sectionPrincipalSymbol_blockLinearMap_apply`: its principal symbol.
* `TauCeti.isSectionEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff`,
  `TauCeti.isSectionElliptic_blockLinearMap_zero₁₂_zero₂₁_iff`: ellipticity of diagonal operators.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module ℝ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  {Z₁ : M → Type*} [TopologicalSpace (TotalSpace G₁ Z₁)] [∀ x, AddCommGroup (Z₁ x)]
  [∀ x, Module ℝ (Z₁ x)] [∀ x, TopologicalSpace (Z₁ x)] [FiberBundle G₁ Z₁] [VectorBundle ℝ G₁ Z₁]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  {Z₂ : M → Type*} [TopologicalSpace (TotalSpace G₂ Z₂)] [∀ x, AddCommGroup (Z₂ x)]
  [∀ x, Module ℝ (Z₂ x)] [∀ x, TopologicalSpace (Z₂ x)] [FiberBundle G₂ Z₂] [VectorBundle ℝ G₂ Z₂]
  {m : ℕ}

/-! ### The order of a block operator -/

section Order

variable {n : ℕ∞ω} {P₁₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[ℝ] Cₛ^n⟮I; G₁, Z₁⟯}
  {P₁₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[ℝ] Cₛ^n⟮I; G₁, Z₁⟯} {P₂₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[ℝ] Cₛ^n⟮I; G₂, Z₂⟯}
  {P₂₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[ℝ] Cₛ^n⟮I; G₂, Z₂⟯}

/-- **Block operators.** The operator `Γ(E₁ ⊕ E₂) → Γ(Z₁ ⊕ Z₂)` with matrix
`[[P₁₁, P₁₂], [P₂₁, P₂₂]]` is a differential operator of order at most `m` exactly when its four
entries are. -/
theorem blockLinearMap_mem_differentialOperators_iff :
    blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯
        Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ Cₛ^n⟮I; G₁ × G₂, Z₁ ×ᵇ Z₂⟯ m ↔
      P₁₁ ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯ _ _ m ∧
        P₁₂ ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯ _ _ m ∧
          P₂₁ ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯ _ _ m ∧
            P₂₂ ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯ _ _ m := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
  · simpa using comp_mem_differentialOperators (m := 0) fstLinearMap_mem_differentialOperators_zero
      (comp_mem_differentialOperators h inlLinearMap_mem_differentialOperators_zero)
  · simpa using comp_mem_differentialOperators (m := 0) fstLinearMap_mem_differentialOperators_zero
      (comp_mem_differentialOperators h inrLinearMap_mem_differentialOperators_zero)
  · simpa using comp_mem_differentialOperators (m := 0) sndLinearMap_mem_differentialOperators_zero
      (comp_mem_differentialOperators h inlLinearMap_mem_differentialOperators_zero)
  · simpa using comp_mem_differentialOperators (m := 0) sndLinearMap_mem_differentialOperators_zero
      (comp_mem_differentialOperators h inrLinearMap_mem_differentialOperators_zero)
  · rw [blockLinearMap_def]
    simpa using add_mem
      (comp_mem_differentialOperators (m := 0) inlLinearMap_mem_differentialOperators_zero
        (add_mem (comp_mem_differentialOperators h₁₁ fstLinearMap_mem_differentialOperators_zero)
          (comp_mem_differentialOperators h₁₂ sndLinearMap_mem_differentialOperators_zero)))
      (comp_mem_differentialOperators (m := 0) inrLinearMap_mem_differentialOperators_zero
        (add_mem (comp_mem_differentialOperators h₂₁ fstLinearMap_mem_differentialOperators_zero)
          (comp_mem_differentialOperators h₂₂ sndLinearMap_mem_differentialOperators_zero)))

/-- The commutator of a block operator with multiplication by a function is taken entrywise. -/
theorem smulCommutator_blockLinearMap (f : C^n⟮I, M; ℝ⟯) :
    smulCommutator ℝ f (blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂) =
      blockLinearMap (smulCommutator ℝ f P₁₁) (smulCommutator ℝ f P₁₂) (smulCommutator ℝ f P₂₁)
        (smulCommutator ℝ f P₂₂) := by
  refine LinearMap.ext fun s ↦ ?_
  have h₁ : fstLinearMap ℝ I F₁ F₂ n E₁ E₂ (f • s) = f • fstLinearMap ℝ I F₁ F₂ n E₁ E₂ s :=
    mem_differentialOperators_zero_iff.1 fstLinearMap_mem_differentialOperators_zero f s
  have h₂ : sndLinearMap ℝ I F₁ F₂ n E₁ E₂ (f • s) = f • sndLinearMap ℝ I F₁ F₂ n E₁ E₂ s :=
    mem_differentialOperators_zero_iff.1 sndLinearMap_mem_differentialOperators_zero f s
  ext x <;> simp [smulCommutator_apply_apply, h₁, h₂, smul_add] <;> abel

/-- The iterated form of `TauCeti.smulCommutator_blockLinearMap`. -/
theorem smulCommutator_pow_blockLinearMap (f : C^n⟮I, M; ℝ⟯) (k : ℕ) :
    (smulCommutator ℝ f ^ k) (blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂) =
      blockLinearMap ((smulCommutator ℝ f ^ k) P₁₁) ((smulCommutator ℝ f ^ k) P₁₂)
        ((smulCommutator ℝ f ^ k) P₂₁) ((smulCommutator ℝ f ^ k) P₂₂) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow_succ', mul_apply_eq_comp, ih, smulCommutator_blockLinearMap]

end Order

/-! ### The principal symbol and ellipticity -/

section Symbol

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F₁] [ContMDiffVectorBundle ∞ F₁ E₁ I]
  [FiniteDimensional ℝ F₂] [ContMDiffVectorBundle ∞ F₂ E₂ I]
  {P₁₁ : Cₛ^∞⟮I; F₁, E₁⟯ →ₗ[ℝ] Cₛ^∞⟮I; G₁, Z₁⟯}
  {P₁₂ : Cₛ^∞⟮I; F₂, E₂⟯ →ₗ[ℝ] Cₛ^∞⟮I; G₁, Z₁⟯} {P₂₁ : Cₛ^∞⟮I; F₁, E₁⟯ →ₗ[ℝ] Cₛ^∞⟮I; G₂, Z₂⟯}
  {P₂₂ : Cₛ^∞⟮I; F₂, E₂⟯ →ₗ[ℝ] Cₛ^∞⟮I; G₂, Z₂⟯} {x : M}
  (h₁₁ : P₁₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)
  (h₁₂ : P₁₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)
  (h₂₁ : P₂₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)
  (h₂₂ : P₂₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)

/-- **The principal symbol of a block operator** is the matrix of the principal symbols of its
entries. -/
theorem sectionPrincipalSymbol_blockLinearMap_apply (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (v : E₁ x × E₂ x) :
    sectionPrincipalSymbol I hx ⟨blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂,
        blockLinearMap_mem_differentialOperators_iff.2 ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩⟩ ξ v =
      (sectionPrincipalSymbol I hx ⟨P₁₁, h₁₁⟩ ξ v.1 + sectionPrincipalSymbol I hx ⟨P₁₂, h₁₂⟩ ξ v.2,
        sectionPrincipalSymbol I hx ⟨P₂₁, h₂₁⟩ ξ v.1 +
          sectionPrincipalSymbol I hx ⟨P₂₂, h₂₂⟩ ξ v.2) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨s, rfl⟩ := evalLinearMap_surjective (I := I) (F := F₁ × F₂) (V := E₁ ×ᵇ E₂) ∞ x v
  rw [evalLinearMap_apply, ← fstLinearMap_apply (𝕜' := ℝ), ← sndLinearMap_apply (𝕜' := ℝ)]
  simp only [sectionPrincipalSymbol_mvfderiv, smulCommutator_pow_blockLinearMap,
    blockLinearMap_apply, Prod.smul_mk, smul_add]

variable {P : Cₛ^∞⟮I; F₁, E₁⟯ →ₗ[ℝ] Cₛ^∞⟮I; G₁, Z₁⟯} {Q : Cₛ^∞⟮I; F₂, E₂⟯ →ₗ[ℝ] Cₛ^∞⟮I; G₂, Z₂⟯}
  (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)
  (hQ : Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ m)

/-- **Ellipticity of a diagonal operator at a point.** The direct sum `[[P, 0], [0, Q]]` is elliptic
at `x` exactly when `P` and `Q` are. -/
theorem isSectionEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff :
    IsSectionEllipticAt ⟨blockLinearMap P 0 0 Q,
        blockLinearMap_mem_differentialOperators_iff.2 ⟨hP, zero_mem _, zero_mem _, hQ⟩⟩ x ↔
      IsSectionEllipticAt ⟨P, hP⟩ x ∧ IsSectionEllipticAt ⟨Q, hQ⟩ x := by
  simp only [isSectionEllipticAt_iff, ← forall_and]
  refine forall₃_congr fun hx ξ _ ↦ ?_
  have h : ⇑(sectionPrincipalSymbol I hx ⟨blockLinearMap P 0 0 Q,
      blockLinearMap_mem_differentialOperators_iff.2 ⟨hP, zero_mem _, zero_mem _, hQ⟩⟩ ξ) =
      Prod.map (sectionPrincipalSymbol I hx ⟨P, hP⟩ ξ) (sectionPrincipalSymbol I hx ⟨Q, hQ⟩ ξ) := by
    funext v
    rw [sectionPrincipalSymbol_blockLinearMap_apply hP (zero_mem _) (zero_mem _) hQ hx ξ v]
    -- `⟨0, _⟩` is the zero element of the submodule of operators of order at most `m`.
    exact Prod.ext
      (congrArg (_ + ·) (LinearMap.congr_fun (sectionPrincipalSymbol_zero hx ξ) v.2) |>.trans
        (add_zero _))
      (congrArg (· + _) (LinearMap.congr_fun (sectionPrincipalSymbol_zero hx ξ) v.1) |>.trans
        (zero_add _))
  rw [h, Prod.map_bijective]

/-- **Ellipticity of a diagonal operator.** The direct sum `[[P, 0], [0, Q]]` is elliptic exactly
when `P` and `Q` are. -/
theorem isSectionElliptic_blockLinearMap_zero₁₂_zero₂₁_iff :
    IsSectionElliptic ⟨blockLinearMap P 0 0 Q,
        blockLinearMap_mem_differentialOperators_iff.2 ⟨hP, zero_mem _, zero_mem _, hQ⟩⟩ ↔
      IsSectionElliptic ⟨P, hP⟩ ∧ IsSectionElliptic ⟨Q, hQ⟩ := by
  rw [isSectionElliptic_iff, isSectionElliptic_iff, isSectionElliptic_iff, ← forall_and]
  exact forall_congr' fun _ ↦ isSectionEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff hP hQ

end Symbol

end TauCeti
