/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Tensor
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Additivity of the first Chern class of a tensor product of lines over a surface

Let `M` be a compact Hausdorff `C^n` manifold, `1 ≤ n ≤ ∞`, of real dimension at most two, for
instance a closed surface, orientable or not, and let `E₁` and `E₂` be complex line bundles over
`M` whose underlying real bundles are `C^n`. Then

`c₁(E₁ ⊗ E₂) = c₁(E₁) + c₁(E₂)` in `H²(M; ℤ)`

(`TauCeti.firstChernClass_tensorProduct_eq_add_of_finrank_le_two`).

The proof produces sections with disjoint zero sets and applies the additivity of `c₁` for such
sections (`TauCeti.firstChernClass_tensorProduct_eq_add_of_disjoint`). Since the real rank of a
complex line is two, at least the dimension of `M`, a generic section `s₂` of `E₂` has finitely
many zeros (`TauCeti.exists_contMDiffSection_regular_finite_zero_of_finrank_eq`), or none at all
below dimension two (`TauCeti.exists_contMDiffSection_forall_ne_zero_of_finrank_lt`). A generic
combination `s₁` of a finite family of sections of `E₁` spanning every fibre
(`TauCeti.exists_fin_spanning_contMDiffSection`) avoids zeros at these finitely many points
(`ContMDiffSection.mem_residual_setOf_forall_mem_affineFamily_ne_zero`). The zero sets of `s₁` and
`s₂` are then disjoint and closed.

The real structures on the fibres are part of the data: the `C^n` hypotheses are stated for the
real vector bundles `VectorBundle.restrictScalars ℝ ℂ`, as for holomorphic line bundles over a
Riemann surface read through `ContMDiffVectorBundle.restrictScalars`. The orientation of `M` plays
no role.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the first Chern class of a tensor product of line bundles).
* M. W. Hirsch, *Differential Topology*, Chapter 3 (generic sections and transversality).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

variable {n : ℕ∞ω} {X M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, X) n M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : M → Type} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : M → Type} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℂ] E₂ x)] [∀ x, IsModuleTopology ℂ (E₁ x ⊗[ℂ] E₂ x)]

local instance instVectorBundleRealTensorFirstChernClass₁ : VectorBundle ℝ F₁ E₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ E₁

local instance instVectorBundleRealTensorFirstChernClass₂ : VectorBundle ℝ F₂ E₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ E₂

/-- **Additivity of `c₁` of a tensor product of lines over a surface.** Let `M` be a compact
Hausdorff `C^n` manifold, `1 ≤ n ≤ ∞`, modelled on a real normed space of dimension at most two,
and let `E₁` and `E₂` be complex line bundles over `M` whose underlying real bundles are `C^n`.
Then `c₁(E₁ ⊗ E₂) = c₁(E₁) + c₁(E₂)`. -/
theorem firstChernClass_tensorProduct_eq_add_of_finrank_le_two [ENat.LEInfty n]
    [ContMDiffVectorBundle n F₁ E₁ 𝓘(ℝ, X)] [ContMDiffVectorBundle n F₂ E₂ 𝓘(ℝ, X)]
    (hF₁ : finrank ℂ F₁ = 1) (hF₂ : finrank ℂ F₂ = 1) (hX : finrank ℝ X ≤ 2)
    (hn : 1 ≤ n := by norm_num) :
    firstChernClass (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) =
      firstChernClass F₁ E₁ + firstChernClass F₂ E₂ := by
  rcases isEmpty_or_nonempty M with _ | _
  · simp only [firstChernClass_eq_zero_of_isEmpty, add_zero]
  have : FiniteDimensional ℝ X := .of_locallyCompact_manifold M 𝓘(ℝ, X)
  have : FiniteDimensional ℝ F₁ := .trans ℝ ℂ F₁
  have : FiniteDimensional ℝ F₂ := .trans ℝ ℂ F₂
  have : Nontrivial F₁ := Module.nontrivial_of_finrank_eq_succ hF₁
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact X M
  have hF₂ℝ : finrank ℝ X ≤ finrank ℝ F₂ := by
    rwa [← Module.finrank_mul_finrank ℝ ℂ F₂, Complex.finrank_real_complex, hF₂]
  -- A section `s₂` of `E₂` with finitely many zeros: none below dimension two.
  obtain ⟨s₂, hZ₂⟩ : ∃ s₂ : ContMDiffSection 𝓘(ℝ, X) F₂ n E₂, {x | s₂ x = 0}.Finite := by
    rcases hF₂ℝ.lt_or_eq with h | h
    · obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_ne_zero_of_finrank_lt (V := E₂) h hn
      exact ⟨s, by simp [hs]⟩
    · obtain ⟨s, -, hs⟩ := exists_contMDiffSection_regular_finite_zero_of_finrank_eq (V := E₂) h hn
      exact ⟨s, hs⟩
  -- A section `s₁` of `E₁` without zeros at the zeros of `s₂`.
  obtain ⟨m, σ, hspan⟩ :=
    exists_fin_spanning_contMDiffSection (n := n) (I := 𝓘(ℝ, X)) (F := F₁) (V := E₁)
  obtain ⟨a, ha⟩ := (dense_of_mem_residual
    (ContMDiffSection.mem_residual_setOf_forall_mem_affineFamily_ne_zero 0 σ hZ₂.countable
      fun x _ ↦ VectorBundle.exists_ne_zero_of_span_range_eq_top F₁ (hspan x))).nonempty
  set s₁ := ContMDiffSection.affineFamily 0 σ a
  have hs₁ : Continuous fun x ↦ TotalSpace.mk' F₁ x (s₁ x) := s₁.contMDiff.continuous
  have hZ₁ : IsClosed {x | s₁ x = 0} := by
    have hcompl : {x | s₁ x = 0}ᶜ =
        (fun x ↦ TotalSpace.mk' F₁ x (s₁ x)) ⁻¹' zeroSectionCompl F₁ E₁ := by
      ext x
      simp
    rw [← isOpen_compl_iff, hcompl]
    exact (isOpen_zeroSectionCompl F₁ E₁).preimage hs₁
  exact firstChernClass_tensorProduct_eq_add_of_disjoint hF₁ hF₂ hZ₁ hZ₂.isClosed
    (Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ha x hx₂ hx₁) hs₁ (fun _ hx ↦ hx)
    s₂.contMDiff.continuous (fun _ hx ↦ hx)

end TauCeti
