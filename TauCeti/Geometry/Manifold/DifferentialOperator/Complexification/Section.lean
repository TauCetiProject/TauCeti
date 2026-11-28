/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule

/-!
# Complexification of differential operators between vector bundles

Base change of an operator on real sections acts on the real and imaginary parts of sections
of the complexified bundles. The identification of complexified real sections with sections of
the complexified bundle is the native `ContMDiffSection.complexificationEquiv`.

At every regularity level, complexification preserves the order filtration of differential
operators. The key identity is that commutators with real functions commute with
complexification. For a complex multiplier, decompose it into its real part plus `i` times its
imaginary part and use complex linearity of the commutator in the multiplier.
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold TensorProduct

section Complexification

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {r : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, TauCeti.IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, TauCeti.IsComplexificationTopology (W x)]

open TauCeti

local notation "Γℂ⟮" A ", " U "; " n "⟯" => Cₛ^n⟮I; Complexification A, fun x ↦ ℂ ⊗[ℝ] U x⟯

namespace ContMDiffSection

variable {r' : ℕ∞ω}

/-- Complexify an operator on sections by base change, using the canonical equivalences with
sections of the complexified bundles. -/
def complexifyLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯) :
    Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯ :=
  (complexificationEquiv I G r' W).toLinearMap ∘ₗ D.baseChange ℂ ∘ₗ
    (complexificationEquiv I F r V).symm.toLinearMap

/-- The complexified operator applies the original operator separately to the real and imaginary
parts of a section. -/
theorem complexifyLinearMap_apply (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Γℂ⟮F, V; r⟯) :
    complexifyLinearMap D s =
      oneTmulLinearMap I G r' W (D (realPartLinearMap I F r V s)) +
        ITmulLinearMap I G r' W (D (imaginaryPartLinearMap I F r V s)) := by
  simp [complexifyLinearMap, complexificationEquiv_tmul_eq_smul, I_smul_oneTmulLinearMap]

/-- On a section included from the real bundle, complexification evaluates to the inclusion of
the original result. -/
@[simp]
theorem complexifyLinearMap_oneTmulLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Cₛ^r⟮I; F, V⟯) :
    complexifyLinearMap D (oneTmulLinearMap I F r V s) = oneTmulLinearMap I G r' W (D s) := by
  simp [complexifyLinearMap_apply]

/-- Complexification sends the zero operator to the zero operator. -/
@[simp]
theorem complexifyLinearMap_zero :
    complexifyLinearMap (0 : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯) = 0 := by
  simp [complexifyLinearMap]

/-- The real part after the complexified operator is the original operator on the real part. -/
@[simp]
theorem realPartLinearMap_complexifyLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Γℂ⟮F, V; r⟯) :
    realPartLinearMap I G r' W (complexifyLinearMap D s) = D (realPartLinearMap I F r V s) := by
  simp [complexifyLinearMap_apply]

/-- The imaginary part after the complexified operator is the original operator on the imaginary
part. -/
@[simp]
theorem imaginaryPartLinearMap_complexifyLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Γℂ⟮F, V; r⟯) :
    imaginaryPartLinearMap I G r' W (complexifyLinearMap D s) =
      D (imaginaryPartLinearMap I F r V s) := by
  simp [complexifyLinearMap_apply]

end ContMDiffSection

namespace TauCeti

open ContMDiffSection

/-- The commutator with multiplication by a real function commutes with complexification of a
section operator. -/
@[simp]
theorem smulCommutator_ofReal_complexifySectionLinearMap (f : C^r⟮I, M; ℝ⟯)
    (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; G, W⟯) :
    smulCommutator ℂ (ContMDiffMap.ofReal f) (complexifyLinearMap D) =
      complexifyLinearMap (smulCommutator ℝ f D) := by
  refine LinearMap.ext fun s ↦ (ContMDiffSection.complexificationEquivProd I G r W).injective ?_
  apply Prod.ext <;> simp

/-- For a complex multiplier the commutator splits into the complexifications of the
commutators of the original section operator with the real and imaginary parts. -/
theorem smulCommutator_complexifySectionLinearMap (f : C^r⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; G, W⟯) :
    smulCommutator ℂ f (complexifyLinearMap D) =
      complexifyLinearMap (smulCommutator ℝ f.re D) +
        Complex.I • complexifyLinearMap (smulCommutator ℝ f.im D) := by
  calc
    _ = smulCommutator ℂ (ContMDiffMap.ofReal f.re + Complex.I • ContMDiffMap.ofReal f.im)
        (complexifyLinearMap D) := by rw [ContMDiffMap.ofReal_re_add_I_smul_im]
    _ = _ := by
      simp only [smulCommutator_add, smulCommutator_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smulCommutator_ofReal_complexifySectionLinearMap]

/-- Complexification preserves differential-operator order for section operators. -/
theorem complexifySectionLinearMap_mem_differentialOperators {m : ℕ}
    {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; G, W⟯}
    (hD : D ∈ differentialOperators ℝ C^r⟮I, M; ℝ⟯ Cₛ^r⟮I; F, V⟯ Cₛ^r⟮I; G, W⟯ m) :
    complexifyLinearMap D ∈
      differentialOperators ℂ C^r⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ (Γℂ⟮F, V; r⟯) (Γℂ⟮G, W; r⟯) m := by
  induction m generalizing D with
  | zero =>
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun f ↦ ?_
    rw [smulCommutator_complexifySectionLinearMap,
      smulCommutator_eq_zero_of_mem_differentialOperators_zero hD f.re,
      smulCommutator_eq_zero_of_mem_differentialOperators_zero hD f.im]
    simp only [complexifyLinearMap_zero, smul_zero, add_zero]
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun f ↦ ?_
    rw [smulCommutator_complexifySectionLinearMap]
    exact add_mem (ih (smulCommutator_mem_differentialOperators hD f.re))
      (Submodule.smul_mem _ _ (ih (smulCommutator_mem_differentialOperators hD f.im)))

end TauCeti

end Complexification
