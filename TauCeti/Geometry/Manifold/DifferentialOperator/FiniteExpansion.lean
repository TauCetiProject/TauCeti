/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Projective
import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
import TauCeti.Geometry.Manifold.VectorField.DualFrame
import TauCeti.RingTheory.Derivation.DifferentialOperator.FiniteExpansion

/-!
# Differential operators on a compact manifold are determined by finitely many values

Let `M` be a compact manifold without boundary and `E`, `F` smooth complex vector bundles over `M`
of finite rank. This file shows that the differential operators `P : Γ(E) → Γ(F)` of order at most
`m`, in Grothendieck's sense for commutators with multiplication by complex-valued smooth functions
(`TauCeti.differentialOperators`), are determined by their values on finitely many sections, through
one formula: there are sections `w₁, …, w_k` of `E` and scalar-valued differential operators
`D₁, …, D_k : Γ(E) → C^∞(M, ℂ)` of order at most `m` such that

`P u = ∑ⱼ Dⱼ(u) P(wⱼ)`

for all such `P` and all `u`
(`TauCeti.exists_forall_mem_differentialOperators_section_apply_eq_sum`).
So a family of differential operators is a combination of the fixed operators `Dⱼ` with the sections
`P(wⱼ)` as coefficients, and it depends on parameters as well as these sections do.

This is the case of smooth sections of the algebraic statement
`TauCeti.exists_forall_mem_differentialOperators_apply_eq_sum`. The sections of `E` are a finite
projective module over the smooth functions (`ContMDiffSection.projective_of_compactSpace`), and for
smooth functions `uₖ` and vector fields `Xₖ` with `v = ∑ₖ duₖ(v) Xₖ`
(`TauCeti.Manifold.exists_fin_sum_mvfderiv_smul_eq`), every derivation `δ : C^∞(M, ℂ) → Γ(F)`
satisfies `δ g = ∑ₖ Xₖ(g) δ(uₖ)`: at a point `x`, the function
`g - g(x) - ∑ₖ Xₖ(g)(x) (uₖ - uₖ(x))` vanishes with its differential, so it is a sum of products of
functions vanishing at `x`, on which `δ` vanishes at `x`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

omit [FiniteDimensional ℝ EM] [T2Space M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] in
/-- A derivation of the smooth functions into the sections of a bundle vanishes at `x` on the
square of the ideal of functions vanishing at `x`. -/
private theorem derivation_apply_eq_zero_of_mem_sq
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; W, F⟯) {x : M} {h : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hh : h ∈ complexSmoothVanishingIdeal I x ^ 2) : δ h x = 0 := by
  rw [sq] at hh
  refine Submodule.mul_induction_on hh (fun a ha b hb ↦ ?_) fun a b ha hb ↦ ?_
  · rw [mem_complexSmoothVanishingIdeal_iff] at ha hb
    simp [ha, hb]
  · simp [ha, hb]

variable (I M W F) in
/-- On a compact manifold there are finitely many complex-valued smooth functions `u k` and
derivations `X k` such that `δ g = ∑ k, X k g • δ (u k)` for every derivation `δ` into the smooth
sections of a complex vector bundle. -/
private theorem exists_fin_forall_derivation_apply_eq_sum :
    ∃ (m : ℕ) (u : Fin m → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
      (X : Fin m → Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯),
      ∀ (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; W, F⟯) (g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯),
        δ g = ∑ k, X k g • δ (u k) := by
  obtain ⟨m, u, X, hX⟩ := Manifold.exists_fin_sum_mvfderiv_smul_eq I M
  let Y (k : Fin m) := Derivation.complexify (vectorFieldDerivation (X k))
  have hY (k : Fin m) (g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) : Y k g x = mvfderiv I g x (X k x) :=
    ContMDiffSection.complexify_vectorFieldDerivation_apply_apply _ _ _
  refine ⟨m, fun k ↦ ContMDiffMap.ofReal (u k), Y, fun δ g ↦ ContMDiffSection.ext fun x ↦ ?_⟩
  -- Subtract from `g` its first-order part at `x` in the functions `u k`.
  set h₀ := g - ∑ k, Y k g x • ContMDiffMap.ofReal (u k) with hh₀
  set h := h₀ - algebraMap ℂ _ (h₀ x) with hh
  have hYu (j k : Fin m) : Y j (ContMDiffMap.ofReal (u k)) x = mvfderiv I (u k) x (X j x) := by
    simp [Y]
  have hYh (j : Fin m) : Y j h x = 0 := by
    have h₁ : Y j g x = ∑ k, Y k g x * mvfderiv I (u k) x (X j x) := by
      rw [hY]
      conv_lhs => rw [← hX x (X j x), map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Complex.real_smul, mul_comm, hY]
    simp only [hh, hh₀, map_sub, Derivation.map_algebraMap, sub_zero, map_sum, Derivation.map_smul]
    simp [hYu, ← h₁]
  have hmem : h ∈ complexSmoothVanishingIdeal I x ^ 2 := by
    refine (mem_complexSmoothVanishingIdeal_sq_iff x h).2 ⟨by simp [hh], ?_⟩
    ext v
    conv_lhs => rw [← hX x v, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, ← hY, hYh, smul_zero]
  have h₂ := derivation_apply_eq_zero_of_mem_sq δ hmem
  simp only [hh, hh₀, map_sub, Derivation.map_algebraMap, sub_zero, map_sum,
    Derivation.map_smul] at h₂
  simpa [sub_eq_zero] using h₂

/-- **Differential operators are determined by finitely many values.** Let `E` and `F` be smooth
complex vector bundles over a compact manifold `M` without boundary. There are finitely many smooth
sections `w j` of `E` and differential operators `D j : Γ(E) → C^∞(M, ℂ)` of order at most `m` such
that `P u = ∑ j, D j u • P (w j)` for every differential operator `P : Γ(E) → Γ(F)` of order at most
`m` and every smooth section `u` of `E`. The order is Grothendieck's, for commutators with
multiplication by complex-valued smooth functions. -/
theorem exists_forall_mem_differentialOperators_section_apply_eq_sum
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
    [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E I] (m : ℕ) :
    ∃ (k : ℕ)
      (D : Fin k → differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯
        C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ m)
      (w : Fin k → Cₛ^∞⟮I; V, E⟯),
      ∀ P ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯ Cₛ^∞⟮I; W, F⟯ m,
        ∀ u, P u = ∑ j, (D j).val u • P (w j) := by
  have := ContMDiffSection.finite_of_compactSpace (I := I) (W := V) (F := E)
  have := ContMDiffSection.projective_of_compactSpace (I := I) (W := V) (F := E)
  obtain ⟨_, _, _, hX⟩ := exists_fin_forall_derivation_apply_eq_sum I M W F
  exact exists_forall_mem_differentialOperators_apply_eq_sum hX m

end TauCeti
