/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KKTheory.TechnicalTheorem.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.Graded.Multiplier
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.SigmaUnital

/-!
# Kasparov's technical theorem on a countably generated Hilbert module

For a countably generated graded Hilbert module `E`, the algebra `K(E)` of module-compact
operators is σ-unital and its multiplier algebra is the algebra of adjointable operators, so
Kasparov's technical theorem applies to it.

## Main declarations

* `TauCeti.CStarModuleGrading.exists_add_eq_one_of_gradedDerives`: the technical theorem for
  adjointable operators on `E` modulo module-compact operators.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 12.4.2.
-/

public section

open CStarModule TauCeti.AdjointableMap
open scoped MultiplierAlgebra

namespace TauCeti.CStarModuleGrading

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [CompleteSpace E] (S : CStarModuleGrading γ E)

/-- **Kasparov's technical theorem** on a countably generated graded Hilbert module. Let `A₁` and
`A₂` be σ-unital C⋆-subalgebras of the adjointable operators on `E` with `A₁ * A₂` module-compact,
where `A₁` is stable under the grading, and let `Δ` be a separable set of homogeneous operators
graded-deriving `A₁`. Then there are even positive operators `M` and `N` with `M + N = 1` such
that `M * A₁`, `N * A₂` and `[M, Δ]` are module-compact. -/
theorem exists_add_eq_one_of_gradedDerives (hE : IsCountablyGenerated A E)
    (A₁ A₂ : NonUnitalStarSubalgebra ℂ (AdjointableMap A E E))
    [IsClosed (A₁ : Set (AdjointableMap A E E))] [IsClosed (A₂ : Set (AdjointableMap A E E))]
    (h₁ : ∃ h : A₁, TauCeti.CStarAlgebra.IsStrictlyPositive h)
    (h₂ : ∃ h : A₂, TauCeti.CStarAlgebra.IsStrictlyPositive h)
    (hγ : ∀ a ∈ A₁, S.operatorGrading a ∈ A₁)
    (h₁₂ : ∀ a ∈ A₁, ∀ b ∈ A₂, a * b ∈ compactOperator A E E)
    {Δ : Set (AdjointableMap A E E)} (hΔ : TopologicalSpace.IsSeparable Δ)
    (hd : ∀ d ∈ Δ, S.operatorGrading.GradedDerives A₁ d) :
    ∃ M N : AdjointableMap A E E, M ∈ S.operatorGrading.even ∧ N ∈ S.operatorGrading.even ∧
      0 ≤ M ∧ 0 ≤ N ∧ M + N = 1 ∧ (∀ a ∈ A₁, M * a ∈ compactOperator A E E) ∧
      (∀ a ∈ A₂, N * a ∈ compactOperator A E E) ∧
      ∀ d ∈ Δ, M * d - d * M ∈ compactOperator A E E := by
  let J := (compactOperatorIdeal A E).toNonUnitalStarSubalgebra
  let := CStarAlgebra.spectralOrder J
  have := CStarAlgebra.spectralOrderedRing J
  let := CStarAlgebra.spectralOrder 𝓜(ℂ, J)
  have := CStarAlgebra.spectralOrderedRing 𝓜(ℂ, J)
  set Φ := multiplierStarAlgEquiv A E
  let Ψ : AdjointableMap A E E →⋆ₙₐ[ℂ] 𝓜(ℂ, J) := NonUnitalStarAlgHom.ofClass Φ
  have hΦi : Isometry Φ := StarAlgEquiv.isometry Φ
  have hgr : S.operatorGrading.IsGradedHom S.compactOperatorGrading.multiplier Ψ :=
    StarGrading.isGradedHom_iff.mpr fun T ↦ (S.multiplier_compactOperatorGrading T).symm
  have hmem (T) : Ψ T ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J ↔ T ∈ compactOperator A E E :=
    multiplierStarAlgEquiv_mem_coeTwoSidedIdeal_iff
  obtain ⟨M, N, hM, hN, hM0, hN0, hMN, hMA, hNA, hMd⟩ :=
    S.compactOperatorGrading.exists_add_eq_one_of_gradedDerives
      ((isCountablyGenerated_iff_of_starAlgEquiv
        (compactOperatorIdeal A E).toNonUnitalStarSubalgebraEquiv.symm).mp hE)
      (A₁.map Ψ) (A₂.map Ψ) (A₁.exists_isStrictlyPositive_map Ψ h₁)
      (A₂.exists_isStrictlyPositive_map Ψ h₂)
      (fun _ hx ↦ by
        obtain ⟨a, ha, rfl⟩ := NonUnitalStarSubalgebra.mem_map.mp hx
        exact NonUnitalStarSubalgebra.mem_map.mpr ⟨_, hγ a ha, hgr.map_apply a⟩)
      (fun _ hx _ hy ↦ by
        obtain ⟨a, ha, rfl⟩ := NonUnitalStarSubalgebra.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := NonUnitalStarSubalgebra.mem_map.mp hy
        rw [← map_mul]
        exact (hmem _).mpr (h₁₂ a ha b hb))
      (Δ := Ψ '' Δ) (hΔ.image hΦi.continuous)
      (by
        rintro _ ⟨d, hd', rfl⟩
        rw [NonUnitalStarSubalgebra.coe_map]
        exact hgr.map_gradedDerives (hd d hd'))
  have hΨ (m) : Ψ (Φ.symm m) = m := Φ.apply_symm_apply m
  have hgr' : (compactOperatorGrading S).multiplier.IsGradedHom S.operatorGrading
      (NonUnitalStarAlgHom.ofClass Φ.symm) := StarGrading.isGradedHom_iff.mpr fun m ↦
    Φ.symm_apply_eq.mpr ((hgr.map_apply (Φ.symm m)).trans (congrArg _ (hΨ m))).symm
  refine ⟨Φ.symm M, Φ.symm N, hgr'.map_mem_even hM, hgr'.map_mem_even hN, map_nonneg Φ.symm hM0,
    map_nonneg Φ.symm hN0, by rw [← map_add, hMN, map_one],
    fun a ha ↦ (hmem _).mp ?_, fun a ha ↦ (hmem _).mp ?_, fun d hd' ↦ (hmem _).mp ?_⟩
  · rw [map_mul, hΨ]
    exact hMA _ ⟨a, ha, rfl⟩
  · rw [map_mul, hΨ]
    exact hNA _ ⟨a, ha, rfl⟩
  · rw [map_sub, map_mul, map_mul, hΨ]
    exact hMd _ ⟨d, hd', rfl⟩

end TauCeti.CStarModuleGrading
