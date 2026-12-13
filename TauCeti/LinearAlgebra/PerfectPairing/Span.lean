/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Pairings between cyclic spans

A bilinear pairing whose value on two generators is a unit restricts to a perfect pairing between
their cyclic spans, identifying each cyclic span with the dual of the other. The ambient modules
may be different, and the coefficient ring need only be a commutative semiring.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

private theorem compl₁₂_span_singleton_bijective_of_isUnit (B : M →ₗ[R] N →ₗ[R] R)
    {x : M} {y : N} (hxy : IsUnit (B x y)) :
    Function.Bijective (B.compl₁₂ (R ∙ x).subtype (R ∙ y).subtype) := by
  obtain ⟨u, hu⟩ := hxy
  have hy : y ∈ R ∙ y := Submodule.mem_span_singleton_self y
  refine ⟨fun v w hvw ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp v.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.property
    have hval : b * (u : R) = c * (u : R) := by
      simpa [← hb, ← hc, hu, smul_eq_mul] using DFunLike.congr_fun hvw ⟨y, hy⟩
    exact Subtype.ext <| by rw [← hb, ← hc, u.mul_left_inj.mp hval]
  · refine ⟨⟨(↑u⁻¹ * f ⟨y, hy⟩) • x,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)⟩, ?_⟩
    ext z
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp z.property
    have hz : z = b • (⟨y, hy⟩ : R ∙ y) := Subtype.ext hb.symm
    rw [hz, map_smul, map_smul]
    simp [← hu, smul_eq_mul, mul_right_comm (↑u⁻¹ : R)]

/-- A bilinear pairing whose value on two generators is a unit restricts to a perfect pairing
between their cyclic spans. -/
theorem isPerfPair_compl₁₂_span_singleton_of_isUnit (B : M →ₗ[R] N →ₗ[R] R)
    {x : M} {y : N} (hxy : IsUnit (B x y)) :
    (B.compl₁₂ (R ∙ x).subtype (R ∙ y).subtype).IsPerfPair where
  bijective_left := compl₁₂_span_singleton_bijective_of_isUnit B hxy
  bijective_right := by
    have hflip : (B.compl₁₂ (R ∙ x).subtype (R ∙ y).subtype).flip =
        B.flip.compl₁₂ (R ∙ y).subtype (R ∙ x).subtype := by
      ext
      rfl
    rw [hflip]
    exact compl₁₂_span_singleton_bijective_of_isUnit B.flip hxy

end LinearMap
