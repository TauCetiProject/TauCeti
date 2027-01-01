/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Perfect pairings and spans

A bilinear pairing whose value on two generators is a unit restricts to a perfect pairing between
their cyclic spans, identifying each cyclic span with the dual of the other. The ambient modules
may be different, and the coefficient ring need only be a commutative semiring.

If the pairing `p : M × N → R` identifies `M` with the dual of `N`, for example if it is perfect,
and `b` is a basis of `N`, a family in `M` spans `M` exactly when its families of coordinates
`j ↦ p m (b j)` span all functions on the index of `b`
(`LinearMap.span_range_apply_basis_eq_top_iff`).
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

/-- Let the pairing `p` identify `M` with the dual of `N`, for example a perfect pairing, and let
`b` be a basis of `N`. A family of vectors spans `M` exactly when the families of their coordinates
`j ↦ p m (b j)` span `J → R`. -/
theorem span_range_apply_basis_eq_top_iff {J κ : Type*} {p : M →ₗ[R] N →ₗ[R] R}
    (hp : Function.Bijective p) (b : Module.Basis J R N) {m : κ → M} :
    Submodule.span R (Set.range fun k j ↦ p (m k) (b j)) = ⊤ ↔
      Submodule.span R (Set.range m) = ⊤ := by
  let e : M ≃ₗ[R] (J → R) := (LinearEquiv.ofBijective p hp).trans (b.constr R).symm
  have he : (fun k j ↦ p (m k) (b j)) = e ∘ m := by
    ext k j
    simp [e, Module.Basis.constr_symm_apply]
  rw [he, Set.range_comp, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span]
  exact Submodule.map_eq_top_iff

end LinearMap
