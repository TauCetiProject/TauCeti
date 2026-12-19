/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Rotating a Lagrangian subspace off another one

Let `V` be a finite-dimensional real inner product space with a symplectic form `ω` and an almost
complex structure `J` compatible with it, `ω(v, J w) = ⟪v, w⟫`. The rotations
`R_θ = cos θ + sin θ J` (`TauCeti.AlmostComplexStructure.rotation`) act on `V` as multiplication by
`e^{iθ}`, and they satisfy

`ω(R_a v, R_b w) = cos (b - a) ω(v, w) + sin (b - a) ⟪v, w⟫`

(`TauCeti.SymplecticForm.apply_rotation_rotation`). In particular every `R_θ` preserves `ω`, so it
carries Lagrangian subspaces to Lagrangian subspaces
(`TauCeti.SymplecticForm.IsLagrangian.map_rotation`).

For two isotropic subspaces `L₀` and `L₁`, the angles `θ` at which the rotated subspace `R_θ L₁`
meets `L₀` are rare: in every half-open interval of length `π` there are only finitely many of them
(`TauCeti.SymplecticForm.IsIsotropic.finite_setOf_not_disjoint_map_rotation`). Indeed, if `R_θ w`
and `R_θ' w'` lie in `L₀` for nonzero `w, w' ∈ L₁`, then
`0 = ω(R_θ w, R_θ' w') = sin (θ' - θ) ⟪w, w'⟫`, so `w` and `w'` are orthogonal as soon as
`0 < |θ' - θ| < π`; nonzero pairwise orthogonal vectors are linearly independent, so there are at
most `dim L₁` such angles. Hence every nonempty open interval of angles contains one at which
`R_θ L₁` is transverse to `L₀`
(`TauCeti.SymplecticForm.IsIsotropic.exists_mem_Ioo_disjoint_map_rotation`).

This is how a Cauchy–Riemann operator on the strip `ℝ × [0, 1]` with Lagrangian boundary conditions
`L₀` and `L₁` that are not transverse is reduced to transverse ones: reading sections in the frame
`e^{-θ t J}` replaces the boundary condition `L₁` at `t = 1` by `R_θ L₁`, at the cost of a constant
zeroth-order term.
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L L₀ L₁ : Submodule ℝ V}

/-- **The symplectic form between rotated vectors.** For `J` compatible with `ω`,
`ω(R_a v, R_b w) = cos (b - a) ω(v, w) + sin (b - a) ⟪v, w⟫`, where `R_θ = cos θ + sin θ J`. -/
theorem apply_rotation_rotation (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (a b : ℝ) (v w : V) :
    ω (J.rotation (cos a, sin a) v) (J.rotation (cos b, sin b) w) =
      cos (b - a) * ω v w + sin (b - a) * ⟪v, w⟫ := by
  have h₁ : ω v (J w) = ⟪v, w⟫ := hg v w
  have h₂ : ω (J v) w = -⟪v, w⟫ := by
    rw [← ω.neg_eq, hg, real_inner_comm]
  have h₃ : ω (J v) (J w) = ω v w := by
    rw [hg, real_inner_comm, ← hg, J.apply_apply, ω.apply_neg, ω.neg_eq]
  have h : ∀ x y : V, ω x y = ω.toBilinForm x y := fun _ _ ↦ rfl
  simp only [AlmostComplexStructure.rotation_apply, h, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃, cos_sub, sin_sub]
  ring

/-- For `J` compatible with `ω`, every rotation `R_θ = cos θ + sin θ J` preserves `ω`. -/
theorem apply_rotation_rotation_self (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (θ : ℝ) (v w : V) :
    ω (J.rotation (cos θ, sin θ) v) (J.rotation (cos θ, sin θ) w) = ω v w := by
  rw [apply_rotation_rotation hg]
  simp

/-- The rotation `R_θ = cos θ + sin θ J`, as a linear symplectomorphism of `(V, ω)` for `J`
compatible with `ω`. Its inverse is the rotation `cos θ - sin θ J`. -/
private noncomputable def rotationEquiv (J : AlmostComplexStructure V) (θ : ℝ) : V ≃ₗ[ℝ] V :=
  .ofLinearMap (J.rotation (cos θ, sin θ)).toLinearMap ((-J).rotation (cos θ, sin θ)).toLinearMap
    (by
      ext v
      simpa using congrArg (· v) (J.rotation_comp_rotation_neg (c := (cos θ, sin θ))
        (cos_sq_add_sin_sq θ)))
    (by
      ext v
      simpa using congrArg (· v) (J.rotation_neg_comp_rotation (c := (cos θ, sin θ))
        (cos_sq_add_sin_sq θ)))

/-- For `J` compatible with `ω`, the rotation `R_θ` carries a Lagrangian subspace to a Lagrangian
subspace. -/
theorem IsLagrangian.map_rotation (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL : ω.IsLagrangian L)
    (θ : ℝ) : ω.IsLagrangian (L.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V)) :=
  (IsSymplectomorphism.isLagrangian_map_iff (e := rotationEquiv J θ)
    (isSymplectomorphism_iff.2 (apply_rotation_rotation_self hg θ))).2 hL

/-- **Few angles rotate one isotropic subspace onto another.** Let `J` be compatible with `ω` and
let `L₀` and `L₁` be isotropic subspaces. In every half-open interval
`[a, a + π)` there are only finitely many angles `θ` at which the rotated subspace `R_θ L₁` meets
`L₀` in a nonzero vector, where `R_θ = cos θ + sin θ J`. -/
theorem IsIsotropic.finite_setOf_not_disjoint_map_rotation
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (a : ℝ) :
    {θ ∈ Ico a (a + π) |
      ¬ Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V))}.Finite := by
  set S := {θ ∈ Ico a (a + π) |
    ¬ Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V))}
  -- At each such angle choose a nonzero `w ∈ L₁` with `R_θ w ∈ L₀`.
  have hw : ∀ θ : S, ∃ w ∈ L₁, w ≠ 0 ∧ J.rotation (cos θ, sin θ) w ∈ L₀ := by
    rintro ⟨θ, -, hθ⟩
    obtain ⟨x, hx₀, hx₁, hx⟩ :
        ∃ x ∈ L₀, x ∈ L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V) ∧ x ≠ 0 := by
      by_contra! h
      exact hθ (Submodule.disjoint_def.2 h)
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hx₁
    exact ⟨w, hw, fun h ↦ hx (by simp [h]), hx₀⟩
  choose w hwL₁ hw0 hwL₀ using hw
  -- Vectors chosen at different angles are orthogonal.
  have horth : Pairwise fun θ θ' : S ↦ ⟪w θ, w θ'⟫ = 0 := by
    intro θ θ' hne
    obtain ⟨⟨hθa, hθb⟩, -⟩ := θ.property
    obtain ⟨⟨hθa', hθb'⟩, -⟩ := θ'.property
    have hsin : sin ((θ' : ℝ) - θ) ≠ 0 := by
      rw [Ne, sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith), sub_eq_zero]
      exact fun h ↦ hne (Subtype.ext h.symm)
    have h := apply_rotation_rotation hg θ θ' (w θ) (w θ')
    rw [isIsotropic_iff.1 hL₀ _ (hwL₀ θ) _ (hwL₀ θ'), isIsotropic_iff.1 hL₁ _ (hwL₁ θ) _ (hwL₁ θ'),
      mul_zero, zero_add, eq_comm, mul_eq_zero] at h
    exact h.resolve_left hsin
  have : Finite S := (linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) hw0 horth).finite
  exact Set.toFinite S

/-- **Rotating an isotropic subspace off another one.** Let `J` be compatible with `ω` and let `L₀`
and `L₁` be isotropic subspaces. Every nonempty open interval
contains an angle `θ` at which the rotated subspace `R_θ L₁` is transverse to `L₀`, where
`R_θ = cos θ + sin θ J`. -/
theorem IsIsotropic.exists_mem_Ioo_disjoint_map_rotation
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) {a b : ℝ}
    (hab : a < b) :
    ∃ θ ∈ Ioo a b, Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V)) := by
  have hc : a < min b (a + π) := lt_min hab (by linarith [pi_pos])
  obtain ⟨θ, hθ, hθS⟩ := ((Ioo_infinite hc).sdiff
    (hL₀.finite_setOf_not_disjoint_map_rotation hg hL₁ a)).nonempty
  refine ⟨θ, ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩, ?_⟩
  by_contra h
  exact hθS ⟨⟨hθ.1.le, hθ.2.trans_le (min_le_right _ _)⟩, h⟩

end TauCeti.SymplecticForm
