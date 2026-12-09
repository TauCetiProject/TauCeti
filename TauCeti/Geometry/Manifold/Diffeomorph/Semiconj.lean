/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Tangent subspaces and derivative estimates through a diffeomorphism

A diffeomorphism `h : M → N` pushes a family of tangent subspaces on `M` forward to a family on
`N`, taking the subspace at `x` to its image under `Dh_x` at `h x`
(`Diffeomorph.pushTangentSubspace`); equivalently, the pushed subspace at `y` is the preimage of
the subspace at `h⁻¹ y` under `D(h⁻¹)_y` (`Diffeomorph.pushTangentSubspace_eq_comap`).

When `h` semiconjugates `f : M → M` to `g : N → N`, pushing a tangent subspace through `Dh` commutes
with mapping it by the dynamics (`Diffeomorph.map_mfderiv_map_mfderiv_of_semiconj`), and a
derivative estimate for `f` transfers to `g` along `Dh`, scaled by bounds for `‖Dh‖` and
`‖D(h⁻¹)‖` (`Diffeomorph.norm_mfderiv_apply_le_of_semiconj`). These are the linear-algebra steps
in transporting hyperbolic splittings along a conjugacy.
-/

public section

open Bundle ContinuousLinearMap Filter Function
open scoped ContDiff Manifold

namespace Diffeomorph

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- The pushforward of a family of tangent subspaces along a diffeomorphism `h`: at `y` it is the
image of the subspace at `h⁻¹ y` under `Dh_(h⁻¹ y)`. -/
noncomputable def pushTangentSubspace (h : M ≃ₘ^n⟮I, J⟯ N)
    (V : ∀ x : M, Submodule 𝕜 (TangentSpace I x)) (y : N) : Submodule 𝕜 (TangentSpace J y) :=
  -- The image lies in the tangent space at `h (h⁻¹ y)`, which is the point `y`; every tangent
  -- space `TangentSpace J z` is `F`, so it is used as a subspace at `y` directly. A cast along
  -- `h (h⁻¹ y) = y` would not reduce at `y = h x` and would only obstruct the lemmas below.
  (V (h.symm y)).map (mfderiv I J h (h.symm y)).toLinearMap

/-- At any point `y = h x`, the pushed subspace is the image of the subspace at `x` under
`Dh_x`. -/
theorem pushTangentSubspace_apply_of_eq (h : M ≃ₘ^n⟮I, J⟯ N)
    (V : ∀ x : M, Submodule 𝕜 (TangentSpace I x)) {x : M} {y : N} (hxy : h x = y) :
    h.pushTangentSubspace V y = (V x).map (mfderiv I J h x).toLinearMap := by
  -- The subspaces at the base points `h z` are read in the common fibre `F` over `y`.
  let W (z : M) : Submodule 𝕜 (TangentSpace J y) := (V z).map (mfderiv I J h z).toLinearMap
  exact congrArg W (by rw [← hxy, h.symm_apply_apply])

/-- The pushed subspace at `h x` is the image of the subspace at `x` under `Dh_x`. -/
@[simp]
theorem pushTangentSubspace_apply_image (h : M ≃ₘ^n⟮I, J⟯ N)
    (V : ∀ x : M, Submodule 𝕜 (TangentSpace I x)) (x : M) :
    h.pushTangentSubspace V (h x) = (V x).map (mfderiv I J h x).toLinearMap :=
  h.pushTangentSubspace_apply_of_eq V rfl

/-- The pushed subspace at `y` is the preimage of the subspace at `h⁻¹ y` under `D(h⁻¹)_y`. -/
theorem pushTangentSubspace_eq_comap (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (V : ∀ x : M, Submodule 𝕜 (TangentSpace I x)) (y : N) :
    h.pushTangentSubspace V y = (V (h.symm y)).comap (mfderiv J I h.symm y).toLinearMap := by
  obtain ⟨x, rfl⟩ : ∃ x, h x = y := h.surjective y
  -- `V` is evaluated at `h.symm (h x)`, which is the point `x`; every `TangentSpace I z` is `E`,
  -- so the subspaces at the two base points are compared along `congrArg`, as intended.
  let W (z : M) : Submodule 𝕜 (TangentSpace J (h x)) :=
    (V z).comap (mfderiv J I h.symm (h x)).toLinearMap
  refine Eq.trans ?_ (congrArg W (h.symm_apply_apply x).symm)
  rw [pushTangentSubspace_apply_image]
  ext v
  refine ⟨?_, fun hv ↦ ⟨_, hv, h.mfderiv_apply_mfderiv_symm_apply hn x v⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact Submodule.mem_comap.mpr ((h.mfderiv_symm_apply_mfderiv_apply hn x w).symm ▸ hw)

/-- If `h` semiconjugates `f` to `g`, pushing a tangent subspace through `Dh` commutes with mapping
it by the dynamics. -/
theorem map_mfderiv_map_mfderiv_of_semiconj (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {f : M → M}
    {g : N → N} (hc : Semiconj h f g) (x : M) (V : Submodule 𝕜 (TangentSpace I x)) :
    (V.map (mfderiv I J h x).toLinearMap).map (mfderiv J J g (h x)).toLinearMap =
      (V.map (mfderiv I I f x).toLinearMap).map (mfderiv I J h (f x)).toLinearMap := by
  -- The two sides are subspaces of the tangent spaces at `g (h x)` and `h (f x)`, equal points by
  -- `hc x`; both tangent spaces are `F`, and the equation is stated in that common fibre.
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext v
  exact h.mfderiv_apply_mfderiv_of_comp_eventuallyEq hn (.of_forall hc) v

end General

section Riemannian

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)] {n : ℕ∞ω}

/-- If `h` semiconjugates `f` to `g`, an estimate `‖Df_x v‖ ≤ C ‖v‖` transfers to
`‖Dg_(h x) (Dh_x v)‖ ≤ A C B ‖Dh_x v‖`, for bounds `A` on `‖Dh_(f x)‖` and `B` on
`‖D(h⁻¹)_(h x)‖`. -/
theorem norm_mfderiv_apply_le_of_semiconj (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {f : M → M}
    {g : N → N} (hc : Semiconj h f g) {x : M} {v : TangentSpace I x} {A B C : ℝ}
    (hforward : ‖mfderiv I J h (f x)‖ ≤ A)
    (hbackward : ‖mfderiv J I h.symm (h x)‖ ≤ B)
    (hv : ‖mfderiv I I f x v‖ ≤ C * ‖v‖) :
    ‖mfderiv J J g (h x) (mfderiv I J h x v)‖ ≤ A * C * B * ‖mfderiv I J h x v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hA : 0 ≤ A := (opNorm_nonneg _).trans hforward
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv) (norm_pos_iff.mpr hv0)
  have hx : h (f x) = g (h x) := hc x
  have heq := h.mfderiv_apply_mfderiv_of_comp_eventuallyEq hn (.of_forall hc) v
  -- The tangent spaces at `h (f x)` and `g (h x)` are both `F`, so after rewriting the base
  -- point the norm of `heq`'s two sides is taken in the same fibre; this is intended.
  have hnorm :
      ‖mfderiv J J g (h x) (mfderiv I J h x v)‖ = ‖mfderiv I J h (f x) (mfderiv I I f x v)‖ := by
    rw [← hx]
    exact congrArg (fun w : TangentSpace J (h (f x)) ↦ ‖w‖) heq
  have hinverse : ‖v‖ ≤ B * ‖mfderiv I J h x v‖ := by
    have hlen :=
      congrArg (fun w : TangentSpace I (h.symm (h x)) ↦ ‖w‖)
        (h.mfderiv_symm_apply_mfderiv_apply hn x v)
    -- Every `TangentSpace I y` is `E`, so the fixed vector `v` is measured in the fibre over a
    -- varying base point `y`; transporting along `h.symm (h x) = x` gives the norm at `x`.
    have hbase := congrArg (fun y : M ↦ @norm (TangentSpace I y) inferInstance v)
      (h.symm_apply_apply x)
    exact (hlen.trans hbase).symm.le.trans (le_of_opNorm_le _ hbackward _)
  rw [hnorm]
  calc
    _ ≤ A * ‖mfderiv I I f x v‖ := le_of_opNorm_le _ hforward _
    _ ≤ A * (C * (B * ‖mfderiv I J h x v‖)) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hinverse hC)) hA
    _ = _ := by ring

end Riemannian

end Diffeomorph
