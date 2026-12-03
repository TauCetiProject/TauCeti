/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Existence of Fortin operators

Let `A : V →L[𝕜] StrongDual 𝕜 H` be a bounded bilinear form, `A v w = a(v, w)`, on a normed
trial space `V` and an inner product test space `H`, and let `X ≤ V` and `Y ≤ H` be subspaces.
A *Fortin operator* for `(X, Y)` is a map `P : H → Y` with `a(v, P w) = a(v, w)` for all `v ∈ X`
and `w ∈ H`, and `γ ‖P w‖ ≤ ‖w‖`. Fortin's criterion says that such an operator transfers an
inf-sup condition on `V × H` to the discrete pair `X × Y`, with the constant multiplied by `γ`.

This file proves the converse: if `X` is finite-dimensional, `Y` is complete and the discrete
inf-sup condition `α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` holds on `X` with `α > 0`, there is a
continuous linear idempotent Fortin operator with `γ = α / ‖A‖`. So the discrete inf-sup
condition is equivalent to the existence of a uniformly bounded Fortin operator, which is how
it is verified for concrete pairs of finite element spaces.

The operator is built from the map `T : Y → X^*`, `T y = a(·, y)`. The discrete inf-sup
condition makes its transpose injective, so `T` is onto because `X` is finite-dimensional, and
`T` restricts to an isomorphism from the orthogonal complement in `Y` of its kernel onto `X^*`.
Then `P w` is the preimage of `a(·, w)` under this isomorphism. Every element `y` of that
complement is the Riesz representative of `a(v₀, ·)` on `Y` for some `v₀ ∈ X`, which gives
`α ‖P w‖ ≤ ‖A‖ ‖w‖`.

## Main results

* `ContinuousLinearMap.exists_fortin_of_infSup`: the converse of Fortin's criterion.

The completeness of `Y` cannot be dropped: if `H = ℓ²`, `Y` is the dense subspace of finitely
supported sequences, `h ∈ ℓ² \ Y` and `a(v, w) = v ⟪h, w⟫` on `V = X = ℝ`, the discrete inf-sup
condition holds with `α = ‖h‖ = ‖A‖`, but a Fortin operator with `‖P w‖ ≤ ‖w‖` would force
`h ∈ Y`. Finite-dimensional subspaces are complete, so the statement covers finite-dimensional
`Y`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 26.9 (ii).
-/

public section

open Module RCLike

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The map `w ↦ a(·, w)` from the test space to the algebraic dual of the trial space `X`. -/
private noncomputable def testMap (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V) :
    H →ₗ[𝕜] Dual 𝕜 X :=
  coeLM 𝕜 ∘ₗ ((A.comp X.subtypeL).flip : H →ₗ[𝕜] StrongDual 𝕜 X)

private theorem testMap_apply (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V) (w : H)
    (v : X) : testMap A X w v = A v w := by
  simp [testMap]

/-- The test functions `y ∈ Y` with `a(·, y) = 0` on `X` form a closed subspace of `Y`. -/
private theorem isClosed_ker_testMap_comp (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 H) : IsClosed (LinearMap.ker (testMap A X ∘ₗ Y.subtype) : Set Y) := by
  have : (LinearMap.ker (testMap A X ∘ₗ Y.subtype) : Set Y) =
      ⋂ v : X, (fun y : Y ↦ A v y) ⁻¹' {0} := by
    ext y
    simp [LinearMap.ext_iff, testMap_apply]
  rw [this]
  exact isClosed_iInter fun v ↦ isClosed_singleton.preimage (by fun_prop)

/-- Under the discrete inf-sup condition on a finite-dimensional `X`, every linear functional on
`X` is `a(·, y)` for some `y ∈ Y`: the transpose `v ↦ a(v, ·)|_Y` is injective. -/
private theorem surjective_testMap_comp (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) :
    Function.Surjective (testMap A X ∘ₗ Y.subtype) := by
  rw [← LinearMap.flip_flip (testMap A X ∘ₗ Y.subtype), LinearMap.flip_surjective_iff₁,
    injective_iff_map_eq_zero]
  intro v hv
  have h0 : (A v).comp Y.subtypeL = 0 := ext fun z ↦ by
    simpa [testMap_apply] using LinearMap.congr_fun hv z
  have := hstab v
  rw [h0, norm_zero] at this
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hα)

/-- An element of `Y` orthogonal to every `y ∈ Y` with `a(·, y) = 0` on `X` is the Riesz
representative of `a(v₀, ·)` on `Y` for some `v₀ ∈ X`. -/
private theorem exists_apply_eq_inner_of_mem_orthogonal (A : V →L[𝕜] StrongDual 𝕜 H)
    (X : Submodule 𝕜 V) (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] {y : Y}
    (hy : y ∈ (LinearMap.ker (testMap A X ∘ₗ Y.subtype))ᗮ) :
    ∃ v₀ : X, ∀ z : Y, A v₀ z = ⟪y, z⟫_𝕜 := by
  have hmem : (innerₛₗ 𝕜 y : Dual 𝕜 Y) ∈
      (LinearMap.ker (testMap A X ∘ₗ Y.subtype)).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun z hz ↦ by
      simpa using Submodule.inner_left_of_mem_orthogonal hz hy
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hmem
  obtain ⟨v₀, hv₀⟩ := hmem
  exact ⟨v₀, fun z ↦ by simpa [testMap_apply] using LinearMap.congr_fun hv₀ z⟩

/-- The stability estimate behind the converse of Fortin's criterion: under the discrete
inf-sup condition, an element `y` of the orthogonal complement in `Y` of the kernel of
`y ↦ a(·, y)` with `a(·, y) = a(·, w)` on `X` satisfies `α ‖y‖ ≤ ‖A‖ ‖w‖`. -/
private theorem mul_norm_le_of_mem_orthogonal (A : V →L[𝕜] StrongDual 𝕜 H)
    (X : Submodule 𝕜 V) (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) {y : Y}
    (hy : y ∈ (LinearMap.ker (testMap A X ∘ₗ Y.subtype))ᗮ) {w : H}
    (hyw : ∀ v : X, A v y = A v w) : α * ‖y‖ ≤ ‖A‖ * ‖w‖ := by
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_inner_of_mem_orthogonal A X Y hy
  -- `α ‖v₀‖ ≤ ‖a(v₀, ·)|_Y‖ = ‖y‖` and `‖y‖² = re a(v₀, y) = re a(v₀, w) ≤ ‖A‖ ‖v₀‖ ‖w‖`.
  have hv₀y : α * ‖v₀‖ ≤ ‖y‖ := (hstab v₀).trans <| opNorm_le_bound _ (norm_nonneg y) fun z ↦ by
    simpa only [comp_apply, Submodule.subtypeL_apply, hv₀] using norm_inner_le_norm y z
  have hsq : ‖y‖ ^ 2 ≤ ‖A‖ * ‖v₀‖ * ‖w‖ :=
    calc ‖y‖ ^ 2 = re (A v₀ w) := by rw [← hyw, hv₀, ← norm_sq_eq_re_inner]
      _ ≤ ‖A v₀ w‖ := re_le_norm _
      _ ≤ ‖A v₀‖ * ‖w‖ := le_opNorm _ _
      _ ≤ ‖A‖ * ‖v₀‖ * ‖w‖ := by gcongr; exact le_opNorm _ _
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy0
  · rw [← hy0, mul_zero]; positivity
  refine le_of_mul_le_mul_right ?_ hy0
  calc α * ‖y‖ * ‖y‖ = α * ‖y‖ ^ 2 := by ring
    _ ≤ α * (‖A‖ * ‖v₀‖ * ‖w‖) := by gcongr
    _ = ‖A‖ * ‖w‖ * (α * ‖v₀‖) := by ring
    _ ≤ ‖A‖ * ‖w‖ * ‖y‖ := by gcongr

/-- **Converse of Fortin's criterion.** Let `X ≤ V` be finite-dimensional and `Y ≤ H` a
complete subspace of an inner product space, and let the discrete inf-sup condition
`α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` hold on `X` with `α > 0`. Then there is a continuous linear
Fortin operator `P : H →L[𝕜] Y`: it is idempotent, `a(v, P w) = a(v, w)` for `v ∈ X`, and
`(α / ‖A‖) ‖P w‖ ≤ ‖w‖`. -/
theorem exists_fortin_of_infSup (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] [CompleteSpace Y] {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) :
    ∃ P : H →L[𝕜] Y, (∀ w, P (P w : H) = P w) ∧ (∀ (v : X) (w : H), A v (P w) = A v w) ∧
      ∀ w, α / ‖A‖ * ‖P w‖ ≤ ‖w‖ := by
  -- `T y = a(·, y)` on `X` is onto, and its kernel `K` is a closed subspace of `Y`.
  set T := testMap A X ∘ₗ Y.subtype
  set K := LinearMap.ker T
  have : CompleteSpace K := (isClosed_ker_testMap_comp A X Y).completeSpace_coe
  have hsurj : Function.Surjective T := surjective_testMap_comp A X Y hα hstab
  -- `T` restricts to an isomorphism `e : Kᗮ ≃ Xᵛ`.
  have he : Function.Bijective (T ∘ₗ Kᗮ.subtype) := by
    refine ⟨LinearMap.ker_eq_bot.1 <| (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_, fun f ↦ ?_⟩
    · exact Subtype.ext <| (Submodule.mem_bot 𝕜).1 <|
        K.inf_orthogonal_eq_bot ▸ Submodule.mem_inf.2 ⟨hy, y.property⟩
    · obtain ⟨y, rfl⟩ := hsurj f
      refine ⟨⟨y - K.starProjection y, K.sub_starProjection_mem_orthogonal y⟩, ?_⟩
      simp [LinearMap.mem_ker.1 (K.starProjection_apply_mem y)]
  set e := LinearEquiv.ofBijective _ he
  have hTe (f : Dual 𝕜 X) : T (e.symm f) = f := e.apply_symm_apply f
  -- `P w = e⁻¹ a(·, w)`.
  let P₀ : H →ₗ[𝕜] Y := Kᗮ.subtype ∘ₗ e.symm.toLinearMap ∘ₗ testMap A X
  have hP₀ (w : H) : P₀ w = Kᗮ.subtype (e.symm (testMap A X w)) := rfl
  have hTP (w : H) : testMap A X (P₀ w) = testMap A X w := by
    simpa [hP₀, T] using hTe (testMap A X w)
  have hfortin (v : X) (w : H) : A v (P₀ w) = A v w := by
    simpa [testMap_apply] using LinearMap.congr_fun (hTP w) v
  have hstab' (w : H) : α * ‖P₀ w‖ ≤ ‖A‖ * ‖w‖ :=
    mul_norm_le_of_mem_orthogonal A X Y hα hstab (e.symm _).property (hfortin · w)
  have hbound (w : H) : ‖P₀ w‖ ≤ ‖A‖ / α * ‖w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hα]
    exact hstab' w
  refine ⟨P₀.mkContinuous _ hbound, fun w ↦ ?_, hfortin, fun w ↦ ?_⟩
  · -- `P₀` depends on `w` only through `a(·, w)` on `X`, which `P₀ w` reproduces.
    rw [LinearMap.mkContinuous_apply, LinearMap.mkContinuous_apply, hP₀ (P₀ w : H), hTP, hP₀]
  · rw [LinearMap.mkContinuous_apply]
    rcases (norm_nonneg A).eq_or_lt with hA | hA
    · rw [← hA, div_zero, zero_mul]; exact norm_nonneg w
    rw [div_mul_eq_mul_div, div_le_iff₀' hA]
    exact hstab' w

end ContinuousLinearMap
