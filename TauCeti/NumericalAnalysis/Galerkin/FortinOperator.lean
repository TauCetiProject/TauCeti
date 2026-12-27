/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Helly

/-!
# Existence of Fortin operators

Let `A : V →L[𝕜] StrongDual 𝕜 H` be a bounded bilinear form, `A v w = a(v, w)`, on a normed
trial space `V` and an inner product test space `H`, and let `X ≤ V` and `Y ≤ H` be subspaces.
A *Fortin operator* for `(X, Y)` is a map `P : H → Y` with `a(v, P w) = a(v, w)` for all `v ∈ X`
and `w ∈ H`, and `γ ‖P w‖ ≤ ‖w‖` for some `γ > 0`. Fortin's criterion says that such an
operator transfers an inf-sup condition on `V × H` to the discrete pair `X × Y`, with the
constant multiplied by `γ`.

This file proves the converse: if `X` is finite-dimensional, `Y` is complete and the discrete
inf-sup condition `α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` holds on `X` with `α > 0`, there is a
continuous linear idempotent Fortin operator with `γ = α / ‖A‖` when `A ≠ 0`. If `A = 0`,
the discrete condition forces `X = ⊥` and the zero operator works with any positive `γ`.
Together with Fortin's criterion, and given a positive inf-sup constant on `V × H`, the discrete
inf-sup condition is therefore equivalent to the existence of a Fortin operator, with the
constants controlling each other.

The operator is built from the map `T : Y → X^*`, `T y = a(·, y)`. The discrete inf-sup
condition makes its transpose injective, so `T` is onto because `X` is finite-dimensional, and
`T` restricts to an isomorphism from the orthogonal complement in `Y` of its kernel onto `X^*`.
Then `P w` is the preimage of `a(·, w)` under this isomorphism. Every element `y` of that
complement is the Riesz representative of `a(v₀, ·)` on `Y` for some `v₀ ∈ X`, which gives
`α ‖P w‖ ≤ ‖A‖ ‖w‖`.

In applications the inf-sup condition is often available first for a weaker quantity `N v` in place
of `‖v‖`, such as a mesh-weighted seminorm of the gradient of a pressure, in the form
`β N v ≤ ‖(A v).comp Y.subtypeL‖`. If the residual `a(·, w)` of a test function `w` is bounded by
`c N`, a duality argument gives `y ∈ Y` with `a(v, y) = a(v, w)` for all `v` and `‖y‖ ≤ c / β`.
Applied to the error `w = u - I u` of a quasi-interpolation operator, it corrects `I u` to a Fortin
operator `I u + y`.

## Main results

* `ContinuousLinearMap.exists_fortin_of_infSup`: the converse of Fortin's criterion.
* `LinearMap.exists_mem_norm_le_and_forall_apply_eq`: the correction of a test function whose
  residual is bounded by the quantity controlled by an inf-sup condition.

The completeness of `Y` cannot be dropped: if `H = ℓ²`, `Y` is the dense subspace of finitely
supported sequences, `h ∈ ℓ² \ Y` and `a(v, w) = v ⟪h, w⟫` on `V = X = ℝ`, the discrete inf-sup
condition holds with `α = ‖h‖ = ‖A‖`, but a Fortin operator with `‖P w‖ ≤ ‖w‖` would force
`h ∈ Y`. Finite-dimensional subspaces are complete, so the statement covers finite-dimensional
`Y`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 26.9 (ii).
* R. Verfürth, *Error estimates for a mixed finite element approximation of the Stokes equations*,
  RAIRO Anal. Numér. 18 (1984), 175–182 (correction by a mesh-weighted inf-sup condition).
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
      _ ≤ ‖A‖ * ‖v₀‖ * ‖w‖ := A.le_opNorm₂ (v₀ : V) w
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
  have : CompleteSpace K := by
    let F : Y →L[𝕜] StrongDual 𝕜 X := (A.comp X.subtypeL).flip.comp Y.subtypeL
    have hK : K = LinearMap.ker (F : Y →ₗ[𝕜] StrongDual 𝕜 X) := by
      simp only [K, T]
      rw [testMap, LinearMap.comp_assoc, ← Submodule.toLinearMap_subtypeL,
        ← toLinearMap_comp]
      exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 coe_injective)
    rw [hK]
    exact F.isClosed_ker.completeSpace_coe
  have hsurj : Function.Surjective T := surjective_testMap_comp A X Y hα hstab
  -- `T` restricts to an isomorphism `e : Kᗮ ≃ Xᵛ`.
  set e := (T.kerComplementEquivRange K.isCompl_orthogonal.symm).trans
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hsurj))
  have hTe (f : Dual 𝕜 X) : T (e.symm f) = f := by
    simpa [e] using e.apply_symm_apply f
  -- `P w = e⁻¹ a(·, w)`.
  let P₀ : H →ₗ[𝕜] Y := Kᗮ.subtype ∘ₗ e.symm.toLinearMap ∘ₗ testMap A X
  have hP₀ (w : H) : P₀ w = Kᗮ.subtype (e.symm (testMap A X w)) := rfl
  have hTP (w : H) : testMap A X (P₀ w) = testMap A X w := by
    simpa [hP₀, T] using hTe (testMap A X w)
  have hfortin (v : X) (w : H) : A v (P₀ w) = A v w := by
    simpa [testMap_apply] using LinearMap.congr_fun (hTP w) v
  have hstab' (w : H) : α * ‖P₀ w‖ ≤ ‖A‖ * ‖w‖ := by
    have hw : P₀ w ∈ Kᗮ := by
      rw [hP₀, Submodule.subtype_apply]
      exact (e.symm _).property
    exact mul_norm_le_of_mem_orthogonal A X Y hα hstab hw (hfortin · w)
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

namespace LinearMap

variable {𝕜 V H : Type*} [RCLike 𝕜] [AddCommMonoid V] [Module 𝕜 V] [SeminormedAddCommGroup H]
  [NormedSpace 𝕜 H]

/-- **Correction by a weighted inf-sup condition.** Let `a(v, w) = A v w` be linear in `v` and
bounded in `w ∈ H`, let `Y ≤ H` be a reflexive subspace and let `N` be a real function of `v` with
`β N(v) ≤ ‖a(v, ·)|_Y‖` for all `v`, where `β > 0`. If `w ∈ H` satisfies `‖a(v, w)‖ ≤ c N(v)` for
all `v`, there is `y ∈ Y` with `‖y‖ ≤ c / β` and `a(v, y) = a(v, w)` for all `v`. -/
theorem exists_mem_norm_le_and_forall_apply_eq (A : V →ₗ[𝕜] StrongDual 𝕜 H) {Y : Submodule 𝕜 H}
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y)) {N : V → ℝ} {β c : ℝ}
    (hβ : 0 < β) (hc : 0 ≤ c) (hstab : ∀ v, β * N v ≤ ‖(A v).comp Y.subtypeL‖) {w : H}
    (hw : ∀ v, ‖A v w‖ ≤ c * N v) :
    ∃ y ∈ Y, ‖y‖ ≤ c / β ∧ ∀ v, A v y = A v w := by
  suffices h : ∀ a : V →₀ 𝕜, ‖Finsupp.linearCombination 𝕜 (fun v : V ↦ A v w) a‖ ≤
      c / β * ‖Finsupp.linearCombination 𝕜 (fun v : V ↦ (A v).comp Y.subtypeL) a‖ by
    obtain ⟨y, hy, hyw⟩ :=
      (TauCeti.exists_norm_le_and_forall_apply_eq_iff hY _ _ (div_nonneg hc hβ.le)).2 h
    exact ⟨y, y.property, hy, hyw⟩
  intro a
  -- A linear combination of the conditions is the condition for the linear combination `v`.
  let v : V := a.sum fun x c ↦ c • x
  have h₁ : Finsupp.linearCombination 𝕜 (fun v : V ↦ A v w) a = A v w := by
    simp [v, Finsupp.linearCombination_apply, Finsupp.sum]
  have h₂ : Finsupp.linearCombination 𝕜 (fun v : V ↦ (A v).comp Y.subtypeL) a =
      (A v).comp Y.subtypeL := by
    ext z
    simp [v, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [h₁, h₂, div_mul_eq_mul_div, le_div_iff₀ hβ]
  calc ‖A v w‖ * β ≤ c * N v * β := by gcongr; exact hw v
    _ = c * (β * N v) := by ring
    _ ≤ c * ‖(A v).comp Y.subtypeL‖ := by gcongr; exact hstab v

end LinearMap
