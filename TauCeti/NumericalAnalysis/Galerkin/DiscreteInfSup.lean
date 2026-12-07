/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# The discrete inf-sup condition

Let `A : V →L[𝕜] StrongDual 𝕜 W` be a bounded bilinear form, `A v w = a(v, w)`, and let
`X ≤ V` (the trial space) and `Y ≤ W` (the test space) be subspaces. The Galerkin, or
Petrov–Galerkin, approximation of `A u = ℓ` asks for `u_h ∈ X` with `a(u_h, w) = ℓ(w)` for
every `w ∈ Y`, that is `(A u_h).comp Y.subtypeL = ℓ.comp Y.subtypeL`. The relevant operator is
`v ↦ (A v).comp Y.subtypeL` from `X` to `Y⋆`, and the norm of `(A v).comp Y.subtypeL` is the
supremum of `|a(v, w)| / ‖w‖` over nonzero `w ∈ Y` when `Y` is nontrivial.
For the zero test space this norm is zero. The *discrete inf-sup condition* with constant `α`
is `α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` for every `v ∈ X`.

## Main results

* `ContinuousLinearMap.eq_zero_of_exists_infSup_restrict`: in any dimension, the discrete inf-sup
  condition with some `α > 0` forces `(A v).comp Y.subtypeL = 0` only for `v = 0`.
* `ContinuousLinearMap.exists_infSup_restrict_iff`: for a finite-dimensional trial space `X`, the
  discrete inf-sup condition holds with some `α > 0` if and only if `(A v).comp Y.subtypeL = 0`
  only for `v = 0`.
* `ContinuousLinearMap.finiteDimensional_of_restrict_injective`: nondegeneracy in the trial
  space and finite-dimensionality of the test space imply finite-dimensionality of the trial space.
* `ContinuousLinearMap.exists_infSup_restrict_iff_of_finiteDimensional_right`: for a
  finite-dimensional test space, the discrete inf-sup condition is equivalent to nondegeneracy
  in the trial space, without a dimension assumption on the trial space.
* `ContinuousLinearMap.bijective_restrict_iff`: over a complete field, for finite-dimensional
  `Y` and any `X`, the discrete problem is uniquely solvable for all data if and only if `X` and
  `Y` have the same dimension and the discrete inf-sup condition holds with some `α > 0`.
* `ContinuousLinearMap.infSup_restrict_of_coercive`: a coercive form satisfies the discrete
  inf-sup condition on every subspace `X`, with `Y = X` and the coercivity constant.
* `ContinuousLinearMap.infSup_restrict_of_fortin`: **Fortin's criterion**. If `A` satisfies the
  inf-sup condition with constant `α` on `X` and `P : W → Y` preserves `a(v, ·)` for `v ∈ X`
  with `γ ‖P w‖ ≤ ‖w‖`, the discrete bound holds for arbitrary `γ` and gives a positive
  inf-sup constant `γ α` when `γ > 0`. No linearity of `P` is needed.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Theorem 26.6 (discrete well-posedness), Example 26.4 (coercive forms)
  and Lemma 26.9 (i) (Fortin's criterion).
* D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer, 2013, Proposition 5.4.2.
-/

public section

open Function Module

namespace ContinuousLinearMap

section FiniteDimensionalTrialSpace

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The restriction of a bounded bilinear form to `X × Y`, valued in the algebraic dual of `Y`.
No finite-dimensionality or completeness is required. -/
noncomputable def restrictPairing (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) : X →ₗ[𝕜] Dual 𝕜 Y :=
  ContinuousLinearMap.coeLM 𝕜 ∘ₗ (A.bilinearComp X.subtypeL Y.subtypeL).toLinearMap

/-- Evaluation of the restricted algebraic pairing agrees with the ambient bilinear form. -/
@[simp]
theorem restrictPairing_apply (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) (v : X) (w : Y) : A.restrictPairing X Y v w = A v w := by
  simp [restrictPairing]

/-- The restricted pairing is injective exactly when it is nondegenerate in the trial space. -/
theorem injective_restrictPairing_iff (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) : Injective (A.restrictPairing X Y) ↔
      ∀ v ∈ X, (∀ w ∈ Y, A v w = 0) → v = 0 := by
  rw [injective_iff_map_eq_zero]
  simp [LinearMap.ext_iff, Subtype.forall]

/-- Triviality of the restricted operator's kernel is equivalent to pointwise nondegeneracy
of the bilinear form on the trial and test subspaces. -/
theorem forall_comp_eq_zero_imp_iff (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) :
    (∀ v : X, (A v).comp Y.subtypeL = 0 → v = 0) ↔
      ∀ v ∈ X, (∀ w ∈ Y, A v w = 0) → v = 0 := by
  simp [ContinuousLinearMap.ext_iff]

/-- If the discrete inf-sup condition `α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` holds on `X` with some
`α > 0`, then the discrete operator `v ↦ (A v).comp Y.subtypeL` from `X` to `Y⋆` has trivial
kernel. No finite-dimensionality is needed. -/
theorem eq_zero_of_exists_infSup_restrict {A : V →L[𝕜] StrongDual 𝕜 W} {X : Submodule 𝕜 V}
    {Y : Submodule 𝕜 W} (h : ∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) :
    ∀ v : X, (A v).comp Y.subtypeL = 0 → v = 0 := by
  obtain ⟨α, hα, h⟩ := h
  intro v hv
  have hle := h v
  rw [hv, norm_zero] at hle
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])

/-- For a finite-dimensional trial space `X ≤ V` and any test space `Y ≤ W`, the discrete
inf-sup condition `α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` holds with some `α > 0` if and only if the
discrete operator `v ↦ (A v).comp Y.subtypeL` from `X` to `Y⋆` has trivial kernel. No
completeness of `𝕜` is needed. -/
theorem exists_infSup_restrict_iff (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) [FiniteDimensional 𝕜 X] :
    (∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) ↔
      ∀ v : X, (A v).comp Y.subtypeL = 0 → v = 0 := by
  refine ⟨eq_zero_of_exists_infSup_restrict, fun hinj ↦ ?_⟩
  -- The restricted pairing `X → Y →ₗ 𝕜` is injective, so its flip `Y → Dual X` is onto; pick
  -- `z i ∈ Y` representing the `i`-th coordinate functional of a basis `b` of `X`.
  let b := Module.finBasis 𝕜 X
  have hT : Injective (A.restrictPairing X Y) :=
    (A.injective_restrictPairing_iff X Y).2 ((A.forall_comp_eq_zero_imp_iff X Y).1 hinj)
  choose z hz using fun i ↦ LinearMap.flip_surjective_iff₁.2 hT (b.coord i)
  have hcoord (v : X) (i : Fin (finrank 𝕜 X)) : b.repr v i = (A v).comp Y.subtypeL (z i) := by
    simpa using (LinearMap.congr_fun (hz i) v).symm
  set C := ∑ i, ‖b i‖ * ‖z i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨(C + 1)⁻¹, by positivity, fun v ↦ ?_⟩
  rw [inv_mul_le_iff₀ (by linarith)]
  calc ‖v‖ = ‖∑ i, b.repr v i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b i‖ * ‖z i‖ * ‖(A v).comp Y.subtypeL‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, hcoord]
      nlinarith [le_opNorm ((A v).comp Y.subtypeL) (z i), norm_nonneg (b i)]
    _ ≤ (C + 1) * ‖(A v).comp Y.subtypeL‖ := by
      rw [← Finset.sum_mul]
      gcongr
      linarith

/-- If a bilinear form restricted to `X × Y` has trivial kernel in `X` and `Y` is
finite-dimensional, then `X` is finite-dimensional. -/
theorem finiteDimensional_of_restrict_injective (A : V →L[𝕜] StrongDual 𝕜 W)
    (X : Submodule 𝕜 V) (Y : Submodule 𝕜 W) [FiniteDimensional 𝕜 Y]
    (hA : ∀ v ∈ X, (∀ w ∈ Y, A v w = 0) → v = 0) : FiniteDimensional 𝕜 X := by
  exact FiniteDimensional.of_injective (A.restrictPairing X Y)
    ((A.injective_restrictPairing_iff X Y).2 hA)

/-- For a finite-dimensional test space `Y` and any trial space `X`, the discrete inf-sup
condition holds with some `α > 0` exactly when the restricted bilinear form is nondegenerate
in `X`. Either side forces `X` to be finite-dimensional; no completeness of `𝕜` is needed. -/
theorem exists_infSup_restrict_iff_of_finiteDimensional_right
    (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V) (Y : Submodule 𝕜 W)
    [FiniteDimensional 𝕜 Y] :
    (∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) ↔
      ∀ v ∈ X, (∀ w ∈ Y, A v w = 0) → v = 0 := by
  refine ⟨fun h ↦ (A.forall_comp_eq_zero_imp_iff X Y).1
    (eq_zero_of_exists_infSup_restrict h), fun h ↦ ?_⟩
  have := A.finiteDimensional_of_restrict_injective X Y h
  exact (A.exists_infSup_restrict_iff X Y).2 ((A.forall_comp_eq_zero_imp_iff X Y).2 h)

/-- **Discrete well-posedness.** For a finite-dimensional test space `Y ≤ W` and any trial space
`X ≤ V`, the discrete operator `v ↦ (A v).comp Y.subtypeL` from `X` to `Y⋆` is bijective if and
only if `finrank X = finrank Y` and the discrete inf-sup condition holds with some `α > 0`; either
side forces `X` to be finite-dimensional. The field must be complete, so that every linear
functional on `Y` is bounded. -/
theorem bijective_restrict_iff [CompleteSpace 𝕜] (A : V →L[𝕜] StrongDual 𝕜 W)
    (X : Submodule 𝕜 V) (Y : Submodule 𝕜 W) [FiniteDimensional 𝕜 Y] :
    Bijective (fun v : X ↦ (A v).comp Y.subtypeL) ↔
      finrank 𝕜 X = finrank 𝕜 Y ∧ ∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖ := by
  -- A trivial kernel of the discrete operator makes `X` finite-dimensional.
  have hfin (h : ∀ v : X, (A v).comp Y.subtypeL = 0 → v = 0) : FiniteDimensional 𝕜 X :=
    A.finiteDimensional_of_restrict_injective X Y ((A.forall_comp_eq_zero_imp_iff X Y).1 h)
  have key (_ : FiniteDimensional 𝕜 X) : Bijective (fun v : X ↦ (A v).comp Y.subtypeL) ↔
      finrank 𝕜 X = finrank 𝕜 Y ∧ ∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖ := by
    -- The discrete operator, bundled as a linear map.
    let T : X →ₗ[𝕜] StrongDual 𝕜 Y :=
      (A.bilinearComp X.subtypeL Y.subtypeL).toLinearMap
    have hTv (v : X) : T v = (A v).comp Y.subtypeL := by ext y; simp [T]
    have hdim : finrank 𝕜 (StrongDual 𝕜 Y) = finrank 𝕜 Y :=
      (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := Y) (F' := 𝕜)).symm.finrank_eq.trans
        Subspace.dual_finrank_eq
    -- In finite dimension, injectivity of `T` is the discrete inf-sup condition.
    have hinj : Injective T ↔ ∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖ := by
      rw [exists_infSup_restrict_iff, injective_iff_map_eq_zero]
      simp_rw [hTv]
    have hT : (fun v : X ↦ (A v).comp Y.subtypeL) = T :=
      funext fun v ↦ (hTv v).symm
    rw [hT, ← hinj]
    exact ⟨fun h ↦ ⟨(LinearEquiv.ofBijective T h).finrank_eq.trans hdim, h.1⟩,
      fun ⟨hd, h⟩ ↦ ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hd.trans hdim.symm)).1 h⟩⟩
  refine ⟨fun h ↦ (key (hfin fun v hv ↦ h.1 (hv.trans (by simp)))).1 h, fun h ↦ ?_⟩
  exact (key (hfin (eq_zero_of_exists_infSup_restrict h.2))).2 h

end FiniteDimensionalTrialSpace

section Field

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Fortin's criterion.** Let `A` satisfy the inf-sup condition `α ‖v‖ ≤ ‖A v‖` on the trial
space `X`, with `α > 0`, and let `P : W → Y` be a Fortin operator: `A v (P w) = A v w` for
`v ∈ X` and `γ ‖P w‖ ≤ ‖w‖`. The discrete bound holds for arbitrary `γ` and yields a positive
inf-sup constant `γ α` when `γ > 0`. The map `P` need not be linear. -/
theorem infSup_restrict_of_fortin (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) (P : W → Y) {α γ : ℝ} (hα : 0 < α)
    (hA : ∀ v : X, α * ‖v‖ ≤ ‖A v‖) (hP : ∀ w, γ * ‖P w‖ ≤ ‖w‖)
    (hfortin : ∀ (v : X) (w : W), A v (P w) = A v w) :
    ∀ v : X, γ * α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖ := by
  intro v
  rcases le_or_gt γ 0 with hγ | hγ
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hγ hα.le)
      (norm_nonneg v)).trans (norm_nonneg _)
  -- `|a(v, w)| = |a(v, P w)| ≤ ‖(A v)|_Y‖ ‖P w‖ ≤ ‖(A v)|_Y‖ ‖w‖ / γ`, so `γ ‖A v‖ ≤ ‖(A v)|_Y‖`.
  have hbound : ‖A v‖ ≤ ‖(A v).comp Y.subtypeL‖ / γ := by
    refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hPw : ‖P w‖ ≤ ‖w‖ / γ := by rw [le_div_iff₀' hγ]; exact hP w
    calc ‖A v w‖ = ‖(A v).comp Y.subtypeL (P w)‖ := by
          rw [comp_apply, Submodule.subtypeL_apply, hfortin]
      _ ≤ ‖(A v).comp Y.subtypeL‖ * ‖P w‖ := le_opNorm _ _
      _ ≤ ‖(A v).comp Y.subtypeL‖ * (‖w‖ / γ) := by gcongr
      _ = ‖(A v).comp Y.subtypeL‖ / γ * ‖w‖ := by ring
  calc γ * α * ‖v‖ = γ * (α * ‖v‖) := by ring
    _ ≤ γ * ‖A v‖ := by gcongr; exact hA v
    _ ≤ ‖(A v).comp Y.subtypeL‖ := by rwa [le_div_iff₀' hγ] at hbound

end Field

section Real

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Coercivity passes to subspaces.** If `α ‖v‖ ^ 2 ≤ B v v` for every `v`, then on every
subspace `X` the discrete inf-sup condition holds with the same constant and test space `Y = X`:
`α ‖v‖ ≤ ‖(B v).comp X.subtypeL‖` for `v ∈ X`. -/
theorem infSup_restrict_of_coercive (B : V →L[ℝ] StrongDual ℝ V) (X : Submodule ℝ V) {α : ℝ}
    (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    ∀ v : X, α * ‖v‖ ≤ ‖(B v).comp X.subtypeL‖ := fun v ↦
  mul_norm_le_norm_of_mul_sq_le (by simpa using hB v)

end Real

end ContinuousLinearMap
