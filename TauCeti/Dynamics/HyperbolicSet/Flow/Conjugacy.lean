/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
public import TauCeti.Dynamics.HyperbolicSet.Conjugacy
public import TauCeti.Dynamics.Flow.Conjugacy
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound

/-!
# Conjugacy of hyperbolic sets of flows

A `C¹` diffeomorphism `h : M → N` conjugating a `C¹` flow `g` on `M` to a flow `ψ` on `N`
(`h ∘ g^t = ψ^t ∘ h` for every `t`) carries hyperbolic splittings and compact hyperbolic sets of
`g` to those of `ψ`. The generator of `ψ` at `h x` is `Dh_x X(x)`
(`Flow.mfderiv_generator_of_semiconj`), so `Dh_x` carries the decomposition
`T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x` to a decomposition of `T_(h x)N` of the same shape, and the
hyperbolicity estimates transfer with the constant scaled by bounds for `‖Dh‖` on `Λ` and
`‖D(h⁻¹)‖` on `h '' Λ`, which exist by compactness.

## Main definitions

* `TauCeti.FlowHyperbolicSplitting.map`: the image of a hyperbolic splitting of `g` over `Λ` under
  a conjugacy `h` from `g` to `ψ`, a hyperbolic splitting of `ψ` over `h '' Λ`. Its stable and
  unstable subspaces at `h x` are the images under `Dh_x`
  (`TauCeti.FlowHyperbolicSplitting.stable_map`, `TauCeti.FlowHyperbolicSplitting.unstable_map`,
  and at any point `y = h x` `TauCeti.FlowHyperbolicSplitting.stable_map_of_eq`,
  `TauCeti.FlowHyperbolicSplitting.unstable_map_of_eq`),
  its rate is unchanged, and its constant is scaled by bounds for `‖Dh‖` and `‖D(h⁻¹)‖`.

## Main results

* `TauCeti.IsFlowHyperbolicSet.image_of_semiconj`: the image of a hyperbolic set of a flow under
  a `C¹` conjugacy is a hyperbolic set of the conjugate flow.
* `TauCeti.IsFlowHyperbolicSet.image_conjFlow`: in particular for the conjugate flow
  `Homeomorph.conjFlow` along `h`.
* `TauCeti.IsAnosovFlow.of_semiconj`, `TauCeti.IsAnosovFlow.conjFlow`: a flow `C¹` conjugate to
  an Anosov flow is Anosov.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold Topology

namespace TauCeti

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- The family of tangent subspaces on `N` obtained by pushing a family on `M` through a
diffeomorphism: at `y` it is the image of the subspace at `h⁻¹ y` under `Dh_(h⁻¹ y)`. -/
private def pushFlowSubspace (h : M ≃ₘ^1⟮I, J⟯ N) (V : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (y : N) : Submodule ℝ (TangentSpace J y) :=
  -- The image lies in the tangent space at `h (h⁻¹ y)`, which is the point `y`; every tangent
  -- space `TangentSpace J z` is `F`, so it is used as a subspace at `y` directly.
  (V (h.symm y)).map (mfderiv I J h (h.symm y)).toLinearMap

private theorem pushFlowSubspace_apply_image (h : M ≃ₘ^1⟮I, J⟯ N)
    (V : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    pushFlowSubspace h V (h x) = (V x).map (mfderiv I J h x).toLinearMap := by
  -- As in `pushFlowSubspace`, the subspaces at the base points `h z` are read in the common
  -- fibre `F` over `h x`.
  let W (z : M) : Submodule ℝ (TangentSpace J (h x)) := (V z).map (mfderiv I J h z).toLinearMap
  exact congrArg W (h.symm_apply_apply x)

private theorem pushFlowSubspace_apply_of_eq (h : M ≃ₘ^1⟮I, J⟯ N)
    (V : ∀ x : M, Submodule ℝ (TangentSpace I x)) {x : M} {y : N} (hxy : h x = y) :
    pushFlowSubspace h V y = (V x).map (mfderiv I J h x).toLinearMap := by
  -- The two sides are read in the common fibre `F` over `y`.
  let W (z : M) : Submodule ℝ (TangentSpace J y) := (V z).map (mfderiv I J h z).toLinearMap
  exact congrArg W (by rw [← hxy, h.symm_apply_apply])

namespace FlowHyperbolicSplitting

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
  {g : Flow ℝ M} {ψ : Flow ℝ N} {Λ : Set M} {A B : ℝ}

/-- The image of a hyperbolic splitting of a flow `g` over an invariant set `Λ` under a `C¹`
diffeomorphism `h` conjugating `g` to a flow `ψ`, a hyperbolic splitting of `ψ` over `h '' Λ`.
Its subspaces at `h x` are the images under `Dh_x`, the rate is unchanged, and the constant `C`
becomes `A * C * B` for bounds `A` and `B` on `‖Dh‖` over `Λ` and on `‖D(h⁻¹)‖` over `h '' Λ`. -/
def map (S : FlowHyperbolicSplitting I g Λ) (h : M ≃ₘ^1⟮I, J⟯ N)
    (hc : ∀ t, Semiconj h (g t) (ψ t)) (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
    (hinv : IsInvariant g Λ) (hA : 0 < A) (hB : 0 < B)
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B) :
    FlowHyperbolicSplitting J ψ (h '' Λ) where
  C := A * S.C * B
  rate := S.rate
  stable := pushFlowSubspace h S.stable
  unstable := pushFlowSubspace h S.unstable
  C_pos := mul_pos (mul_pos hA S.C_pos) hB
  rate_pos := S.rate_pos
  stable_eq_bot y hy := by
    have hx : h.symm y ∉ Λ := fun hx ↦ hy ⟨h.symm y, hx, h.apply_symm_apply y⟩
    rw [pushFlowSubspace, S.stable_eq_bot _ hx]
    exact Submodule.map_bot _
  unstable_eq_bot y hy := by
    have hx : h.symm y ∉ Λ := fun hx ↦ hy ⟨h.symm y, hx, h.apply_symm_apply y⟩
    rw [pushFlowSubspace, S.unstable_eq_bot _ hx]
    exact Submodule.map_bot _
  disjoint_span_generator y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [pushFlowSubspace_apply_image, ← Flow.mfderiv_generator_of_semiconj hg
      (h.mdifferentiable one_ne_zero x) hc, ← ContinuousLinearMap.coe_coe,
      ← Submodule.map_span_singleton, ← h.mfderivToContinuousLinearEquiv_toLinearMap one_ne_zero]
    exact Submodule.disjoint_map (LinearEquiv.injective _) (S.disjoint_span_generator x hx)
  isCompl y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [pushFlowSubspace_apply_image, pushFlowSubspace_apply_image,
      ← Flow.mfderiv_generator_of_semiconj hg (h.mdifferentiable one_ne_zero x) hc,
      ← ContinuousLinearMap.coe_coe, ← Submodule.map_span_singleton, ← Submodule.map_sup,
      ← h.mfderivToContinuousLinearEquiv_toLinearMap one_ne_zero]
    exact Submodule.isCompl_map _ (S.isCompl x hx)
  map_stable y hy t := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [pushFlowSubspace_apply_image, pushFlowSubspace_apply_of_eq h S.stable (hc t x),
      ← S.map_stable x hx t]
    -- The two sides are subspaces of the tangent spaces at `ψ t (h x)` and `h (g t x)`, equal
    -- points; both tangent spaces are `F`.
    exact map_mfderiv_map_mfderiv_of_semiconj (hc t) x (S.stable x)
  map_unstable y hy t := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [pushFlowSubspace_apply_image, pushFlowSubspace_apply_of_eq h S.unstable (hc t x),
      ← S.map_unstable x hx t]
    exact map_mfderiv_map_mfderiv_of_semiconj (hc t) x (S.unstable x)
  norm_stable_le y hy t ht v hv := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [pushFlowSubspace_apply_image] at hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact (norm_mfderiv_apply_le_of_semiconj (hc t) (hAB _ (hinv t hx))
      (hBA (h x) (mem_image_of_mem h hx)) (S.norm_stable_le x hx t ht w hw)).trans_eq
      (by simp only [ContinuousLinearMap.coe_coe]; ring)
  norm_unstable_le y hy t ht v hv := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [pushFlowSubspace_apply_image] at hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact (norm_mfderiv_apply_le_of_semiconj (hc (-t)) (hAB _ (hinv (-t) hx))
      (hBA (h x) (mem_image_of_mem h hx)) (S.norm_unstable_le x hx t ht w hw)).trans_eq
      (by simp only [ContinuousLinearMap.coe_coe]; ring)

section Map

variable (S : FlowHyperbolicSplitting I g Λ) (h : M ≃ₘ^1⟮I, J⟯ N)
  (hc : ∀ t, Semiconj h (g t) (ψ t)) (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
  (hinv : IsInvariant g Λ) (hA : 0 < A) (hB : 0 < B)
  (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B)

@[simp]
theorem C_map : (S.map h hc hg hinv hA hB hAB hBA).C = A * S.C * B := by
  unfold map; rfl

@[simp]
theorem rate_map : (S.map h hc hg hinv hA hB hAB hBA).rate = S.rate := by
  unfold map; rfl

/-- The stable subspace of `S.map h hc hg hinv hA hB hAB hBA` at `h x` is the image of the stable
subspace of `S` at `x` under `Dh_x`. -/
@[simp]
theorem stable_map (x : M) :
    (S.map h hc hg hinv hA hB hAB hBA).stable (h x) =
      (S.stable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushFlowSubspace_apply_image h S.stable x

/-- The unstable subspace of `S.map h hc hg hinv hA hB hAB hBA` at `h x` is the image of the
unstable subspace of `S` at `x` under `Dh_x`. -/
@[simp]
theorem unstable_map (x : M) :
    (S.map h hc hg hinv hA hB hAB hBA).unstable (h x) =
      (S.unstable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushFlowSubspace_apply_image h S.unstable x

/-- The stable subspace of `S.map h hc hg hinv hA hB hAB hBA` at any point `y = h x` is the image of
the stable subspace of `S` at `x` under `Dh_x`. -/
theorem stable_map_of_eq {x : M} {y : N} (hxy : h x = y) :
    (S.map h hc hg hinv hA hB hAB hBA).stable y =
      (S.stable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushFlowSubspace_apply_of_eq h S.stable hxy

/-- The unstable subspace of `S.map h hc hg hinv hA hB hAB hBA` at any point `y = h x` is the image
of the unstable subspace of `S` at `x` under `Dh_x`. -/
theorem unstable_map_of_eq {x : M} {y : N} (hxy : h x = y) :
    (S.map h hc hg hinv hA hB hAB hBA).unstable y =
      (S.unstable x).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushFlowSubspace_apply_of_eq h S.unstable hxy

end Map

end FlowHyperbolicSplitting

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
  {g : Flow ℝ M} {ψ : Flow ℝ N} {Λ : Set M}

/-- **Hyperbolicity is invariant under `C¹` conjugacy of flows.** If a `C¹` diffeomorphism `h`
conjugates a flow `g` to a flow `ψ`, then the image under `h` of a hyperbolic set of `g` is a
hyperbolic set of `ψ`, for any continuous Riemannian metric on the target. See
`TauCeti.FlowHyperbolicSplitting.map` for the image of a splitting, with its subspaces and
constants. -/
theorem IsFlowHyperbolicSet.image_of_semiconj (hΛ : IsFlowHyperbolicSet I g Λ)
    (h : M ≃ₘ^1⟮I, J⟯ N) (hc : ∀ t, Semiconj h (g t) (ψ t)) :
    IsFlowHyperbolicSet J ψ (h '' Λ) := by
  have hg := hΛ.contMDiff.mdifferentiable one_ne_zero
  obtain ⟨S⟩ := hΛ.nonempty_flowHyperbolicSplitting
  have hK := hΛ.isCompact.image h.continuous
  obtain ⟨A, hA, hAB⟩ := hΛ.isCompact.exists_pos_bound_norm_mfderiv
    (fun x _ ↦ h.contMDiffAt (x := x))
  obtain ⟨B, hB, hBA⟩ := hK.exists_pos_bound_norm_mfderiv
    (fun y _ ↦ h.symm.contMDiffAt (x := y))
  refine (isFlowHyperbolicSet_iff).2 ⟨Flow.contMDiff_uncurry_of_semiconj h hc hΛ.contMDiff, hK, ?_,
    ?_, ⟨S.map h hc hg hΛ.isInvariant hA hB hAB hBA⟩⟩
  · rintro t _ ⟨x, hx, rfl⟩
    exact ⟨g t x, hΛ.isInvariant t hx, hc t x⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← Flow.mfderiv_generator_of_semiconj hg (h.mdifferentiable one_ne_zero x) hc,
      ← h.mfderivToContinuousLinearEquiv_apply one_ne_zero]
    exact (map_ne_zero_iff _ (h.mfderivToContinuousLinearEquiv one_ne_zero x).injective).2
      (hΛ.generator_ne_zero hx)

/-- The image under a `C¹` diffeomorphism `h` of a hyperbolic set of a flow `g` is a hyperbolic
set of the conjugate flow `Homeomorph.conjFlow` along `h`. -/
theorem IsFlowHyperbolicSet.image_conjFlow (hΛ : IsFlowHyperbolicSet I g Λ)
    (h : M ≃ₘ^1⟮I, J⟯ N) :
    IsFlowHyperbolicSet J (h.toHomeomorph.conjFlow g) (h '' Λ) :=
  hΛ.image_of_semiconj h (h.toHomeomorph.isSemiconjugacy_conjFlow g).semiconj

/-- **Being Anosov is invariant under `C¹` conjugacy of flows.** -/
theorem IsAnosovFlow.of_semiconj (hg : IsAnosovFlow I g) (h : M ≃ₘ^1⟮I, J⟯ N)
    (hc : ∀ t, Semiconj h (g t) (ψ t)) : IsAnosovFlow J ψ := by
  have := hg.compactSpace
  have : CompactSpace N := h.toHomeomorph.compactSpace
  refine isAnosovFlow_iff.2 ⟨this, ?_⟩
  simpa [Set.image_univ_of_surjective h.surjective] using
    hg.isFlowHyperbolicSet.image_of_semiconj h hc

/-- The conjugate flow `Homeomorph.conjFlow` of an Anosov flow along a `C¹` diffeomorphism is
Anosov. -/
theorem IsAnosovFlow.conjFlow (hg : IsAnosovFlow I g) (h : M ≃ₘ^1⟮I, J⟯ N) :
    IsAnosovFlow J (h.toHomeomorph.conjFlow g) :=
  hg.of_semiconj h (h.toHomeomorph.isSemiconjugacy_conjFlow g).semiconj

end TauCeti
