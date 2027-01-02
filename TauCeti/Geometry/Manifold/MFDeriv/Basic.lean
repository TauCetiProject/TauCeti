/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Basic facts about manifold derivatives

This file collects general facts about `mfderiv` that need nothing beyond Mathlib's basic
manifold-derivative API.

## Main results

* `TauCeti.mfderiv_comp_of_apply_eq_self`: the chain rule at a fixed point `f x = x` of the
  inner map, with both derivatives taken at `x`, so no cast between `T_(f x) M` and `T_x M` is
  needed.
* `Filter.EventuallyEq.mfderiv_comp_mfderiv_of_comp`: if `f ∘ g = h ∘ f` near a fixed point `x` of
  `g`, with `g` differentiable at `x` and `h` at `f x` (nothing is asked of `f`), then
  `df_x ∘ dg_x = dh_(f x) ∘ df_x`.
* `MDifferentiableAt.mfderiv_apply_mfderiv_of_apply_eq_self_of_eventuallyEq`: if `f ∘ φ = R ∘ f`
  near a fixed point `x` of `φ`, with `R` continuous linear and `φ` differentiable at `x`, then
  `df_x ∘ dφ_x = R ∘ df_x`.
* `HasMFDerivAt.iterate`: the chain rule for iterates at a fixed point, `d(f^[n])_x = (df_x) ^ n`.
* `HasMFDerivAt.iterate_of_mapsTo`: the chain rule for iterates on an invariant set over which
  the differential is a fixed endomorphism `f'` of the model space, `d(f^[n])_x = f' ^ n`.
* `TauCeti.mdifferentiableAt_iterate`: if `f` is differentiable at the first `n` points of the
  orbit of `x`, then `f^[n]` is differentiable at `x`.
* `MDifferentiable.iterate`: every iterate of a differentiable self-map is differentiable.
* `MDifferentiable.mfderiv_iterate_succ_apply`: the chain rule for iterates of a differentiable
  self-map, `d(f^[n + 1])_x v = d(f^[n])_(f x) (df_x v)`.
* `TauCeti.surjective_mfderiv_id`: the identity map has surjective differential.
* `MDifferentiableOn.eventually_mdifferentiableAt`: a map differentiable on a neighbourhood of
  `x` is differentiable at every point near `x`.
* `TauCeti.mfderiv_injective_of_leftInverse`: a map with a left inverse differentiable along its
  image has injective derivative.
* `TauCeti.mfderiv_apply_mfderiv_of_eventuallyEq_comp`: if `Φ ∘ Ψ = κ` near `x`, then `dΦ` takes
  `dΨ(u)` to `dκ(u)`.
* `MDifferentiableAt.mfderiv_apply_mfderiv_of_eventuallyEq_id`,
  `MDifferentiableAt.surjective_mfderiv_of_eventuallyEq_id`: if `g ∘ f =ᶠ[𝓝 x] id`, then
  `dg_(f x) (df_x v) = v` and `dg_(f x)` is surjective.
* `MDifferentiableAt.surjective_mfderiv_of_comp_eventuallyEq`: a map `k` with `i₂ ∘ k = π ∘ j`
  near a point, where `j` and `k` are differentiable there and `i₁` and `i₂` have injective
  derivatives at the image points, has surjective derivative when `dπ` is surjective and every
  tangent vector whose image under `dπ` is tangent to the image of `i₂` is carried by `di₁` into
  the image of `d(i₁ ∘ j)`.
* `TauCeti.mfderiv_comp_const_add_smul_apply`: the chain rule for the affine reparametrization
  `w ↦ c + ε • w` of a map from a normed space, `d(u(c + ε •))_w = ε • du_(c + ε • w)`, with no
  differentiability hypothesis.
* `TauCeti.mfderiv_comp_smul_apply`: the chain rule for the dilation `w ↦ ε • w`,
  `d(u(ε •))_w = ε • du_(ε • w)`, with no differentiability hypothesis.
* `TauCeti.finiteDimensional_of_injective_mfderiv`: a map into a finite-dimensional manifold
  whose differential is injective at some point has a finite-dimensional source model.
* `TauCeti.injective_mfderiv_of_injective_mfderiv_comp`: if `d(g ∘ f)_x` is injective and `f`, `g`
  are differentiable at `x`, `f x`, then `df_x` is injective.
* `TauCeti.injective_mfderiv_comp`: if `df_x` and `dg_(f x)` are injective, so is `d(g ∘ f)_x`.
* `TauCeti.surjective_mfderiv_comp`: if `df_x` and `dg_(f x)` are surjective, then `d(g ∘ f)_x` is
  surjective.
* `TauCeti.range_mfderiv_comp`: the range of `d(g ∘ f)_x` is the image under `dg_(f x)` of the
  range of `df_x`.
* `TauCeti.mfderiv_comp_eq_zero_iff_of_injective`: if `dg_(f x)` is injective, `d(g ∘ f)_x`
  vanishes exactly when `df_x` does.
* `TauCeti.mfderiv_ne_zero_of_injective`: an injective differential out of a manifold with a
  nontrivial model space is nonzero.
-/

public section

open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {x : M}

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- The chain rule at a fixed point: if `f x = x`, the derivative of `g ∘ f` at `x` is the
composite of the derivatives of `g` and `f` at `x`, the tangent space at `f x` being that at `x`. -/
theorem mfderiv_comp_of_apply_eq_self {f : M → M} {g : M → N} (hg : MDifferentiableAt I J g x)
    (hf : MDifferentiableAt I I f x) (hfx : f x = x) :
    mfderiv I J (g ∘ f) x = (mfderiv I J g x).comp (mfderiv I I f x) := by
  have h := mfderiv_comp_of_eq hg hf hfx
  -- `mfderiv_comp_of_eq` takes the derivative of `g` at `f x`; replace that point by `x`.
  generalize hz : f x = z at h
  obtain rfl : z = x := hz.symm.trans hfx
  exact h

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- **Semiconjugate maps intertwine the differentials.** If `f ∘ g = h ∘ f` near a fixed point `x`
of `g`, where `g` is differentiable at `x` and `h` at `f x`, then `df_x ∘ dg_x = dh_(f x) ∘ df_x`.
Where `f` is not differentiable both sides vanish. For an equivariant map, `g` and `h` are the
actions of an element fixing `x`. -/
theorem _root_.Filter.EventuallyEq.mfderiv_comp_mfderiv_of_comp {f : M → N} {g : M → M} {h : N → N}
    (hfg : f ∘ g =ᶠ[𝓝 x] h ∘ f) (hx : g x = x) (hg : MDifferentiableAt I I g x)
    (hh : MDifferentiableAt J J h (f x)) :
    (mfderiv I J f x).comp (mfderiv I I g x) = (mfderiv J J h (f x)).comp (mfderiv I J f x) := by
  by_cases hf : MDifferentiableAt I J f x
  · rw [← mfderiv_comp_of_apply_eq_self hf hg hx, hfg.mfderiv_eq, mfderiv_comp x hh hf]
    -- The cast is between the tangent spaces at `(f ∘ g) x` and `(h ∘ f) x`, which is
    -- definitionally the identity.
    rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (ContinuousLinearMap.zero_comp _).trans (ContinuousLinearMap.comp_zero _).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
/-- **Linearizing a conjugacy at a fixed point.** If `f ∘ φ = R ∘ f` near a fixed point `x` of
`φ`, for a map `f` into a normed space and a continuous linear map `R`, and `φ` is differentiable at
`x`, then the differential of `f` at `x` intertwines the differential of `φ` at `x` with `R`. -/
theorem _root_.MDifferentiableAt.mfderiv_apply_mfderiv_of_apply_eq_self_of_eventuallyEq
    {φ : M → M} {f : M → F} {R : F →L[𝕜] F} (hφ : MDifferentiableAt I I φ x) (hx : φ x = x)
    (hfφ : f ∘ φ =ᶠ[𝓝 x] R ∘ f) (v : TangentSpace I x) :
    mfderiv I 𝓘(𝕜, F) f x (mfderiv I I φ x v) = R (mfderiv I 𝓘(𝕜, F) f x v) := by
  exact (DFunLike.congr_fun
    (Filter.EventuallyEq.mfderiv_comp_mfderiv_of_comp hfφ hx hφ R.mdifferentiableAt) v).trans
      (DFunLike.congr_fun R.mfderiv_eq _)

/-- **The chain rule for iterates on an invariant set.** If `f` maps `s` into itself and has the
same differential `f'`, an endomorphism of the model space `E`, at every point of `s`, then `f^[n]`
has differential `f' ^ n` at every point of `s`. -/
theorem _root_.HasMFDerivAt.iterate_of_mapsTo {f : M → M} {s : Set M} {f' : E →L[𝕜] E}
    (hs : Set.MapsTo f s s) (hf : ∀ y ∈ s, HasMFDerivAt I I f y f') (hx : x ∈ s) (n : ℕ) :
    HasMFDerivAt I I f^[n] x (f' ^ n) := by
  induction n generalizing x with
  | zero => exact hasMFDerivAt_id x
  | succ n ihn =>
    rw [Function.iterate_succ, pow_succ]
    exact (ihn (hs hx)).comp x (hf x hx)

/-- **The chain rule for iterates at a fixed point.** If `f x = x` and `f` has differential `f'`
at `x`, an endomorphism of `T_x M`, then `f^[n]` has differential `f' ^ n` at `x`. This is the
manifold version of `HasFDerivAt.iterate`. -/
theorem _root_.HasMFDerivAt.iterate {f : M → M} {f' : TangentSpace I x →L[𝕜] TangentSpace I x}
    (hf : HasMFDerivAt I I f x f') (hx : f x = x) (n : ℕ) :
    HasMFDerivAt I I f^[n] x (f' ^ n) :=
  HasMFDerivAt.iterate_of_mapsTo (s := {x}) (Set.mapsTo_singleton.2 hx) (by rintro y rfl; exact hf)
    rfl n

/-- **Iterates of a map differentiable along an orbit.** If `f` is differentiable at the points
`f^[m] x`, `m < n`, of the orbit of `x`, then `f^[n]` is differentiable at `x`. -/
theorem mdifferentiableAt_iterate {f : M → M} {n : ℕ}
    (hf : ∀ m < n, MDifferentiableAt I I f (f^[m] x)) : MDifferentiableAt I I f^[n] x := by
  induction n with
  | zero => exact mdifferentiableAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (hf n n.lt_succ_self).comp x (ih fun m hm ↦ hf m (hm.trans n.lt_succ_self))

/-- Every iterate of a differentiable self-map of a manifold is differentiable. -/
protected theorem _root_.MDifferentiable.iterate {f : M → M} (hf : MDifferentiable I I f) (n : ℕ) :
    MDifferentiable I I f^[n] := fun _ ↦ mdifferentiableAt_iterate fun _ _ ↦ hf _

/-- **The chain rule for iterates.** For a differentiable map `f`, the differential of
`f^[n + 1] = f^[n] ∘ f` at `x` is the differential of `f^[n]` at `f x` after that of `f` at `x`. -/
theorem _root_.MDifferentiable.mfderiv_iterate_succ_apply {f : M → M} (hf : MDifferentiable I I f)
    (n : ℕ) (x : M) (v : TangentSpace I x) :
    mfderiv I I f^[n + 1] x v = mfderiv I I f^[n] (f x) (mfderiv I I f x v) := by
  rw [Function.iterate_succ]
  exact mfderiv_comp_apply x (hf.iterate n (f x)) (hf x) v

/-- The identity map of a manifold has surjective differential at every point. -/
theorem surjective_mfderiv_id : Function.Surjective (mfderiv I I (@id M) x) := by
  rw [mfderiv_id]
  exact Function.surjective_id

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map differentiable on a neighbourhood `s` of `x` is differentiable at every point near `x`.
This is the manifold version of `DifferentiableOn.eventually_differentiableAt`. -/
theorem _root_.MDifferentiableOn.eventually_mdifferentiableAt {f : M → N} {s : Set M}
    (h : MDifferentiableOn I J f s) (hs : s ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y :=
  (eventually_eventually_nhds.2 hs).mono fun _ => h.mdifferentiableAt

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map `f` with a left inverse `g` has injective derivative at every point `x` where `f` is
differentiable and `g` is differentiable at `f x`: by the chain rule, `dg_(f x)` is a left inverse
of `df_x`. -/
theorem mfderiv_injective_of_leftInverse {f : M → N} {g : N → M}
    (hg : MDifferentiableAt J I g (f x)) (hf : MDifferentiableAt I J f x)
    (hgf : Function.LeftInverse g f) : Function.Injective (mfderiv I J f x) := by
  have h := mfderiv_comp x hg hf
  rw [hgf.comp_eq_id, mfderiv_id] at h
  exact Function.LeftInverse.injective (g := mfderiv J I g (f x)) fun v ↦
    (DFunLike.congr_fun h v).symm

variable {E' H' N E'' H'' P : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] in
/-- If `Φ ∘ Ψ = κ` on a neighbourhood of `x`, the differential of `Φ` at `Ψ x` takes `dΨ(u)` to
`dκ(u)`. -/
theorem mfderiv_apply_mfderiv_of_eventuallyEq_comp {Ψ : M → N} {Φ : N → P} {κ : M → P}
    (hΦΨ : Φ ∘ Ψ =ᶠ[𝓝 x] κ) (hΦ : MDifferentiableAt J K Φ (Ψ x))
    (hΨ : MDifferentiableAt I J Ψ x) (u : TangentSpace I x) :
    mfderiv J K Φ (Ψ x) (mfderiv I J Ψ x u) = mfderiv I K κ x u := by
  rw [← mfderiv_comp_apply x hΦ hΨ, hΦΨ.mfderiv_eq]
  -- The cast between the tangent spaces at `(Φ ∘ Ψ) x` and `κ x` is definitionally the identity.
  rfl

section EventuallyEqId

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- If `g ∘ f =ᶠ[𝓝 x] id` and both maps are differentiable, then `dg_(f x) (df_x v) = v`. -/
theorem _root_.MDifferentiableAt.mfderiv_apply_mfderiv_of_eventuallyEq_id {f : M → N} {g : N → M}
    (hg : MDifferentiableAt J I g (f x)) (hf : MDifferentiableAt I J f x)
    (hgf : g ∘ f =ᶠ[𝓝 x] id) (v : TangentSpace I x) :
    mfderiv J I g (f x) (mfderiv I J f x v) = v := by
  simpa using mfderiv_apply_mfderiv_of_eventuallyEq_comp hgf hg hf v

/-- If `g ∘ f =ᶠ[𝓝 x] id` and both maps are differentiable, then `dg_(f x)` is surjective. -/
theorem _root_.MDifferentiableAt.surjective_mfderiv_of_eventuallyEq_id {f : M → N} {g : N → M}
    (hg : MDifferentiableAt J I g (f x)) (hf : MDifferentiableAt I J f x)
    (hgf : g ∘ f =ᶠ[𝓝 x] id) : Function.Surjective (mfderiv J I g (f x)) :=
  fun v ↦ ⟨mfderiv I J f x v, hg.mfderiv_apply_mfderiv_of_eventuallyEq_id hf hgf v⟩

end EventuallyEqId

variable {E₁ H₁ M₁ E₂ H₂ M₂ F H' N F₂ H₂' N₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [TopologicalSpace H₂'] {J₂ : ModelWithCorners 𝕜 F₂ H₂'}
  [TopologicalSpace N₂] [ChartedSpace H₂' N₂] in
/-- **Surjectivity of a derivative by a diagram chase.** Let `j : M → M₁` and `k : M → M₂` be
differentiable at `x`, and let `k` cover `π ∘ j` near `x`, for a map `π : M₁ → N₂`, along
`i₂ : M₂ → N₂`, that is `i₂ ∘ k = π ∘ j` near `x`. Let `i₁ : M₁ → N` have injective derivative at
`j x` and `i₂` at `k x`. Suppose `dπ` is surjective at `j x`, and every tangent vector `v` of `M₁`
at `j x` with `dπ v` in the image of `di₂` has `di₁ v` in the image of `d(i₁ ∘ j)`. Then `dk` is
surjective at `x`. -/
theorem _root_.MDifferentiableAt.surjective_mfderiv_of_comp_eventuallyEq {i₁ : M₁ → N}
    {i₂ : M₂ → N₂} {π : M₁ → N₂} {j : M → M₁} {k : M → M₂}
    (hj : MDifferentiableAt I I₁ j x) (hk : MDifferentiableAt I I₂ k x)
    (hik : i₂ ∘ k =ᶠ[𝓝 x] π ∘ j)
    (hi₁inj : Function.Injective (mfderiv I₁ J i₁ (j x)))
    (hi₂inj : Function.Injective (mfderiv I₂ J₂ i₂ (k x)))
    (hπsurj : Function.Surjective (mfderiv I₁ J₂ π (j x)))
    (hkey : ∀ v w, mfderiv I₂ J₂ i₂ (k x) w = mfderiv I₁ J₂ π (j x) v →
      ∃ u, mfderiv I J (i₁ ∘ j) x u = mfderiv I₁ J i₁ (j x) v) :
    Function.Surjective (mfderiv I I₂ k x) := by
  intro w
  obtain ⟨v, hv⟩ := hπsurj (mfderiv I₂ J₂ i₂ (k x) w)
  by_cases hπ : MDifferentiableAt I₁ J₂ π (j x)
  swap
  · -- The zero map `dπ` is surjective, so `di₂ w = 0`.
    rw [mfderiv_zero_of_not_mdifferentiableAt hπ, zero_apply] at hv
    exact ⟨0, hi₂inj (by rw [map_zero, map_zero]; exact hv)⟩
  obtain ⟨u, hu⟩ := hkey v w hv.symm
  -- `di₁ (dj u) = d(i₁ ∘ j) u = di₁ v`, so `dj u = v`, and then
  -- `di₂ (dk u) = dπ (dj u) = dπ v = di₂ w`.
  have hju : mfderiv I I₁ j x u = v := hi₁inj <| by
    rw [← mfderiv_comp_apply x (mdifferentiableAt_of_mfderiv_injective hi₁inj) hj]
    exact hu
  refine ⟨u, hi₂inj ?_⟩
  exact (mfderiv_apply_mfderiv_of_eventuallyEq_comp hik
    (mdifferentiableAt_of_mfderiv_injective hi₂inj) hk u).trans
      ((mfderiv_comp_apply x hπ hj u).trans ((congrArg _ hju).trans hv))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
/-- **The derivative of an affine reparametrization.** For a map `u` from a normed space, the
derivative of `w ↦ u (c + ε • w)` at `w` is `ε` times the derivative of `u` at `c + ε • w`. No
differentiability is needed: for `ε ≠ 0` the reparametrization is invertible, so both maps are
differentiable or neither is, and for `ε = 0` the reparametrized map is constant. This is the
manifold version of `fderiv_comp_smul` and `fderiv_comp_add_left`. -/
theorem mfderiv_comp_const_add_smul_apply (u : F → M) (c w : F) (ε : 𝕜) (v : F) :
    mfderiv 𝓘(𝕜, F) I (fun w ↦ u (c + ε • w)) w v =
      ε • mfderiv 𝓘(𝕜, F) I u (c + ε • w) v := by
  rcases eq_or_ne ε 0 with rfl | hε
  · have h : (fun w ↦ u (c + (0 : 𝕜) • w)) = fun _ ↦ u c := by simp
    rw [h, mfderiv_const]
    exact (zero_smul 𝕜 (mfderiv 𝓘(𝕜, F) I u (c + (0 : 𝕜) • w) v)).symm
  have hφ : HasMFDerivAt 𝓘(𝕜, F) 𝓘(𝕜, F) (fun w ↦ c + ε • w) w
      (ε • ContinuousLinearMap.id 𝕜 F) :=
    (((hasFDerivAt_id (𝕜 := 𝕜) w).const_smul ε).const_add c).hasMFDerivAt
  by_cases hu : MDifferentiableAt 𝓘(𝕜, F) I u (c + ε • w)
  · have h := (hu.hasMFDerivAt.comp w hφ).mfderiv
    rw [Function.comp_def] at h
    rw [h]
    exact map_smul (mfderiv 𝓘(𝕜, F) I u (c + ε • w)) ε v
  -- Otherwise neither map is differentiable: `u` is the reparametrized map composed with the
  -- inverse affine map `y ↦ ε⁻¹ • (y - c)`.
  have hu' : ¬MDifferentiableAt 𝓘(𝕜, F) I (fun w ↦ u (c + ε • w)) w := fun h ↦ by
    have hψ : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, F) (fun y ↦ ε⁻¹ • (y - c)) (c + ε • w) :=
      ((differentiableAt_id.sub_const c).const_smul ε⁻¹).mdifferentiableAt
    have h' : MDifferentiableAt 𝓘(𝕜, F) I (fun w ↦ u (c + ε • w))
        (ε⁻¹ • ((c + ε • w) - c)) := by
      simpa [smul_smul, hε] using h
    exact hu (by simpa [Function.comp_def, smul_smul, hε] using h'.comp (c + ε • w) hψ)
  rw [mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hu']
  exact (smul_zero ε).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
/-- **The derivative of a dilation.** For a map `u` from a normed space, the derivative of
`w ↦ u (ε • w)` at `w` is `ε` times the derivative of `u` at `ε • w`, with no differentiability
hypothesis. This is the case `c = 0` of `TauCeti.mfderiv_comp_const_add_smul_apply`. -/
theorem mfderiv_comp_smul_apply (u : F → M) (w : F) (ε : 𝕜) (v : F) :
    mfderiv 𝓘(𝕜, F) I (fun w ↦ u (ε • w)) w v = ε • mfderiv 𝓘(𝕜, F) I u (ε • w) v := by
  have h := mfderiv_comp_const_add_smul_apply (I := I) u 0 w ε v
  have hu : (fun w ↦ u (0 + ε • w)) = fun w ↦ u (ε • w) := by simp only [zero_add]
  rwa [hu, zero_add] at h

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map into a finite-dimensional manifold whose differential is injective at some point has a
finite-dimensional model space. -/
theorem finiteDimensional_of_injective_mfderiv {f : M → N}
    (hinj : Function.Injective (mfderiv I J f x)) : FiniteDimensional 𝕜 E := by
  have : FiniteDimensional 𝕜 (TangentSpace I x) :=
    Module.Finite.of_injective (mfderiv I J f x).toLinearMap hinj
  exact (tangentSpaceCastModel I x).toLinearEquiv.finiteDimensional

section Comp

variable {E' H' N E'' H'' P : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]

/-- If `g ∘ f` has injective differential at `x`, where `f` is differentiable at `x` and `g` at
`f x`, then `f` has injective differential at `x`: by the chain rule,
`d(g ∘ f)_x = dg_(f x) ∘ df_x`. -/
theorem injective_mfderiv_of_injective_mfderiv_comp {f : M → N} {g : N → P}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x)
    (hinj : Function.Injective (mfderiv I K (g ∘ f) x)) :
    Function.Injective (mfderiv I J f x) := by
  rw [mfderiv_comp x hg hf, ContinuousLinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- If `f` has injective differential at `x` and `g` has injective differential at `f x`, then
`g ∘ f` has injective differential at `x`: both maps are then differentiable there, and by the
chain rule `d(g ∘ f)_x = dg_(f x) ∘ df_x`. -/
theorem injective_mfderiv_comp {f : M → N} {g : N → P}
    (hg : Function.Injective (mfderiv J K g (f x))) (hf : Function.Injective (mfderiv I J f x)) :
    Function.Injective (mfderiv I K (g ∘ f) x) := by
  rw [mfderiv_comp x (mdifferentiableAt_of_mfderiv_injective hg)
    (mdifferentiableAt_of_mfderiv_injective hf), ContinuousLinearMap.coe_comp]
  exact hg.comp hf

/-- If `f` has surjective differential at `x` and `g` has surjective differential at `f x`, then
`g ∘ f` has surjective differential at `x`. If both maps are differentiable there, this is the chain
rule `d(g ∘ f)_x = dg_(f x) ∘ df_x`; otherwise one of the differentials is zero, and then the
tangent space of `P` is zero. -/
theorem surjective_mfderiv_comp {f : M → N} {g : N → P}
    (hg : Function.Surjective (mfderiv J K g (f x)))
    (hf : Function.Surjective (mfderiv I J f x)) :
    Function.Surjective (mfderiv I K (g ∘ f) x) := by
  by_cases h : MDifferentiableAt J K g (f x) ∧ MDifferentiableAt I J f x
  · rw [mfderiv_comp x h.1 h.2, ContinuousLinearMap.coe_comp]
    exact hg.comp hf
  · -- One of the two surjective differentials is zero, so every tangent vector `w` is.
    refine fun w ↦ ⟨0, (map_zero _).trans ?_⟩
    obtain ⟨u, rfl⟩ := hg w
    obtain ⟨v, rfl⟩ := hf u
    obtain h | h := not_and_or.1 h
    · rw [mfderiv_zero_of_not_mdifferentiableAt h, zero_apply]
    · rw [mfderiv_zero_of_not_mdifferentiableAt h, zero_apply, map_zero]

/-- The range of the differential of `g ∘ f` at `x`, where `f` is differentiable at `x` and `g`
at `f x`, is the image under `dg_(f x)` of the range of `df_x`. -/
theorem range_mfderiv_comp {f : M → N} {g : N → P}
    (hg : MDifferentiableAt J K g (f x)) (hf : MDifferentiableAt I J f x) :
    LinearMap.range (mfderiv I K (g ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv I J f x).toLinearMap).map
        (mfderiv J K g (f x) : TangentSpace J (f x) →ₗ[𝕜] TangentSpace K (g (f x))) := by
  rw [mfderiv_comp x hg hf]
  exact LinearMap.range_comp _ _

/-- If `g` has injective differential at `f x` and `f` is differentiable at `x`, then `g ∘ f` and
`f` have the same critical points: `d(g ∘ f)_x = dg_(f x) ∘ df_x` vanishes exactly when `df_x`
does. -/
theorem mfderiv_comp_eq_zero_iff_of_injective {f : M → N} {g : N → P}
    (hg : Function.Injective (mfderiv J K g (f x))) (hf : MDifferentiableAt I J f x) :
    mfderiv I K (g ∘ f) x = 0 ↔ mfderiv I J f x = 0 := by
  rw [mfderiv_comp x (mdifferentiableAt_of_mfderiv_injective hg) hf]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ hg ?_, fun h ↦ ?_⟩
  · simpa using congr($h v)
  · rw [h, ContinuousLinearMap.comp_zero]

end Comp

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map out of a manifold modelled on a nontrivial space whose differential at `x` is injective
has nonzero differential at `x`. -/
theorem mfderiv_ne_zero_of_injective [Nontrivial E] {f : M → N}
    (hinj : Function.Injective (mfderiv I J f x)) : mfderiv I J f x ≠ 0 := by
  -- The tangent space at `x` is the nontrivial model space, so the zero map is not injective.
  have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  exact ContinuousLinearMap.ne_zero_of_injective hinj

end TauCeti
