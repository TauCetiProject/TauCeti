/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ConnectedFiber
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Symplectic forms descended along submersions

Let `f : M → M'` be a surjective smooth submersion from a boundaryless manifold, and let `σ` be a
smooth two-form on `M` that is basic for `f` (`TauCeti.RoughForm.IsBasic`). Then `σ` is the
pullback of a unique smooth two-form `β` on `M'`, its descent
`TauCeti.SmoothForm.descendedForm`. This file determines when `β` is symplectic.

Since `σ_x(u, w) = β_(f x)(df_x u, df_x w)` and `df_x` is surjective, a vector `u` lies in the
kernel of `σ_x` exactly when `df_x u` lies in the kernel of `β_(f x)`. So `β` is nondegenerate
exactly when the kernel of `σ_x` is the kernel of `df_x` at every point
(`TauCeti.SmoothTwoForm.isNondegenerate_descendedForm_iff`). As descent detects closedness, `β` is
symplectic exactly when `σ` is closed and has these kernels
(`TauCeti.SmoothTwoForm.isSymplectic_descendedForm_iff`).

This is the final step of symplectic reduction: on a regular level `Z = μ⁻¹(c)` of a moment map
with free and proper stabilizer action, the restriction of the symplectic form is closed, basic for
the orbit projection `Z → Z / G_c`, and has kernel the tangent spaces of the orbits, which are the
kernels of the derivative of the projection; its descent is the reduced symplectic form.

## Main results

* `TauCeti.SmoothTwoForm.isBasic_of_mpullback_eq_of_ker_mfderiv_le`: an invariant two-form whose
  kernels contain the vertical vectors is basic.
* `TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq_of_isPreconnected`: along a
  surjective submersion with preconnected fibres, a closed two-form whose kernels are the vertical
  spaces descends to a unique symplectic form, with no group action along the fibres.
* `TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq`: a closed basic two-form with
  these kernels descends to a unique symplectic form.
* `TauCeti.SmoothTwoForm.eval₂_descendedForm_mfderiv`: the descent evaluates on images under the
  derivative of `f` as the form.
* `TauCeti.SmoothTwoForm.isNondegenerate_descendedForm_iff`: the descent of a basic two-form is
  nondegenerate exactly when the kernel of the form is the kernel of the derivative of `f`.
* `TauCeti.SmoothTwoForm.isSymplectic_descendedForm_iff`: the descent is symplectic exactly when
  the form is moreover closed.

## References

* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the Marsden–Weinstein–Meyer theorem: the reduced form as the
  descent of the restricted form).
* Jerrold Marsden and Alan Weinstein, *Reduction of symplectic manifolds with symmetry*, Reports
  on Mathematical Physics 5 (1974), 121–130.
-/

public section

noncomputable section

open Function Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

section Basic

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [IsManifold I ∞ M] {f : M → M'}

/-- A two-form whose null space at `x` contains a subspace `W` of the tangent space at `x` vanishes
at `x` as soon as one of its two arguments lies in `W`. -/
theorem apply_eq_zero_of_le_ker_bilinFormAt {σ : SmoothTwoForm I M} {x : M}
    {W : Submodule ℝ (TangentSpace I x)} (hW : W ≤ LinearMap.ker (σ.bilinFormAt x))
    (v : Fin 2 → TangentSpace I x) {j : Fin 2} (hj : v j ∈ W) :
    σ.val x v = 0 := by
  -- A vector of `W` is a null direction of `σ_x`, in either slot.
  have hnull (u w : TangentSpace I x) (hu : u ∈ W) :
      SmoothBundleForm.eval₂ σ x u w = 0 := by
    rw [← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.1 (hW hu), LinearMap.zero_apply]
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ← SmoothBundleForm.eval₂_apply]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · exact hnull _ _ hj
  · rw [SmoothBundleForm.eval₂_swap, hnull _ _ hj, neg_zero]

/-- A two-form whose null space at `x` contains the kernel of the derivative of `f` at `x` vanishes
at `x` as soon as one of its two arguments is vertical. -/
theorem apply_eq_zero_of_ker_mfderiv_le {σ : SmoothTwoForm I M} {x : M}
    (hker : (mfderiv I I' f x).ker ≤ LinearMap.ker (σ.bilinFormAt x))
    (v : Fin 2 → TangentSpace I x) {j : Fin 2} (hj : mfderiv I I' f x (v j) = 0) :
    σ.val x v = 0 :=
  apply_eq_zero_of_le_ker_bilinFormAt hker v hj

/-- **Invariant two-forms with vertical null directions are basic.** Let `f` be differentiable and
let `τ` be a family of differentiable self-maps of `M` over `f` (`f ∘ τ i = f`) that is transitive
on the fibres of `f`. A two-form `σ` invariant under every `τ i` whose kernel at each point contains
the kernel of the derivative of `f` is basic for `f`. -/
theorem isBasic_of_mpullback_eq_of_ker_mfderiv_le {ι : Type*} {τ : ι → M → M}
    (hf : MDifferentiable I I' f) (hτ : ∀ i, MDifferentiable I I (τ i)) (hfτ : ∀ i, f ∘ τ i = f)
    (hτf : ∀ x y, f x = f y → x = y ∨ ∃ i, τ i x = y) {σ : SmoothTwoForm I M}
    (hker : ∀ x, (mfderiv I I' f x).ker ≤ LinearMap.ker (σ.bilinFormAt x))
    (hσ : ∀ i, TauCeti.mpullback I I (τ i) σ.val = σ.val) :
    RoughForm.IsBasic (V := ℝ) I' f σ.val :=
  RoughForm.isBasic_of_mpullback_eq hf hτ hfτ hτf
    (fun x v _ hj ↦ apply_eq_zero_of_ker_mfderiv_le (hker x) v hj) hσ

end Basic

section Descent

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [IsManifold I ∞ M] [IsManifold I' ∞ M'] [I.Boundaryless]
  {f : M → M'} {hf : IsSubmersion I I' ∞ f} {hsurj : Surjective f} {σ : SmoothTwoForm I M}
  {hσ : RoughForm.IsBasic (V := ℝ) I' f σ.val}

/-- The descent `β` of a basic two-form `σ` evaluates on images under the derivative of `f` as
`σ`: `σ_x(u, w) = β_(f x)(df_x u, df_x w)`. -/
theorem eval₂_descendedForm_mfderiv (x : M) (u w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.descendedForm hf hsurj σ hσ) (f x)
        (mfderiv I I' f x u) (mfderiv I I' f x w) =
      SmoothBundleForm.eval₂ σ x u w := by
  rw [← SmoothForm.eval₂_mpullback f hf.contMDiff, SmoothForm.mpullback_descendedForm]

/-- **The descended form is nondegenerate exactly when the kernels match.** The descent of a
two-form `σ` basic for a surjective smooth submersion `f` is nondegenerate exactly when, at every
point `x`, the kernel of `σ_x` is the kernel of the derivative of `f` at `x`. -/
theorem isNondegenerate_descendedForm_iff :
    IsNondegenerate (SmoothForm.descendedForm hf hsurj σ hσ) ↔
      ∀ x, LinearMap.ker (σ.bilinFormAt x) = (mfderiv I I' f x).ker := by
  simpa only [SmoothForm.mpullback_descendedForm] using
    (isNondegenerate_iff_forall_ker_bilinFormAt_mpullback
      (η := SmoothForm.descendedForm hf hsurj σ hσ) hf.contMDiff hsurj
      (hf.surjective_mfderiv (by simp)))

/-- **Symplectic descent.** The descent of a two-form `σ` basic for a surjective smooth
submersion `f` is symplectic exactly when `σ` is closed and, at every point `x`, the kernel of
`σ_x` is the kernel of the derivative of `f` at `x`. -/
theorem isSymplectic_descendedForm_iff :
    IsSymplectic (SmoothForm.descendedForm hf hsurj σ hσ) ↔
      SmoothForm.IsClosed σ ∧
        ∀ x, LinearMap.ker (σ.bilinFormAt x) = (mfderiv I I' f x).ker :=
  isSymplectic_iff_of_mpullback_eq hf.contMDiff hsurj (hf.surjective_mfderiv (by simp))
    SmoothForm.mpullback_descendedForm

end Descent

section Existence

variable {E H Z E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {p : Z → Q} {σ : SmoothTwoForm I Z} {η : SmoothTwoForm J Q}

variable [I.Boundaryless]

/-- **Existence and uniqueness of the descended symplectic form.** For a surjective smooth
submersion `p` out of a manifold whose model has no boundary, and a closed basic two-form `σ`
whose null space at every point is the kernel of the derivative of `p`, there is exactly one
symplectic two-form `η` with `p^* η = σ`. -/
theorem existsUnique_isSymplectic_mpullback_eq (hp : IsSubmersion I J ∞ p)
    (hsurj : Surjective p) (hσ : σ.IsClosed)
    (hbasic : RoughForm.IsBasic (V := ℝ) (k := 2) J p σ.val)
    (hker : ∀ z, LinearMap.ker (σ.bilinFormAt z) = (mfderiv I J p z).ker) :
    ∃! η : SmoothTwoForm J Q, η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = σ :=
  ⟨SmoothForm.descendedForm hp hsurj σ hbasic,
    ⟨(isSymplectic_descendedForm_iff (hf := hp) (hsurj := hsurj) (hσ := hbasic)).mpr ⟨hσ, hker⟩,
      SmoothForm.mpullback_descendedForm⟩,
    fun _ h ↦ SmoothForm.eq_descendedForm_iff.mpr h.2⟩

/-- **Symplectic descent along a submersion with connected fibres.** For a surjective smooth
submersion `p` out of a manifold whose model has no boundary, with preconnected fibres, and a
closed two-form `σ` whose null space at every point is the kernel of the derivative of `p`, there
is exactly one symplectic two-form `η` with `p^* η = σ`. No symmetry along the fibres is assumed:
closedness makes `σ` basic (`TauCeti.SmoothForm.IsClosed.isBasic`). This is the reduction of a
presymplectic form by its characteristic foliation when the leaves are the fibres of `p`. -/
theorem existsUnique_isSymplectic_mpullback_eq_of_isPreconnected (hp : IsSubmersion I J ∞ p)
    (hsurj : Surjective p) (hconn : ∀ q, IsPreconnected (p ⁻¹' {q})) (hσ : σ.IsClosed)
    (hker : ∀ z, LinearMap.ker (σ.bilinFormAt z) = (mfderiv I J p z).ker) :
    ∃! η : SmoothTwoForm J Q, η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = σ :=
  existsUnique_isSymplectic_mpullback_eq hp hsurj hσ
    (SmoothForm.IsClosed.isBasic (k := 1) hσ hp hconn fun z v _ hj ↦
      apply_eq_zero_of_ker_mfderiv_le (hker z).ge v hj) hker

end Existence

end TauCeti.SmoothTwoForm
