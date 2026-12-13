/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Conjugating jets by the differential of a diffeomorphism

Let `ψ : M → N` be a `C^n` diffeomorphism with `n ≠ 0`, between manifolds modelled on `E` and
`E'`, and let `A_(q, x)` and `A'_(q, y)` be families of endomorphisms of the tangent spaces of `M`
and `N`, indexed by a normed space `F`. An intertwining relation `dψ_x ∘ B = B' ∘ dψ_x` says that
`B'` is `B` conjugated by the invertible differential `dψ_x`, a continuous linear equivalence from
`E →L[𝕜] E` to `E' →L[𝕜] E'` (`Diffeomorph.eq_arrowCongr_of_mfderiv`). Since iterated derivatives
commute with translations of the variable and with continuous linear equivalences, if `ψ`
conjugates `A_(q', x)` to the translate `A'_(q' + c, ψ x)` for all `q'` near `q`, it conjugates the
jets of every order at `q` in the same way, without any smoothness of the families
(`Diffeomorph.mfderiv_iteratedFDeriv_apply_of_eventually`).

## Main results

* `Diffeomorph.arrowCongr_mfderivToContinuousLinearEquiv_apply`: conjugation by `dψ_x`,
  evaluated on the image of `dψ_x`.
* `Diffeomorph.eq_arrowCongr_of_mfderiv`: intertwining by `dψ_x` is conjugation by `dψ_x`.
* `Diffeomorph.mfderiv_iteratedFDeriv_apply_of_eventually`: conjugation of a family by `dψ_x`
  near a point passes to its jets of every order.
-/

public section

open Filter
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

/-- Conjugation by `dψ_x`, evaluated on the image of `dψ_x`. -/
theorem arrowCongr_mfderivToContinuousLinearEquiv_apply (ψ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (T : E →L[𝕜] E) (v : TangentSpace I x) :
    (ψ.mfderivToContinuousLinearEquiv hn x).arrowCongr
      (ψ.mfderivToContinuousLinearEquiv hn x) T (mfderiv I J ψ x v) =
      mfderiv I J ψ x (T v) := by
  have hL := ψ.mfderivToContinuousLinearEquiv_apply hn x
  refine (ContinuousLinearEquiv.arrowCongr_apply _ _ _ _).trans ?_
  rw [← hL v, ContinuousLinearEquiv.symm_apply_apply]
  exact hL (T v)

/-- If `dψ_x ∘ B = B' ∘ dψ_x`, then `B'` is `B` conjugated by `dψ_x`. -/
theorem eq_arrowCongr_of_mfderiv (ψ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {x : M} {B : E →L[𝕜] E}
    {B' : E' →L[𝕜] E'}
    (h : ∀ v : TangentSpace I x, mfderiv I J ψ x (B v) = B' (mfderiv I J ψ x v)) :
    B' = (ψ.mfderivToContinuousLinearEquiv hn x).arrowCongr
      (ψ.mfderivToContinuousLinearEquiv hn x) B := by
  ext w
  obtain ⟨v, rfl⟩ := (ψ.mfderivToContinuousLinearEquiv hn x).surjective w
  rw [mfderivToContinuousLinearEquiv_apply]
  exact ((arrowCongr_mfderivToContinuousLinearEquiv_apply ψ hn x B v).trans (h v)).symm

/-- **Conjugating jets by a diffeomorphism.** Let `A_(q, x)` and `A'_(q, y)` be families of
endomorphisms of the tangent spaces of `M` and `N`, indexed by a normed space. If a `C^n`
diffeomorphism `ψ : M → N` with `n ≠ 0` satisfies `dψ_x ∘ A_(q', x) = A'_(q' + c, ψ x) ∘ dψ_x`
for all `q'` near `q`, their jets of every order `k` satisfy
`dψ_x ∘ D^k A_(·, x)(q)(m) = D^k A'_(·, ψ x)(q + c)(m) ∘ dψ_x`. -/
theorem mfderiv_iteratedFDeriv_apply_of_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (ψ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {A : F → M → E →L[𝕜] E}
    {A' : F → N → E' →L[𝕜] E'} {q c : F} {x : M}
    (h : ∀ᶠ q' in 𝓝 q, ∀ v : TangentSpace I x,
      mfderiv I J ψ x (A q' x v) = A' (q' + c) (ψ x) (mfderiv I J ψ x v))
    (k : ℕ) (m : Fin k → F) (v : TangentSpace I x) :
    mfderiv I J ψ x (iteratedFDeriv 𝕜 k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv 𝕜 k (fun q' ↦ A' q' (ψ x)) (q + c) m (mfderiv I J ψ x v) := by
  rw [ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually _ (f := fun q' ↦ A q' x)
    (g := fun q' ↦ A' q' (ψ x)) (h.mono fun q' hq' ↦ eq_arrowCongr_of_mfderiv ψ hn hq') k]
  exact (arrowCongr_mfderivToContinuousLinearEquiv_apply ψ hn x _ v).symm

end Diffeomorph
