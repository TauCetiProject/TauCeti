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

Let `ψ` be a diffeomorphism of a manifold `M` modelled on `E`, and let `A_(q, x)` be a family of
endomorphisms of the tangent spaces of `M`, indexed by a normed space `F`. An intertwining
relation `dψ_x ∘ B = B' ∘ dψ_x` says that `B'` is `B` conjugated by the invertible differential
`dψ_x`, a continuous linear automorphism of the operator space `E →L[ℝ] E`
(`Diffeomorph.eq_arrowCongr_of_mfderiv`). Since iterated derivatives commute with translations of
the variable and with continuous linear equivalences, if `ψ` conjugates `A_(q', x)` to its
translate `A_(q' + c, ψ x)` for all `q'` near `q`, it conjugates the jets of every order at `q`
in the same way, without any smoothness of the family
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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Conjugation by `dψ_x`, evaluated on the image of `dψ_x`. -/
theorem arrowCongr_mfderivToContinuousLinearEquiv_apply (ψ : M ≃ₘ⟮I, I⟯ M) (x : M)
    (T : E →L[ℝ] E) (v : TangentSpace I x) :
    (ψ.mfderivToContinuousLinearEquiv (by simp) x).arrowCongr
      (ψ.mfderivToContinuousLinearEquiv (by simp) x) T (mfderiv I I ψ x v) =
      mfderiv I I ψ x (T v) := by
  have hL := ψ.mfderivToContinuousLinearEquiv_apply (by simp) x
  refine (ContinuousLinearEquiv.arrowCongr_apply _ _ _ _).trans ?_
  rw [← hL v, ContinuousLinearEquiv.symm_apply_apply]
  exact hL (T v)

/-- If `dψ_x ∘ B = B' ∘ dψ_x`, then `B'` is `B` conjugated by `dψ_x`. -/
theorem eq_arrowCongr_of_mfderiv (ψ : M ≃ₘ⟮I, I⟯ M) {x : M} {B B' : E →L[ℝ] E}
    (h : ∀ v : TangentSpace I x, mfderiv I I ψ x (B v) = B' (mfderiv I I ψ x v)) :
    B' = (ψ.mfderivToContinuousLinearEquiv (by simp) x).arrowCongr
      (ψ.mfderivToContinuousLinearEquiv (by simp) x) B := by
  ext w
  obtain ⟨v, rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) x).surjective w
  rw [mfderivToContinuousLinearEquiv_apply]
  exact ((arrowCongr_mfderivToContinuousLinearEquiv_apply ψ x B v).trans (h v)).symm

/-- **Conjugating jets by a diffeomorphism.** Let `A_(q, x)` be a family of endomorphisms of the
tangent spaces of `M`, indexed by a normed space. If a diffeomorphism `ψ` of `M` satisfies
`dψ_x ∘ A_(q', x) = A_(q' + c, ψ x) ∘ dψ_x` for all `q'` near `q`, its jets of every order `k`
satisfy `dψ_x ∘ D^k A_(·, x)(q)(m) = D^k A_(·, ψ x)(q + c)(m) ∘ dψ_x`. -/
theorem mfderiv_iteratedFDeriv_apply_of_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ψ : M ≃ₘ⟮I, I⟯ M) {A : F → M → E →L[ℝ] E} {q c : F} {x : M}
    (h : ∀ᶠ q' in 𝓝 q, ∀ v : TangentSpace I x,
      mfderiv I I ψ x (A q' x v) = A (q' + c) (ψ x) (mfderiv I I ψ x v))
    (k : ℕ) (m : Fin k → F) (v : TangentSpace I x) :
    mfderiv I I ψ x (iteratedFDeriv ℝ k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ k (fun q' ↦ A q' (ψ x)) (q + c) m (mfderiv I I ψ x v) := by
  rw [ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually _ (f := fun q' ↦ A q' x)
    (g := fun q' ↦ A q' (ψ x)) (h.mono fun q' hq' ↦ eq_arrowCongr_of_mfderiv ψ hq') k]
  exact (arrowCongr_mfderivToContinuousLinearEquiv_apply ψ x _ v).symm

end Diffeomorph
