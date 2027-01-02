/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Bilinear
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetric
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Characteristic forms along `Ad`-invariant multilinear forms

Let `G` be a compact matrix structure group with Lie algebra `𝔤`, let `g ∈ G`, and let `f` be a
continuous multilinear map on `𝔤 × ⋯ × 𝔤` that is invariant under the adjoint action of this `g`,
`f(Ad(g) X₁, …, Ad(g) X_k) = f(X₁, …, X_k)`. For `𝔤`-valued forms `φᵢ`, the wedge
`f(φ₁ ∧ ⋯ ∧ φ_k)` along `f` (`ContinuousMultilinearMap.multilinearWedge`) is unchanged when every
`φᵢ` is replaced by `Ad(g) φᵢ`. So a form `f` invariant under `Ad(g)` for every `g ∈ G` gives a
wedge invariant under the adjoint action of all of `G`.

Under a gauge transformation `O` the curvature of a connection transforms by
`F[O·A] = Ad(O) F[A]` (`TauCeti.connectionCurvature_gaugeAction`), pointwise by the adjoint action
of the value of `O`. Hence for an `Ad`-invariant symmetric `k`-linear form `f`, the characteristic
form `f(F ∧ ⋯ ∧ F)` of a curvature form is gauge invariant; and its size is controlled by
`‖f(F ∧ ⋯ ∧ F)‖ ≤ (2k)! / 2ᵏ ‖f‖ ‖F‖ᵏ`
(`ContinuousMultilinearMap.norm_multilinearWedge_apply_le` with all degrees equal to two). These
are the pointwise facts behind the characteristic numbers `∫ f(F ∧ ⋯ ∧ F)` of connections on
`ℝ^{2k}`. The group need not be connected, so the invariance hypothesis is stated with group
elements `Ad(g)`, rather than with the adjoint action of the Lie algebra.

The bilinear form `-⟨·,·⟩` given by the inner product of the Lie algebra
(`TauCeti.CompactMatrixStructureGroup.negInner`) is `Ad`-invariant. Its characteristic form is the
four-form `-⟨F ∧ F⟩`.

## Main definitions

* `TauCeti.CompactMatrixStructureGroup.negInner`: the form `f(X, Y) = -⟨X, Y⟩`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.multilinearWedge_Ad_compContinuousAlternatingMap`: the wedge
  along a multilinear form invariant under `Ad(g)` is invariant under `Ad(g)` applied to the values
  of the forms.
* `TauCeti.CompactMatrixStructureGroup.bilinearWedgePow_eq_of_forall_eq_Ad`: the same for the form
  `f(T ∧ ⋯ ∧ T)` of a curvature given as a skew bilinear map `T`.
* `TauCeti.CompactMatrixStructureGroup.bilinearWedgePow_negInner_apply`: the value of `-⟨T ∧ T⟩` on
  four vectors.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1 (the
  characteristic numbers `∫ f(F ∧ ⋯ ∧ F)` of a connection).
* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

noncomputable section

namespace TauCeti.CompactMatrixStructureGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  {k : ℕ} {E W : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] {d : Fin k → ℕ}

/-- **Gauge invariance of characteristic forms.** If the multilinear form `f` on the Lie algebra
`𝔤` of a structure group is invariant under the adjoint action `Ad(g)` of an element `g` of the
group, then `f(Ad(g) φ₁ ∧ ⋯ ∧ Ad(g) φ_k) = f(φ₁ ∧ ⋯ ∧ φ_k)` for all `𝔤`-valued forms `φᵢ`. -/
theorem multilinearWedge_Ad_compContinuousAlternatingMap {g : S.group}
    {f : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ S.NormedLieAlgebra) W}
    (hf : ∀ X : Fin k → S.NormedLieAlgebra, f (fun i ↦ S.Ad g (X i)) = f X)
    (φ : ∀ i, E [⋀^Fin (d i)]→L[ℝ] S.NormedLieAlgebra) :
    f.multilinearWedge (fun i ↦
        ((S.Ad g).toContinuousLinearEquiv : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra)
          |>.compContinuousAlternatingMap (φ i)) =
      f.multilinearWedge φ := by
  have hAd : f.compContinuousLinearMap (fun _ ↦
      ((S.Ad g).toContinuousLinearEquiv : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra)) = f :=
    ContinuousMultilinearMap.ext fun X ↦ by simpa using hf X
  rw [ContinuousMultilinearMap.multilinearWedge_compContinuousAlternatingMap, hAd]

/-- **Gauge invariance of the characteristic form of a bilinear map.** If `f` is invariant under
`Ad(g)` and `T' = Ad(g) T`, then `f(T' ∧ ⋯ ∧ T') = f(T ∧ ⋯ ∧ T)`. -/
theorem bilinearWedgePow_eq_of_forall_eq_Ad {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : S.group}
    {f : S.NormedLieAlgebra [×k]→L[ℝ] W}
    (hf : ∀ X : Fin k → S.NormedLieAlgebra, f (fun i ↦ S.Ad g (X i)) = f X)
    {T T' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hT : ∀ v w, T' v w = S.Ad g (T v w)) :
    f.bilinearWedgePow T' = f.bilinearWedgePow T := by
  have hT' : T' = ContinuousLinearMap.compL ℝ E _ _
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L T := by
    ext1 v; ext1 w
    simp [hT]
  have hAd : f.compContinuousLinearMap (fun _ ↦
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) = f :=
    ContinuousMultilinearMap.ext fun X ↦ by simpa using hf X
  rw [hT', f.bilinearWedgePow_compL_comp, hAd]

/-! ### The form `-⟨·,·⟩` -/

/-- The bilinear form `f(X, Y) = -⟨X, Y⟩` on the Lie algebra of a structure group, whose
characteristic number in dimension four is `χ(A) = -∫ ⟨F ∧ F⟩`. -/
def negInner : S.NormedLieAlgebra [×2]→L[ℝ] ℝ :=
  -(continuousMultilinearCurryFin2 ℝ S.NormedLieAlgebra ℝ).symm (innerSL ℝ)

@[simp]
theorem negInner_apply (X : Fin 2 → S.NormedLieAlgebra) :
    S.negInner X = -inner ℝ (X 0) (X 1) := by
  simp only [negInner, _root_.neg_apply, continuousMultilinearCurryFin2_symm_apply]
  exact congrArg _ (innerSL_apply_apply ℝ (X 0) (X 1))

/-- The form `-⟨·,·⟩` is symmetric. -/
theorem negInner_mem_symmetric :
    S.negInner ∈ ContinuousMultilinearMap.symmetric ℝ S.NormedLieAlgebra ℝ (Fin 2) := by
  refine ContinuousMultilinearMap.mem_symmetric.2 fun X σ ↦ ?_
  obtain rfl | rfl : σ = 1 ∨ σ = Equiv.swap 0 1 := by decide +revert
  · rw [Equiv.Perm.coe_one, Function.comp_id]
  · simp [real_inner_comm]

/-- The form `-⟨·,·⟩` is `Ad(G)`-invariant. -/
theorem negInner_Ad (g : S.group) (X : Fin 2 → S.NormedLieAlgebra) :
    S.negInner (fun i ↦ S.Ad g (X i)) = S.negInner X := by
  simp only [negInner_apply, LinearIsometryEquiv.inner_map_map]

/-- **The density of `χ` in an orthonormal frame**: for a skew bilinear map `T`, the four-form
`-⟨T ∧ T⟩` takes on `(a, b, c, d)` the value
`-2 (⟨T(a, b), T(c, d)⟩ - ⟨T(a, c), T(b, d)⟩ + ⟨T(a, d), T(b, c)⟩)`. -/
theorem bilinearWedgePow_negInner_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hT : ∀ v w, T w v = -T v w) (v : Fin 4 → E) :
    S.negInner.bilinearWedgePow T v = -(2 * (inner ℝ (T (v 0) (v 1)) (T (v 2) (v 3)) -
      inner ℝ (T (v 0) (v 2)) (T (v 1) (v 3)) + inner ℝ (T (v 0) (v 3)) (T (v 1) (v 2)))) := by
  have hv : ![v 0, v 1, v 2, v 3] = v := FinVec.etaExpand_eq v
  have h := S.negInner.bilinearWedgePow_two_apply
    (fun x y ↦ by simp only [negInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_comm]) hT (v 0) (v 1) (v 2) (v 3)
  rw [hv] at h
  refine h.trans ?_
  simp only [negInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

end TauCeti.CompactMatrixStructureGroup
