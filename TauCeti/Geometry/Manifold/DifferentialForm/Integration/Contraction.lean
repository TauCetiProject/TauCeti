/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ByParts
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.VerticalDegree

/-!
# Integration by parts along a Hamiltonian direction

Let `σ` be a closed two-form and `κ` a closed `q`-form on an oriented manifold `M` without boundary
of dimension `2 (m + 1) + q`, let `f` be a compactly supported smooth function, and let `X` be a
field of tangent vectors with `ι_X σ = df` and `ι_X κ = 0`. For every one-form `α`,

`∫ α(X) σ ^ (m + 1) ∧ κ = (m + 1) ∫ f σ ^ m ∧ dα ∧ κ`

(`TauCeti.integralTopForm_apply_smul_wedgePow_succ_wedge_eq`). Indeed
`α ∧ σ ^ (m + 1) ∧ κ` vanishes for degree reasons, so contracting it with `X` gives
`α(X) σ ^ (m + 1) ∧ κ = (m + 1) α ∧ df ∧ σ ^ m ∧ κ`, and Stokes' theorem moves the derivative from
`f` to `α`. No regularity of `X` is needed.

If a torus acts on a symplectic manifold with moment map `μ`, `f = φ ∘ μ`, and `α` is a component of
a connection form, then `α(X)` is, up to sign, a directional derivative of `φ` at `μ`: the identity
trades a derivative of `φ` for a factor of the curvature `dα`. This is the mechanism behind the
piecewise polynomial behaviour of the pushforward of the Liouville measure along `μ`.

The two sides are integrals of forms of the equal degrees `2 (m + 1) + q` and `2 m + (2 + q)`, so
they refer to two orientations: the second is the reindexing of the first along the identification
of the index types (`TauCeti.Manifold.Orientation.reindex`).

## Main results

* `TauCeti.integralTopForm_apply_smul_wedgePow_succ_wedge_eq`: the integration by parts
  formula.

## References

* J. J. Duistermaat, G. J. Heckman, *On the variation in the cohomology of the symplectic form of
  the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, Chapter 7.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Two top forms of degrees `k = m` that agree up to the canonical identification `Fin k ≃ Fin m`
have the same integral, for an orientation and its reindexing. This is the pointwise form of
`TauCeti.integralTopForm_reindex_finCongr`. -/
private theorem integralTopForm_reindex_finCongr_eq {k m : ℕ} (h : k = m)
    (o : Manifold.Orientation I M (Fin k))
    {φ : RoughForm I M ℝ m} {ψ : RoughForm I M ℝ k} (H : ∀ x v, ψ x v = φ x (v ∘ Fin.cast h.symm)) :
    integralTopForm (o.reindex (finCongr h)) φ = integralTopForm o ψ := by
  rw [integralTopForm_reindex_finCongr]
  subst h
  exact congrArg _ (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ (H x v).symm)

omit [FiniteDimensional ℝ E] in
/-- The value of a wedge of smooth real forms at a point is the wedge of the values. -/
private theorem wedge_val_apply [IsManifold I 1 M] {k l : ℕ} (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) (x : M) :
    (SmoothForm.wedge φ ψ).val x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (φ.val x) (ψ.val x) := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']

omit [FiniteDimensional ℝ E] in
/-- If `θ` is closed and `ι_X σ = df` at `x`, then `d(f θ) = ι_X σ ∧ θ` at `x`. -/
private theorem mextDeriv_funSMul_val_apply [IsManifold I ∞ M] {k : ℕ} {σ : SmoothForm I M ℝ 2}
    (f : C^∞⟮I, M; ℝ⟯) {x : M} {X : TangentSpace I x}
    (hX : ∀ v, σ.val x ![X, v] = mfderiv I 𝓘(ℝ) f x v) {θ : SmoothForm I M ℝ k}
    (hθ : θ ∈ closedForms I M k) (v : Fin (k + 1) → TangentSpace I x) :
    mextDeriv (SmoothForm.funSMulₗ f θ).val x v = (1 : ℝ) •
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.curryLeftTopological (n := 1) (σ.val x) X) (θ.val x))
        (v ∘ Fin.cast (by omega)) := by
  have hdf : mextDeriv (RoughForm.ofFunction I f) x =
      ContinuousAlternatingMap.curryLeftTopological (n := 1) (σ.val x) X := by
    ext u
    have hu : u = ![u 0] := List.ofFn_inj.mp rfl
    rw [hu, mextDeriv_ofFunction_apply, ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    exact (hX (u 0)).symm
  have h := SmoothForm.mextDerivₗ_funSMulₗ_apply f θ x v
  rw [(mem_closedForms_iff_mextDerivₗ_eq_zero I θ).1 hθ, mextDerivₗ_apply,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', hdf] at h
  simpa using h

variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

/-- **Integration by parts along a Hamiltonian direction.** Let `σ` be a closed two-form and `κ` a
closed `q`-form on an oriented manifold of dimension `2 (m + 1) + q`, `f` a compactly supported
smooth function, and `X` a field of tangent vectors with `ι_X σ = df` such that `κ` vanishes as soon
as one of its arguments is `X`. Then for every one-form `α`
`∫ α(X) σ ^ (m + 1) ∧ κ = (m + 1) ∫ f σ ^ m ∧ (dα ∧ κ)`. The orientation on the right is `o`, read
in the degree `2 m + (2 + q)`. -/
theorem integralTopForm_apply_smul_wedgePow_succ_wedge_eq {m q : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * (m + 1) + q))) (α : SmoothForm I M ℝ 1)
    {σ : SmoothForm I M ℝ 2} (hσ : σ ∈ closedForms I M 2) {κ : SmoothForm I M ℝ q}
    (hκ : κ ∈ closedForms I M q) (f : C^∞⟮I, M; ℝ⟯) (hf : HasCompactSupport f)
    {X : ∀ x : M, TangentSpace I x} (hX : ∀ x v, σ.val x ![X x, v] = mfderiv I 𝓘(ℝ) f x v)
    (hκX : ∀ x v i, v i = X x → κ.val x v = 0) :
    integralTopForm o (fun x ↦ α.val x ![X x] •
        (SmoothForm.wedge (σ.wedgePow (m + 1)) κ).val x) =
      (m + 1) * integralTopForm
        (o.reindex (finCongr (show 2 * (m + 1) + q = 2 * m + (2 + q) by omega))) (fun x ↦ f x •
          (SmoothForm.wedge (σ.wedgePow m) (SmoothForm.wedge (mextDerivₗ I 1 α) κ)).val x) := by
  -- With `θ = σ ^ m ∧ κ`, the left integrand is `(m + 1) α ∧ d(f θ)`.
  set θ := SmoothForm.wedge (σ.wedgePow m) κ
  have hθ : θ ∈ closedForms I M (2 * m + q) :=
    SmoothForm.wedge_mem_closedForms (SmoothForm.wedgePow_mem_closedForms hσ m) hκ
  have hdim : finrank ℝ E = 2 * (m + 1) + q := by simpa using o.card_eq.symm
  have h₁ : 2 * (m + 1) + q = 1 + (2 * m + q + 1) := by omega
  have h₂ : 1 + (2 * m + q + 1) = 1 + 1 + (2 * m + q) := by omega
  have h₃ : 1 + 1 + (2 * m + q) = 2 * m + (2 + q) := by omega
  let o₁ := o.reindex (finCongr h₁)
  let o₂ := o₁.reindex (finCongr h₂)
  have ho : o.reindex (finCongr (h₁.trans (h₂.trans h₃))) = o₂.reindex (finCongr h₃) := by
    simp only [o₁, o₂, Manifold.Orientation.reindex_reindex]
    rfl
  have hd (x) (v : Fin (2 * m + q + 1) → TangentSpace I x) :=
    mextDeriv_funSMul_val_apply f (hX x) hθ v
  have hleft : integralTopForm o (fun x ↦ α.val x ![X x] •
      (SmoothForm.wedge (σ.wedgePow (m + 1)) κ).val x) =
        integralTopForm o₁ (((m : ℝ) + 1) •
          RoughForm.wedge α.val (mextDeriv (SmoothForm.funSMulₗ f θ).val)) := by
    refine (integralTopForm_reindex_finCongr_eq h₁ o fun x v ↦ ?_).symm
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    have h := ContinuousAlternatingMap.apply_mul_wedgePow_succ_pairedWedge_apply (m := m)
      (α.val x) (σ.val x) (κ.val x) (hκX x) hdim.le v
    have hr := ContinuousAlternatingMap.pairedWedge_apply_of_right_eq_smul_cast
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (show 1 + (2 * m + q) = 2 * m + q + 1 by omega) 1 (hd x) (α.val x) (v ∘ Fin.cast h₁.symm)
    rw [wedge_val_apply, SmoothForm.wedgePow_apply, Pi.smul_apply, _root_.smul_apply,
      _root_.smul_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply', smul_eq_mul, smul_eq_mul]
    refine h.trans (congrArg _ ?_)
    rw [one_smul, wedge_val_apply, SmoothForm.wedgePow_apply] at hr
    exact hr.symm
  rw [ho, hleft, integralTopForm_smul,
    integralTopForm_wedge_mextDeriv o₁ (α.isSmoothForm.of_le (by simp))
    ((SmoothForm.funSMulₗ f θ).isSmoothForm.of_le (by simp))
    (hf.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (SmoothForm.tsupport_funSMulₗ_subset_left f θ))]
  rw [integralTopForm_reindex_finCongr_eq h₃ o₂
    (ψ := RoughForm.wedge (mextDeriv α.val) (SmoothForm.funSMulₗ f θ).val) fun x v ↦ ?_]
  · rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul]
  · have h := ContinuousAlternatingMap.pairedWedge_wedgePow_pairedWedge_left_comm (m := m)
      ((mextDerivₗ I 1 α).val x) (σ.val x) (κ.val x) v
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.pairedWedge_smul_right, wedge_val_apply, wedge_val_apply,
      wedge_val_apply, SmoothForm.wedgePow_apply, _root_.smul_apply, _root_.smul_apply,
      ← mextDerivₗ_apply]
    exact congrArg _ h

end TauCeti
