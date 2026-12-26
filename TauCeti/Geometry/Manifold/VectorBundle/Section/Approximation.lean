/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Approximation
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Uniform approximation of continuous sections by `C^n` sections

Let `E` be a `C^n` vector bundle with continuous fibre norms over a σ-compact Hausdorff manifold
`M` of finite dimension, `n ≤ ∞`. For every continuous section `X` of `E` and every continuous
`ε : M → ℝ` with positive values there is a `C^n` section `Y` with `‖Y x - X x‖ < ε x` for all `x`
that vanishes wherever `X` does (`ModelWithCorners.exists_contMDiffSection_norm_sub_lt`), so that
the support of `Y` lies in the support of `X`. When `‖X‖ ≤ r` and `ε` is constant, the approximating
section may be taken to satisfy the same bound
(`ModelWithCorners.exists_contMDiffSection_norm_sub_le`).

The conditions on the value at `x`, to be within `ε x` of `X x` and to vanish if `X x` does, are
convex, so by a partition of unity it suffices to satisfy them locally. Near a zero of `X` the zero
section does; near any other point, an extension of the value of `X` there does. The bound is
restored by rescaling, which preserves zeros.

## References

* A. Dedecker and P. Massot, `Mathlib.Geometry.Manifold.SmoothApprox`. The first theorem extends
  `Continuous.exists_contMDiff_approx` from vector-valued maps to sections, and its proof follows
  the one there, with `FiberBundle.extend` in place of a constant map.
-/

public section

open Bundle Filter Set Topology TauCeti
open scoped ContDiff Manifold

namespace ModelWithCorners

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (I : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (n : ℕ∞) [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ContinuousFiberNorm F E] {X : ∀ x, E x}

/-- **Approximation of continuous sections.** For a continuous section `X` and a continuous
precision `ε : M → ℝ` with positive values, there is a `C^n` section `Y` with `‖Y x - X x‖ < ε x`
for all `x` that vanishes wherever `X` does. -/
theorem exists_contMDiffSection_norm_sub_lt (hX : Continuous fun x ↦ TotalSpace.mk' F x (X x))
    {ε : M → ℝ} (hε : Continuous ε) (hε₀ : ∀ x, 0 < ε x) :
    ∃ Y : Cₛ^n⟮I; F, E⟯, (∀ x, X x = 0 → Y x = 0) ∧ ∀ x, ‖Y x - X x‖ < ε x := by
  suffices hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x, E x,
      ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) U ∧
        ∀ x ∈ U, s x ∈ {v | X x = 0 → v = 0} ∩ Metric.ball (X x) (ε x) by
    obtain ⟨Y, hY⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (F_fiber := F) (n := n) E
      (fun x ↦ {v | X x = 0 → v = 0} ∩ Metric.ball (X x) (ε x)) (fun x ↦ .inter
        (fun v hv w hw a b _ _ _ h ↦ by simp [hv h, hw h]) (convex_ball _ _)) hloc
    exact ⟨Y, fun x ↦ (hY x).1, fun x ↦ mem_ball_iff_norm.1 (hY x).2⟩
  intro x₀
  have hnorm := hX.norm_bundle_of_continuousFiberNorm
  by_cases hx₀ : X x₀ = 0
  · -- Near a zero of `X`, take the zero section.
    refine ⟨{x | ‖X x‖ < ε x},
      hnorm.continuousAt.eventually_lt hε.continuousAt (by simpa [hx₀] using hε₀ x₀),
      0, (contMDiff_zeroSection ℝ E).contMDiffOn, fun x hx ↦ ⟨fun _ ↦ rfl, ?_⟩⟩
    simpa [mem_ball_iff_norm] using hx
  -- Near any other point `x₀`, take an extension of `X x₀`.
  obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := n) I F (X x₀)
  have hcont : ContinuousAt (fun x ↦ ‖FiberBundle.extend F (X x₀) x + -X x‖) x₀ :=
    ((hs.continuousOn.continuousAt hU).add_section ℝ
      (Continuous.neg_section ℝ hX).continuousAt).norm_bundle_of_continuousFiberNorm
  have hlt : ∀ᶠ x in 𝓝 x₀, ‖FiberBundle.extend F (X x₀) x + -X x‖ < ε x :=
    hcont.eventually_lt hε.continuousAt (by simpa using hε₀ x₀)
  have hne : ∀ᶠ x in 𝓝 x₀, ‖X x‖ ≠ 0 :=
    hnorm.continuousAt.eventually_ne (norm_ne_zero_iff.2 hx₀)
  refine ⟨U ∩ {x | ‖FiberBundle.extend F (X x₀) x + -X x‖ < ε x ∧ ‖X x‖ ≠ 0},
    inter_mem hU (hlt.and hne), _, hs.mono inter_subset_left, fun x hx ↦
      ⟨fun h ↦ (hx.2.2 (by simp [h])).elim, mem_ball_iff_norm.2 ?_⟩⟩
  rw [sub_eq_add_neg]
  exact hx.2.1

/-- **Approximation with bounds and supports.** A continuous section `X` with `‖X‖ ≤ r` is a
uniform limit of `C^n` sections `Y` with `‖Y‖ ≤ r` that vanish wherever `X` does. -/
theorem exists_contMDiffSection_norm_sub_le (hX : Continuous fun x ↦ TotalSpace.mk' F x (X x))
    {r : ℝ} (hr : ∀ x, ‖X x‖ ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Cₛ^n⟮I; F, E⟯, (∀ x, X x = 0 → Y x = 0) ∧ (∀ x, ‖Y x - X x‖ ≤ ε) ∧
      ∀ x, ‖Y x‖ ≤ r := by
  obtain ⟨Z, hZ0, hZX⟩ := I.exists_contMDiffSection_norm_sub_lt n hX continuous_const
    fun _ ↦ half_pos hε
  have h (x : M) := norm_smul_sub_le_and_norm_smul_le (half_pos hε) (hr x) (hZX x).le
  exact ⟨(r / (r + ε / 2)) • Z, fun x hx ↦ by simp [hZ0 x hx],
    fun x ↦ (h x).1.trans_eq (add_halves ε), fun x ↦ (h x).2⟩

end ModelWithCorners
