/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Analysis.Calculus.DifferentialForm.Relative.FirstJet
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Primitives from a homotopy on an open set

Let `W` be an open subset of a manifold `M` and `S : W × [0, 1] → W` a smooth homotopy from
`S (·, 0)` to the identity. For a closed form `Δ` on `M` vanishing at every point of the image of
`S (·, 0)`, the homotopy operator gives a primitive `β = h (S^* Δ)` of the restriction of `Δ` to
`W` (`TauCeti.exists_relative_primitive_of_homotopy`), by the homotopy formula
`d β = S (·, 1)^* Δ - S (·, 0)^* Δ`. Moreover `β` vanishes at every point that `S` fixes at all
times, and it is invariant under every diffeomorphism of `M` preserving `W` and `Δ` and commuting
with `S`. If the slices `S (·, t)` carry a tangent vector to null directions of `Δ`, then `β`
vanishes on that vector (`TauCeti.homotopyOperator_mpullback_apply_apply_eq_zero`).

Moreover `β` has zero first jet at every point `x₀` that `S` fixes at all times and whose chart
point is an interior point of the model (there `Δ` vanishes as a full ambient tensor, since
`x₀ = S (x₀, 0)`): in the chart at `x₀`, the coordinate expression of `β` has zero derivative
(`TauCeti.hasFDerivAt_inChartAt_homotopyOperator_mpullback_of_forall_apply_eq`). In the chart at
`x₀` the homotopy operator is the flat cylinder homotopy operator of a pullback along the chart
expression of `S`, which is stationary at `x₀`, and the flat operator has zero first jet there
(`TauCeti.hasFDerivAt_cylinderHomotopy_pullback_of_forall_apply_eq`). This is the input to Moser's
argument with identity differential along the fixed points of the homotopy.

This is the relative Poincaré lemma for an arbitrary homotopy, without a vector bundle structure:
for fibre scaling on a vector bundle, `S (·, 0)` is the retraction onto the zero section, which `S`
fixes at all times. When `S` commutes with a group action, `β` is invariant, with no averaging over
the group.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ}

section Stationary

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

omit [IsManifold I ∞ M] in
/-- **A tube around a stationary segment.** If `S : M × [0, 1] → N` is continuous and stationary at
`x₀`, with value `y₀`, and the chart point of `x₀` is an interior point of the model, then some open
neighbourhood `u` of that chart point lies in the chart target, and `S` maps the cylinder over `u`,
read through `TauCeti.cylinderChart`, into the chart at `y₀`. -/
private theorem exists_isOpen_cylinderChart_mem_extChartAt_source {S : M × Icc (0 : ℝ) 1 → N}
    (hS : Continuous S) {x₀ : M} {y₀ : N} (hx₀ : ∀ t, S (x₀, t) = y₀)
    (hint : extChartAt I x₀ x₀ ∈ interior (range I)) :
    ∃ u : Set E, IsOpen u ∧ extChartAt I x₀ x₀ ∈ u ∧ u ⊆ (extChartAt I x₀).target ∧
      ∀ p ∈ u ×ˢ Icc (0 : ℝ) 1, S (cylinderChart I x₀ p) ∈ (extChartAt I' y₀).source := by
  set T := (extChartAt I x₀).target
  have hcyl (p : E × ℝ) : S (cylinderChart I x₀ p) =
      S ((extChartAt I x₀).symm p.1, projIcc 0 1 zero_le_one p.2) :=
    congrArg S (cylinderChart_apply x₀ p)
  -- The chart target is a neighbourhood of the chart point, an interior point of the model.
  have hT : T ∈ 𝓝 (extChartAt I x₀ x₀) :=
    TauCeti.extChartAt_target_mem_nhds_of_mem_interior
      ((extChartAt I x₀).map_source (mem_extChartAt_source x₀)) hint
  have hc : ContinuousOn (fun p ↦ S (cylinderChart I x₀ p)) (interior T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ fun p _ ↦ hcyl p
    exact hS.comp_continuousOn ((((continuousOn_extChartAt_symm x₀).mono
      interior_subset).comp continuousOn_fst
        fun p (hp : p ∈ interior T ×ˢ (univ : Set ℝ)) ↦ hp.1).prodMk
      (continuous_projIcc.comp continuous_snd).continuousOn)
  -- The tube lemma around the compact segment `{extChartAt I x₀ x₀} × [0, 1]`.
  obtain ⟨u, v, hu, -, hxu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (hc.isOpen_inter_preimage
      (isOpen_interior.prod isOpen_univ) (isOpen_extChartAt_source (I := I') y₀)) fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := hp
      rw [mem_singleton_iff] at hp1
      refine ⟨⟨hp1 ▸ mem_interior_iff_mem_nhds.2 hT, mem_univ _⟩, ?_⟩
      rw [mem_preimage, hcyl, hp1, extChartAt_to_inv, hx₀]
      exact mem_extChartAt_source y₀
  exact ⟨u, hu, hxu rfl, fun y hy ↦
    interior_subset (huv (show (y, (0 : ℝ)) ∈ u ×ˢ v from ⟨hy, hv ⟨le_rfl, zero_le_one⟩⟩)).1.1,
    fun p hp ↦ (huv ⟨hp.1, hv hp.2⟩).2⟩

omit [IsManifold I ∞ M] [CompleteSpace F] in
/-- On the flat cylinder over an open subset `u` of the chart target at `x₀` whose cylinder `S`
maps into the chart at `y₀`, the pullback of `S^* Δ` is the flat pullback of the chart expression
of `Δ` along the chart expression `extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀` of `S`. -/
private theorem mpullbackWithin_cylinderChart_mpullback_eq [IsManifold I 1 M] [IsManifold I' 1 N]
    {S : M × Icc (0 : ℝ) 1 → N} (hS : ContMDiff (I.prod (𝓡∂ 1)) I' 1 S) {x₀ : M} {y₀ : N}
    {u : Set E} (hu : IsOpen u) (huT : u ⊆ (extChartAt I x₀).target)
    (hsrc : ∀ p ∈ u ×ˢ Icc (0 : ℝ) 1, S (cylinderChart I x₀ p) ∈ (extChartAt I' y₀).source)
    (hΦ : ContDiffOn ℝ 1 (extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀) (u ×ˢ Icc 0 1))
    (Δ : RoughForm I' N F (k + 1)) {y : E} (hy : y ∈ u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mpullbackWithin 𝓘(ℝ, E × ℝ) (I.prod (𝓡∂ 1)) (cylinderChart I x₀) (u ×ˢ Icc 0 1)
        (mpullback (I.prod (𝓡∂ 1)) I' S Δ) (y, t) =
      (Δ.inChartAt y₀ (extChartAt I' y₀ (S (cylinderChart I x₀ (y, t))))).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀) (u ×ˢ Icc 0 1) (y, t)) := by
  set Φ := extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀
  have hyt : (y, t) ∈ u ×ˢ Icc (0 : ℝ) 1 := ⟨hy, ht⟩
  have hU : UniqueDiffOn ℝ (u ×ˢ Icc (0 : ℝ) 1) :=
    UniqueDiffOn.prod hu.uniqueDiffOn (uniqueDiffOn_Icc zero_lt_one)
  have hΦT : MapsTo Φ (u ×ˢ Icc 0 1) (extChartAt I' y₀).target := fun p hp ↦
    (extChartAt I' y₀).map_source (hsrc p hp)
  have hcomp : EqOn (S ∘ cylinderChart I x₀) ((extChartAt I' y₀).symm ∘ Φ) (u ×ˢ Icc 0 1) :=
    fun p hp ↦ ((extChartAt I' y₀).left_inv (hsrc p hp)).symm
  rw [← mpullbackWithin_univ, ← mpullbackWithin_comp_at
    ((contMDiffOn_cylinderChart (n := 1) x₀ huT _ hyt).mdifferentiableWithinAt one_ne_zero)
    ((hS _).mdifferentiableAt one_ne_zero).mdifferentiableWithinAt (mapsTo_univ _ _)
    (hU _ hyt).uniqueMDiffWithinAt, mpullbackWithin_congr hcomp hyt,
    mpullbackWithin_comp_apply_of_hasFDerivWithinAt
      ((hΦ.differentiableOn one_ne_zero _ hyt).hasFDerivWithinAt)
      (mdifferentiableWithinAt_extChartAt_symm (hΦT hyt))
      (hΦT.mono_right (extChartAt_target_subset_range y₀)) (hU _ hyt) Δ]
  congr 1
  ext v
  exact (mpullbackWithin_apply _ _ Δ _ v).trans (RoughForm.inChartAt_apply Δ y₀ _ v).symm

omit [IsManifold I ∞ M] [CompleteSpace F] in
/-- **The homotopy operator along a stationary homotopy has zero first jet.** Let
`S : M × [0, 1] → N` be a `C¹` map which is stationary at `x₀`, with `S (x₀, t) = y₀` for all `t`,
where the chart point of `x₀` is an interior point of the model, and let `Δ` be a form on `N`
vanishing at `y₀`, whose coordinate expression in the chart at `y₀` is differentiable at the chart
point. Then in the chart at `x₀`, the homotopy operator of `S^* Δ` has zero derivative at the chart
point of `x₀`. It also vanishes at `x₀` (`TauCeti.homotopyOperator_mpullback_apply_eq_zero`). -/
theorem hasFDerivAt_inChartAt_homotopyOperator_mpullback_of_forall_apply_eq [IsManifold I 1 M]
    [IsManifold I' 1 N] {S : M × Icc (0 : ℝ) 1 → N} (hS : ContMDiff (I.prod (𝓡∂ 1)) I' 1 S)
    {x₀ : M} {y₀ : N} (hx₀ : ∀ t, S (x₀, t) = y₀) (hint : extChartAt I x₀ x₀ ∈ interior (range I))
    {Δ : RoughForm I' N F (k + 1)}
    (hΔ : DifferentiableAt ℝ (Δ.inChartAt y₀) (extChartAt I' y₀ y₀)) (hΔ0 : Δ y₀ = 0) :
    HasFDerivAt ((homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' S Δ)).inChartAt x₀)
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) (extChartAt I x₀ x₀) := by
  obtain ⟨u, hu, hxu, huT, hsrc⟩ :=
    exists_isOpen_cylinderChart_mem_extChartAt_source (I' := I') hS.continuous hx₀ hint
  -- In the chart at `x₀`, over `u`, the homotopy operator is the flat cylinder homotopy operator
  -- of a pullback along the chart expression `Φ` of `S`, which is `C¹` and stationary at `x₀`.
  set Φ := extChartAt I' y₀ ∘ S ∘ cylinderChart I x₀
  -- `Φ` is `C¹`, as a composite of `S`, the cylinder chart and the chart at `y₀`.
  have hΦ : ContDiffOn ℝ 1 Φ (u ×ˢ Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := y₀)).comp
      (hS.comp_contMDiffOn (contMDiffOn_cylinderChart x₀ huT)) fun p hp ↦ by
        rw [← extChartAt_source I']
        exact hsrc p hp)
  refine (hasFDerivAt_cylinderHomotopy_pullback_of_forall_apply_eq hu hxu hΦ
    (c := extChartAt I' y₀ y₀) (fun t _ ↦ ?_) hΔ ?_).congr_of_eventuallyEq ?_
  · simp only [Φ, Function.comp_apply, cylinderChart_apply, extChartAt_to_inv, hx₀]
  · exact (RoughForm.inChartAt_extChartAt_self Δ y₀).trans hΔ0
  · filter_upwards [hu.mem_nhds hxu] with y hy
    rw [inChartAt_homotopyOperator x₀ huT hu.uniqueDiffOn _ hy]
    exact cylinderHomotopy_congr fun t ht ↦
      mpullbackWithin_cylinderChart_mpullback_eq hS hu huT hsrc hΦ Δ hy ht

/-- The homotopy operator of a pullback `f^* σ` vanishes on tangent vectors `v` at `x` when, at
every time `t`, the form `σ` at `f (x, t)` vanishes on every family of tangent vectors whose vectors
after the first are the images of `v` under the derivative of the slice `f (·, t)`. In degree one,
this holds when the slices of `f` carry `v` to null directions of the two-form `σ`. -/
theorem homotopyOperator_mpullback_apply_apply_eq_zero
    {f : M × Icc (0 : ℝ) 1 → N} (hf : MDifferentiable (I.prod (𝓡∂ 1)) I' f)
    {σ : RoughForm I' N F (k + 1)}
    (hσ : IsSmoothForm (I.prod (𝓡∂ 1)) 0 (mpullback (I.prod (𝓡∂ 1)) I' f σ)) {x : M}
    {v : Fin k → TangentSpace I x}
    (h : ∀ (t : Icc (0 : ℝ) 1) (u : TangentSpace I' (f (x, t))),
      σ (f (x, t)) (Matrix.vecCons u fun i ↦ mfderiv I I' (fun y ↦ f (y, t)) x (v i)) = 0) :
    homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I' f σ) x v = 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine (homotopyOperator_apply_apply hσ x v).trans ?_
  refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
  set s := projIcc (0 : ℝ) 1 zero_le_one t
  -- The slice `f (·, s)` is `f` after the inclusion `y ↦ (y, s)`, whose derivative is `v ↦ (v, 0)`.
  have hs (w : TangentSpace I x) : mfderiv I I' (fun y ↦ f (y, s)) x w =
      mfderiv (I.prod (𝓡∂ 1)) I' f (x, s) (w, (0 : TangentSpace (𝓡∂ 1) s)) :=
    (mfderiv_comp_apply x (hf (x, s))
      (mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := s))) w).trans
      (congrArg _ (mfderiv_prod_left_apply x s w))
  have key := h s (mfderiv (I.prod (𝓡∂ 1)) I' f (x, s) ((0 : E), (1 : TangentSpace (𝓡∂ 1) s)))
  simp only [hs] at key
  refine (mpullback_apply (I := I.prod (𝓡∂ 1)) (I' := I') f σ (x, s) _).trans
    (Eq.trans (congrArg (σ (f (x, s))) (funext fun i ↦ ?_)) key)
  -- Both families are given by `Matrix.vecCons`, so compare the first vectors and the others.
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · -- `Matrix.cons_val_zero` on both sides. It cannot be used to rewrite, since the entries on the
    -- left have type `E × EuclideanSpace ℝ (Fin 1)`, which is the tangent space only by definition.
    rfl
  · -- `Matrix.cons_val_succ` on both sides, with the zero vectors of `EuclideanSpace ℝ (Fin 1)` and
    -- `TangentSpace (𝓡∂ 1) s` identified by the definition of the tangent space.
    rfl

end Stationary

/-- `TauCeti.homotopyOperator_mpullback_apply_apply_eq_zero` for a homotopy `S` of an open set `W`
and the restriction to `W` of a form `Δ` on `M`. -/
private theorem homotopyOperator_mpullback_subtype_val_apply_eq_zero {W : Opens M}
    {Δ : SmoothForm I M F (k + 1)} {S : W × Icc (0 : ℝ) 1 → W}
    (hS : ContMDiff (I.prod (𝓡∂ 1)) I ∞ S) {x : W} {v : Fin k → TangentSpace I x}
    (hv : ∀ t (u : TangentSpace I (S (x, t) : M)), Δ.val (S (x, t)) (Matrix.vecCons u fun i ↦
      mfderiv I I (fun y ↦ (S (y, t) : M)) x (v i)) = 0) :
    homotopyOperator (mpullback (F := F) (I.prod (𝓡∂ 1)) I S
      (mpullback (F := F) I I (Subtype.val : W → M) Δ.val)) x v = 0 := by
  have hSM := contMDiff_subtypeVal.comp hS
  rw [← mpullback_comp (hS.mdifferentiable (by simp))
    (contMDiff_subtypeVal (n := 1).mdifferentiable (by simp))]
  exact homotopyOperator_mpullback_apply_apply_eq_zero (hSM.mdifferentiable (by simp))
    ((Δ.isSmoothForm.mpullback hSM).of_le (by simp)) hv

/-- **The homotopy-operator primitive on an open set.** Let `S` be a smooth homotopy of an open set
`W` of `M`, from `S (·, 0)` to the identity, and let `Δ` be a closed form on `M` vanishing at every
point of the image of `S (·, 0)`. Then `β = h (S^* Δ)` is a smooth primitive of `Δ` on `W`. It
vanishes at every point which `S` fixes at all times, and has zero first jet at each such point
whose chart point is an interior point of the model. It vanishes on every family `v` of tangent
vectors at `x` such that, for all `t`, `Δ` at `S (x, t)` vanishes on every family whose vectors
after the first are the images of `v` under the derivative of `S (·, t)`. It is invariant under
every diffeomorphism of `M` preserving `W` and `Δ` and commuting with `S`. -/
theorem exists_relative_primitive_of_homotopy {W : Opens M} {Δ : SmoothForm I M F (k + 1)}
    (hΔ : Δ.IsClosed) (S : W × Icc (0 : ℝ) 1 → W) (hS : ContMDiff (I.prod (𝓡∂ 1)) I ∞ S)
    (hS1 : ∀ x, S (x, 1) = x) (hS0 : ∀ x, Δ.val (S (x, 0) : M) = 0) :
    ∃ β : SmoothForm I W F k, mextDeriv β.val = mpullback (F := F) I I (Subtype.val : W → M) Δ.val ∧
      (∀ x, (∀ t, S (x, t) = x) → β.val x = 0) ∧
      (∀ x, (∀ t, S (x, t) = x) → extChartAt I x x ∈ interior (range I) →
        HasFDerivAt (RoughForm.inChartAt β.val x) (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
          (extChartAt I x x)) ∧
      (∀ x (v : Fin k → TangentSpace I x), (∀ t (u : TangentSpace I (S (x, t) : M)),
        Δ.val (S (x, t)) (Matrix.vecCons u fun i ↦
          mfderiv I I (fun y ↦ (S (y, t) : M)) x (v i)) = 0) → β.val x v = 0) ∧
      ∀ (g : M ≃ₘ⟮I, I⟯ M) (hgW : ∀ x, x ∈ W ↔ g x ∈ W), mpullback (F := F) I I g Δ.val = Δ.val →
        (∀ x t, S (g.subtype hgW x, t) = g.subtype hgW (S (x, t))) →
          mpullback (F := F) (k := k) I I (g.subtype hgW) β.val = β.val := by
  set η := SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal Δ
  have hηv : η.val = mpullback (F := F) I I (Subtype.val : W → M) Δ.val :=
    SmoothForm.coe_mpullback _ _ _
  have hηc : mextDeriv η.val = 0 := (SmoothForm.isClosed_def _).1 (hΔ.mpullback _ _)
  -- `IsSmoothForm.homotopyOperator` at `r = ⊤` is stated for a `C^(⊤ + 1)` manifold.
  have : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) W := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨⟨homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I S η.val),
    (IsSmoothForm.homotopyOperator (r := ⊤)
      (η.isSmoothForm.mpullback hS)).mem_smoothBundleForms⟩, ?_, fun x hx ↦ ?_,
    fun x hx hint ↦ ?_, fun x v hv ↦ ?_, fun g hgW hgΔ hgS ↦ ?_⟩
  · -- `d β = S (·, 1)^* η - S (·, 0)^* η`, the first term is `η` and the second vanishes.
    rw [mextDeriv_homotopyOperator_mpullback (hS.of_le (by simp))
      (η.isSmoothForm.of_le (by simp)) hηc]
    have h1 : (fun x ↦ S (x, 1)) = id := funext hS1
    have h0 : mpullback (F := F) I I (fun x ↦ S (x, 0)) η.val = 0 := by
      funext x
      refine mpullback_apply_eq_zero ?_
      rw [SmoothForm.coe_mpullback_subtype_val_apply]
      exact hS0 x
    rw [h1, mpullback_id, h0, sub_zero, hηv]
  · exact homotopyOperator_mpullback_apply_eq_zero hx η.val
  · -- `η` is smooth, so its chart expression is differentiable at the interior chart point. It
    -- vanishes at `x`, which is `S (x, 0)`.
    refine hasFDerivAt_inChartAt_homotopyOperator_mpullback_of_forall_apply_eq
      (hS.of_le (by simp)) hx hint ?_
      (by rw [SmoothForm.coe_mpullback_subtype_val_apply, ← hx 0]; exact hS0 x)
    exact ((η.isSmoothForm.contDiffWithinAt_inChartAt_self x).contDiffAt
      (mem_interior_iff_mem_nhds.1 hint)).differentiableAt (by simp)
  · have h := homotopyOperator_mpullback_subtype_val_apply_eq_zero hS hv
    rwa [← hηv] at h
  · -- The homotopy is equivariant and `η` is invariant, so the homotopy operator is invariant.
    refine mpullback_homotopyOperator_mpullback_of_comp_eq (hS.mdifferentiable (by simp))
      ((η.isSmoothForm.mpullback hS).of_le (by simp)) ((g.subtype hgW).mdifferentiable (by simp))
      ((g.subtype hgW).mdifferentiable (by simp)) ?_ hgS
    rw [hηv, mpullback_subtype_mpullback_subtype_val g hgW, hgΔ]

end TauCeti
