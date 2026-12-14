/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Naturality of the cutoff current

Let `(V, J, ∇)` be a Hermitian line over a manifold `M`, `α` a smooth section and
`Θ = d(χ(|α|²) τ) - f` its cutoff current (`CovariantDerivative.cutoffCurrent`). For a smooth map
`f : N → M`, the cutoff current of the pulled-back Hermitian line `f*V`
(`CovariantDerivative.IsHermitianLine.pullback`) and the pulled-back section `α ∘ f` is the
pullback of the cutoff current:

`Θ_{f^*∇}(α ∘ f) = f^* Θ_∇(α)`

(`CovariantDerivative.IsHermitianLine.cutoffCurrent_pullback`). The cutoff phase form pulls back
pointwise (`CovariantDerivative.cutoffPhaseForm_pullback`), since the phase form does
(`CovariantDerivative.phaseForm_pullback_comp`); pullback commutes with the exterior derivative
(`TauCeti.mpullback_mextDeriv_at`), and the curvature form pulls back
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_pullback`).

In Taubes's analysis, `f` is a disc mapped into the four-manifold, and this naturality computes
the framed charge of the disc from the cutoff current of the pulled-back line
(`TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Pullback`).

## Main results

* `CovariantDerivative.cutoffPhaseForm_pullback`: the cutoff phase form is natural under pullback
  along smooth maps.
* `CovariantDerivative.IsHermitianLine.cutoffCurrent_pullback`: the cutoff current is natural
  under pullback along smooth maps.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5–§6.
-/

public section

open Bundle Filter TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ F V]
  [FiniteDimensional ℝ EN] [T2Space N] [IsManifold IN ∞ N] in
/-- **The cutoff phase form of a pulled-back section is the pulled-back cutoff phase form.** For a
smooth map `f`, the cutoff phase form of `α ∘ f` for the pullback connection on `f*V` and the
field `J ∘ f` is `f^*(χ(|α|²) τ)`. -/
theorem cutoffPhaseForm_pullback {α : Π x : M, V x} (hα : MDiff (T% α))
    (f : C^∞⟮IN, N; I, M⟯) (χ : ℝ → ℝ) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).cutoffPhaseForm (fun y ↦ J (f y)) χ
        (fun y ↦ α (f y)) =
      mpullback IN I f (cov.cutoffPhaseForm J χ α) := by
  funext y
  ext v
  -- The fibres of `f*V` are those of `V` by definition, which `rw` cannot see through on the
  -- pullback side, so its defining equation is applied first, and the phase-form factors are then
  -- matched by `phaseForm_pullback_comp` up to this definitional identification.
  refine (cutoffPhaseForm_apply _ _ _ _ _ _).trans ?_
  rw [mpullback_apply, cutoffPhaseForm_apply]
  exact congrArg _ (phaseForm_pullback_comp (f := ContinuousMap.ofClass f) J
    (f.contMDiff.mdifferentiableAt (by simp)) (hα (f y)) _)

namespace IsHermitianLine

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The cutoff current is natural**: for a smooth map `f`, the cutoff current of the pulled-back
Hermitian line `f*V` and the pulled-back section `α ∘ f` is the pullback `f^*Θ` of the cutoff
current of `α`. -/
theorem cutoffCurrent_pullback (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (f : C^∞⟮IN, N; I, M⟯) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).cutoffCurrent (fun y ↦ J (f y)) χ
        (fun y ↦ α (f y)) =
      mpullback IN I f (cov.cutoffCurrent J χ α) := by
  have hτ := (isSmoothForm_def ∞ _).mp
    (isSmoothForm_cutoffPhaseForm (cov := cov) hL.contMDiff hα hχ hχ₀)
  have hΘ : cov.cutoffCurrent J χ α =
      mextDeriv (cov.cutoffPhaseForm J χ α) - cov.lineCurvatureForm J :=
    funext fun x ↦ cutoffCurrent_apply χ α x
  funext y
  refine (cutoffCurrent_apply _ _ y).trans ?_
  rw [cutoffPhaseForm_pullback (hα.mdifferentiable (by simp)) f χ,
    ← mpullback_mextDeriv_at ((f.contMDiff y).of_le (by simp)) ((hτ (f y)).of_le (by simp)),
    hL.lineCurvatureForm_pullback f, hΘ, map_sub, Pi.sub_apply]

end IsHermitianLine

end CovariantDerivative
