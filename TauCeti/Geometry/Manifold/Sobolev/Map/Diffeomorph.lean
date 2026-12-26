/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Submersion

/-!
# Sobolev maps and diffeomorphisms

Let `M'`, `M`, `N` and `P` be boundaryless `C¹` manifolds, `M'` and `M` modelled on
finite-dimensional real spaces with Haar `volume`, and `N` and `P` on normed spaces. This file
records that the class `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`) and the weak differentials of
continuous maps (`TauCeti.HasWeakMFDerivMap`) are invariant under `C^n` diffeomorphisms, `1 ≤ n`,
of the source and of the target:

* `Diffeomorph.isSobolevMap_comp_diffeomorph_iff`: for `e : M' ≃ M`, `f ∘ e` is in
  `W^{1,p}_loc(M', N)` exactly when `f` is in `W^{1,p}_loc(M, N)`;
* `Diffeomorph.hasWeakMFDerivMap_comp_diffeomorph_iff`: `x ↦ Df (e x) ∘ de_x` is a weak
  differential of `f ∘ e` exactly when `Df` is one of `f`;
* `Diffeomorph.isSobolevMap_diffeomorph_comp_iff`,
  `Diffeomorph.hasWeakMFDerivMap_diffeomorph_comp_iff`: the same for `Φ ∘ f` with `Φ : N ≃ P`.

One direction is the chain rule for a submersion or for a `C¹` outer map, and the other is the same
rule for the inverse diffeomorphism. Completeness of the models of `N` and `P` is not assumed: a
weak derivative in a chart supplies it. For a
diffeomorphism `M' ≃ M`, finite dimension is assumed for the model of `M'` only.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E₀ H₀ M' E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M'] [ChartedSpace H₀ M']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {p : ℝ≥0∞} {n : ℕ∞ω}

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I 1 M] [J.Boundaryless] [IsManifold J 1 N]

section Source

variable [MeasureSpace E₀] [FiniteDimensional ℝ E₀] [BorelSpace E₀]
  [(volume : Measure E₀).IsAddHaarMeasure] [I₀.Boundaryless] [IsManifold I₀ 1 M']
  (e : M' ≃ₘ^n⟮I₀, I⟯ M)

/-- **Invariance under diffeomorphisms of the source.** For a `C^n` diffeomorphism `e : M' ≃ M`,
`1 ≤ n`, the map `f ∘ e` is in `W^{1,p}_loc(M', N)` exactly when `f` is in `W^{1,p}_loc(M, N)`. -/
@[simp]
theorem _root_.Diffeomorph.isSobolevMap_comp_diffeomorph_iff (hn : 1 ≤ n) :
    IsSobolevMap I₀ J p (f ∘ e) ↔ IsSobolevMap I J p f := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · have : IsEmpty M' := e.toEquiv.isEmpty
    exact iff_of_true (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
      (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
  have : FiniteDimensional ℝ E := ((e.isLocalDiffeomorph (e.symm x₀)).finiteDimensional_iff
    (zero_lt_one.trans_le hn).ne').1 inferInstance
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_isLocalDiffeomorph e.isLocalDiffeomorph hn⟩
  have h' := h.comp_isLocalDiffeomorph e.symm.isLocalDiffeomorph hn
  rwa [Function.comp_assoc, show e ∘ e.symm = id from funext e.apply_symm_apply,
    Function.comp_id] at h'

/-- **Invariance of the weak differential under diffeomorphisms of the source.** For a `C^n`
diffeomorphism `e : M' ≃ M`, `1 ≤ n`, and a continuous map `f`, the family `x ↦ Df (e x) ∘ de_x` is
a weak differential of `f ∘ e` exactly when `Df` is a weak differential of `f`. -/
theorem _root_.Diffeomorph.hasWeakMFDerivMap_comp_diffeomorph_iff (hn : 1 ≤ n)
    (hf : Continuous f) :
    HasWeakMFDerivMap I₀ J (f ∘ e) (fun x ↦ (Df (e x)).comp (mfderiv I₀ I e x)) ↔
      HasWeakMFDerivMap I J f Df := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · have : IsEmpty M' := e.toEquiv.isEmpty
    exact iff_of_true (hasWeakMFDerivMap_iff.2 isEmptyElim) (hasWeakMFDerivMap_iff.2 isEmptyElim)
  have : FiniteDimensional ℝ E := ((e.isLocalDiffeomorph (e.symm x₀)).finiteDimensional_iff
    (zero_lt_one.trans_le hn).ne').1 inferInstance
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_isLocalDiffeomorph hf e.isLocalDiffeomorph hn⟩
  refine (h.comp_isLocalDiffeomorph (hf.comp e.continuous) e.symm.isLocalDiffeomorph
    hn).congr_of_eq (funext fun x ↦ congrArg f (e.apply_symm_apply x)) fun x v ↦ ?_
  -- The tangent spaces are the model spaces by definition, so `Df` can be compared at equal points.
  have hDf : ∀ y, y = x → (Df y v : E') = Df x v := by rintro _ rfl; rfl
  refine Eq.trans ?_ (hDf _ (e.apply_symm_apply x))
  exact congrArg (Df (e (e.symm x)))
    (e.symm.mfderiv_symm_apply_mfderiv_apply (zero_lt_one.trans_le hn).ne' x v)

end Source

section Target

variable [FiniteDimensional ℝ E] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold K 1 P] (Φ : N ≃ₘ^n⟮J, K⟯ P)

/-- **Invariance under diffeomorphisms of the target.** For a `C^n` diffeomorphism `Φ : N ≃ P`,
`1 ≤ n`, the map `Φ ∘ f` is in `W^{1,p}_loc(M, P)` exactly when `f` is in `W^{1,p}_loc(M, N)`. -/
@[simp]
theorem _root_.Diffeomorph.isSobolevMap_diffeomorph_comp_iff (hn : 1 ≤ n) :
    IsSobolevMap I K p (Φ ∘ f) ↔ IsSobolevMap I J p f := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact iff_of_true (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
      (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
  have hE := (Φ.isLocalDiffeomorph (f x₀)).completeSpace_iff hn0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : CompleteSpace E' := hE.2 (h.memW1pLoc x₀).completeSpace
    have h' := h.contMDiff_comp Φ.symm.contMDiff hn
    rwa [← Function.comp_assoc, show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply,
        Function.id_comp] at h'
  · have : CompleteSpace E'' := hE.1 (h.memW1pLoc x₀).completeSpace
    exact h.contMDiff_comp Φ.contMDiff hn

/-- **Invariance of the weak differential under diffeomorphisms of the target.** For a `C^n`
diffeomorphism `Φ : N ≃ P`, `1 ≤ n`, and a continuous map `f`, the family `x ↦ dΦ_{f x} ∘ Df x` is a
weak differential of `Φ ∘ f` exactly when `Df` is a weak differential of `f`. -/
theorem _root_.Diffeomorph.hasWeakMFDerivMap_diffeomorph_comp_iff (hn : 1 ≤ n)
    (hf : Continuous f) :
    HasWeakMFDerivMap I K (Φ ∘ f) (fun x ↦ (mfderiv J K Φ (f x)).comp (Df x)) ↔
      HasWeakMFDerivMap I J f Df := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact iff_of_true (hasWeakMFDerivMap_iff.2 isEmptyElim) (hasWeakMFDerivMap_iff.2 isEmptyElim)
  have hE := (Φ.isLocalDiffeomorph (f x₀)).completeSpace_iff hn0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : CompleteSpace E' := hE.2 (hasWeakMFDerivMap_iff.1 h x₀).completeSpace
    exact (h.contMDiff_comp (Φ.continuous.comp hf) Φ.symm.contMDiff hn).congr_of_eq
      (funext fun x ↦ Φ.symm_apply_apply (f x)) fun x v ↦
        Φ.mfderiv_symm_apply_mfderiv_apply hn0 (f x) (Df x v)
  · have : CompleteSpace E'' := hE.1 (hasWeakMFDerivMap_iff.1 h x₀).completeSpace
    exact h.contMDiff_comp hf Φ.contMDiff hn

end Target

end TauCeti
