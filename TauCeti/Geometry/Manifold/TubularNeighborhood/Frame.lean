/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

/-!
# The derivative of a framed chart of a tube

Let `f : S → X` be a smooth embedding of a real surface modelled on `ℂ`, with a normal bundle
`N_f` of rank two, and let `Φ = TauCeti.SmoothEmbedding.tube` be its tube. A map `φ : ℂ → S` and a
frame `Ψ w : ℂ ≃ N_f(φ w)` along it give a framed chart

`τ : ℂ × ℂ → X`,  `(w, v) ↦ Φ (Ψ w v)`.

When `φ` is differentiable at `0` and the frame reads a fixed linear equivalence `σ` in the
trivialization of `N_f` at `φ 0`, the derivative of `τ` at the origin is computed by
`TauCeti.SmoothEmbedding.exists_mfderiv_tube_frame`: along `ℂ × {0}` it is the derivative of
`f ∘ φ`, along `{0} × ℂ` it is `Ψ 0` modulo the tangent plane of `f`, up to a positive factor, and
it is the sum of these two partial derivatives. The positive factor is the one of
`TauCeti.SmoothEmbedding.exists_pos_normalClass_mfderiv_tube`.
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace E X] [IsManifold I ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **The derivative of a framed chart of a tube.** Let `τ (w, v) = Φ (Ψ w v)` be the framed chart
of the tube `Φ` of an embedding `f` of a surface, along a map `φ : ℂ → S` differentiable at `0`
and a frame `Ψ` of the normal bundle that reads `σ` in the trivialization at `φ 0`. At the origin,
along `ℂ × {0}` the derivative of `τ` is the derivative of `f ∘ φ`, along `{0} × ℂ` it is `Ψ 0` up
to a positive factor modulo the tangent plane of `f`, and it is the sum of the two partial
derivatives. -/
theorem exists_mfderiv_tube_frame (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X)
    (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ) (φ : C(ℂ, S))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) (σ : ℂ ≃L[ℝ] ℂ) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ (Ψ : ∀ w, ℂ ≃L[ℝ] f.isImmersion.NormalSpace (φ w) hn)
      (hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2)),
      (∀ q : ℂ × ℂ, (trivializationAt ℂ (fun x ↦ f.isImmersion.NormalSpace x hn)
        (φ 0) (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2) →
      ∃ r : ℝ, 0 < r ∧
        (∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (y, 0)) 0 w =
          mfderiv 𝓘(ℝ, ℂ) I f (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 w)) ∧
        (∀ ν : ℂ, f.isImmersion.normalClass (φ 0) hn
          (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (0, z)) 0 ν) = r • Ψ 0 ν) ∧
        ∀ v : ℂ × ℂ, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I ((f.tube hdim).comp ⟨_, hΨ⟩) (0, 0) v =
          mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (y, 0)) 0 v.1 +
            mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (f.tube hdim).comp ⟨_, hΨ⟩ (0, z)) 0 v.2 := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro Ψ hΨ hfib
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) S := .of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) X := .of_le (n := ∞) (by simp)
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  set N : S → Type := fun x ↦ f.isImmersion.NormalSpace x hn
  set e := trivializationAt ℂ N (φ 0)
  set Φ := f.tube hdim
  set c : C(ℂ × ℂ, TotalSpace ℂ N) := ⟨_, hΨ⟩
  set τ := Φ.comp c
  set P := c (0, 0)
  have hc0 : P = zeroSection ℂ N (φ 0) :=
    congrArg (TotalSpace.mk' ℂ (φ 0)) (map_zero (Ψ 0))
  -- The derivative of the frame at the origin.
  set Lc : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      ((σ : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hcd : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) c (0, 0) Lc := by
    refine TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.2 ⟨?_, ?_⟩
    · have h := hφ.hasMFDerivAt.comp (0, 0)
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) ((0, 0) : ℂ × ℂ))
      exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    · have h := (σ : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp (0, 0) (hasMFDerivAt_snd
        (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) ((0, 0) : ℂ × ℂ))
      -- The trivialization at the base point `(c (0, 0)).proj` is `e`, since this base point is
      -- `φ 0` by definition of `c`.
      change HasMFDerivAt _ _ (fun q ↦ (e (c q)).2) _ _
      rw [show (fun q ↦ (e (c q)).2) = (σ : ℂ →L[ℝ] ℂ) ∘ Prod.snd from funext hfib]
      exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  -- The tube at `P`, the zero vector over `φ 0`.
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ P :=
    ((f.contMDiff_tube hdim) P).mdifferentiableAt (by simp)
  set D := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ P
  obtain ⟨r, hr, hrv⟩ := f.exists_pos_normalClass_mfderiv_tube hdim
  have hzs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0) :=
    (contMDiff_zeroSection (n := 1) ℝ (F := ℂ) (E := N) _).mdifferentiableAt one_ne_zero
  -- Along the zero section the tube is `f`, and on vertical vectors it is the identity of
  -- normal classes up to the factor `r`.
  have htube : (∀ v : N (φ 0), f.isImmersion.normalClass (φ 0) hn
        (D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, v))) =
          r (φ 0) • v) ∧
      ∀ u, D (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0) u) =
        mfderiv 𝓘(ℝ, ℂ) I f (φ 0) u := by
    have key : ∀ p, p = zeroSection ℂ N (φ 0) →
        MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ p →
        (∀ v : N (φ 0), f.isImmersion.normalClass (φ 0) hn
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ p
            ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, v))) =
          r (φ 0) • v) ∧
        ∀ u, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ p
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0) u) =
          mfderiv 𝓘(ℝ, ℂ) I f (φ 0) u := by
      rintro _ rfl hp
      refine ⟨hrv (φ 0), fun u ↦ ?_⟩
      have h : HasMFDerivAt 𝓘(ℝ, ℂ) I f (φ 0)
          ((mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I Φ (zeroSection ℂ N (φ 0))).comp
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0))) :=
        (hp.hasMFDerivAt.comp (φ 0) hzs.hasMFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ (f.tube_zeroSection hdim x).symm)
      rw [h.mfderiv]
      rfl
    exact key P hc0 hΦd
  -- The derivative of the frame splits along the zero section and the fibre.
  have hLc : ∀ v : ℂ × ℂ, D (Lc v) =
      D (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 v.1)) +
      D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm (0, Ψ 0 v.2)) := by
    intro v
    have hv : (Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 v.1, Ψ 0 v.2) = Lc v := by
      rw [Bundle.zeroSectionTangentEquiv_symm_apply,
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e
          (FiberBundle.mem_baseSet_trivializationAt' (φ 0))]
      exact Prod.ext rfl (hfib (0, v.2))
    exact (congrArg D (hv.symm.trans (Bundle.zeroSectionTangentEquiv_symm_eq _ _ _))).trans
      (map_add D _ _)
  have hτd : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I τ (0, 0) (D.comp Lc) := by
    have h := hΦd.hasMFDerivAt.comp (0, 0) hcd
    exact h
  -- The partial derivatives of `τ` are its derivative on `ℂ × {0}` and on `{0} × ℂ`.
  have hpart₁ : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w = D (Lc (w, 0)) := fun w ↦
    (mfderiv_comp_apply_of_eq (g := τ) (f := fun y : ℂ ↦ (y, (0 : ℂ))) 0 hτd.mdifferentiableAt
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) rfl w).trans (by
        rw [mfderiv_prod_left, hτd.mfderiv]
        rfl)
  have hpart₂ : ∀ ν : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ τ (0, z)) 0 ν = D (Lc (0, ν)) := fun ν ↦
    (mfderiv_comp_apply_of_eq (g := τ) (f := fun z : ℂ ↦ ((0 : ℂ), z)) 0 hτd.mdifferentiableAt
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) rfl ν).trans (by
        rw [mfderiv_prod_right, hτd.mfderiv]
        rfl)
  refine ⟨r (φ 0), hr (φ 0), fun w ↦ ?_, fun ν ↦ ?_, fun v ↦ ?_⟩
  · have h0 : D ((Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm
        (0, Ψ 0 0)) = 0 := by
      rw [map_zero (Ψ 0), Prod.mk_zero_zero,
        map_zero (Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) (V := N) (φ 0)).symm]
      exact map_zero D
    rw [hpart₁, hLc, h0, add_zero]
    exact htube.2 _
  · -- `(0 : ℂ)` is the zero of `ℂ`, as it appears in `Lc (0, ν)`, not that of the tangent space.
    have h0 : D (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 (0 : ℂ))) = 0 := by
      have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 (0 : ℂ) = 0 := map_zero _
      rw [h, map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (zeroSection ℂ N) (φ 0))]
      exact map_zero D
    rw [hpart₂, hLc]
    dsimp only
    rw [h0, zero_add]
    exact htube.1 _
  · exact mfderiv_prod_eq_add_apply hτd.mdifferentiableAt

end TauCeti.SmoothEmbedding
