/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Embedding
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.FiberDeriv
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Smoothness and uniform bounds for pseudoholomorphic normal discs

Let `f : S → X` be an embedding of a manifold with `J`-invariant tangent spaces and real codimension
two into a Riemannian almost complex manifold `(X, J)`, and let `Ψ : N → X` be a tube of
pseudoholomorphic normal discs of radius `R` around it
(`TauCeti.SmoothEmbedding.IsNormalDiscTube`). Such a map `Ψ` is only required to be `C¹` on the disc
bundle. For a metric for which `J` is orthogonal along `f`, this file proves two facts about the
discs `a ↦ Ψ(a s)`, for `s` a unit normal class:

* each disc is `C^∞` on `|a| < R`, by elliptic regularity for pseudoholomorphic curves;
* if `S` is compact and the metric is continuous, the derivatives `∂ₛ` (in the direction `1`) of
  all the discs are bounded by one constant on every smaller closed disc `|a| ≤ R'`.

The second statement follows from the joint continuity of `d/da Ψ(a s)` in `s` and `a`
(`ContMDiffOn.continuousOn_mk_mfderiv_smul`) and the compactness of the set of unit normal classes
(`TauCeti.SmoothEmbedding.isCompact_setOf_norm_normalRepresentative_fiberEquiv_eq_one`).
So the directional energy `∫ |∂ₛ|²` of the disc of radius `ε ≤ R'` in each normal direction is
`O(ε²)`, uniformly over the submanifold.

## Main results

* `TauCeti.SmoothEmbedding.IsNormalDiscTube.contMDiffOn_smul`: the normal discs are smooth.
* `TauCeti.SmoothEmbedding.IsNormalDiscTube.exists_forall_norm_mfderiv_smul_le`: the uniform bound
  for the derivatives `∂ₛ` (in the direction `1`) of the normal discs.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 (elliptic regularity).
-/

public section

open Bundle Complex Metric Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothEmbedding

variable {E V P H G S X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold I' ∞ X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  {f : SmoothEmbedding I I' ∞ S X} {J : SmoothAlmostComplexStructure I' X}
  {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E}
  {hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn)}

/-- The complex structure `J_N` induced by `J` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

namespace IsNormalDiscTube

variable {R : ℝ}

/-- **The normal discs are smooth.** A tube of normal discs is only assumed `C¹` on the disc
bundle, but if `J` is orthogonal at `f x`, each disc `a ↦ Ψ(a s)`, for a unit normal class `s` at
`x`, is smooth on `|a| < R`, by elliptic regularity for pseudoholomorphic curves. -/
theorem contMDiffOn_smul [I'.Boundaryless]
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) {x : S}
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) (ball 0 R) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  intro s hs
  have hline : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) 1
      (fun a : ℂ ↦ (⟨x, a • s⟩ : TotalSpace ℂ (JN).Fiber)) :=
    (contMDiff_id (I := 𝓘(ℝ, ℂ)) (M := ℂ)).smul_totalSpace
      (contMDiff_const (c := (⟨x, s⟩ : TotalSpace ℂ (JN).Fiber)))
  exact (isPseudoholomorphicOn_iff.2 fun z hz ↦
    (h.isPseudoholomorphicAt_smul x s hs z hz).isPseudoholomorphicWithinAt).contMDiffOn isOpen_ball
    (h.isLocalDiffeomorphOn.contMDiffOn.comp hline.contMDiffOn
      fun a ha ↦ (mk_smul_mem_normalDiscBundle_iff hJg hs).2 ha)

/-- **The derivatives `∂ₛ` of the normal discs are uniformly bounded.** For a continuous Riemannian
metric for which `J` is orthogonal along `f`, a tube of normal discs of radius `R` around an
embedded compact manifold and `R' < R`, there is a constant `L ≥ 0` that bounds the derivative `∂ₛ`
(in the direction `1`) of every disc `a ↦ Ψ(a s)`, `s` a unit normal class, on `|a| ≤ R'`. -/
theorem exists_forall_norm_mfderiv_smul_le [CompactSpace S]
    [IsContMDiffRiemannianBundle I' 0 V (fun y : X ↦ TangentSpace I' y)]
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R)
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)
    {R' : ℝ} (hR' : R' < R) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x (s : (JN).Fiber x),
      ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 → ∀ a ∈ closedBall (0 : ℂ) R',
        ‖mfderiv 𝓘(ℝ, ℂ) I' (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) a (1 : ℂ)‖ ≤ L := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have : IsContinuousRiemannianBundle V (fun y : X ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 0) (F := V)
      (V := fun y : X ↦ TangentSpace I' y)
  have : IsManifold I 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 X := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 P (fun x ↦ f.isImmersion.NormalSpace x hn) I :=
    f.normalSpaceContMDiffVectorBundle hn (by simp) hdim
  have : ContMDiffVectorBundle 1 ℂ (JN).Fiber I := (JN).contMDiffVectorBundle_fiber ℂ
    ((f.contMDiff_normalComplexStructure hn J (m := ∞) (by simp) hdim hJ).of_le (by simp))
  have hc := (continuous_norm_bundle V (fun y : X ↦ TangentSpace I' y)).comp_continuousOn
    (h.isLocalDiffeomorphOn.contMDiffOn.continuousOn_mk_mfderiv_smul
      (isOpen_normalDiscBundle R) (1 : ℂ))
  obtain ⟨L, hL⟩ := ((isCompact_setOf_norm_normalRepresentative_fiberEquiv_eq_one ℂ).prod
    (isCompact_closedBall (0 : ℂ) R')).exists_bound_of_continuousOn (hc.mono fun p hp ↦
      (mk_smul_mem_normalDiscBundle_iff (hJg _) hp.1).2 (closedBall_subset_ball hR' hp.2))
  refine ⟨max L 0, le_max_right _ _, fun x s hs a ha ↦ le_max_of_le_left ?_⟩
  exact (Real.le_norm_self _).trans (hL (⟨x, s⟩, a) ⟨hs, ha⟩)

end IsNormalDiscTube

end SmoothEmbedding

end TauCeti
