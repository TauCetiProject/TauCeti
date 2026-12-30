/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Continuous
public import TauCeti.Topology.VectorBundle.Associated.Circle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.FirstChernClass
import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.Smoothing
import TauCeti.Topology.VectorBundle.Associated.Circle.UnitFrame
import TauCeti.Topology.VectorBundle.Associated.Equiv
import TauCeti.Topology.VectorBundle.Hom

/-!
# Complex line bundles over a compact manifold are classified by the first Chern class

Let `M` be a compact manifold without boundary. Two complex line bundles over `M` are isomorphic
exactly when they have the same first Chern class in `H²(M; ℤ)`, torsion classes included
(`TauCeti.firstChernClass_eq_iff_exists_continuousLinearEquiv`). In particular a complex line bundle
has a continuous section vanishing nowhere, that is, it is trivial, exactly when its first Chern
class is zero (`TauCeti.firstChernClass_eq_zero_iff_exists_forall_ne_zero`). The line bundles are
only topological; no smooth structure on them is assumed.

A complex line bundle is the line `P ×_{U(1)} ℂ` of a principal circle bundle `P`
(`TauCeti.exists_principalBundle_circle_associatedBundle_equiv`), which may be taken smooth
(`TauCeti.exists_contMDiffFiberBundle_associatedBundle_equiv`), and smooth principal circle bundles
are classified by the first Chern classes of their lines
(`TauCeti.circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq`,
`TauCeti.circleBundleTransitionClass_eq_iff_nonempty_equiv`).

## Main results

* `TauCeti.exists_contMDiffFiberBundle_associatedBundle_equiv`: a complex line bundle over a
  second countable manifold is the line of a smooth principal circle bundle.
* `TauCeti.firstChernClass_eq_iff_exists_continuousLinearEquiv`: complex line bundles over a compact
  manifold are isomorphic exactly when their first Chern classes agree.
* `TauCeti.firstChernClass_eq_zero_iff_exists_forall_ne_zero`: a complex line bundle over a compact
  manifold has a section vanishing nowhere exactly when its first Chern class is zero.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (the first Chern class classifies complex line bundles).
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]

section Reduction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {L : M → Type*} [TopologicalSpace (TotalSpace F L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℂ (L x)] [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [VectorBundle ℂ F L]

include IM

variable (F L) in
/-- **Every complex line bundle over a manifold is the line of a smooth principal circle bundle.**
For a complex line bundle `L` over a Hausdorff, second countable, finite-dimensional manifold
without boundary there are a smooth principal circle bundle `P` and complex linear isomorphisms
`P ×_{U(1)} ℂ ≃ L`, continuous on total spaces. The inverses are then continuous as well
(`TauCeti.continuous_bundle_symm`). -/
theorem exists_contMDiffFiberBundle_associatedBundle_equiv (hF : finrank ℂ F = 1) :
    ∃ (P : M → Type) (_ : TopologicalSpace (TotalSpace Circle P)) (_ : ∀ x, TopologicalSpace (P x))
      (_ : FiberBundle Circle P) (_ : ∀ x, MulAction Circleᵐᵒᵖ (P x)) (_ : PrincipalBundle Circle P)
      (_ : ContMDiffFiberBundle ∞ Circle P IM (𝓡 1))
      (Φ : ∀ x, AssociatedBundle Circle P ℂ x ≃L[ℂ] L x),
      Continuous fun v : TotalSpace ℂ (AssociatedBundle Circle P ℂ) ↦
        TotalSpace.mk' F v.proj (Φ v.proj v.snd) := by
  have := Manifold.locallyCompact_of_finiteDimensional IM (M := M)
  obtain ⟨P, _, _, _, _, _, Φ, hΦ⟩ := exists_principalBundle_circle_associatedBundle_equiv F L hF
  obtain ⟨Q, _, _, _, _, _, _, ⟨ψ⟩⟩ := exists_contMDiffFiberBundle_equiv IM P
  exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun x ↦ (ψ.symm.associatedContinuousLinearEquiv ℂ ℂ x).trans (Φ x),
    hΦ.comp (ψ.symm.continuous_associatedContinuousLinearEquiv (𝕜 := ℂ) (F := ℂ))⟩

end Reduction

variable {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {L : M → Type} [TopologicalSpace (TotalSpace F L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℂ (L x)] [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [VectorBundle ℂ F L]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {L' : M → Type} [TopologicalSpace (TotalSpace F' L')] [∀ x, AddCommGroup (L' x)]
  [∀ x, Module ℂ (L' x)] [∀ x, TopologicalSpace (L' x)] [FiberBundle F' L'] [VectorBundle ℂ F' L']

include IM

/-- **Complex line bundles over a compact manifold are classified by the first Chern class.** Two
complex line bundles `L` and `L'` over a compact manifold without boundary have the same first Chern
class in `H²(M; ℤ)`, torsion included, exactly when there are complex linear isomorphisms
`L x ≃ L' x` that are continuous on total spaces. The inverses are then continuous as well
(`TauCeti.continuous_bundle_symm`). -/
theorem firstChernClass_eq_iff_exists_continuousLinearEquiv (hF : finrank ℂ F = 1)
    (hF' : finrank ℂ F' = 1) :
    firstChernClass F L = firstChernClass F' L' ↔ ∃ Φ : ∀ x, L x ≃L[ℂ] L' x,
      Continuous fun v : TotalSpace F L ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd) := by
  refine ⟨fun h ↦ ?_, fun ⟨Φ, hΦ⟩ ↦ firstChernClass_eq_of_fiberwise hΦ⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  obtain ⟨P, _, _, _, _, _, _, Φ, hΦ⟩ :=
    exists_contMDiffFiberBundle_associatedBundle_equiv IM F L hF
  obtain ⟨P', _, _, _, _, _, _, Φ', hΦ'⟩ :=
    exists_contMDiffFiberBundle_associatedBundle_equiv IM F' L' hF'
  rw [← firstChernClass_eq_of_fiberwise hΦ, ← firstChernClass_eq_of_fiberwise hΦ',
    firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
    firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
    ← circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq P IM P',
    circleBundleTransitionClass_eq_iff_nonempty_equiv] at h
  obtain ⟨ψ⟩ := h
  exact ⟨fun x ↦ (Φ x).symm.trans ((ψ.associatedContinuousLinearEquiv ℂ ℂ x).trans (Φ' x)),
    hΦ'.comp ((ψ.continuous_associatedContinuousLinearEquiv (𝕜 := ℂ) (F := ℂ)).comp
      (continuous_bundle_symm Φ hΦ))⟩

/-- **A complex line bundle over a compact manifold is trivial exactly when its first Chern class
vanishes.** A complex line bundle over a compact manifold without boundary has a continuous section
vanishing nowhere if and only if its first Chern class in `H²(M; ℤ)` is zero. -/
theorem firstChernClass_eq_zero_iff_exists_forall_ne_zero (hF : finrank ℂ F = 1) :
    firstChernClass F L = 0 ↔
      ∃ s : ∀ x, L x, (Continuous fun x ↦ TotalSpace.mk' F x (s x)) ∧ ∀ x, s x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs, hs₀⟩ ↦ firstChernClass_eq_zero_of_forall_ne_zero hF hs hs₀⟩
  obtain ⟨Φ, hΦ⟩ := (firstChernClass_eq_iff_exists_continuousLinearEquiv IM (finrank_self ℂ) hF).1
    ((firstChernClass_trivial M ℂ).trans h.symm)
  exact ⟨fun x ↦ Φ x 1, hΦ.comp ((Bundle.Trivial.homeomorphProd M ℂ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)), fun x ↦ (Φ x).map_ne_zero_iff.2 one_ne_zero⟩

end TauCeti
