/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.FirstChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor

/-!
# Smooth equivalences between twists of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure on a Riemannian vector bundle over a manifold, and let `L` and `L'`
be smooth principal `U(1)`-bundles. Over a second countable manifold without boundary the
transition class (`TauCeti.circleBundleTransitionClass`) classifies `L` up to smooth isomorphism
(`TauCeti.circleBundleTransitionClass_eq_iff_exists_equivariant`). This file draws the consequence
for the twists `s ⊗ L` (`TauCeti.SpinCStructure.twist`): they are classified, up to *smooth*
equivalence, by the transition class of `L`, and so, over a compact manifold, by the first Chern
class `c₁(L)` of the line `L ×_{U(1)} ℂ`, torsion classes included
(`TauCeti.circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq`). Smoothness of the
equivalence is what is needed to transport smooth spinors and connections from one twist to the
other.

The equivalence `s ⊗ L ≃ s ⊗ L'` is the twist of the identity of `s` by an isomorphism `L ≃ L'`.
For trivial `L` it is followed by the smooth equivalence `s ⊗ (X × U(1)) ≃ s`
(`TauCeti.SpinCStructure.contMDiff_fiberwiseMap_twistTrivialEquiv`).

## Main results

* `SpinCStructure.exists_contMDiff_twist_equiv_twist_iff_circleBundleTransitionClass_eq`: `s ⊗ L`
  and `s ⊗ L'` are smoothly equivalent exactly when `L` and `L'` have the same transition class.
* `SpinCStructure.exists_contMDiff_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero`:
  `s ⊗ L` and `s` are smoothly equivalent exactly when the transition class of `L` vanishes.
* `TauCeti.SpinCStructure.exists_contMDiff_twist_equiv_twist_iff_lineFirstChernClass_eq`: over a
  compact manifold, `s ⊗ L` and `s ⊗ L'` are smoothly equivalent exactly when `c₁(L) = c₁(L')`.
* `TauCeti.SpinCStructure.exists_contMDiff_twist_equiv_self_iff_lineFirstChernClass_eq_zero`: over a
  compact manifold, `s ⊗ L` and `s` are smoothly equivalent exactly when `c₁(L) = 0`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Manifold Module MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hpos(" n ")" =>
  QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The structure group `Spinᶜ(n)`. -/
local notation "SpinC(" n ")" => spinCGroup (realCliffordForm n 0) hpos(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

section Classification

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : M → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} [NeZero n] (s : SpinCStructure F E n)
  (L : M → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L IM (𝓡 1)]
  (L' : M → Type) [TopologicalSpace (TotalSpace Circle L')] [∀ x, TopologicalSpace (L' x)]
  [FiberBundle Circle L'] [∀ x, MulAction Circleᵐᵒᵖ (L' x)] [PrincipalBundle Circle L']
  [ContMDiffFiberBundle ∞ Circle L' IM (𝓡 1)]

section TransitionClass

variable [SecondCountableTopology M]

/-- **Twists of a `Spinᶜ` structure are classified up to smooth equivalence by the transition
class.** Over a second countable manifold without boundary, the twists of `s` by smooth principal
`U(1)`-bundles `L` and `L'` are smoothly equivalent exactly when `L` and `L'` have the same
transition class in `H²(M; ℤ)`. Torsion classes are included. -/
theorem exists_contMDiff_twist_equiv_twist_iff_circleBundleTransitionClass_eq :
    (∃ φ : (s.twist L).Equiv (s.twist L'), ContMDiff (IM.prod IC(n)) (IM.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ φ.toEquiv x)) ↔
      circleBundleTransitionClass L IM = circleBundleTransitionClass L' IM := by
  refine ⟨fun ⟨φ, _⟩ ↦ (nonempty_twist_equiv_twist_iff IM L L' s).1 ⟨φ⟩, fun h ↦ ?_⟩
  obtain ⟨ψ, hψ, hψs⟩ := (circleBundleTransitionClass_eq_iff_exists_equivariant L IM L').1 h
  refine ⟨twistEquiv (.refl s) (.ofContMDiff ψ hψ hψs),
    contMDiff_fiberwiseMap_twistEquiv ?_ (by simpa using hψs)⟩
  simpa only [OrthonormalFrameLift.Equiv.refl_toEquiv] using
    ManifoldTotalSpace.contMDiff_fiberwiseMap_refl

/-- **A twist of a `Spinᶜ` structure `s` is smoothly equivalent to `s` exactly when the transition
class of the twisting bundle vanishes**, over a second countable manifold without boundary. -/
theorem exists_contMDiff_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero :
    (∃ φ : (s.twist L).Equiv s, ContMDiff (IM.prod IC(n)) (IM.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ φ.toEquiv x)) ↔
      circleBundleTransitionClass L IM = 0 := by
  refine ⟨fun ⟨φ, _⟩ ↦
    (s.nonempty_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero IM L).1 ⟨φ⟩, fun h ↦ ?_⟩
  have h₀ : circleBundleTransitionClass (Bundle.Trivial M Circle) IM = 0 :=
    (s.nonempty_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero IM _).1
      ⟨s.twistTrivialEquiv⟩
  obtain ⟨φ, hφ⟩ :=
    (s.exists_contMDiff_twist_equiv_twist_iff_circleBundleTransitionClass_eq IM L
      (Bundle.Trivial M Circle)).2 (h.trans h₀.symm)
  refine ⟨φ.trans s.twistTrivialEquiv, ?_⟩
  simpa only [OrthonormalFrameLift.Equiv.trans_toEquiv, _root_.Equiv.coe_trans] using
    s.contMDiff_fiberwiseMap_twistTrivialEquiv.fiberwiseMap_comp hφ

end TransitionClass

section FirstChernClass

variable [CompactSpace M]

/-- The first Chern class `c₁(L)` of the line `L ×_{U(1)} ℂ`. -/
local notation "c₁[" L "]" =>
  lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)

/-- **Twists of a `Spinᶜ` structure are classified up to smooth equivalence by the first Chern
class.** Over a compact manifold without boundary, the twists of `s` by smooth principal
`U(1)`-bundles `L` and `L'` are smoothly equivalent exactly when `c₁(L) = c₁(L')` in `H²(M; ℤ)`.
Torsion classes are included. -/
theorem exists_contMDiff_twist_equiv_twist_iff_lineFirstChernClass_eq :
    (∃ φ : (s.twist L).Equiv (s.twist L'), ContMDiff (IM.prod IC(n)) (IM.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ φ.toEquiv x)) ↔
      c₁[L] = c₁[L'] := by
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  exact (s.exists_contMDiff_twist_equiv_twist_iff_circleBundleTransitionClass_eq IM L L').trans
    (circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq L IM L')

/-- **A twist of a `Spinᶜ` structure `s` is smoothly equivalent to `s` exactly when the first Chern
class of the twisting line vanishes**, over a compact manifold without boundary. -/
theorem exists_contMDiff_twist_equiv_self_iff_lineFirstChernClass_eq_zero :
    (∃ φ : (s.twist L).Equiv s, ContMDiff (IM.prod IC(n)) (IM.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ φ.toEquiv x)) ↔
      c₁[L] = 0 := by
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  exact (s.exists_contMDiff_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero IM L).trans
    (circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero L IM)

end FirstChernClass

end Classification

end TauCeti.SpinCStructure
