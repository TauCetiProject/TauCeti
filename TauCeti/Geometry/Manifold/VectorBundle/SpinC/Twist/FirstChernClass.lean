/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.FirstChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor

/-!
# Smooth equivalences between twists of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure on a Riemannian vector bundle over a manifold, and let `L` and `L'`
be smooth principal `U(1)`-bundles. Over a compact manifold the first Chern class of the line
`L ×_{U(1)} ℂ` classifies `L` up to smooth isomorphism, torsion classes included
(`TauCeti.lineFirstChernClass_eq_iff_exists_equivariant`). This file draws the consequence for the
twists `s ⊗ L` (`TauCeti.SpinCStructure.twist`): they are classified, up to *smooth* equivalence, by
`c₁(L)`. Smoothness of the equivalence is what is needed to transport smooth spinors and connections
from one twist to the other.

The equivalence `s ⊗ L ≃ s ⊗ L'` is the twist of the identity of `s` by an isomorphism `L ≃ L'`.
For trivial `L` it is followed by `s ⊗ (X × U(1)) ≃ s`
(`TauCeti.SpinCStructure.twistTrivialEquiv`). The inverse of the latter is the map
`p ↦ [(p, 1), 1]`, which is smooth because the canonical map `(p, w) ↦ [(p, w), 1]` is.

## Main results

* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_twistTrivialEquiv`: the equivalence
  `s ⊗ (X × U(1)) ≃ s` is smooth.
* `TauCeti.SpinCStructure.exists_contMDiff_twist_equiv_twist_iff`: `s ⊗ L` and `s ⊗ L'` are smoothly
  equivalent exactly when `c₁(L) = c₁(L')`.
* `TauCeti.SpinCStructure.exists_contMDiff_twist_equiv_self_iff`: `s ⊗ L` and `s` are smoothly
  equivalent exactly when `c₁(L) = 0`.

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

section Trivial

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} [NeZero n] (s : SpinCStructure F E n)

/-- The equivalence `s ⊗ (B × U(1)) ≃ s` sends `[(p, 1), 1]` to `p`. -/
@[simp]
theorem twistTrivialEquiv_toEquiv_twistInl_mk_one (x : B) (p : s.P x) :
    s.twistTrivialEquiv.toEquiv x
      (s.twistInl (Bundle.Trivial B Circle) x
        (FiberProd.mk (Q := Bundle.Trivial B Circle) p (1 : Circle))) = p := by
  rw [twistInl_def]
  refine (OrthonormalFrameLift.twistTrivialEquiv_toEquiv_inl _ _ _ _ _ _ _ x p 1).trans ?_
  rw [← Prod.one_eq_mk, map_one, op_one, one_smul]

/-- **The equivalence `s ⊗ (B × U(1)) ≃ s` is smooth.** -/
theorem contMDiff_fiberwiseMap_twistTrivialEquiv :
    ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ s.twistTrivialEquiv.toEquiv x) := by
  -- The inverse is `p ↦ [(p, 1), 1]`.
  have hsymm : (fun x ↦ ⇑(s.twistTrivialEquiv.toEquiv x).symm) = fun x ↦
      s.twistInl (Bundle.Trivial B Circle) x ∘ fun p ↦
        FiberProd.mk (Q := Bundle.Trivial B Circle) p (1 : Circle) :=
    funext fun x ↦ funext fun p ↦ (Equiv.symm_apply_eq _).2
      (s.twistTrivialEquiv_toEquiv_twistInl_mk_one x p).symm
  have h : ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n))
        fun x ↦ (s.twistTrivialEquiv.toEquiv x).symm) := by
    rw [hsymm]
    refine s.contMDiff_fiberwiseMap_twistInl.fiberwiseMap_comp
      (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
        ⟨ManifoldTotalSpace.contMDiff_fiberwiseMap_refl, ?_⟩)
    rw [ManifoldTotalSpace.fiberwiseMap_eq]
    exact (ManifoldTotalSpace.contMDiff_unitSection (B := B) (F := Circle)).comp
      (ManifoldTotalSpace.contMDiff_proj ∞ SpinC(n) s.P IB IC(n))
  refine contMDiff_symm_of_equivariant (fun x ↦ (s.twistTrivialEquiv.toEquiv x).symm)
    (fun x g p ↦ ?_) h
  rw [← OrthonormalFrameLift.Equiv.symm_toEquiv]
  exact s.twistTrivialEquiv.symm.map_smul x p g

end Trivial

section Classification

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M]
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

/-- The first Chern class `c₁(L)` of the line `L ×_{U(1)} ℂ`. -/
local notation "c₁[" L "]" =>
  lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)

/-- **Twists of a `Spinᶜ` structure are classified up to smooth equivalence by the first Chern
class.** Over a compact manifold without boundary, the twists of `s` by smooth principal
`U(1)`-bundles `L` and `L'` are smoothly equivalent exactly when `c₁(L) = c₁(L')` in `H²(M; ℤ)`.
Torsion classes are included. -/
theorem exists_contMDiff_twist_equiv_twist_iff :
    (∃ φ : (s.twist L).Equiv (s.twist L'), ContMDiff (IM.prod IC(n)) (IM.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ φ.toEquiv x)) ↔
      c₁[L] = c₁[L'] := by
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  refine ⟨fun ⟨φ, _⟩ ↦ (circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq L IM L').1
    ((nonempty_twist_equiv_twist_iff IM L L' s).1 ⟨φ⟩), fun h ↦ ?_⟩
  obtain ⟨ψ, hψ, hψs⟩ := (lineFirstChernClass_eq_iff_exists_equivariant L IM L').1 h
  refine ⟨twistEquiv (.refl s) (.ofContMDiff ψ hψ hψs),
    contMDiff_fiberwiseMap_twistEquiv ?_ (by simpa using hψs)⟩
  simpa only [OrthonormalFrameLift.Equiv.refl_toEquiv] using
    ManifoldTotalSpace.contMDiff_fiberwiseMap_refl

/-- **A twist of a `Spinᶜ` structure `s` is smoothly equivalent to `s` exactly when the first Chern
class of the twisting line vanishes**, over a compact manifold without boundary. -/
theorem exists_contMDiff_twist_equiv_self_iff :
    (∃ φ : (s.twist L).Equiv s, ContMDiff (IM.prod IC(n)) (IM.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC(n)) (F' := SpinC(n)) fun x ↦ φ.toEquiv x)) ↔
      c₁[L] = 0 := by
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  have h₀ : c₁[Bundle.Trivial M Circle] = 0 :=
    lineFirstChernClass_eq_zero_of_continuous_section (s := fun _ ↦ (1 : Circle))
      ((Bundle.Trivial.homeomorphProd M Circle).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  refine ⟨fun ⟨φ, _⟩ ↦ (circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero L IM).1
    ((s.nonempty_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero IM L).1 ⟨φ⟩), fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (s.exists_contMDiff_twist_equiv_twist_iff IM L (Bundle.Trivial M Circle)).2
    (h.trans h₀.symm)
  refine ⟨φ.trans s.twistTrivialEquiv, ?_⟩
  simpa only [OrthonormalFrameLift.Equiv.trans_toEquiv, _root_.Equiv.coe_trans] using
    s.contMDiff_fiberwiseMap_twistTrivialEquiv.fiberwiseMap_comp hφ

end Classification

end TauCeti.SpinCStructure
