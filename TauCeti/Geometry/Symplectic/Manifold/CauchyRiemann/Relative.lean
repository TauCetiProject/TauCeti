/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Universal
import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Geometry.Symplectic.Manifold.Energy.Exact

/-!
# Transversality with `J` prescribed on a closed part of a contractible region

Let `f : S → N` be a somewhere injective closed pseudoholomorphic curve, for an almost complex
structure `J` tamed by a closed two-form `σ`. The universal linearized Cauchy–Riemann operator at
`f` is onto as soon as `J` may be varied in some open set which `f` meets
(`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`).
This file treats the case in which `J` is prescribed on a closed set `K` and may be varied only on
its complement. If `K` lies in a contractible open set `U`, for instance if it is the image of a
closed ball under an open embedding of a larger ball, then `f` always meets the complement of `K`: a
closed pseudoholomorphic curve inside `U` has area zero by Stokes' theorem, so it is constant
(`TauCeti.apply_eq_of_isPseudoholomorphicAt_of_range_subset_of_contractibleSpace`), while a
somewhere injective curve is not. Since the injective points of `f` are dense, one of them is mapped
outside `K` (`TauCeti.IsSomewhereInjective.exists_isInjectivePoint_apply_notMem`), and variations of
`J` supported outside `K` make the universal operator onto.

This is how structures which are standard on an embedded symplectic ball are made regular in
Gromov's proof of the nonsqueezing theorem.

## Main results

* `TauCeti.IsSomewhereInjective.exists_isInjectivePoint_apply_notMem`: a somewhere injective closed
  curve has an injective point mapped outside `K`.
* `range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_compl_eq_top` and
  `range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_compl_eq_top`
  in the namespace `TauCeti`: the universal linearized operator is onto with variations of `J`
  supported outside `K`, for tame `J`, and with compatible variations for compatible `J`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 2.2 (the energy identity), Section 3.2
  (Proposition 3.2.1 and its proof) and Section 9.3 (the proof of the nonsqueezing theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff ENNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [ConnectedSpace S] [T2Space S]
  {σ : SmoothTwoForm I N} {J : SmoothAlmostComplexStructure I N} {K : Set N}

/-- **A somewhere injective closed curve has injective points outside a contractible region.** Let
`u` be a smooth somewhere injective pseudoholomorphic map from a closed connected Riemann surface
into an almost complex manifold `(N, J)` tamed by a closed two-form, and let `K` be a closed subset
of a contractible open subset `U` of `N`. Then `u` has an injective point `z` with `u z ∉ K`. -/
theorem IsSomewhereInjective.exists_isInjectivePoint_apply_notMem [CompactSpace S] {u : S → N}
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (hJ : σ.Tames J) (hσ : σ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) (hhol : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hK : IsClosed K) (U : Opens N) [ContractibleSpace U] (hKU : K ⊆ U) :
    ∃ z, IsInjectivePoint 𝓘(ℝ, ℂ) I u z ∧ u z ∉ K := by
  -- Some point is mapped outside `K`: a curve in the contractible region `U` would be constant.
  obtain ⟨z₀, hz₀⟩ : ∃ z, u z ∉ K := by
    by_contra! huK
    obtain ⟨z, z', hz⟩ := h.exists_apply_ne
    exact hz (apply_eq_of_isPseudoholomorphicAt_of_range_subset_of_contractibleSpace hσ
      (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold
        ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)) hu
      hhol.isPseudoholomorphicAt (fun c ↦ SmoothTwoForm.tames_iff.1 hJ (u c)) U
      (range_subset_iff.2 fun c ↦ hKU (huK c)) z z')
  exact h.exists_isInjectivePoint_apply_mem (hu.of_le (by simp)) hhol hK.isOpen_compl hz₀

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)] {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- `f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

variable {A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure f).Fiber} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [MeasurableSpace S] [BorelSpace S]

/-- **The universal linearized operator of a somewhere injective closed curve is onto with `J`
prescribed on a closed part of a contractible region.** Let `f` be a somewhere injective closed
pseudoholomorphic curve in `(N, J)`, with `J` tamed by a closed two-form `σ`, and let `K` be a
closed subset of a contractible open subset `U` of `N`. In the setting of
`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`, the
range of `D_f : W^{1,p} → Lᵖ` and the variation forms of the smooth variations of `J` with compact
support outside `K` span all `Lᵖ` `(0,1)`-forms. -/
theorem range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_compl_eq_top
    (hJ : σ.Tames J) (hσ : σ.IsClosed) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f)
    (hK : IsClosed K) (U : Opens N) [ContractibleSpace U] (hKU : K ⊆ U) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (structureVariations f J A p Kᶜ) = ⊤ := by
  have := A.compactSpace
  obtain ⟨z₀, -, hz₀⟩ :=
    hfi.exists_isInjectivePoint_apply_notMem hJ hσ f.contMDiff hf hK U hKU
  exact range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top hp
    hp_top hj hf hfi hK.isOpen_compl hz₀

/-- **The universal linearized operator of a somewhere injective closed curve is onto with
compatible variations and `J` prescribed on a closed part of a contractible region.** In the setting
of
`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_compl_eq_top`,
let `J` be compatible with the closed two-form `σ`. Then the range of `D_f` and the variation forms
of the smooth variations of `J` tangent to the `σ`-compatible structures, with compact support
outside `K`, span all `Lᵖ` `(0,1)`-forms. -/
theorem
  range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_compl_eq_top
    (hJ : σ.Compatible J) (hσ : σ.IsClosed) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f)
    (hK : IsClosed K) (U : Opens N) [ContractibleSpace U] (hKU : K ⊆ U) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (compatibleStructureVariations f J A p hJ.isNondegenerate Kᶜ) = ⊤ := by
  have := A.compactSpace
  obtain ⟨z₀, -, hz₀⟩ :=
    hfi.exists_isInjectivePoint_apply_notMem hJ.tames hσ f.contMDiff hf hK U hKU
  exact range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_eq_top
    hJ.isNondegenerate hJ.invariant hp hp_top hj hf hfi hK.isOpen_compl
    (fun z _ ↦ hJ.isNondegenerate.tames_iff.1 hJ.tames (f z)) hz₀

end TauCeti
