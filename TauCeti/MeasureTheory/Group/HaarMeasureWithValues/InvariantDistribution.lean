/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Dual
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Translation
public import TauCeti.RepresentationTheory.Dual

/-!
# Haar measures are the invariant distributions

Let `G` be a topological group acting on itself by left translation. An `A`-valued Haar measure
on `G` (`TauCeti.HaarMeasureWithValues A G`) is a finitely additive function on the compact open
subsets of `G` that is invariant under left translation, so the Haar measures are exactly the
invariant elements of the translation representation `TauCeti.compactOpensAddContentRep` of `G` on
the finitely additive functions (`TauCeti.HaarMeasureWithValues.equivInvariants`).

When `G` is Hausdorff and `A` is a commutative ring, finitely additive functions are the
`A`-valued distributions on `G`, the linear functionals on the locally constant functions
`G → A` with compact support (`TauCeti.CompactOpensAddContent.equivDual`), and translation of
finitely additive functions is the dual of translation of test functions. Hence integration
`μ ↦ (f ↦ ∫ f dμ)` identifies `Haar(G, A)` with the module `Hom_G(C_c^∞(G, A), A)` of invariant
distributions, the invariants of the dual of `TauCeti.compactlySupportedRep`
(`TauCeti.HaarMeasureWithValues.equivDualInvariants`). Under this identification the right
translation `(g • μ)(K) = μ(K g)` of Haar measures is precomposition with the right translation
`f ↦ (x ↦ f(x g⁻¹))` of test functions
(`TauCeti.HaarMeasureWithValues.coe_equivDualInvariants_rightTranslation`).

As `Haar(G, A)` is free of rank one when `G` has a compact open subgroup `U₀` of pro-order
invertible in `A` (`TauCeti.HaarMeasureWithValues.basisNormalized`), invariant distributions are
then unique up to a scalar: every invariant distribution `L` is `L(1_{U₀})` times integration
against the Haar measure normalised on `U₀`
(`TauCeti.HaarMeasureWithValues.eq_smul_integral_normalized_of_mem_invariants_dual`).

This is the form in which Haar measures enter the exceptional operations on the classifying stack
of a locally profinite group: the exceptional pullback of the coefficient ring along the point of
the classifying stack is `Hom_G(C_c^∞(G, A), A) = Haar(G, A)`, with `G` acting by right
translation.

## Main definitions

* `TauCeti.HaarMeasureWithValues.equivInvariants`: the Haar measures with values in an
  `R`-module `A` are the translation-invariant `A`-valued finitely additive functions on the
  compact open subsets of `G`.
* `TauCeti.HaarMeasureWithValues.equivDualInvariants`: integration identifies the `A`-valued Haar
  measures with the `G`-invariant linear functionals on `C_c^∞(G, A)`.

## Main results

* `TauCeti.HaarMeasureWithValues.integral_mem_invariants_dual`: integration against a Haar measure
  is an invariant distribution.
* `TauCeti.HaarMeasureWithValues.coe_equivDualInvariants_rightTranslation`: the identification
  intertwines right translation of Haar measures with right translation of test functions.
* `TauCeti.HaarMeasureWithValues.eq_smul_integral_normalized_of_mem_invariants_dual`:
  **uniqueness of invariant distributions** in the presence of a compact open subgroup of
  invertible pro-order.

## References

* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Examples 4.2.2 and 4.2.4, pp. 26–27, for the module of Haar measures
  as `Hom_G(C_c(G, Λ), Λ)`.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.1, for Haar measures on locally profinite
  groups as invariant linear functionals on locally constant functions with compact support.
-/

public section

open TopologicalSpace LocallyConstant MulOpposite

namespace TauCeti.HaarMeasureWithValues

variable {R A G : Type*} [Group G] [TopologicalSpace G]

/-! ### Haar measures are the invariant finitely additive functions -/

section Invariants

variable [ContinuousConstSMul G G] [CommRing R] [AddCommGroup A] [Module R A]

/-- The finitely additive function underlying a Haar measure is invariant under translation. -/
theorem toCompactOpensAddContent_mem_invariants (μ : HaarMeasureWithValues A G) :
    μ.toCompactOpensAddContent ∈ (compactOpensAddContentRep R G A G).invariants :=
  mem_invariants_compactOpensAddContentRep_iff.2 μ.apply_smul

variable (R A G) in
/-- **Haar measures are the invariant finitely additive functions.** The `A`-valued Haar measures
on `G` are the `A`-valued finitely additive functions on the compact open subsets of `G` that are
invariant under the translation action of `G` on itself, as an isomorphism of `R`-modules. -/
def equivInvariants :
    HaarMeasureWithValues A G ≃ₗ[R] (compactOpensAddContentRep R G A G).invariants where
  toFun μ := ⟨μ.toCompactOpensAddContent, μ.toCompactOpensAddContent_mem_invariants⟩
  map_add' μ ν := Subtype.ext (toCompactOpensAddContent_add μ ν)
  map_smul' c μ := Subtype.ext (toCompactOpensAddContent_smul μ c)
  invFun ν := ⟨ν, mem_invariants_compactOpensAddContentRep_iff.1 ν.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivInvariants_apply (μ : HaarMeasureWithValues A G) :
    (equivInvariants R A G μ : CompactOpensAddContent A G) = μ.toCompactOpensAddContent :=
  (rfl)

@[simp]
theorem toCompactOpensAddContent_equivInvariants_symm_apply
    (ν : (compactOpensAddContentRep R G A G).invariants) :
    ((equivInvariants R A G).symm ν).toCompactOpensAddContent = ν :=
  (rfl)

end Invariants

/-! ### Haar measures are the invariant distributions -/

section Dual

variable [CommRing A] [T2Space G]

section Equiv

variable [ContinuousConstSMul G G]

/-- **Integration against a Haar measure is an invariant distribution**: `f ↦ ∫ f dμ` is a
`G`-invariant linear functional on `C_c^∞(G, A)`. -/
theorem integral_mem_invariants_dual (μ : HaarMeasureWithValues A G) :
    (μ.integral : Module.Dual A (compactlySupported A G A)) ∈
      (compactlySupportedRep A G G A).dual.invariants :=
  Representation.mem_invariants_dual_iff.2 μ.integral_compactlySupportedRep

variable (A G) in
/-- **Haar measures are the invariant distributions.** Integration `μ ↦ (f ↦ ∫ f dμ)` is an
isomorphism from the `A`-valued Haar measures on a Hausdorff group `G` to
`Hom_G(C_c^∞(G, A), A)`, the `G`-invariant `A`-linear functionals on the locally constant
functions `G → A` with compact support. The inverse sends an invariant functional `L` to
`K ↦ L(1_K)`. -/
noncomputable def equivDualInvariants :
    HaarMeasureWithValues A G ≃ₗ[A] (compactlySupportedRep A G G A).dual.invariants :=
  (equivInvariants A A G).trans <|
    (CompactOpensAddContent.equivDual A G).ofSubmodules _ _ <| by
      rw [Submodule.map_equiv_eq_comap_symm]
      ext L
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        ← equivDual_mem_invariants_iff, LinearEquiv.apply_symm_apply]

@[simp]
theorem coe_equivDualInvariants_apply (μ : HaarMeasureWithValues A G) :
    (equivDualInvariants A G μ : Module.Dual A (compactlySupported A G A)) = μ.integral := by
  simp [equivDualInvariants]

/-- The Haar measure of an invariant distribution `L` gives a compact open set `K` the volume
`L(1_K)`. -/
@[simp]
theorem equivDualInvariants_symm_apply_apply
    (L : (compactlySupportedRep A G G A).dual.invariants) (K : CompactOpens G) :
    (equivDualInvariants A G).symm L K =
      (L : Module.Dual A (compactlySupported A G A))
        ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩ := by
  simp [equivDualInvariants]

end Equiv

/-- **Right translation of invariant distributions.** Under the identification of Haar measures
with invariant distributions, the right translate `(g • μ)(K) = μ(K g)` corresponds to the
distribution `f ↦ ∫ f(x g⁻¹) dμ(x)`, the precomposition with right translation of test
functions. -/
theorem coe_equivDualInvariants_rightTranslation [SeparatelyContinuousMul G] (g : G)
    (μ : HaarMeasureWithValues A G) :
    (equivDualInvariants A G (rightTranslation A A G g μ) :
        Module.Dual A (compactlySupported A G A)) =
      (equivDualInvariants A G μ : Module.Dual A (compactlySupported A G A)) ∘ₗ
        compactlySupportedRep A Gᵐᵒᵖ G A (op g) :=
  LinearMap.ext fun f ↦ by
    rw [coe_equivDualInvariants_apply, coe_equivDualInvariants_apply, LinearMap.comp_apply,
      integral_rightTranslation]

/-- **Uniqueness of invariant distributions.** If `G` has a compact open subgroup `U₀` of
pro-order invertible in `A`, every `G`-invariant linear functional `L` on `C_c^∞(G, A)` is
`L(1_{U₀})` times integration against the Haar measure normalised on `U₀`. -/
theorem eq_smul_integral_normalized_of_mem_invariants_dual [IsTopologicalGroup G]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)
    {L : Module.Dual A (compactlySupported A G A)}
    (hL : L ∈ (compactlySupportedRep A G G A).dual.invariants) :
    L = L ⟨compactOpenIndicator (U₀.toCompactOpens hU₀) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩ • (normalized A U₀ hU₀ h).integral := by
  -- `L` is integration against a Haar measure `μ`, which is its volume of `U₀` times the
  -- normalised measure; that volume is `L(1_{U₀})`.
  obtain ⟨μ, hμ⟩ := (equivDualInvariants A G).surjective ⟨L, hL⟩
  obtain rfl : μ.integral = L := by rw [← coe_equivDualInvariants_apply, hμ]
  conv_lhs => rw [eq_smul_normalized hU₀ h μ]
  ext f
  simp [CompactOpensAddContent.integral_compactOpenIndicator]

end Dual

end TauCeti.HaarMeasureWithValues
