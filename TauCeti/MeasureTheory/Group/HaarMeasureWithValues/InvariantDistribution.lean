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

When `G` is Hausdorff and `A` is a commutative semiring, finitely additive functions are the
`A`-valued distributions on `G`, the linear functionals on the locally constant functions
`G → A` with compact support (`TauCeti.CompactOpensAddContent.equivDual`). If `A` is a commutative
ring, translation of finitely additive functions is the dual of translation of test functions, a
representation on the dual module. Hence integration `μ ↦ (f ↦ ∫ f dμ)` identifies `Haar(G, A)`
with the module `Hom_G(C_c^∞(G, A), A)` of invariant
distributions, the invariants of the dual of `TauCeti.compactlySupportedRep`
(`TauCeti.HaarMeasureWithValues.equivDualInvariants`). Under this identification the right
translation `(g • μ)(K) = μ(K g)` of Haar measures is precomposition with the right translation
`f ↦ (x ↦ f(x g⁻¹))` of test functions
(`TauCeti.HaarMeasureWithValues.coe_equivDualInvariants_rightTranslation`).

Uniqueness of invariant distributions needs neither subtraction in `A` nor a condition on
pro-orders. Let `A` be a commutative semiring and `U₀` a compact open subgroup of `G`. The volumes
for two Haar measures are proportional, `ν(K) μ(U₀) = ν(U₀) μ(K)`
(`TauCeti.HaarMeasureWithValues.apply_mul_apply_toCompactOpens_comm`). If `G` is Hausdorff, an
invariant linear functional `L` on `C_c^∞(G, A)` satisfies `L(f) μ(U₀) = L(1_{U₀}) ∫ f dμ` for
every Haar measure `μ`
(`TauCeti.HaarMeasureWithValues.apply_mul_apply_toCompactOpens_eq_apply_mul_integral`). If `A` is a
commutative ring and the pro-order of `U₀` is invertible in `A`, there is a Haar measure normalised
by `μ(U₀) = 1`, and `L` is `L(1_{U₀})` times integration against it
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
* `TauCeti.HaarMeasureWithValues.exists_integral_eq_of_forall_compactlySupportedRep`: over a
  commutative semiring, every invariant functional is integration against a Haar measure.
* `TauCeti.HaarMeasureWithValues.apply_mul_apply_toCompactOpens_eq_apply_mul_integral`:
  **uniqueness of invariant distributions** over a commutative semiring, in the form that invariant
  functionals are proportional to the integral.
* `TauCeti.HaarMeasureWithValues.ker_integral_eq_coinvariantsKer`: if a compact open subgroup has
  unit volume, the test functions of integral `0` are the sums of differences `g • f - f`, so
  integration identifies the coinvariants of `C_c^∞(G, M)` with `M`.
* `TauCeti.HaarMeasureWithValues.coe_equivDualInvariants_rightTranslation`: the identification
  intertwines right translation of Haar measures with right translation of test functions.
* `TauCeti.HaarMeasureWithValues.eq_smul_integral_normalized_of_mem_invariants_dual`: the
  normalised special case over a commutative ring, in the presence of a compact open subgroup of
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

variable {R A G M : Type*} [Group G] [TopologicalSpace G]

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

/-! ### Uniqueness of invariant functionals over a semiring -/

section Unique

variable [CommSemiring A] [T2Space G]

open scoped Pointwise in
/-- **Invariant functionals are integrals, over a commutative semiring.** An `A`-linear functional
on `C_c^∞(G, A)` that is invariant under left translation is integration against a Haar measure. -/
theorem exists_integral_eq_of_forall_compactlySupportedRep [ContinuousConstSMul G G]
    {L : compactlySupported A G A →ₗ[A] A}
    (hL : ∀ g f, L (compactlySupportedRep A G G A g f) = L f) :
    ∃ ν : HaarMeasureWithValues A G, ν.integral = L := by
  have hinv (g : G) (K : CompactOpens G) : (CompactOpensAddContent.equivDual A G).symm L (g • K) =
      (CompactOpensAddContent.equivDual A G).symm L K := by
    rw [CompactOpensAddContent.equivDual_symm_apply, CompactOpensAddContent.equivDual_symm_apply,
      ← compactlySupportedRep_apply_compactOpenIndicator, hL]
  refine ⟨⟨_, hinv⟩, ?_⟩
  rw [← CompactOpensAddContent.equivDual_apply]
  exact (CompactOpensAddContent.equivDual A G).apply_symm_apply L

/-- **Uniqueness of invariant functionals, over a commutative semiring.** For a compact
open subgroup `U₀`, a Haar measure `μ` and an `A`-linear functional `L` on `C_c^∞(G, A)` that is
invariant under left translation, `L(f) μ(U₀) = L(1_{U₀}) ∫ f dμ`. -/
theorem apply_mul_apply_toCompactOpens_eq_apply_mul_integral [IsTopologicalGroup G]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) {L : compactlySupported A G A →ₗ[A] A}
    (hL : ∀ g f, L (compactlySupportedRep A G G A g f) = L f) (μ : HaarMeasureWithValues A G)
    (f : compactlySupported A G A) :
    L f * μ (U₀.toCompactOpens hU₀) =
      L ⟨compactOpenIndicator (U₀.toCompactOpens hU₀) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩ * μ.integral f := by
  -- `L` is integration against a Haar measure `ν`, and `ν(U₀) • μ = μ(U₀) • ν`.
  obtain ⟨ν, rfl⟩ := exists_integral_eq_of_forall_compactlySupportedRep hL
  have key : μ (U₀.toCompactOpens hU₀) • ν.toCompactOpensAddContent =
      ν (U₀.toCompactOpens hU₀) • μ.toCompactOpensAddContent :=
    CompactOpensAddContent.ext fun K ↦ by
      rw [CompactOpensAddContent.smul_apply, CompactOpensAddContent.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_comm, apply_mul_apply_toCompactOpens_comm hU₀ μ ν K]
  calc ν.integral f * μ (U₀.toCompactOpens hU₀)
      = (μ (U₀.toCompactOpens hU₀) • ν.toCompactOpensAddContent).integral f := by
        rw [CompactOpensAddContent.integral_smul_measure, smul_eq_mul, mul_comm]
    _ = (ν (U₀.toCompactOpens hU₀) • μ.toCompactOpensAddContent).integral f := by rw [key]
    _ = _ := by
        rw [CompactOpensAddContent.integral_smul_measure,
          CompactOpensAddContent.integral_compactOpenIndicator, smul_eq_mul, smul_eq_mul, mul_one]

end Unique

/-! ### Coinvariants of test functions -/

section Coinvariants

variable [CommRing A] [AddCommGroup M] [Module A M] [T2Space G] [IsTopologicalGroup G]
  {U₀ : OpenSubgroup G}

open scoped Pointwise in
/-- Modulo translations, a test function invariant under right translation by a compact open
subgroup `W` is the indicator of `W` times the sum of its values on the cosets of `W`. -/
private theorem exists_sub_compactOpenIndicator_mem_coinvariantsKer (W : OpenSubgroup G)
    (hW : IsCompact (W : Set G)) (φ : G ⧸ (W : Subgroup G) →₀ M) :
    (⟨(compactlySupportedRightInvariantEquiv (R := A) W hW).symm φ,
          compactlySupportedRightInvariant_le_compactlySupported _ (Subtype.property _)⟩ -
        ⟨compactOpenIndicator (W.toCompactOpens hW) (φ.sum fun _ m ↦ m),
          compactOpenIndicator_mem_compactlySupported _ _⟩ : compactlySupported A G M) ∈
      Representation.Coinvariants.ker (compactlySupportedRep A G G M) := by
  classical
  -- Both terms are additive in `φ`, so it suffices to consider the indicator of one coset `g W`.
  induction φ using Finsupp.induction_linear with
  | zero => convert Submodule.zero_mem _; ext x; simp
  | add φ ψ hφ hψ =>
    convert Submodule.add_mem _ hφ hψ using 1
    ext x
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl]
    simp [compactOpenIndicator_add, add_sub_add_comm]
  | single q m =>
    convert Representation.Coinvariants.sub_mem_ker (ρ := compactlySupportedRep A G G M) q.out
      ⟨compactOpenIndicator (W.toCompactOpens hW) m,
        compactOpenIndicator_mem_compactlySupported _ _⟩ using 1
    rw [compactlySupportedRep_apply_compactOpenIndicator, Finsupp.sum_single_index rfl]
    congr 1
    ext x
    rw [compactlySupportedRightInvariantEquiv_symm_apply, Finsupp.single_apply]
    by_cases hx : (x : G ⧸ (W : Subgroup G)) = q
    · rw [ite_eq_left hx, compactOpenIndicator_of_mem
        ((W.mem_out_smul_toCompactOpens_iff hW q x).2 hx)]
    · rw [ite_eq_right hx, compactOpenIndicator_of_notMem
        (mt (W.mem_out_smul_toCompactOpens_iff hW q x).1 hx)]

/-- **The coinvariants of test functions.** Let `μ` be a Haar measure for which a compact open
subgroup has unit volume. A test function with values in an `A`-module has integral `0` if and only
if it is a sum of differences `g • f - f` of a test function `f` and a left translate of it. -/
theorem ker_integral_eq_coinvariantsKer (μ : HaarMeasureWithValues A G)
    (hU₀ : IsCompact (U₀ : Set G)) (hμ : IsUnit (μ (U₀.toCompactOpens hU₀))) :
    LinearMap.ker (μ.integral (M := M)) =
      Representation.Coinvariants.ker (compactlySupportedRep A G G M) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨V, hV⟩ := exists_openSubgroup_forall_mul_eq (mem_compactlySupported.1 f.property)
    let W := V ⊓ U₀
    have hWc : IsCompact (W : Set G) := hU₀.of_isClosed_subset W.isClosed fun _ h ↦ h.2
    have hW : IsUnit (μ (W.toCompactOpens hWc)) := by
      rw [μ.apply_toCompactOpens_eq_relIndex_smul hU₀ hWc inf_le_right, nsmul_eq_mul] at hμ
      exact isUnit_of_mul_isUnit_right hμ
    let F : compactlySupportedRightInvariant A M (W : Subgroup G) := ⟨f.val,
      mem_compactlySupportedRightInvariant.2 ⟨mem_compactlySupported.1 f.property,
        fun u hu x ↦ (hV u hu.1 x).2⟩⟩
    have hsum := exists_sub_compactOpenIndicator_mem_coinvariantsKer (A := A) W hWc
      (compactlySupportedRightInvariantEquiv W hWc F)
    have h0 : ((compactlySupportedRightInvariantEquiv W hWc F).sum fun _ m ↦ m) = 0 :=
      hW.smul_eq_zero.1 <| (μ.integral_eq_smul_sum W hWc F).symm.trans hf
    convert hsum using 1
    ext x
    simp [h0, F]
  · rintro _ ⟨⟨g, f⟩, rfl⟩
    simp [μ.integral_compactlySupportedRep]

end Coinvariants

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
    (CompactOpensAddContent.equivDual A G).ofSubmodules _ _ (map_equivDual_invariants A G G)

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
  ext f
  simpa using apply_mul_apply_toCompactOpens_eq_apply_mul_integral hU₀
    (Representation.mem_invariants_dual_iff.1 hL) (normalized A U₀ hU₀ h) f

end Dual

end TauCeti.HaarMeasureWithValues
