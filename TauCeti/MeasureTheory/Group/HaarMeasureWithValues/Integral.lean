/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Integral
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
public import TauCeti.Topology.LocallyConstant.CompactSupport.MapCoeff

/-!
# Integration against a Haar measure with values in a ring

Let `G` be a topological group, `A` a commutative semiring, `μ` an `A`-valued Haar measure on `G`
(`TauCeti.HaarMeasureWithValues A G`, with no normalisation) and `M` an `A`-module. A locally
constant function `f : G → M` with compact support, an element of `C_c^∞(G, M)`, is a finite sum
`f = ∑ 1_{K_i} • m_i` of indicators of compact open sets, and its integral is
`∫ f dμ = ∑ μ(K_i) • m_i` (`TauCeti.HaarMeasureWithValues.integral`). No topology or completeness
is needed on `M`, and taking `M = A` gives the scalar integral on `C_c^∞(G, A)`.

The integral only uses finite additivity of `μ`: it is the integral against the underlying
finitely additive function on compact open sets (`TauCeti.CompactOpensAddContent.integral`), where
its independence of the chosen expansion is proved. This file restates that API for Haar measures
and adds what left invariance gives: on a finite discrete group the integral is `μ({1})` times the
sum of the values, and a test function invariant under a compact open subgroup `U` integrates to
`μ(U)` times its sum over the cosets of `U`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.integral μ`: the `A`-linear map `C_c^∞(G, M) → M`, `f ↦ ∫ f dμ`.

## Main results

* `TauCeti.HaarMeasureWithValues.integral_eq_sum`: the integral computed from any finite family of
  pairwise disjoint compact open sets adapted to `f`.
* `TauCeti.HaarMeasureWithValues.integral_compactOpenIndicator`: `∫ 1_K • m dμ = μ(K) • m`.
* `TauCeti.HaarMeasureWithValues.integral_eq_sum_smul_of_eq_sum_compactOpenIndicator`: the
  integral of a finite sum of indicators `∑ 1_{K_i} • m_i`, with overlaps allowed, is
  `∑ μ(K_i) • m_i`.
* `TauCeti.HaarMeasureWithValues.eq_integral_of_apply_compactOpenIndicator`: uniqueness; a linear
  map with these values on indicators is the integral.
* `TauCeti.HaarMeasureWithValues.integral_smul_measure`: `∫ f d(cμ) = c ∫ f dμ`.
* `TauCeti.HaarMeasureWithValues.integral_comp_commSL`: naturality under a semilinear map
  `M → N` over a ring homomorphism `σ : A →+* B`, integrating against `σ ∘ μ`; in particular
  `TauCeti.HaarMeasureWithValues.integral_comp_comm`, naturality under `A`-linear maps.
* `TauCeti.HaarMeasureWithValues.integral_eq_smul_sum_of_discrete`: on a finite discrete group,
  `∫ f dμ = μ({1}) • ∑_g f(g)`.
* `TauCeti.HaarMeasureWithValues.integral_eq_smul_sum`: for a compact open subgroup `U` and a
  right `U`-invariant test function, the integral is the coset sum `μ(U) • ∑_{gU} f(g)`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.2, pp. 28–29.
-/

public section

open Set TopologicalSpace LocallyConstant
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {A G M : Type*} [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]

section CommSemiring

variable [CommSemiring A] [AddCommMonoid M] [Module A M] (μ : HaarMeasureWithValues A G)

/-- **The integral** `∫ f dμ` of a locally constant function `f : G → M` with compact support
against an `A`-valued Haar measure `μ`: the sum `∑ μ(K_i) • m_i` over any finite expansion
`f = ∑ 1_{K_i} • m_i` by indicators of compact open sets
(`TauCeti.HaarMeasureWithValues.integral_eq_sum_smul_of_eq_sum_compactOpenIndicator`). For
`M = A` this is the scalar integral on `C_c^∞(G, A)`. It is the integral against the underlying
finitely additive function of `μ`. -/
noncomputable def integral : compactlySupported A G M →ₗ[A] M :=
  μ.toCompactOpensAddContent.integral

theorem integral_eq_integral_toCompactOpensAddContent :
    μ.integral (M := M) = μ.toCompactOpensAddContent.integral :=
  (rfl)

/-- **Independence of the expansion.** For any finite family of pairwise disjoint compact open sets
`K i` such that `f` takes the value `v i` on `K i` and vanishes off their union,
`∫ f dμ = ∑ μ(K i) • v i`. -/
theorem integral_eq_sum (f : compactlySupported A G M) {ι : Type*} {s : Finset ι}
    {K : ι → CompactOpens G} {v : ι → M}
    (hK : (s : Set ι).PairwiseDisjoint fun i ↦ (K i : Set G))
    (hv : ∀ i ∈ s, ∀ x ∈ K i, (f : LocallyConstant G M) x = v i)
    (hKf : ∀ x, (f : LocallyConstant G M) x ≠ 0 → ∃ i ∈ s, x ∈ K i) :
    μ.integral f = ∑ i ∈ s, μ (K i) • v i := by
  rw [integral_eq_integral_toCompactOpensAddContent,
    μ.toCompactOpensAddContent.integral_eq_sum f hK hv hKf, coe_toCompactOpensAddContent]

/-- The integral against the zero Haar measure vanishes. -/
@[simp]
theorem integral_zero_measure (f : compactlySupported A G M) :
    (0 : HaarMeasureWithValues A G).integral f = 0 := by
  simp [integral_eq_integral_toCompactOpensAddContent]

/-- The integral of the indicator `1_K • m` of a compact open set is `μ(K) • m`. -/
@[simp]
theorem integral_compactOpenIndicator [T2Space G] (K : CompactOpens G) (m : M) :
    μ.integral ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ =
      μ K • m := by
  simp [integral_eq_integral_toCompactOpensAddContent]

/-- **Expansions with overlaps.** If `f = ∑ 1_{K_i} • m_i` is a finite sum of indicators of compact
open sets, possibly overlapping, then `∫ f dμ = ∑ μ(K_i) • m_i`. -/
theorem integral_eq_sum_smul_of_eq_sum_compactOpenIndicator [T2Space G]
    (f : compactlySupported A G M) {ι : Type*} (s : Finset ι) (K : ι → CompactOpens G)
    (m : ι → M) (hf : (f : LocallyConstant G M) = ∑ i ∈ s, compactOpenIndicator (K i) (m i)) :
    μ.integral f = ∑ i ∈ s, μ (K i) • m i := by
  rw [integral_eq_integral_toCompactOpensAddContent, μ.toCompactOpensAddContent
    |>.integral_eq_sum_smul_of_eq_sum_compactOpenIndicator f s K m hf, coe_toCompactOpensAddContent]

/-- **Uniqueness.** An `A`-linear map on `C_c^∞(G, M)` sending each indicator `1_K • m` of a
compact open set to `μ(K) • m` is the integral against `μ`. -/
theorem eq_integral_of_apply_compactOpenIndicator [T2Space G]
    (L : compactlySupported A G M →ₗ[A] M)
    (hL : ∀ (K : CompactOpens G) (m : M),
      L ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ = μ K • m) :
    L = μ.integral :=
  μ.toCompactOpensAddContent.eq_integral_of_apply_compactOpenIndicator L fun K m ↦ by
    rw [hL, coe_toCompactOpensAddContent]

/-- **Integrals against a rescaled measure**: `∫ f d(cμ) = c ∫ f dμ`. -/
@[simp]
theorem integral_smul_measure [T2Space G] (c : A) (f : compactlySupported A G M) :
    (c • μ).integral f = c • μ.integral f := by
  simp [integral_eq_integral_toCompactOpensAddContent]

/-- **Semilinear naturality.** For a ring homomorphism `σ : A →+* B` and a `σ`-semilinear map
`φ : M → N`, integrating `φ ∘ f` against the `B`-valued Haar measure `σ ∘ μ` gives
`φ (∫ f dμ)`. -/
@[simp]
theorem integral_comp_commSL {B N : Type*} [CommSemiring B] [AddCommMonoid N] [Module B N]
    (σ : A →+* B) (φ : M →ₛₗ[σ] N) (f : compactlySupported A G M) :
    (μ.map (σ : A →+ B)).integral (compactlySupported.map φ f) = φ (μ.integral f) := by
  simp [integral_eq_integral_toCompactOpensAddContent]

/-- **Naturality.** Integration commutes with `A`-linear maps `φ : M → N`. -/
@[simp]
theorem integral_comp_comm {N : Type*} [AddCommMonoid N] [Module A N] (φ : M →ₗ[A] N)
    (f : compactlySupported A G M) :
    μ.integral (compactlySupported.map φ f) = φ (μ.integral f) := by
  simp [integral_eq_integral_toCompactOpensAddContent]

/-- **Coset sums.** For a compact open subgroup `U` and a test function `f` invariant under right
translation by `U`, the integral is the sum over the cosets `gU` of `μ(U) • f(g)`, written through
the finitely supported function on `G ⧸ U` attached to `f`. -/
theorem integral_eq_smul_sum [IsTopologicalGroup G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (f : compactlySupportedRightInvariant A M (U : Subgroup G)) :
    μ.integral ⟨f, compactlySupportedRightInvariant_le_compactlySupported _ f.property⟩ =
      μ (U.toCompactOpens hU) •
        (compactlySupportedRightInvariantEquiv U hU f).sum fun _ m ↦ m := by
  classical
  set φ := compactlySupportedRightInvariantEquiv U hU f
  rw [integral_eq_sum μ _ (s := φ.support) (K := fun q ↦ q.out • U.toCompactOpens hU)
      (v := fun q ↦ φ q) (U.pairwiseDisjoint_out_smul_toCompactOpens hU _)
      (fun q _ x hx ↦ by simp [φ, ← (U.mem_out_smul_toCompactOpens_iff hU q x).1 hx])
      fun x hx ↦ ⟨x, by simpa [φ] using hx, (U.mem_out_smul_toCompactOpens_iff hU _ x).2 rfl⟩,
    Finsupp.sum, Finset.smul_sum]
  simp

/-- **Finite discrete groups.** On a finite discrete group the integral is the volume of a point
times the sum of the values: `∫ f dμ = μ({1}) • ∑_g f(g)`. -/
theorem integral_eq_smul_sum_of_discrete [DiscreteTopology G] [Fintype G]
    (f : compactlySupported A G M) :
    μ.integral f = μ ⟨⟨{1}, isCompact_singleton⟩, isOpen_discrete _⟩ •
      ∑ g, (f : LocallyConstant G M) g := by
  classical
  let K : G → CompactOpens G := fun g ↦ ⟨⟨{g}, isCompact_singleton⟩, isOpen_discrete _⟩
  have hKcoe (g : G) : (K g : Set G) = {g} := rfl
  have hKmem (g x : G) : x ∈ K g ↔ x = g := by
    rw [← SetLike.mem_coe, hKcoe, mem_singleton_iff]
  -- Each point is a translate of the identity, so all points have the same volume.
  have hK (g : G) : μ (K g) = μ (K 1) := by
    rw [← μ.apply_smul g (K 1)]
    congr 1
    exact CompactOpens.ext (by simp [hKcoe, CompactOpens.coe_smul])
  rw [integral_eq_sum μ f (s := Finset.univ) (K := K) (v := fun g ↦ (f : LocallyConstant G M) g)
      (fun g _ g' _ hgg' ↦ by
        rw [Function.onFun, hKcoe, hKcoe]
        exact Set.disjoint_singleton.2 hgg')
      (fun g _ x hx ↦ by rw [(hKmem g x).1 hx]) fun x _ ↦ ⟨x, Finset.mem_univ x, (hKmem x x).2 rfl⟩,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [hK]

end CommSemiring

end TauCeti.HaarMeasureWithValues
