/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import TauCeti.Topology.LocallyConstant.CompactSupport.MapCoeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators

/-!
# Integration against a finitely additive function on compact open sets

Let `X` be a topological space, `A` a commutative semiring, `μ` an `A`-valued finitely additive
function on the compact open subsets of `X` (`TauCeti.CompactOpensAddContent A X`) and `M` an
`A`-module. A locally constant function `f : X → M` with compact support, an element of
`C_c^∞(X, M)`, is a finite sum `f = ∑ 1_{K_i} • m_i` of indicators of compact open sets, and its
integral is `∫ f dμ = ∑ μ(K_i) • m_i` (`TauCeti.CompactOpensAddContent.integral`). No topology or
completeness is needed on `M`, and taking `M = A` gives the scalar integral on `C_c^∞(X, A)`.
Integration against an `A`-valued Haar measure (`TauCeti.HaarMeasureWithValues`) is the special
case of a left-invariant `μ`, and integration against the Dirac function `δ_x` is
evaluation at `x` (`TauCeti.CompactOpensAddContent.integral_dirac`).

The integral is defined through the expansion of `f` by its nonzero fibres. The sum does not
depend on the expansion: for any finite family of pairwise disjoint compact open sets `K i` on which
`f` takes the values `v i`, and off whose union `f` vanishes, `∫ f dμ = ∑ μ(K i) • v i`
(`TauCeti.CompactOpensAddContent.integral_eq_sum`). Two such families are compared through their
common refinement `K i ∩ L j`, using finite additivity of `μ`; on the support of the first family
`K i ∩ L j` is compact, so no separation hypothesis on `X` is needed. Linearity follows by applying
this to the nonzero fibres of the pair `x ↦ (f x, g x)` of two test functions, and then the formula
holds for every expansion by indicators, with overlaps allowed
(`TauCeti.CompactOpensAddContent.integral_eq_sum_smul_of_eq_sum_compactOpenIndicator`).

## Main definitions

* `TauCeti.CompactOpensAddContent.integral μ`: the `A`-linear map `C_c^∞(X, M) → M`,
  `f ↦ ∫ f dμ`.

## Main results

* `TauCeti.CompactOpensAddContent.integral_eq_sum`: the integral computed from any finite family of
  pairwise disjoint compact open sets adapted to `f`.
* `TauCeti.CompactOpensAddContent.integral_compactOpenIndicator`: `∫ 1_K • m dμ = μ(K) • m`.
* `TauCeti.CompactOpensAddContent.integral_eq_sum_smul_of_eq_sum_compactOpenIndicator`: the
  integral of a finite sum of indicators `∑ 1_{K_i} • m_i`, with overlaps allowed, is
  `∑ μ(K_i) • m_i`.
* `TauCeti.CompactOpensAddContent.eq_integral_of_apply_compactOpenIndicator`: uniqueness; a linear
  map with these values on indicators is the integral.
* `TauCeti.CompactOpensAddContent.integral_add_measure`,
  `TauCeti.CompactOpensAddContent.integral_smul_measure`: the integral is linear in `μ`.
* `TauCeti.CompactOpensAddContent.integral_comp_commSL`: naturality under a semilinear map
  `M → N` over a ring homomorphism `σ : A →+* B`, integrating against `σ ∘ μ`; in particular
  `TauCeti.CompactOpensAddContent.integral_comp_comm`, naturality under `A`-linear maps.
* `TauCeti.CompactOpensAddContent.integral_dirac`: integration against `δ_x` is evaluation at `x`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.2, pp. 28–29.
-/

public section

open Set TopologicalSpace LocallyConstant

namespace TauCeti.CompactOpensAddContent

variable {A X M : Type*} [TopologicalSpace X]

/-- The nonzero fibres in an expansion `F = ∑ 1_{K p} • p` of a test function are adapted to `F`:
`F` takes the value `p` on `K p`, and every point where `F` is nonzero lies in some `K p`. -/
private theorem adapted_of_sum_indicator {N : Type*} [AddCommMonoid N] {F : LocallyConstant X N}
    {s : Finset N} {K : N → CompactOpens X} (hfib : ∀ p ∈ s, (K p : Set X) = F ⁻¹' {p})
    (hsum : ⇑F = ∑ p ∈ s, (K p : Set X).indicator fun _ ↦ p) :
    (∀ p ∈ s, ∀ x ∈ K p, F x = p) ∧ ∀ x, F x ≠ 0 → ∃ p ∈ s, x ∈ K p := by
  refine ⟨fun p hp x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rwa [← SetLike.mem_coe, hfib p hp] at hx
  · -- A point outside every fibre contributes nothing to the expansion of `F`.
    by_contra! h
    refine hx ?_
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun p hp ↦ indicator_of_notMem (h p hp) _

section Semiring

variable [Semiring A] [AddCommMonoid M] [Module A M] (μ : CompactOpensAddContent A X)

open Classical in
/-- The value of `μ` on a set that is compact and open, and `0` for any other set. -/
private noncomputable def volume (S : Set X) : A :=
  if h : IsCompact S ∧ IsOpen S then μ ⟨⟨S, h.1⟩, h.2⟩ else 0

private theorem volume_coe (K : CompactOpens X) : volume μ (K : Set X) = μ K := by
  rw [volume, dite_eq_left ⟨K.isCompact, K.isOpen⟩]
  exact congrArg μ (CompactOpens.ext rfl)

private theorem volume_empty : volume μ (∅ : Set X) = 0 := by
  rw [← CompactOpens.coe_bot, volume_coe, apply_bot]

/-- Refining an expansion: if `f` takes the value `v i` on `K i`, and the pairwise disjoint compact
open sets `L j` cover the support of `f`, then `∑ μ(K i) • v i = ∑ μ(K i ∩ L j) • v i`. -/
private theorem sum_eq_sum_sum_inter {f : X → M} {ι κ : Type*} {s : Finset ι}
    {K : ι → CompactOpens X} {v : ι → M} (hv : ∀ i ∈ s, ∀ x ∈ K i, f x = v i) {t : Finset κ}
    {L : κ → CompactOpens X} (hL : (t : Set κ).PairwiseDisjoint fun j ↦ (L j : Set X))
    (hLf : ∀ x, f x ≠ 0 → ∃ j ∈ t, x ∈ L j) :
    ∑ i ∈ s, μ (K i) • v i = ∑ i ∈ s, ∑ j ∈ t, volume μ ((K i : Set X) ∩ L j) • v i := by
  classical
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases h0 : v i = 0
  · simp [h0]
  -- Since `f = v i ≠ 0` on `K i`, the sets `L j` cover `K i`, so `K i ∩ L j` is `K i` minus the
  -- other `L j'`: a compact set.
  have hcov (x : X) (hx : x ∈ K i) : ∃ j ∈ t, x ∈ L j := hLf x (by rwa [hv i hi x hx])
  have hc (j : κ) (hj : j ∈ t) : IsCompact ((K i : Set X) ∩ L j) := by
    have h : (K i : Set X) ∩ L j = (K i : Set X) \ ⋃ j' ∈ t.erase j, (L j' : Set X) := by
      ext x
      simp only [mem_inter_iff, mem_sdiff, mem_iUnion, Finset.mem_erase, SetLike.mem_coe,
        not_exists]
      refine ⟨fun ⟨hxK, hxL⟩ ↦ ⟨hxK, fun j' ⟨hj', hj't⟩ hxL' ↦
        Set.disjoint_left.1 (hL hj't hj hj') hxL' hxL⟩, fun ⟨hxK, hx⟩ ↦ ⟨hxK, ?_⟩⟩
      obtain ⟨j', hj't, hxL'⟩ := hcov x hxK
      by_cases hjj : j' = j
      · exact hjj ▸ hxL'
      · exact absurd hxL' (hx j' ⟨hjj, hj't⟩)
    rw [h]
    exact (K i).isCompact.diff (isOpen_biUnion fun j' _ ↦ (L j').isOpen)
  let P : κ → CompactOpens X := fun j ↦
    if hj : j ∈ t then ⟨⟨(K i : Set X) ∩ L j, hc j hj⟩, (K i).isOpen.inter (L j).isOpen⟩ else ⊥
  have hP (j : κ) (hj : j ∈ t) : (P j : Set X) = (K i : Set X) ∩ L j := by
    simp only [P, dite_eq_left hj]
    rfl
  have hdisj : (t : Set κ).PairwiseDisjoint fun j ↦ (P j : Set X) := fun j hj j' hj' hjj' ↦ by
    rw [Function.onFun, hP j hj, hP j' hj']
    exact (hL hj hj' hjj').mono inter_subset_right inter_subset_right
  have hsup : t.sup P = K i := by
    refine CompactOpens.ext (Set.ext fun x ↦ ?_)
    simp only [CompactOpens.coe_finsetSup, mem_iUnion, exists_prop]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [hP j hj] at hx
      exact hx.1
    · obtain ⟨j, hj, hxL⟩ := hcov x hx
      exact ⟨j, hj, by rw [hP j hj]; exact ⟨hx, hxL⟩⟩
  have hμ : μ (K i) = ∑ j ∈ t, μ (P j) := by rw [← μ.apply_finsetSup hdisj, hsup]
  rw [← Finset.sum_smul, hμ]
  exact congrArg (· • v i) (Finset.sum_congr rfl fun j hj ↦ by rw [← volume_coe, hP j hj])

/-- **Independence of the expansion.** Two finite families of pairwise disjoint compact open sets
adapted to the same function, each covering its support, give the same sum. -/
private theorem sum_eq_sum_of_adapted {f : X → M} {ι κ : Type*}
    {s : Finset ι} {K : ι → CompactOpens X} {v : ι → M}
    (hK : (s : Set ι).PairwiseDisjoint fun i ↦ (K i : Set X)) (hv : ∀ i ∈ s, ∀ x ∈ K i, f x = v i)
    (hKf : ∀ x, f x ≠ 0 → ∃ i ∈ s, x ∈ K i) {t : Finset κ} {L : κ → CompactOpens X} {w : κ → M}
    (hL : (t : Set κ).PairwiseDisjoint fun j ↦ (L j : Set X)) (hw : ∀ j ∈ t, ∀ x ∈ L j, f x = w j)
    (hLf : ∀ x, f x ≠ 0 → ∃ j ∈ t, x ∈ L j) :
    ∑ i ∈ s, μ (K i) • v i = ∑ j ∈ t, μ (L j) • w j := by
  rw [sum_eq_sum_sum_inter μ hv hL hLf, sum_eq_sum_sum_inter μ hw hK hKf, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inter_comm]
  -- On a nonempty overlap both values are the value of `f`; an empty overlap has volume `0`.
  by_cases h : ∃ x, x ∈ K i ∧ x ∈ L j
  · obtain ⟨x, hxK, hxL⟩ := h
    rw [← hv i hi x hxK, ← hw j hj x hxL]
  · have hempty : (L j : Set X) ∩ K i = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ h ⟨x, hx.2, hx.1⟩
    rw [hempty, volume_empty, zero_smul, zero_smul]

/-- The integral of a test function through its expansion by nonzero fibres; see
`TauCeti.CompactOpensAddContent.integralAux_eq_sum` for its value on any adapted family. -/
private noncomputable def integralAux (f : LocallyConstant X M) (hf : HasCompactSupport f) : M :=
  ∑ m ∈ (exists_pairwiseDisjoint_sum_indicator hf).choose,
    μ ((exists_pairwiseDisjoint_sum_indicator hf).choose_spec.choose m) • m

private theorem integralAux_eq_sum {f : LocallyConstant X M}
    (hf : HasCompactSupport f) {ι : Type*} {s : Finset ι} {K : ι → CompactOpens X} {v : ι → M}
    (hK : (s : Set ι).PairwiseDisjoint fun i ↦ (K i : Set X)) (hv : ∀ i ∈ s, ∀ x ∈ K i, f x = v i)
    (hKf : ∀ x, f x ≠ 0 → ∃ i ∈ s, x ∈ K i) :
    integralAux μ f hf = ∑ i ∈ s, μ (K i) • v i := by
  obtain ⟨-, hfib, hdisj, hsum⟩ :=
    (exists_pairwiseDisjoint_sum_indicator hf).choose_spec.choose_spec
  obtain ⟨hv', hcov⟩ := adapted_of_sum_indicator hfib hsum
  exact sum_eq_sum_of_adapted μ hdisj hv' hcov hK hv hKf

/-- **Naturality of the auxiliary integral.** Let `σ : A →+* B` and let `ν` be the `B`-valued
function `σ ∘ μ`. If `g = φ ∘ f` for a `σ`-semilinear map `φ`, then the integral of `g` against `ν`
is `φ` applied to the integral of `f` against `μ`. -/
private theorem integralAux_comp_left {B N : Type*} [Semiring B] [AddCommMonoid N] [Module B N]
    {σ : A →+* B} (ν : CompactOpensAddContent B X) (hν : ∀ K, ν K = σ (μ K)) (φ : M →ₛₗ[σ] N)
    {f : LocallyConstant X M} (hf : HasCompactSupport f) {g : LocallyConstant X N}
    (hg : HasCompactSupport g) (hfg : ∀ x, g x = φ (f x)) :
    integralAux ν g hg = φ (integralAux μ f hf) := by
  obtain ⟨s, K, -, hfib, hd, hsum⟩ := exists_pairwiseDisjoint_sum_indicator hf
  obtain ⟨hv, hcov⟩ := adapted_of_sum_indicator hfib hsum
  rw [integralAux_eq_sum μ hf hd hv hcov,
    integralAux_eq_sum ν hg hd (v := φ) (fun m hm x hx ↦ by rw [hfg, hv m hm x hx])
      fun x hx ↦ hcov x fun h ↦ hx (by rw [hfg, h, map_zero]), map_sum]
  simp only [map_smulₛₗ, hν]

end Semiring

section CommSemiring

variable [CommSemiring A] [AddCommMonoid M] [Module A M] (μ : CompactOpensAddContent A X)

private theorem integralAux_add {f g : LocallyConstant X M} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    integralAux μ (f + g) (hf.add hg) = integralAux μ f hf + integralAux μ g hg := by
  -- Expand the pair `x ↦ (f x, g x)` by its nonzero fibres: both functions are constant on them.
  let F : LocallyConstant X (M × M) :=
    ⟨fun x ↦ (f x, g x), f.isLocallyConstant.prodMk g.isLocallyConstant⟩
  have hF : HasCompactSupport F := hf.comp₂_left hg (m := Prod.mk) rfl
  have hFx (x : X) : F x = (f x, g x) := rfl
  obtain ⟨s, K, -, hfib, hd, hsum⟩ := exists_pairwiseDisjoint_sum_indicator hF
  obtain ⟨hv, hcov⟩ := adapted_of_sum_indicator hfib hsum
  have hv₁ (p : M × M) (hp : p ∈ s) (x : X) (hx : x ∈ K p) : f x = p.1 := by
    rw [← hv p hp x hx, hFx]
  have hv₂ (p : M × M) (hp : p ∈ s) (x : X) (hx : x ∈ K p) : g x = p.2 := by
    rw [← hv p hp x hx, hFx]
  have hF0 (x : X) (h : F x = 0) : f x = 0 ∧ g x = 0 := by rwa [hFx, Prod.mk_eq_zero] at h
  rw [integralAux_eq_sum μ hf hd hv₁ fun x hx ↦ hcov x fun h ↦ hx (hF0 x h).1,
    integralAux_eq_sum μ hg hd hv₂ fun x hx ↦ hcov x fun h ↦ hx (hF0 x h).2,
    integralAux_eq_sum μ (hf.add hg) hd (v := fun p ↦ p.1 + p.2)
      (fun p hp x hx ↦ by simp [hv₁ p hp x hx, hv₂ p hp x hx]) fun x hx ↦ hcov x fun h ↦ hx <| by
        simp [(hF0 x h).1, (hF0 x h).2]]
  simp only [smul_add, Finset.sum_add_distrib]

private theorem integralAux_smul (c : A) {f : LocallyConstant X M} (hf : HasCompactSupport f) :
    integralAux μ (c • f) (hf.smul_left (f := fun _ ↦ c)) = c • integralAux μ f hf := by
  rw [integralAux_comp_left μ μ (fun _ ↦ rfl) (c • LinearMap.id) hf (hf.smul_left (f := fun _ ↦ c))
    fun x ↦ by simp]
  simp

/-- **The integral** `∫ f dμ` of a locally constant function `f : X → M` with compact support
against an `A`-valued finitely additive function `μ` on compact open sets: the sum
`∑ μ(K_i) • m_i` over any finite expansion `f = ∑ 1_{K_i} • m_i` by indicators of compact open sets
(`TauCeti.CompactOpensAddContent.integral_eq_sum_smul_of_eq_sum_compactOpenIndicator`). For `M = A`
this is the scalar integral on `C_c^∞(X, A)`. -/
noncomputable def integral : compactlySupported A X M →ₗ[A] M where
  toFun f := integralAux μ f (mem_compactlySupported.1 f.property)
  map_add' _ _ := integralAux_add μ _ _
  map_smul' c _ := integralAux_smul μ c _

/-- **Independence of the expansion.** For any finite family of pairwise disjoint compact open sets
`K i` such that `f` takes the value `v i` on `K i` and vanishes off their union,
`∫ f dμ = ∑ μ(K i) • v i`. -/
theorem integral_eq_sum (f : compactlySupported A X M) {ι : Type*} {s : Finset ι}
    {K : ι → CompactOpens X} {v : ι → M}
    (hK : (s : Set ι).PairwiseDisjoint fun i ↦ (K i : Set X))
    (hv : ∀ i ∈ s, ∀ x ∈ K i, (f : LocallyConstant X M) x = v i)
    (hKf : ∀ x, (f : LocallyConstant X M) x ≠ 0 → ∃ i ∈ s, x ∈ K i) :
    μ.integral f = ∑ i ∈ s, μ (K i) • v i :=
  integralAux_eq_sum μ (mem_compactlySupported.1 f.property) hK hv hKf

/-- Every test function has an expansion by pairwise disjoint compact open sets adapted to it, as in
`TauCeti.CompactOpensAddContent.integral_eq_sum`: its nonzero fibres. -/
private theorem exists_adapted (f : compactlySupported A X M) :
    ∃ (s : Finset M) (K : M → CompactOpens X),
      (s : Set M).PairwiseDisjoint (fun p ↦ (K p : Set X)) ∧
      (∀ p ∈ s, ∀ x ∈ K p, (f : LocallyConstant X M) x = p) ∧
      ∀ x, (f : LocallyConstant X M) x ≠ 0 → ∃ p ∈ s, x ∈ K p := by
  obtain ⟨s, K, -, hfib, hd, hsum⟩ :=
    exists_pairwiseDisjoint_sum_indicator (mem_compactlySupported.1 f.property)
  exact ⟨s, K, hd, adapted_of_sum_indicator hfib hsum⟩

/-- The integral against the zero function vanishes. -/
@[simp]
theorem integral_zero_measure (f : compactlySupported A X M) :
    (0 : CompactOpensAddContent A X).integral f = 0 := by
  obtain ⟨s, K, hd, hv, hcov⟩ := exists_adapted f
  rw [integral_eq_sum _ f hd hv hcov]
  simp

/-- The integral of the indicator `1_K • m` of a compact open set is `μ(K) • m`. -/
@[simp]
theorem integral_compactOpenIndicator [T2Space X] (K : CompactOpens X) (m : M) :
    μ.integral ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ =
      μ K • m := by
  classical
  rw [integral_eq_sum μ _ (s := {()}) (K := fun _ ↦ K) (v := fun _ ↦ m) (by simp)
    (fun _ _ x hx ↦ compactOpenIndicator_of_mem hx m) fun x hx ↦ ⟨(), by simp, by_contra fun h ↦
      hx (compactOpenIndicator_of_notMem h m)⟩]
  simp

/-- An `A`-linear map on `C_c^∞(X, M)` sending each indicator `1_K • m` of a compact open set to
`μ(K) • m` sends any expansion `f = ∑ 1_{K_i} • m_i`, possibly overlapping, to
`∑ μ(K_i) • m_i`. -/
private theorem apply_eq_sum_smul_of_eq_sum_compactOpenIndicator [T2Space X]
    (L : compactlySupported A X M →ₗ[A] M)
    (hL : ∀ (K : CompactOpens X) (m : M),
      L ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ = μ K • m)
    (f : compactlySupported A X M) {ι : Type*} (s : Finset ι) (K : ι → CompactOpens X)
    (m : ι → M) (hf : (f : LocallyConstant X M) = ∑ i ∈ s, compactOpenIndicator (K i) (m i)) :
    L f = ∑ i ∈ s, μ (K i) • m i := by
  have : f = ∑ i ∈ s, ⟨compactOpenIndicator (K i) (m i),
      compactOpenIndicator_mem_compactlySupported (K i) (m i)⟩ :=
    Subtype.ext (by rw [hf, Submodule.coe_sum])
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hL (K i) (m i)

/-- **Expansions with overlaps.** If `f = ∑ 1_{K_i} • m_i` is a finite sum of indicators of compact
open sets, possibly overlapping, then `∫ f dμ = ∑ μ(K_i) • m_i`. -/
theorem integral_eq_sum_smul_of_eq_sum_compactOpenIndicator [T2Space X]
    (f : compactlySupported A X M) {ι : Type*} (s : Finset ι) (K : ι → CompactOpens X)
    (m : ι → M) (hf : (f : LocallyConstant X M) = ∑ i ∈ s, compactOpenIndicator (K i) (m i)) :
    μ.integral f = ∑ i ∈ s, μ (K i) • m i :=
  apply_eq_sum_smul_of_eq_sum_compactOpenIndicator μ μ.integral (integral_compactOpenIndicator μ)
    f s K m hf

/-- **Uniqueness.** An `A`-linear map on `C_c^∞(X, M)` sending each indicator `1_K • m` of a
compact open set to `μ(K) • m` is the integral against `μ`. -/
theorem eq_integral_of_apply_compactOpenIndicator [T2Space X]
    (L : compactlySupported A X M →ₗ[A] M)
    (hL : ∀ (K : CompactOpens X) (m : M),
      L ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ = μ K • m) :
    L = μ.integral := by
  ext f
  obtain ⟨s, K, hf⟩ := exists_eq_sum_compactOpenIndicator (mem_compactlySupported.1 f.property)
  rw [apply_eq_sum_smul_of_eq_sum_compactOpenIndicator μ L hL f s K id hf,
    integral_eq_sum_smul_of_eq_sum_compactOpenIndicator μ f s K id hf]

/-- **Additivity in the function**: `∫ f d(μ + ν) = ∫ f dμ + ∫ f dν`. -/
@[simp]
theorem integral_add_measure (ν : CompactOpensAddContent A X) (f : compactlySupported A X M) :
    (μ + ν).integral f = μ.integral f + ν.integral f := by
  obtain ⟨s, K, hd, hv, hcov⟩ := exists_adapted f
  rw [integral_eq_sum _ f hd hv hcov, integral_eq_sum μ f hd hv hcov,
    integral_eq_sum ν f hd hv hcov, ← Finset.sum_add_distrib]
  simp only [add_apply, add_smul]

/-- **Integrals against a rescaled function**: `∫ f d(cμ) = c ∫ f dμ`. -/
@[simp]
theorem integral_smul_measure (c : A) (f : compactlySupported A X M) :
    (c • μ).integral f = c • μ.integral f := by
  obtain ⟨s, K, hd, hv, hcov⟩ := exists_adapted f
  rw [integral_eq_sum _ f hd hv hcov, integral_eq_sum μ f hd hv hcov, Finset.smul_sum]
  simp only [smul_apply, smul_assoc]

/-- **Semilinear naturality.** For a ring homomorphism `σ : A →+* B` and a `σ`-semilinear map
`φ : M → N`, integrating `φ ∘ f` against the `B`-valued function `σ ∘ μ` gives `φ (∫ f dμ)`. -/
@[simp]
theorem integral_comp_commSL {B N : Type*} [CommSemiring B] [AddCommMonoid N] [Module B N]
    (σ : A →+* B) (φ : M →ₛₗ[σ] N) (f : compactlySupported A X M) :
    (μ.map (σ : A →+ B)).integral (compactlySupported.map φ f) = φ (μ.integral f) :=
  integralAux_comp_left μ _ (map_apply μ _) φ (mem_compactlySupported.1 f.property)
    (mem_compactlySupported.1 (compactlySupported.map φ f).property)
    (compactlySupported.map_apply φ f)

/-- **Naturality.** Integration commutes with `A`-linear maps `φ : M → N`. -/
@[simp]
theorem integral_comp_comm {N : Type*} [AddCommMonoid N] [Module A N] (φ : M →ₗ[A] N)
    (f : compactlySupported A X M) :
    μ.integral (compactlySupported.map φ f) = φ (μ.integral f) := by
  simpa only [RingHom.toAddMonoidHom_id, map_id] using
    integral_comp_commSL μ (RingHom.id A) φ f

variable (A M) in
/-- **Integration against a Dirac function is evaluation**: `∫ f dδ_x = f(x)`. -/
@[simp]
theorem integral_dirac (x : X) :
    (dirac A x).integral = compactlySupported.evalₗ A M x := by
  ext f
  obtain ⟨s, K, hd, hv, hcov⟩ := exists_adapted f
  rw [integral_eq_sum _ f hd hv hcov, compactlySupported.evalₗ_apply]
  by_cases hf : (f : LocallyConstant X M) x = 0
  · -- Every term vanishes: either `x ∉ K p`, or `x ∈ K p` and `p = f x = 0`.
    rw [hf]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases hx : x ∈ K p
    · rw [← hv p hp x hx, hf, smul_zero]
    · rw [dirac_apply_of_notMem hx, zero_smul]
  · -- Only the set `K p` containing `x` contributes, with value `p = f x`.
    obtain ⟨p, hp, hx⟩ := hcov x hf
    rw [Finset.sum_eq_single_of_mem p hp fun q hq hqp ↦ ?_, dirac_apply_of_mem hx, one_smul,
      hv p hp x hx]
    rw [dirac_apply_of_notMem fun hxq ↦ hqp (hd.elim_set hq hp x hxq hx), zero_smul]

end CommSemiring

end TauCeti.CompactOpensAddContent
