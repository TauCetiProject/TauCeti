/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Analysis.Polynomial.SymmetricPower
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Topology.Sym.Family
import TauCeti.Data.Fin.Sum

/-!
# A charted-space structure on a symmetric power

If a Hausdorff space `α` is charted by a proper algebraically closed normed field `K` — the case of
interest being a Riemann surface, charted by `ℂ` — then its `n`-th symmetric power `Sym α n` is
charted by `Fin n → K`. This is the local-coordinate part of the manifold structure on the
symmetric power of a Riemann surface used by Ozsváth--Szabó
([arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1).

The chart at an unordered tuple `s` is assembled from three inputs, each already available:

* in a Hausdorff space the distinct points `z₁, …, z_k` of `s` have pairwise disjoint open
  neighbourhoods `V₁, …, V_k` inside prescribed ones — here, inside the coordinate patches
  `(chartAt K z_j).source` — and `s` is the concatenation of unordered tuples of points of the
  `V_j`, with multiplicities `n₁, …, n_k` as the degrees
  (`Finset.exists_mem_range_sumSubtype_of_t2`);
* that concatenation is an open embedding
  `Sym^{n₁}(V₁) × ⋯ × Sym^{n_k}(V_k) ↪ Sym α n` (`Sym.isOpenEmbedding_sumSubtype`);
* each factor is an open subspace of affine space, charted by the elementary symmetric functions
  of its points read in the ambient coordinate
  (`Sym.isOpenEmbedding_coeffEquiv_comp_map`), and the factors regroup into `Fin n → K`
  because the multiplicities add up to `n` (`TauCeti.piSigmaConstHomeomorph`).

The charts so obtained depend on choices — of the separating neighbourhoods, and of the regrouping
bijection — so the atlas below is a choice of one chart per point, exactly as much as a charted
structure asks for. Over `ℂ`, the transition between any two of the explicit charts is analytic
(`TauCeti.contDiffOn_symOpenPartialHomeomorph_trans` in
`TauCeti/Geometry/Manifold/SymmetricPower/Transition.lean`), so that the symmetric power of a
complex curve is a complex analytic manifold for this charted structure
(`TauCeti.isManifold_symChartedSpace` in `TauCeti/Geometry/Manifold/SymmetricPower/Manifold.lean`).
`TauCeti/Geometry/Manifold/SymmetricPower/TotallyReal.lean` proves the tangent-space criterion
for products of locally parametrized immersed curves, which applies to these tori once their
attaching curves are locally parametrized.

## Main declarations

* `TauCeti.symOpenPartialHomeomorph`: an explicit elementary-symmetric chart built from a disjoint
  family of coordinate patches.
* `TauCeti.exists_symOpenPartialHomeomorph`: every unordered tuple lies in the source of a partial
  homeomorphism from `Sym α n` to `Fin n → K`.
* `TauCeti.symChartAt`: a chosen elementary-symmetric chart around each unordered tuple.
* `TauCeti.symChartedSpace`: a charted-space structure on `Sym α n` over `Fin n → K`.
* `TauCeti.symChartedSpace_chartAt` and `TauCeti.symChartedSpace_atlas`: its preferred charts and
  atlas.
* `TauCeti.mem_iff_pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_zero`,
  `TauCeti.mem_iff_sum_smul_proj_symOpenPartialHomeomorph_eq_neg_pow` and
  `TauCeti.exists_continuousLinearMap_ne_zero_mem_iff_symChartAt`: the unordered tuples
  through a fixed point `z` are cut out by one affine equation, with nonzero linear part, in every
  chart that they meet. For a basepoint `z` of a Heegaard surface this is the divisor
  `V_z = {z} × Sym^{g-1}(Σ)` of Ozsváth--Szabó, which is therefore an affine hyperplane in
  elementary symmetric coordinates; its topology is in `TauCeti/Topology/Sym/Cons.lean`.
-/

public section

open Topology

namespace TauCeti

variable {K : Type*} [NormedField K] [IsAlgClosed K] [ProperSpace K]
variable {α : Type*}

section SymOpenPartialHomeomorph

variable [TopologicalSpace α] {n : ℕ}

/-- The elementary-symmetric partial homeomorphism obtained from a disjoint family `V` of
coordinate patches `φ` and an explicit regrouping `e` of their degrees. Its source is
`Set.range (Sym.sumSubtype V m hm)`, and on a concatenated tuple it applies `φ i` to the points in
the `i`-th patch, takes their elementary-symmetric coefficients, and regroups those coefficient
vectors along `e`. The argument `hp` only supplies the nonempty domain needed for the junk value
of the inverse constructed by `IsOpenEmbedding.toOpenPartialHomeomorph`. -/
noncomputable def symOpenPartialHomeomorph {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) :
    OpenPartialHomeomorph (Sym α n) (Fin n → K) :=
  letI := hp
  let hΦ : IsOpenEmbedding (Sym.sumSubtype V m hm) :=
    Sym.isOpenEmbedding_sumSubtype hVo hVdisj hm
  let hφ : ∀ i, IsOpenEmbedding fun x : ↥(V i) => φ i (x : α) :=
    fun i => (φ i).isOpenEmbedding_comp (hVo i).isOpenEmbedding_subtypeVal
      (by simpa using hVsub i)
  let hΘ : IsOpenEmbedding (Pi.map fun i => fun t : Sym ↥(V i) (m i) =>
      Sym.coeffEquiv K (m i)
        (Sym.map (fun x : ↥(V i) => φ i (x : α)) t)) :=
    IsOpenEmbedding.piMap fun i => Sym.isOpenEmbedding_coeffEquiv_comp_map (hφ i)
  let hΨ := (piSigmaConstHomeomorph K e).isOpenEmbedding.comp hΘ
  (hΦ.toOpenPartialHomeomorph _).symm.trans (hΨ.toOpenPartialHomeomorph _)

/-- The source of an elementary-symmetric chart is exactly the range of the family
concatenation used to construct it. -/
@[simp]
theorem symOpenPartialHomeomorph_source {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) :
    (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source =
      Set.range (Sym.sumSubtype V m hm) := by
  rw [symOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]

/-- An elementary-symmetric chart evaluates a concatenated tuple by taking the coefficient vector
in each coordinate patch and regrouping those vectors along `e`. -/
@[simp]
theorem symOpenPartialHomeomorph_apply {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) (p : ∀ i, Sym ↥(V i) (m i)) :
    symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp (Sym.sumSubtype V m hm p) =
      piSigmaConstHomeomorph K e (fun i =>
        Sym.coeffEquiv K (m i) (Sym.map (fun x : ↥(V i) => φ i (x : α)) (p i))) := by
  rw [symOpenPartialHomeomorph, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- The coordinate of an elementary-symmetric chart at the position `e ⟨i, k⟩` of a concatenated
tuple is the `k`-th elementary-symmetric coefficient of its `i`-th part, read in `φ i`. -/
theorem symOpenPartialHomeomorph_sumSubtype_apply_sigma {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) (p : ∀ i, Sym ↥(V i) (m i)) (i : ι)
    (k : Fin (m i)) :
    symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp (Sym.sumSubtype V m hm p) (e ⟨i, k⟩) =
      Sym.coeffEquiv K (m i) (Sym.map (fun x : ↥(V i) => φ i (x : α)) (p i)) k := by
  rw [symOpenPartialHomeomorph_apply, piSigmaConstHomeomorph_apply, e.symm_apply_apply]

/-- The inverse elementary-symmetric chart sends the regrouped coefficient vectors back to the
corresponding concatenated tuple. -/
@[simp]
theorem symOpenPartialHomeomorph_symm_apply {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) (p : ∀ i, Sym ↥(V i) (m i)) :
    (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).symm
        (piSigmaConstHomeomorph K e (fun i =>
          Sym.coeffEquiv K (m i) (Sym.map (fun x : ↥(V i) => φ i (x : α)) (p i)))) =
      Sym.sumSubtype V m hm p := by
  rw [← symOpenPartialHomeomorph_apply φ V m hm hVo hVsub hVdisj e hp p]
  apply OpenPartialHomeomorph.left_inv
  rw [symOpenPartialHomeomorph_source]
  exact Set.mem_range_self p

end SymOpenPartialHomeomorph

variable [TopologicalSpace α] [ChartedSpace K α] {n : ℕ} in
/-- In the elementary-symmetric chart with one block per point of a tuple `p`, built from disjoint
coordinate patches `V i` of the charts `φᵢ` of `α` at the points `p i`, a tuple `w` with `w i ∈ V i`
lies in the source and is read as its negated coordinates `(φᵢ(wᵢ))ᵢ`. -/
theorem ofFn_mem_source_and_symOpenPartialHomeomorph_ofFn_eq {p : Fin n → α}
    {V : Fin n → Set α} (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (chartAt K (p i)).source) (hVdisj : Pairwise (Function.onFun Disjoint V))
    (hm : ∑ _i : Fin n, 1 = n) (hq : Nonempty (∀ i, Sym ↥(V i) 1)) {w : Fin n → α}
    (hw : ∀ i, w i ∈ V i) :
    Sym.ofFn w ∈ (symOpenPartialHomeomorph (fun i => chartAt K (p i)) V (fun _ => 1) hm hVo
        hVsub hVdisj (Equiv.sigmaUnique (Fin n) fun _ => Fin 1) hq).source ∧
      symOpenPartialHomeomorph (fun i => chartAt K (p i)) V (fun _ => 1) hm hVo hVsub hVdisj
        (Equiv.sigmaUnique (Fin n) fun _ => Fin 1) hq (Sym.ofFn w) =
        -fun j => chartAt K (p j) (w j) := by
  have hsum : Sym.ofFn w =
      Sym.sumSubtype V (fun _ => 1) hm fun i => Sym.ofFn fun _ => ⟨w i, hw i⟩ := by
    rw [Sym.sumSubtype_ofFn hm (Equiv.sigmaUnique (Fin n) fun _ => Fin 1)]
    simp [Equiv.sigmaUnique_symm_apply]
  rw [hsum, symOpenPartialHomeomorph_source, symOpenPartialHomeomorph_apply]
  refine ⟨Set.mem_range_self _, funext fun j => ?_⟩
  rw [piSigmaConstHomeomorph_apply, Equiv.sigmaUnique_symm_apply]
  exact Sym.coeffEquiv_one_apply (by simp [Sym.map_ofFn])

variable [TopologicalSpace α] [ChartedSpace K α] {n : ℕ} in
/-- Near a tuple `p` of points in disjoint coordinate patches `V i`, the elementary-symmetric chart
with one block per point reads the tuple `w` as its negated coordinates `(φᵢ(wᵢ))ᵢ`, where `φᵢ` is
the chart of `α` at `p i`. -/
theorem eventually_mem_source_symOpenPartialHomeomorph_ofFn {p : Fin n → α}
    {V : Fin n → Set α} (hVo : ∀ i, IsOpen (V i)) (hpV : ∀ i, p i ∈ V i)
    (hVsub : ∀ i, V i ⊆ (chartAt K (p i)).source) (hVdisj : Pairwise (Function.onFun Disjoint V))
    (hm : ∑ _i : Fin n, 1 = n) (hq : Nonempty (∀ i, Sym ↥(V i) 1)) :
    ∀ᶠ w in 𝓝 p,
      Sym.ofFn w ∈ (symOpenPartialHomeomorph (fun i => chartAt K (p i)) V (fun _ => 1) hm hVo
        hVsub hVdisj (Equiv.sigmaUnique (Fin n) fun _ => Fin 1) hq).source ∧
      symOpenPartialHomeomorph (fun i => chartAt K (p i)) V (fun _ => 1) hm hVo hVsub hVdisj
        (Equiv.sigmaUnique (Fin n) fun _ => Fin 1) hq (Sym.ofFn w) =
        -fun j => chartAt K (p j) (w j) := by
  filter_upwards [isOpen_set_pi Set.finite_univ (fun i _ => hVo i) |>.mem_nhds
    fun i _ => hpV i] with w hw
  exact ofFn_mem_source_and_symOpenPartialHomeomorph_ofFn_eq hVo hVsub hVdisj hm hq
    fun i => hw i trivial

section BasepointDivisor

variable [TopologicalSpace α] {n : ℕ}

/-- The target of an elementary-symmetric chart is the range of its coefficient-coordinate map. -/
@[simp]
theorem symOpenPartialHomeomorph_target {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) :
    (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).target =
      Set.range fun p : ∀ i, Sym ↥(V i) (m i) =>
        piSigmaConstHomeomorph K e (fun i =>
          Sym.coeffEquiv K (m i) (Sym.map (fun x : ↥(V i) => φ i (x : α)) (p i))) := by
  rw [symOpenPartialHomeomorph, OpenPartialHomeomorph.trans_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]
  rfl

/-- **The unordered tuples through a point satisfy one affine equation in an elementary-symmetric
chart.** If `z` lies in the `j`-th coordinate patch `V j`, a tuple `s` of the source of the chart
contains `z` exactly when the monic polynomial whose lower coefficients are the `j`-th block of
coordinates of `s` vanishes at `φ j z`. -/
theorem mem_iff_pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_zero {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) {j : ι} {z : α} (hz : z ∈ V j) {s : Sym α n}
    (hs : s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source) :
    s ∈ Sym.basepointDivisor z ↔ φ j z ^ m j + ∑ k : Fin (m j),
      symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s (e ⟨j, k⟩) * φ j z ^ (k : ℕ) =
        0 := by
  rw [symOpenPartialHomeomorph_source] at hs
  obtain ⟨p, rfl⟩ := hs
  -- the coordinates of the `j`-th block are the elementary-symmetric coordinates of the `j`-th part
  simp only [symOpenPartialHomeomorph_sumSubtype_apply_sigma, Sym.mem_basepointDivisor]
  rw [← Sym.mem_iff_pow_add_sum_coeffEquiv_mul_pow_eq_zero,
    Sym.mem_sumSubtype_iff (fun i hij hz' => Set.disjoint_left.1 (hVdisj hij) hz' hz) hz,
    Sym.mem_basepointDivisor, _root_.Sym.mem_map]
  refine ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨x, hx, hxz⟩
  obtain rfl : x = ⟨z, hz⟩ := Subtype.ext ((φ j).injOn (hVsub j x.property) (hVsub j hz) hxz)
  exact hx

/-- **The divisor equation of an elementary-symmetric chart is a product of differences.** On a
tuple `s` of the source of the chart, the monic polynomial whose lower coefficients are the `j`-th
block of coordinates of `s`, evaluated at `a`, is the product of the differences between `a` and
the coordinates, in the patch chart `φ j`, of the points of `s` lying in the `j`-th patch `V j`. -/
theorem pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_prod {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) (j : ι) (a : K) [∀ i, DecidablePred (· ∈ V i)]
    {s : Sym α n} (hs : s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source) :
    a ^ m j + ∑ k : Fin (m j),
        symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s (e ⟨j, k⟩) * a ^ (k : ℕ) =
      (((s : Multiset α).filter (· ∈ V j)).map fun x => a - φ j x).prod := by
  rw [symOpenPartialHomeomorph_source] at hs
  obtain ⟨p, rfl⟩ := hs
  simp only [symOpenPartialHomeomorph_sumSubtype_apply_sigma]
  rw [← TauCeti.Polynomial.eval_monicOfCoeff, ← Sym.toMonic_eq_monicOfCoeff_coeffEquiv,
    Sym.eval_toMonic, Sym.filter_mem_sumSubtype hVdisj, Sym.coe_map]
  simp [Multiset.map_map]

/-- **The affine equation of the unordered tuples through a point, with its linear part.** If `z`
lies in the `j`-th coordinate patch `V j`, a tuple `s` of the source of the chart contains `z`
exactly when the continuous linear functional weighting the `j`-th block of coordinates by the
powers of `φ j z` takes the value `-φ j z ^ m j` at `s`. -/
theorem mem_iff_sum_smul_proj_symOpenPartialHomeomorph_eq_neg_pow {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) {j : ι} {z : α} (hz : z ∈ V j) {s : Sym α n}
    (hs : s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source) :
    s ∈ Sym.basepointDivisor z ↔
      (∑ k : Fin (m j), φ j z ^ (k : ℕ) • ContinuousLinearMap.proj (e ⟨j, k⟩) :
        (Fin n → K) →L[K] K) (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s) =
        -φ j z ^ m j := by
  rw [mem_iff_pow_add_sum_symOpenPartialHomeomorph_mul_pow_eq_zero φ V m hm hVo hVsub hVdisj e hp
    hz hs, add_comm, add_eq_zero_iff_eq_neg]
  simp [mul_comm]

/-- **The unordered tuples through a point form an affine hyperplane in every elementary-symmetric
chart that they meet.** If some tuple of the source of the chart contains `z`, then there are a
nonzero continuous linear functional `ℓ` and a scalar `b` such that a tuple of the source contains
`z` exactly when its coordinates satisfy `ℓ = b`. -/
theorem exists_continuousLinearMap_ne_zero_mem_iff_symOpenPartialHomeomorph {ι : Type*}
    [Fintype ι] (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) {z : α}
    (hz : ∃ s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source,
      s ∈ Sym.basepointDivisor z) :
    ∃ (ℓ : (Fin n → K) →L[K] K) (b : K), ℓ ≠ 0 ∧
      ∀ s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source,
        s ∈ Sym.basepointDivisor z ↔
          ℓ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s) = b := by
  obtain ⟨s₀, hs₀, hzs₀⟩ := hz
  obtain ⟨j, hj⟩ : ∃ j, z ∈ V j := by
    rw [symOpenPartialHomeomorph_source] at hs₀
    obtain ⟨p, rfl⟩ := hs₀
    exact Sym.exists_mem_of_mem_sumSubtype (Sym.mem_basepointDivisor.1 hzs₀)
  -- the equation is `φ j z ^ m j + ℓ c = 0`, where `ℓ` weights the `j`-th block of coordinates
  -- by the powers of `φ j z`
  let ℓ : (Fin n → K) →L[K] K :=
    ∑ k : Fin (m j), φ j z ^ (k : ℕ) • ContinuousLinearMap.proj (e ⟨j, k⟩)
  have hℓ (c : Fin n → K) : ℓ c = ∑ k : Fin (m j), c (e ⟨j, k⟩) * φ j z ^ (k : ℕ) := by
    simp [ℓ, mul_comm]
  have hiff : ∀ s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source,
      s ∈ Sym.basepointDivisor z ↔
        ℓ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s) = -φ j z ^ m j :=
    fun _ hs => mem_iff_sum_smul_proj_symOpenPartialHomeomorph_eq_neg_pow φ V m hm hVo hVsub
      hVdisj e hp hj hs
  refine ⟨ℓ, -φ j z ^ m j, fun hℓ0 => ?_, hiff⟩
  -- the block of `z` is nonempty, and `ℓ` takes the value `1` on its constant coordinate
  have hpos : 0 < m j := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := (hiff s₀ hs₀).1 hzs₀
    rw [hℓ0, h0] at h
    simp at h
  have hone : ℓ (Pi.single (e ⟨j, ⟨0, hpos⟩⟩) 1) = 1 := by
    rw [hℓ, Finset.sum_eq_single ⟨0, hpos⟩]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [hℓ0] at hone
  exact zero_ne_one hone

end BasepointDivisor

section SymChartSupport

variable {n : ℕ}

/-- The distinct points of an unordered tuple, used as the index of its coordinate patches. -/
noncomputable def symChartSupport (s : Sym α n) : Finset α :=
  letI := Classical.decEq α
  (s : Multiset α).toFinset

open scoped Classical in
/-- The support of an unordered tuple consists exactly of the points that occur in it. -/
@[simp]
theorem mem_symChartSupport {a : α} {s : Sym α n} : a ∈ symChartSupport s ↔ a ∈ s := by
  simp [symChartSupport, _root_.Sym.mem_coe]

end SymChartSupport

section SymChartedSpace

variable [TopologicalSpace α] [T2Space α] [ChartedSpace K α] {n : ℕ}

open scoped Classical in
/-- **Every unordered tuple of points of a Hausdorff charted space has a chart around it.** The
chart is the elementary symmetric coordinates of the points of the tuple, taken in disjoint
coordinate patches of `α` around its distinct points and regrouped into a single `n`-tuple of
scalars. -/
theorem exists_symOpenPartialHomeomorph (s : Sym α n) :
    ∃ chart : OpenPartialHomeomorph (Sym α n) (Fin n → K), s ∈ chart.source ∧
      ∃ (V : ↥(symChartSupport s) → Set α)
        (m : ↥(symChartSupport s) → ℕ) (hm : ∑ i, m i = n)
        (hVo : ∀ i, IsOpen (V i))
        (hVsub : ∀ i, V i ⊆ (chartAt K (i : α)).source)
        (hVdisj : Pairwise (Function.onFun Disjoint V))
        (e : (Σ i, Fin (m i)) ≃ Fin n) (hp : Nonempty (∀ i, Sym ↥(V i) (m i))),
        chart = symOpenPartialHomeomorph
          (fun i : ↥(symChartSupport s) => chartAt K (i : α))
          V m hm hVo hVsub hVdisj e hp := by
  rw [symChartSupport]
  obtain ⟨V, hVo, -, hVsub, hVdisj, hparts⟩ :=
    (s : Multiset α).toFinset.exists_mem_range_sumSubtype_of_t2
      (fun a => (chartAt K a).source)
      (fun a _ => (chartAt K a).open_source) fun a _ => mem_chart_source K a
  obtain ⟨hm, hmem⟩ := hparts s fun a ha =>
    Multiset.mem_toFinset.2 (_root_.Sym.mem_coe.2 ha)
  set m : ↥(s : Multiset α).toFinset → ℕ :=
    fun i => Multiset.count (i : α) (s : Multiset α)
  let e : (Σ i, Fin (m i)) ≃ Fin n := (nonempty_sigmaFinEquiv hm).some
  let hp : Nonempty (∀ i, Sym ↥(V i) (m i)) := ⟨hmem.choose⟩
  refine ⟨symOpenPartialHomeomorph
      (fun i : ↥(s : Multiset α).toFinset => chartAt K (i : α))
      V m hm hVo hVsub hVdisj e hp,
    ?_, V, m, hm, hVo, hVsub, hVdisj, e, hp, rfl⟩
  rw [symOpenPartialHomeomorph_source]
  exact hmem

/-- A chosen elementary-symmetric chart around an unordered tuple. -/
noncomputable def symChartAt (s : Sym α n) :
    OpenPartialHomeomorph (Sym α n) (Fin n → K) :=
  (exists_symOpenPartialHomeomorph (K := K) s).choose

/-- The tuple lies in the source of its chosen elementary-symmetric chart. -/
@[simp]
theorem mem_symChartAt_source (s : Sym α n) : s ∈ (symChartAt (K := K) s).source :=
  (exists_symOpenPartialHomeomorph (K := K) s).choose_spec.1

/-- The chosen chart is one of the explicit elementary-symmetric charts constructed from disjoint
coordinate patches around the tuple's distinct points. -/
theorem symChartAt_spec (s : Sym α n) :
    ∃ (V : ↥(symChartSupport s) → Set α)
      (m : ↥(symChartSupport s) → ℕ) (hm : ∑ i, m i = n)
      (hVo : ∀ i, IsOpen (V i))
      (hVsub : ∀ i, V i ⊆ (chartAt K (i : α)).source)
      (hVdisj : Pairwise (Function.onFun Disjoint V))
      (e : (Σ i, Fin (m i)) ≃ Fin n) (hp : Nonempty (∀ i, Sym ↥(V i) (m i))),
      symChartAt (K := K) s =
        symOpenPartialHomeomorph
          (fun i : ↥(symChartSupport s) => chartAt K (i : α))
          V m hm hVo hVsub hVdisj e hp :=
  (exists_symOpenPartialHomeomorph (K := K) s).choose_spec.2

/-- **The symmetric power of a Hausdorff space charted by `K` is charted by `Fin n → K`.** This
constructs only the `ChartedSpace` structure. Reading it as a topological-manifold result also
requires suitable countability hypotheses, which are not assumed here; the Hausdorff instance is
already supplied by `Sym.instT2Space`.

Deliberately not an instance: when `α := K`, a later canonical single-chart structure built from
`Sym.coeffHomeomorph` would have the same instance key. -/
@[instance_reducible]
noncomputable def symChartedSpace : ChartedSpace (Fin n → K) (Sym α n) where
  atlas := Set.range (symChartAt (K := K))
  chartAt := symChartAt (K := K)
  mem_chart_source := mem_symChartAt_source
  chart_mem_atlas s := ⟨s, rfl⟩

/-- The preferred chart of `symChartedSpace` is the chosen elementary-symmetric chart. -/
@[simp]
theorem symChartedSpace_chartAt (s : Sym α n) :
    @chartAt (Fin n → K) _ (Sym α n) _ (symChartedSpace (K := K)) s = symChartAt (K := K) s :=
  (rfl)

/-- The atlas of `symChartedSpace` consists of the chosen elementary-symmetric chart at every
unordered tuple. -/
@[simp]
theorem symChartedSpace_atlas :
    @atlas (Fin n → K) _ (Sym α n) _ (symChartedSpace (K := K)) =
      Set.range (symChartAt (K := K)) :=
  (rfl)

/-- **The unordered tuples through a point form an affine hyperplane in every chart of
`TauCeti.symChartedSpace` that they meet.** If some tuple of the source of the chosen chart at `t`
contains `z`, then there are a nonzero continuous linear functional `ℓ` and a scalar `b` such that
a tuple of that source contains `z` exactly when its coordinates satisfy `ℓ = b`. -/
theorem exists_continuousLinearMap_ne_zero_mem_iff_symChartAt (z : α) (t : Sym α n)
    (hz : ∃ s ∈ (symChartAt (K := K) t).source, s ∈ Sym.basepointDivisor z) :
    ∃ (ℓ : (Fin n → K) →L[K] K) (b : K), ℓ ≠ 0 ∧
      ∀ s ∈ (symChartAt (K := K) t).source,
        s ∈ Sym.basepointDivisor z ↔ ℓ (symChartAt (K := K) t s) = b := by
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, e, hp, h⟩ := symChartAt_spec (K := K) t
  rw [h] at hz ⊢
  exact exists_continuousLinearMap_ne_zero_mem_iff_symOpenPartialHomeomorph _ V m hm hVo hVsub
    hVdisj e hp hz

/-- Applying the construction with `α := K` charts the symmetric power of the model space by
affine `n`-space. This is the local model used for `Sym^g(Σ)`. -/
noncomputable example : ChartedSpace (Fin n → K) (Sym K n) := symChartedSpace

end SymChartedSpace

end TauCeti
