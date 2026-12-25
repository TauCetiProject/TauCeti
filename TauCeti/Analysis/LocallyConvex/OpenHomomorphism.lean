/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Open homomorphisms onto quotients of spaces of countable dimension

Let `H` be a real vector space of countable dimension with a topology for which every seminorm is
continuous, for instance its finest locally convex topology, and let `q : H → A` be an open
homomorphism onto a topological group. This file gives a criterion for a homomorphism `f : G → A`
from a topological group, not necessarily commutative, to be open: it is enough that for every
`h ∈ H` the line `c ↦ q (c h)` lifts along `f` to a path `ψ : ℝ → G`, continuous at `0`, with
`ψ 0 = 1` (`MonoidHom.isOpenMap_of_forall_exists_path`). No finite-dimensionality of `H` is assumed,
and the lifts of different lines need not be compatible with each other.

Let `b₀, b₁, …` be a basis of `H`, and let `U` be a neighbourhood of `1` in `G`. Choose
neighbourhoods `W 0 ⊆ U` and `W (n + 1) * W (n + 1) ⊆ W n` of `1`, so that
`W 1 * W 2 * ⋯ * W n ⊆ U` for every `n`. The lift `ψₙ` of the line through `bₙ` satisfies
`ψₙ c ∈ W (n + 1)` for `|c| < εₙ`. So every `x = ∑ₙ cₙ bₙ` with `|cₙ| < εₙ` for all `n` satisfies
`q x = f (ψ₀ c₀ * ψ₁ c₁ * ⋯) ∈ f U`, and these `x` contain the open unit ball of the seminorm
`x ↦ ∑ₙ |cₙ| / εₙ`.

## Main results

* `Seminorm.exists_forall_mul_abs_repr_le`: seminorms bounding the coordinates of a basis with
  prescribed weights.
* `MonoidHom.isOpenMap_of_forall_exists_path`: the criterion for openness.
-/

public section

open Filter Topology Set

/-- For a basis `b` of a real vector space, of any cardinality, and weights `w i ≥ 0`, there is a
seminorm `p` which bounds each weighted coordinate: `w i * |b.repr x i| ≤ p x`. -/
theorem Seminorm.exists_forall_mul_abs_repr_le {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    (b : Module.Basis ι ℝ H) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ p : Seminorm ℝ H, ∀ x i, w i * |b.repr x i| ≤ p x := by
  have hsum (x : H) : Summable fun i ↦ w i * |b.repr x i| :=
    summable_of_hasFiniteSupport ((b.repr x).hasFiniteSupport.subset fun i hi h ↦ hi (by simp [h]))
  refine ⟨Seminorm.of (fun x ↦ ∑' i, w i * |b.repr x i|) (fun x y ↦ ?_) fun a x ↦ ?_,
    fun x i ↦ (hsum x).le_tsum i fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _)⟩
  · rw [← (hsum x).tsum_add (hsum y)]
    refine (hsum (x + y)).tsum_le_tsum (fun i ↦ ?_) ((hsum x).add (hsum y))
    rw [map_add, add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw i)
  · rw [Real.norm_eq_abs, ← tsum_mul_left]
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, mul_left_comm]

/-- The induction step of `MonoidHom.isOpenMap_of_forall_exists_path`. Let `W n` be subsets of `G`
containing `1` with `W (n + 1) * W (n + 1) ⊆ W n`, let `b` be a basis whose indices are numbered by
`e`, and let `ψ i` lift the line through `b i`, with `ψ i c ∈ W (e i + 1)` for `|c| < ε i`. If all
coordinates of `x` satisfy `|b.repr x i| < ε i`, and only those with `n ≤ e i < n + m` are nonzero,
then `q x` lifts to `W n`. -/
private theorem MonoidHom.exists_mem_and_eq_ofAdd_of_forall_abs_repr_lt {G A H ι : Type*} [Group G]
    [AddCommGroup A] [AddCommGroup H] [Module ℝ H] {f : G →* Multiplicative A} {q : H →+ A}
    {W : ℕ → Set G} (hW₁ : ∀ n, 1 ∈ W n) (hW : ∀ n, ∀ g ∈ W (n + 1), ∀ g' ∈ W (n + 1), g * g' ∈ W n)
    (b : Module.Basis ι ℝ H) {e : ι → ℕ} (he : Function.Injective e) {ψ : ι → ℝ → G}
    (hψf : ∀ i c, f (ψ i c) = Multiplicative.ofAdd (q (c • b i))) {ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hεW : ∀ i c, |c| < ε i → ψ i c ∈ W (e i + 1)) (m n : ℕ) (x : H)
    (hx : ∀ i, |b.repr x i| < ε i) (hxm : ∀ i, b.repr x i ≠ 0 → n ≤ e i ∧ e i < n + m) :
    ∃ g ∈ W n, f g = Multiplicative.ofAdd (q x) := by
  classical
  induction m generalizing n x with
  | zero =>
    have hx0 : x = 0 := b.repr.map_eq_zero_iff.1 <| Finsupp.ext fun i ↦ by
      by_contra h
      have := hxm i h
      omega
    exact ⟨1, hW₁ n, by simp [hx0]⟩
  | succ m ih =>
    by_cases hn : ∃ i, e i = n
    · -- Split off the coordinate `i` with `e i = n`.
      obtain ⟨i, rfl⟩ := hn
      have hrepr (j) : b.repr (x - b.repr x i • b i) j = if j = i then 0 else b.repr x j := by
        rw [map_sub, map_smul, b.repr_self, sub_apply, smul_apply,
          Finsupp.single_apply]
        aesop
      obtain ⟨g, hg, hfg⟩ := ih (e i + 1) (x - b.repr x i • b i)
        (fun j ↦ by rw [hrepr]; split_ifs <;> simp [hx, hε]) fun j hj ↦ by
          rw [hrepr, ite_ne_left_iff] at hj
          have h₁ := hxm j (Ne.symm hj.2)
          have h₂ := he.ne hj.1
          omega
      refine ⟨ψ i (b.repr x i) * g, hW _ _ (hεW i _ (hx i)) _ hg, ?_⟩
      rw [map_mul, hψf, hfg, ← ofAdd_add, ← map_add, add_sub_cancel]
    · obtain ⟨g, hg, hfg⟩ := ih (n + 1) x hx fun i hi ↦ by
        have h₁ := hxm i hi
        have h₂ : e i ≠ n := fun h ↦ hn ⟨i, h⟩
        omega
      exact ⟨g, by simpa using hW n g hg 1 (hW₁ (n + 1)), hfg⟩

/-- **A criterion for a homomorphism to be open.** Let `H` be a real vector space of countable
dimension with a topology for which every seminorm is continuous, let `q : H → A` be an open
homomorphism to a topological additive group, and let `f : G → A` be a homomorphism from a
topological group. If for every `h : H` there is a path `ψ` in `G`, continuous at `0`, with
`ψ 0 = 1` and `f (ψ c) = q (c • h)` for all `c`, then `f` is open. -/
theorem MonoidHom.isOpenMap_of_forall_exists_path {G A H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    (hH : ∀ p : Seminorm ℝ H, Continuous p) (hdim : Module.rank ℝ H ≤ Cardinal.aleph0)
    (f : G →* Multiplicative A) (q : H →+ A) (hq : IsOpenMap q)
    (hψ : ∀ h : H, ∃ ψ : ℝ → G, ContinuousAt ψ 0 ∧ ψ 0 = 1 ∧
      ∀ c : ℝ, f (ψ c) = Multiplicative.ofAdd (q (c • h))) :
    IsOpenMap f := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun U hU ↦ ?_
  rw [mem_map] at hU
  -- Neighbourhoods `W n` of `1` with `W 0 = f ⁻¹' U` and `W (n + 1) * W (n + 1) ⊆ W n`.
  have step (V : {V : Set G // V ∈ 𝓝 1}) :
      ∃ V' : {V : Set G // V ∈ 𝓝 1}, ∀ g ∈ V'.val, ∀ g' ∈ V'.val, g * g' ∈ V.val := by
    obtain ⟨V', hV', h⟩ := exists_nhds_one_split V.property
    exact ⟨⟨V', hV'⟩, h⟩
  choose next hnext using step
  let W (n : ℕ) : {V : Set G // V ∈ 𝓝 1} := Nat.rec ⟨f ⁻¹' U, hU⟩ (fun _ ↦ next) n
  have hW (n : ℕ) : ∀ g ∈ (W (n + 1)).val, ∀ g' ∈ (W (n + 1)).val, g * g' ∈ (W n).val :=
    hnext (W n)
  -- A basis `b i` of `H`, numbered by `e`, with lifts `ψ i` of the lines through the `b i`.
  let b := Module.Basis.ofVectorSpace ℝ H
  have : Countable (Module.Basis.ofVectorSpaceIndex ℝ H) :=
    Cardinal.mk_le_aleph0_iff.1 (b.mk_eq_rank''.trans_le hdim)
  obtain ⟨e, he⟩ := exists_injective_nat (Module.Basis.ofVectorSpaceIndex ℝ H)
  choose ψ hψc hψ₀ hψf using fun i ↦ hψ (b i)
  have hε (i) : ∃ ε > 0, ∀ c : ℝ, |c| < ε → ψ i c ∈ (W (e i + 1)).val := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1
      ((hψc i).preimage_mem_nhds (by rw [hψ₀]; exact (W (e i + 1)).property))
    exact ⟨ε, hε, fun c hc ↦ h (by simpa using hc)⟩
  choose ε hε hεW using hε
  obtain ⟨p, hp⟩ := Seminorm.exists_forall_mul_abs_repr_le b fun i ↦ (inv_pos.2 (hε i)).le
  -- The open unit ball of `p` is a neighbourhood of `0` which `q` maps into `f (f ⁻¹' U)`.
  have hball : {x | p x < 1} ∈ 𝓝 (0 : H) :=
    (isOpen_lt (hH p) continuous_const).mem_nhds (by simp)
  have hqball := (isOpenMap_ofAdd.comp hq).image_mem_nhds hball
  refine mem_of_superset (by simpa using hqball) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg, hfg⟩ := MonoidHom.exists_mem_and_eq_ofAdd_of_forall_abs_repr_lt
    (q := q) (W := fun n ↦ (W n).val) (fun n ↦ mem_of_mem_nhds (W n).property) hW b he hψf hε hεW
    ((b.repr x).support.sup e + 1) 0 x (fun i ↦ by
      have := (hp x i).trans_lt hx
      rwa [inv_mul_lt_iff₀ (hε i), mul_one] at this)
    fun i hi ↦ ⟨Nat.zero_le _, by
      have := Finset.le_sup (f := e) (Finsupp.mem_support_iff.2 hi)
      omega⟩
  exact mem_of_eq_of_mem hfg.symm hg
