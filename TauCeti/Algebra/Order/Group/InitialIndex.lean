/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Data.Set.Card
import TauCeti.Algebra.Order.Group.Cyclic

/-!
# The initial index of a subgroup of a linearly ordered group

Let `H` be a subgroup of a linearly ordered commutative group `G`. In additive notation, the
*initial index* `ε(G | H)` is the number of `γ ∈ G` with `0 ≤ γ < α` for every positive `α ∈ H`.
We write groups multiplicatively, as Mathlib does for value groups, so these are the `γ ∈ G` with
`γ ≤ 1` and `α < γ` for every `α ∈ H` with `α < 1` (`Subgroup.initialValues`);
`Subgroup.initialIndex` is their number.

Each class of `G / H` contains at most one such element, and it is then the largest element `≤ 1`
of its class (`Subgroup.le_of_mem_initialValues`). So `1 ≤ ε ≤ [G : H]` when the index is finite,
and `ε = [G : H]` exactly when every class has such a representative. The two indices differ in
general: for `H = ℤ ×ₗ ℤ` and `G = ½ℤ ×ₗ ℤ`, `[G : H] = 2` and `ε = 1`. For value groups of an
extension of valued fields this is the initial index of the extension
(`Valuation.initialIndex`).

## Main definitions

* `Subgroup.initialValues`: the elements `γ ≤ 1` of `G` lying above every element `α < 1` of `H`.
* `Subgroup.initialIndex`: their number `ε(G | H)`, `0` when infinite.

## Main results

* `Subgroup.injOn_mk_initialValues`: distinct initial values lie in distinct classes of `G / H`.
* `Subgroup.initialIndex_pos` and `Subgroup.initialIndex_le_index`: `1 ≤ ε ≤ [G : H]` when the
  index is finite.
* `Subgroup.initialIndex_eq_index_of_forall_exists` and `Subgroup.initialIndex_eq_index_iff`:
  `ε = [G : H]` exactly when every class of `G / H` contains an initial value.
* `Subgroup.initialIndex_eq_index_iff_exists_finset`: `ε = [G : H]` exactly when the elements
  `≤ 1` of `G` are covered by finitely many translates `γᵢ · H_{≤ 1}` with `γᵢ ≤ 1`.
* `Subgroup.initialIndex_eq_one_of_denselyOrdered`: if `H` is densely ordered (it has no largest
  element below `1`) and `G / H` is torsion, then `ε = 1`.
* `Subgroup.initialIndex_eq_index_of_isCyclic`: if `H` is cyclic and `G / H` is torsion, then
  `ε = [G : H]`.

## References

* S. D. Cutkosky and J. Novacoski, *Essentially finite generation of valuation rings in terms of
  classical invariants*, Math. Nachr. 294 (2021), §1 and Proposition 3.3.
* O. Endler, *Valuation theory*, Springer, 1972, §18.
-/

public section

namespace Subgroup

variable {G : Type*} [CommGroup G] [LinearOrder G] (H : Subgroup G)

/-- The **initial values** of a subgroup `H` of a linearly ordered commutative group `G`: the
elements `γ ∈ G` with `γ ≤ 1` and `α < γ` for every `α ∈ H` with `α < 1`. In additive notation,
these are the `γ ≥ 0` below every positive element of `H`. -/
def initialValues : Set G :=
  {γ | γ ≤ 1 ∧ ∀ α ∈ H, α < 1 → α < γ}

/-- The **initial index** `ε(G | H)` of a subgroup `H` of a linearly ordered commutative group
`G`: the number of initial values (`Subgroup.initialValues`), `0` when there are infinitely many. -/
noncomputable def initialIndex : ℕ :=
  H.initialValues.ncard

/-- The defining formula of `Subgroup.initialIndex`. -/
theorem initialIndex_def : H.initialIndex = H.initialValues.ncard := (rfl)

variable {H}

@[simp]
theorem mem_initialValues_iff {γ : G} :
    γ ∈ H.initialValues ↔ γ ≤ 1 ∧ ∀ α ∈ H, α < 1 → α < γ :=
  Iff.rfl

variable (H) in
/-- The element `1` is an initial value. -/
theorem one_mem_initialValues : 1 ∈ H.initialValues :=
  ⟨le_rfl, fun _ _ h ↦ h⟩

variable [IsOrderedMonoid G]

/-- **An initial value is the largest element `≤ 1` in its class.** If `γ` is an initial value and
`δ ≤ 1` lies in the same class of `G / H`, then `δ ≤ γ`. -/
theorem le_of_mem_initialValues {γ δ : G} (hγ : γ ∈ H.initialValues) (hδ : δ ≤ 1)
    (h : (γ : G ⧸ H) = δ) : δ ≤ γ := by
  rw [QuotientGroup.eq] at h
  by_contra! hlt
  -- `α = γ / δ` lies in `H` below `1`, so `γ / δ < γ`, which forces `1 < δ`.
  have hα := hγ.2 _ (inv_mem h) (by simpa using hlt)
  simp only [mul_inv_rev, inv_inv] at hα
  exact hδ.not_gt (by simpa using hα)

variable (H) in
/-- **Distinct initial values lie in distinct classes of `G / H`.** -/
theorem injOn_mk_initialValues :
    Set.InjOn (QuotientGroup.mk : G → G ⧸ H) H.initialValues :=
  fun _ hγ _ hδ h ↦ le_antisymm (le_of_mem_initialValues hδ hγ.1 h.symm)
    (le_of_mem_initialValues hγ hδ.1 h)

omit [LinearOrder G] [IsOrderedMonoid G] in
/-- If `γ = g * α` with `α ∈ H`, then `γ` and `g` have the same class in `G / H`. -/
private theorem mk_eq_mk_of_eq_mul {γ g α : G} (hα : α ∈ H) (h : γ = g * α) :
    (g : G ⧸ H) = γ := by
  rw [QuotientGroup.eq]
  simpa [h] using hα

/-- The initial index is the number of classes of `G / H` containing an initial value. -/
private theorem initialIndex_eq_ncard_image :
    H.initialIndex = (QuotientGroup.mk '' H.initialValues : Set (G ⧸ H)).ncard :=
  (H.injOn_mk_initialValues).ncard_image.symm

/-- **The initial index is the index when every class has an initial value.** If every class of
`G / H` contains an initial value, then `ε(G | H) = [G : H]`. -/
theorem initialIndex_eq_index_of_forall_exists
    (h : ∀ g : G, ∃ γ ∈ H.initialValues, (γ : G ⧸ H) = g) :
    H.initialIndex = H.index := by
  rw [initialIndex_eq_ncard_image, index_eq_card, ← Set.ncard_univ]
  congr 1
  refine Set.eq_univ_of_forall fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H g => exact (Set.mem_image ..).2 (h g)

omit [LinearOrder G] [IsOrderedMonoid G] in
/-- If `G / H` is torsion, then some positive power of each element of `G` lies in `H`. -/
private theorem exists_pow_mem_of_isMulTorsion (ht : IsMulTorsion (G ⧸ H)) (g : G) :
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ H := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (ht (g : G ⧸ H))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
  exact ⟨n, hn, h⟩

section FiniteIndex

variable [H.FiniteIndex]

variable (H) in
/-- If `[G : H]` is finite, then there are finitely many initial values. -/
theorem finite_initialValues : H.initialValues.Finite :=
  Set.Finite.of_finite_image (Set.toFinite _) H.injOn_mk_initialValues

variable (H) in
/-- **The initial index is positive** when `[G : H]` is finite: `1 ≤ ε(G | H)`. -/
theorem initialIndex_pos : 0 < H.initialIndex :=
  (Set.ncard_pos H.finite_initialValues).2 ⟨1, H.one_mem_initialValues⟩

variable (H) in
/-- **The initial index is at most the index**: `ε(G | H) ≤ [G : H]` when the latter is
finite. -/
theorem initialIndex_le_index : H.initialIndex ≤ H.index := by
  rw [initialIndex_eq_ncard_image, index_eq_card]
  exact Set.ncard_le_card _

/-- **When the initial index is the index** (Cutkosky–Novacoski, Proposition 3.3). If `[G : H]`
is finite, then `ε(G | H) = [G : H]` exactly when every class of `G / H` contains an initial
value. -/
theorem initialIndex_eq_index_iff :
    H.initialIndex = H.index ↔ ∀ g : G, ∃ γ ∈ H.initialValues, (γ : G ⧸ H) = g := by
  refine ⟨fun h g ↦ ?_, initialIndex_eq_index_of_forall_exists⟩
  rw [initialIndex_eq_ncard_image, index_eq_card] at h
  have huniv := not_ne_iff.1 fun hne ↦ (Set.ncard_lt_card hne).ne h
  exact (Set.mem_image ..).1 (Set.eq_univ_iff_forall.1 huniv _)

/-- Every class of `G / H` contains an element `≤ 1`, when `[G : H]` is finite. -/
private theorem exists_le_one_mk_eq (g : G) : ∃ δ : G, δ ≤ 1 ∧ (δ : G ⧸ H) = g := by
  rcases le_total g 1 with hg | hg
  · exact ⟨g, hg, rfl⟩
  -- Otherwise `g ^ n` lies in `H` for some `n ≥ 1`, and `g / g ^ n ≤ 1`.
  obtain ⟨n, hn, hgn⟩ :=
    exists_pow_mem_of_isMulTorsion (H := H) (fun x ↦ isOfFinOrder_of_finite x) g
  refine ⟨g * (g ^ n)⁻¹, ?_, (mk_eq_mk_of_eq_mul (inv_mem hgn) rfl).symm⟩
  simpa using le_self_pow hg hn.ne'

/-- **When the initial index is the index, by covering** (Cutkosky–Novacoski,
Proposition 3.3(ii)). If `[G : H]` is finite, then `ε(G | H) = [G : H]` exactly when there are
finitely many elements `γᵢ ≤ 1` of `G` such that every element `γ ≤ 1` of `G` is `γᵢ * α` for
some `i` and some `α ≤ 1` in `H`. In additive notation, `G_{≥ 0} = ⋃ᵢ (γᵢ + H_{≥ 0})`. -/
theorem initialIndex_eq_index_iff_exists_finset :
    H.initialIndex = H.index ↔
      ∃ s : Finset G, (∀ g ∈ s, g ≤ 1) ∧
        ∀ γ : G, γ ≤ 1 → ∃ g ∈ s, ∃ α ∈ H, α ≤ 1 ∧ γ = g * α := by
  rw [initialIndex_eq_index_iff]
  constructor
  · -- The initial values cover: `γ = γ₀ * α` with `γ₀` the initial value of the class of `γ`.
    refine fun h ↦ ⟨H.finite_initialValues.toFinset, fun g hg ↦
      ((Set.Finite.mem_toFinset _).1 hg).1, fun γ hγ ↦ ?_⟩
    obtain ⟨γ₀, hγ₀, hγ₀γ⟩ := h γ
    refine ⟨γ₀, (Set.Finite.mem_toFinset _).2 hγ₀, _, QuotientGroup.eq.1 hγ₀γ, ?_, by simp⟩
    simpa [inv_mul_le_one_iff] using le_of_mem_initialValues hγ₀ hγ hγ₀γ
  · -- In the class of `g`, the largest member of `s` is an initial value.
    classical
    rintro ⟨s, hs1, hs⟩ g
    obtain ⟨δ, hδ1, hδg⟩ := exists_le_one_mk_eq (H := H) g
    obtain ⟨t₀, ht₀s, α₀, hα₀, -, ht₀δ⟩ := hs δ hδ1
    obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image
      (s.filter fun t : G ↦ (t : G ⧸ H) = g) id
      ⟨t₀, Finset.mem_filter.2 ⟨ht₀s, (mk_eq_mk_of_eq_mul hα₀ ht₀δ).trans hδg⟩⟩
    rw [Finset.mem_filter] at ht
    refine ⟨t, ⟨hs1 t ht.1, fun α hα hα1 ↦ ?_⟩, ht.2⟩
    by_contra! htα
    -- `t / α ≤ 1` lies in the class of `t` and is `t' * β` with `t' ∈ s` and `β ≤ 1`, so
    -- `t < t / α ≤ t'` contradicts the maximality of `t`.
    obtain ⟨t', ht's, β, hβ, hβ1, hγ⟩ :=
      hs (t * α⁻¹) (by simpa [mul_inv_le_one_iff_le] using htα)
    have ht't := htmax t' (Finset.mem_filter.2 ⟨ht's,
      ((mk_eq_mk_of_eq_mul hβ hγ).trans (mk_eq_mk_of_eq_mul (inv_mem hα) rfl).symm).trans ht.2⟩)
    have hlt : t < t * α⁻¹ := by simpa using one_lt_inv.2 hα1
    have hle : t * α⁻¹ ≤ t' := by rw [hγ]; exact mul_le_of_le_one_right' hβ1
    exact (hlt.trans_le hle).not_ge ht't

end FiniteIndex

section Torsion

/-- **The initial index over a densely ordered subgroup is `1`.** If `H` is densely ordered, that
is, has no largest element below `1` (in additive notation, no least positive element), and
`G / H` is torsion, then `ε(G | H) = 1`. -/
theorem initialIndex_eq_one_of_denselyOrdered [DenselyOrdered H] (ht : IsMulTorsion (G ⧸ H)) :
    H.initialIndex = 1 := by
  rw [initialIndex_def, Set.ncard_eq_one]
  refine ⟨1, Set.eq_singleton_iff_unique_mem.2 ⟨H.one_mem_initialValues, fun γ hγ ↦ ?_⟩⟩
  refine hγ.1.antisymm (not_lt.1 fun hlt ↦ ?_)
  -- Some `δ = γ ^ n` with `n ≥ 1` lies in `H` below `1`. Halving `δ` in `H` gives `α < 1` in `H`
  -- with `δ < α ^ n`, while `α < γ` gives `α ^ n < δ`.
  obtain ⟨n, hn, hγn⟩ := exists_pow_mem_of_isMulTorsion ht γ
  have hδ : (⟨γ ^ n, hγn⟩ : H) < 1 :=
    Subtype.coe_lt_coe.1 ((Left.pow_lt_one_iff' hn).2 hlt)
  obtain ⟨y, hy, hyn⟩ := exists_pow_lt_of_one_lt (one_lt_inv.2 hδ) n
  have hα := hγ.2 _ (inv_mem y.property) (inv_lt_one.2 (Subtype.coe_lt_coe.2 hy))
  have h1 := pow_lt_pow_left hn.ne' hα
  have h2 : (y : G) ^ n < (γ ^ n)⁻¹ := Subtype.coe_lt_coe.2 hyn
  rw [inv_pow, inv_lt] at h1
  exact h1.not_gt h2

/-- **The initial index over a cyclic subgroup is the index.** If `H` is cyclic and `G / H` is
torsion, then `ε(G | H) = [G : H]`. -/
theorem initialIndex_eq_index_of_isCyclic [IsCyclic H] (ht : IsMulTorsion (G ⧸ H)) :
    H.initialIndex = H.index := by
  -- A generator `a ≥ 1` of `H`.
  obtain ⟨a, ha1, hzp⟩ := H.exists_one_le_generator
  have haH : a ∈ H := hzp ▸ mem_zpowers a
  have ha (α) (hα : α ∈ H) : ∃ j : ℤ, a ^ j = α := mem_zpowers_iff.1 (hzp ▸ hα)
  refine initialIndex_eq_index_of_forall_exists fun g ↦ ?_
  -- With `g ^ n = a ^ m`, the member `γ = g * a ^ q` of the class of `g`, for `q = (-m) / n`,
  -- has `γ ^ n = a ^ (-r)` with `r = (-m) % n`, and `a⁻¹ < γ ≤ 1` since `0 ≤ r < n`.
  obtain ⟨n, hn, hgn⟩ := exists_pow_mem_of_isMulTorsion ht g
  obtain ⟨m, hm⟩ := ha _ hgn
  have hγn : (g * a ^ ((-m) / n)) ^ n = a ^ (-((-m) % n)) := by
    have : -((-m) % (n : ℤ)) = m + (-m) / n * n := by rw [Int.emod_def]; ring
    rw [this, zpow_add, hm, zpow_mul, zpow_natCast, mul_pow]
  have hr0 : 0 ≤ (-m) % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hrn : (-m) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  refine ⟨g * a ^ ((-m) / n), ⟨?_, fun α hα hα1 ↦ ?_⟩,
    (mk_eq_mk_of_eq_mul (zpow_mem haH ((-m) / n)) rfl).symm⟩
  · rw [← pow_le_one_iff hn.ne', hγn, zpow_neg]
    exact inv_le_one.2 (one_le_zpow ha1 hr0)
  · obtain ⟨j, rfl⟩ := ha α hα
    have ha1' : 1 < a := ha1.lt_of_ne fun h ↦ by simp [← h] at hα1
    have hj : j ≤ -1 := by
      rw [← zpow_zero a, zpow_lt_zpow_iff_right ha1'] at hα1
      omega
    refine ((zpow_le_zpow_iff_right ha1').2 hj).trans_lt (lt_of_pow_lt_pow_left n ?_)
    rw [hγn, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right ha1']
    omega

end Torsion

end Subgroup
