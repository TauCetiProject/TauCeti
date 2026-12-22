/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Combinatorics.Optimization.LovaszExtension
public import TauCeti.GameTheory.Cooperative.Core
public import TauCeti.GameTheory.Cooperative.MarginalVector
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Algebra.Group.ContinuousInv
import TauCeti.Data.Fintype.Sort
import TauCeti.GameTheory.Cooperative.ConvexCore
import TauCeti.GameTheory.Cooperative.Weber

/-!
# The base polytope of a set function

For a set function `f : Finset α → ℝ` on a finite type `α`, the base polytope
`TauCeti.basePolytope f` is the set of vectors `x : α → ℝ` with `∑ i ∈ S, x i ≤ f S` for every
set `S` and `∑ i, x i = f univ`. The definition is made for every `f`; when `f ∅ < 0` the
polytope is empty.

The base polytope of `f` is the negative of the core of the cooperative game `-f`
(`TauCeti.basePolytope_eq_neg_core`), so it is convex and compact.

For `f ∅ = 0`, every point `x` of the base polytope satisfies
`∑ i, w i * x i ≤ lovaszExtension f w` for every `w`; submodularity is not needed. This is the
inequality `TauCeti.sum_mul_marginalVector_le_of_mem_core` for the core of `-f`. When `f` is
moreover submodular, the marginal vector of `f` along a listing of `α` by nonincreasing values of
`w` lies in the base polytope and attains this bound. This is Edmonds' greedy theorem: the Lovász
extension at `w` is the greatest value of `x ↦ ∑ i, w i * x i` on the base polytope. As a
consequence, the Lovász extension of `f` is convex exactly when `f` is submodular, a theorem of
Lovász.

The base polytope also computes the least value of a submodular `f` with `f ∅ = 0`. For every
point `x` of the base polytope and every set `S`, the sum `∑ i, min (x i) 0` of the negative parts
of `x` is at most `f S` (weak duality). By a theorem of Edmonds, equality holds for some `x` and
`S`, so the least value of `f` is the greatest value of this sum on the base polytope. The sets
`S` with `∑ i ∈ S, x i = f S`, the tight sets of `x`, are closed under union and intersection;
at a point maximizing the sum, such a set attains equality.

## Main definitions

* `TauCeti.basePolytope`: the base polytope of a set function.

## Main statements

* `TauCeti.convex_basePolytope`, `TauCeti.isCompact_basePolytope`: the base polytope is convex
  and compact.
* `TauCeti.sum_mul_le_lovaszExtension`: for `f ∅ = 0`, the Lovász extension bounds the linear
  function `x ↦ ∑ i, w i * x i` on the base polytope.
* `TauCeti.isGreatest_image_basePolytope`: Edmonds' greedy theorem.
* `TauCeti.convexOn_lovaszExtension_iff`: Lovász's theorem.
* `TauCeti.sum_min_le_of_mem_basePolytope`: weak duality for the least value of `f`.
* `TauCeti.IsSubmodular.isSublattice_setOf_sum_eq`: the tight sets of a vector form a
  sublattice.
* `TauCeti.isGreatest_image_sum_min_basePolytope`: Edmonds' min–max theorem for the least value of
  a submodular set function.

## References

* F. Bach, *Learning with Submodular Functions: A Convex Optimization Perspective*,
  arXiv:1111.6453, version 2 (2013), Definition 2.2, Proposition 3.2 (b), Proposition 3.6 and
  Proposition 4.1 (a) and Proposition 10.3.
* J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in Combinatorial
  Structures and Their Applications (1970), 69–87.
-/

public section

open Finset
open Filter Topology
open scoped Pointwise

namespace TauCeti

variable {α : Type*} [Fintype α]

/-- The **base polytope** of a set function `f`: the vectors `x` with `∑ i ∈ S, x i ≤ f S` for
every set `S` and `∑ i, x i = f univ`. -/
def basePolytope (f : Finset α → ℝ) : Set (α → ℝ) :=
  {x | (∀ S : Finset α, ∑ i ∈ S, x i ≤ f S) ∧ ∑ i, x i = f univ}

/-- Membership in the base polytope. -/
@[simp]
theorem mem_basePolytope {f : Finset α → ℝ} {x : α → ℝ} :
    x ∈ basePolytope f ↔ (∀ S : Finset α, ∑ i ∈ S, x i ≤ f S) ∧ ∑ i, x i = f univ :=
  Iff.rfl

/-- A point of the base polytope gives each set at most its value. -/
theorem sum_le_of_mem_basePolytope {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f)
    (S : Finset α) : ∑ i ∈ S, x i ≤ f S :=
  (mem_basePolytope.mp hx).1 S

/-- The coordinates of a point of the base polytope sum to the value at `univ`. -/
theorem sum_eq_of_mem_basePolytope {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f) :
    ∑ i, x i = f univ :=
  (mem_basePolytope.mp hx).2

/-- The base polytope of `f` is the negative of the core of the cooperative game `-f`. -/
theorem basePolytope_eq_neg_core (f : Finset α → ℝ) : basePolytope f = -core (-f) := by
  ext x
  simp only [mem_basePolytope, Set.mem_neg, mem_core, Pi.neg_apply, sum_neg_distrib, neg_inj,
    neg_le_neg_iff]
  exact and_comm

/-- The base polytope is convex. -/
theorem convex_basePolytope (f : Finset α → ℝ) : Convex ℝ (basePolytope f) := by
  rw [basePolytope_eq_neg_core]
  exact (convex_core _).neg

/-- The base polytope is compact. -/
theorem isCompact_basePolytope (f : Finset α → ℝ) : IsCompact (basePolytope f) := by
  rw [basePolytope_eq_neg_core]
  exact (isCompact_core _).neg

section Greedy

variable [DecidableEq α]

/-- If the listing `σ` of `α` orders the values of `w` nonincreasingly, then the Lovász extension
of `f` at `w` is the value at `w` of the linear function given by the marginal vector of `f`
along `σ`. -/
theorem lovaszExtension_eq_sum_mul_marginalVector (f : Finset α → ℝ) (w : α → ℝ)
    (σ : α ≃ Fin (Fintype.card α)) (hw : Antitone (w ∘ σ.symm)) :
    lovaszExtension f w = ∑ i, w i * marginalVector f σ i := by
  rw [lovaszExtension_eq_sum_of_antitone f w σ.symm hw, ← Equiv.sum_comp σ.symm]
  refine sum_congr rfl fun k _ ↦ ?_
  have h₁ : ({i | σ.symm.symm i ≤ k} : Finset α) = orderPrefix σ (k + 1) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_symm, mem_orderPrefix, Fin.le_def]
    omega
  have h₂ : ({i | σ.symm.symm i < k} : Finset α) = orderPrefix σ k := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_symm, mem_orderPrefix, Fin.lt_def]
  rw [marginalVector_symm_apply, h₁, h₂]

/-- For a submodular `f` with `f ∅ = 0`, every marginal vector of `f` lies in the base
polytope of `f`. -/
theorem marginalVector_mem_basePolytope {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (σ : α ≃ Fin (Fintype.card α)) : marginalVector f σ ∈ basePolytope f := by
  rw [basePolytope_eq_neg_core, Set.mem_neg, ← marginalVector_neg]
  exact marginalVector_mem_core_of_isSubmodular_neg (by rwa [neg_neg]) (by simp [h0]) σ

/-- The base polytope of a submodular `f` with `f ∅ = 0` is not empty. -/
theorem basePolytope_nonempty {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0) :
    (basePolytope f).Nonempty :=
  ⟨_, marginalVector_mem_basePolytope hf h0 (Fintype.equivFin α)⟩

end Greedy

/-- For a set function `f` with `f ∅ = 0`, the Lovász extension of `f` at `w` bounds the linear
function `x ↦ ∑ i, w i * x i` on the base polytope of `f`. Submodularity is not needed. -/
theorem sum_mul_le_lovaszExtension {f : Finset α → ℝ} {x : α → ℝ} (h0 : f ∅ = 0)
    (hx : x ∈ basePolytope f) (w : α → ℝ) : ∑ i, w i * x i ≤ lovaszExtension f w := by
  classical
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm w
  rw [basePolytope_eq_neg_core, Set.mem_neg] at hx
  have h := sum_mul_marginalVector_le_of_mem_core (by simp [h0]) hx w σ hσ
  rw [lovaszExtension_eq_sum_mul_marginalVector f w σ hσ]
  simpa only [marginalVector_neg, Pi.neg_apply, mul_neg, sum_neg_distrib, neg_le_neg_iff] using h

/-- **Edmonds' greedy theorem.** For a submodular `f` with `f ∅ = 0`, the Lovász extension at
`w` is the greatest value of the linear function `x ↦ ∑ i, w i * x i` on the base polytope of
`f`. It is attained at a marginal vector of `f` along a listing of `α` by nonincreasing values of
`w`. -/
theorem isGreatest_image_basePolytope [DecidableEq α] {f : Finset α → ℝ} (hf : IsSubmodular f)
    (h0 : f ∅ = 0) (w : α → ℝ) :
    IsGreatest ((fun x : α → ℝ ↦ ∑ i, w i * x i) '' basePolytope f) (lovaszExtension f w) := by
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm w
  refine ⟨⟨marginalVector f σ, marginalVector_mem_basePolytope hf h0 σ,
    (lovaszExtension_eq_sum_mul_marginalVector f w σ hσ).symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact sum_mul_le_lovaszExtension h0 hx w

/-! ### Lovász's theorem -/

section Lovasz

variable [DecidableEq α]

/-- The Lovász extension of a submodular set function is convex. -/
theorem convexOn_lovaszExtension {f : Finset α → ℝ} (hf : IsSubmodular f) :
    ConvexOn ℝ Set.univ (lovaszExtension f) := by
  -- the normalized function `f - f ∅` has the same extension and vanishes at `∅`
  have hg : IsSubmodular fun S ↦ f S + -f ∅ := hf.add (isSubmodular_const (-f ∅))
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  obtain ⟨⟨x, hx, hxw⟩, -⟩ := isGreatest_image_basePolytope hg (by simp) (a • u + b • v)
  have hu := sum_mul_le_lovaszExtension (by simp) hx u
  have hv := sum_mul_le_lovaszExtension (by simp) hx v
  simp only [lovaszExtension_add_const_left] at hxw hu hv
  rw [← hxw, smul_eq_mul, smul_eq_mul]
  calc ∑ i, (a • u + b • v) i * x i = a * ∑ i, u i * x i + b * ∑ i, v i * x i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
          mul_assoc]
    _ ≤ a * lovaszExtension f u + b * lovaszExtension f v :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

/-- A set function whose Lovász extension is convex is submodular. -/
theorem IsSubmodular.of_convexOn_lovaszExtension {f : Finset α → ℝ}
    (hf : ConvexOn ℝ Set.univ (lovaszExtension f)) : IsSubmodular f := by
  rw [isSubmodular_def]
  intro S T
  have hmid := hf.2 (Set.mem_univ ((S : Set α).indicator 1))
    (Set.mem_univ ((T : Set α).indicator 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  -- by positive homogeneity, the extension at the sum is twice its value at the midpoint
  have hsum := lovaszExtension_smul_right f
    ((1 / 2 : ℝ) • (S : Set α).indicator 1 + (1 / 2 : ℝ) • (T : Set α).indicator 1) zero_le_two
  have htwo (u v : α → ℝ) : (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = u + v := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [htwo, lovaszExtension_indicator_add_indicator] at hsum
  rw [lovaszExtension_indicator, lovaszExtension_indicator, smul_eq_mul, smul_eq_mul] at hmid
  linarith

/-- **Lovász's theorem.** The Lovász extension of a set function is convex if and only if the set
function is submodular. -/
theorem convexOn_lovaszExtension_iff (f : Finset α → ℝ) :
    ConvexOn ℝ Set.univ (lovaszExtension f) ↔ IsSubmodular f :=
  ⟨IsSubmodular.of_convexOn_lovaszExtension, convexOn_lovaszExtension⟩

end Lovasz

/-! ### Minimization -/

section Minimization

/-- **Weak duality** for the least value of a set function. For every point `x` of the base
polytope of `f` and every set `S`, the sum of the negative parts `min (x i) 0` is at most
`f S`. -/
theorem sum_min_le_of_mem_basePolytope {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f)
    (S : Finset α) : ∑ i, min (x i) 0 ≤ f S :=
  calc ∑ i, min (x i) 0 ≤ ∑ i ∈ S, min (x i) 0 :=
        sum_le_sum_of_subset_of_nonpos (subset_univ S) fun _ _ _ ↦ min_le_right _ _
    _ ≤ ∑ i ∈ S, x i := sum_le_sum fun _ _ ↦ min_le_left _ _
    _ ≤ f S := sum_le_of_mem_basePolytope hx S

omit [Fintype α] in
/-- For a submodular `f` and a vector `x` with `∑ i ∈ S, x i ≤ f S` for every set `S`, the
*tight* sets of `x`, those with `∑ i ∈ S, x i = f S`, are closed under union and
intersection. -/
theorem IsSubmodular.isSublattice_setOf_sum_eq [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) {x : α → ℝ} (hx : ∀ S, ∑ i ∈ S, x i ≤ f S) :
    IsSublattice {S : Finset α | ∑ i ∈ S, x i = f S} := by
  have key {A B : Finset α} (hA : ∑ i ∈ A, x i = f A) (hB : ∑ i ∈ B, x i = f B) :
      ∑ i ∈ A ⊔ B, x i = f (A ⊔ B) ∧ ∑ i ∈ A ⊓ B, x i = f (A ⊓ B) := by
    have hsub := hf.apply A B
    have hsum : ∑ i ∈ A ⊔ B, x i + ∑ i ∈ A ⊓ B, x i = ∑ i ∈ A, x i + ∑ i ∈ B, x i :=
      sum_union_inter
    have h₁ := hx (A ⊔ B)
    have h₂ := hx (A ⊓ B)
    constructor <;> linarith
  exact ⟨fun _ hA _ hB ↦ (key hA hB).1, fun _ hA _ hB ↦ (key hA hB).2⟩

/-- At a point `x` of the base polytope where the sum of the negative parts is greatest, every
coordinate `i` with `x i < 0` is separated from every coordinate `j` with `0 < x j` by a tight
set. -/
private theorem exists_tight_of_isMaxOn {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f)
    (hmax : IsMaxOn (fun y : α → ℝ ↦ ∑ k, min (y k) 0) (basePolytope f) x) {i j : α}
    (hi : x i < 0) (hj : 0 < x j) : ∃ S : Finset α, ∑ k ∈ S, x k = f S ∧ i ∈ S ∧ j ∉ S := by
  classical
  by_contra! hcon
  have hij : i ≠ j := by
    rintro rfl
    linarith
  have hslack (S : Finset α) (hiS : i ∈ S) (hjS : j ∉ S) : ∑ k ∈ S, x k < f S :=
    (sum_le_of_mem_basePolytope hx S).lt_of_ne fun h ↦ hjS (hcon S h hiS)
  -- a small positive amount `ε` that the move can carry
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ x j ∧ ε ≤ -x i ∧
      ∀ S : Finset α, i ∈ S → j ∉ S → ∑ k ∈ S, x k + ε ≤ f S := by
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    refine hpos.and (nhdsWithin_le_nhds ?_)
    refine ((eventually_lt_nhds hj).and ((eventually_lt_nhds (neg_pos.2 hi)).and
      (eventually_all.2 fun S ↦ ?_))).mono fun ε h ↦ ⟨h.1.le, h.2.1.le, h.2.2⟩
    by_cases hS : i ∈ S ∧ j ∉ S
    · filter_upwards [eventually_lt_nhds (sub_pos.2 (hslack S hS.1 hS.2))] with ε hε _ _
      linarith
    · exact Eventually.of_forall fun _ hiS hjS ↦ absurd ⟨hiS, hjS⟩ hS
  obtain ⟨ε, hε, hεj, hεi, hεS⟩ := hev.exists
  -- move `ε` from the coordinate `j` to the coordinate `i`
  set y : α → ℝ := fun k ↦ x k + (if k = i then ε else 0) - (if k = j then ε else 0) with hy
  have hyS (S : Finset α) : ∑ k ∈ S, y k =
      ∑ k ∈ S, x k + (if i ∈ S then ε else 0) - (if j ∈ S then ε else 0) := by
    simp only [hy, sum_sub_distrib, sum_add_distrib, sum_ite_eq']
  have hyB : y ∈ basePolytope f := by
    refine ⟨fun S ↦ ?_, ?_⟩
    · have := sum_le_of_mem_basePolytope hx S
      rw [hyS]
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp only [hiS, hjS, ↓reduceIte]
      · linarith
      · linarith [hεS S hiS hjS]
      · linarith
      · linarith
    · simp [hyS, sum_eq_of_mem_basePolytope hx]
  have hmin (k : α) : min (y k) 0 = min (x k) 0 + if k = i then ε else 0 := by
    by_cases hki : k = i
    · subst hki
      simp only [hy, hij, ↓reduceIte, sub_zero]
      rw [min_eq_left (by linarith), min_eq_left hi.le]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hy, hki, ↓reduceIte, add_zero]
        rw [min_eq_right (by linarith), min_eq_right hj.le]
      · simp [hy, hki, hkj]
  have hle := isMaxOn_iff.1 hmax y hyB
  simp only [hmin, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at hle
  linarith

/-- **Strong duality** for the least value of a submodular set function. For a submodular `f`
with `f ∅ = 0`, some point `x` of the base polytope and some set `S` satisfy
`∑ i, min (x i) 0 = f S`. By weak duality (`TauCeti.sum_min_le_of_mem_basePolytope`), `x` then
maximizes the sum of the negative parts over the base polytope and `S` minimizes `f`. -/
theorem exists_mem_basePolytope_sum_min_eq [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (h0 : f ∅ = 0) :
    ∃ x ∈ basePolytope f, ∃ S, ∑ i, min (x i) 0 = f S := by
  -- a point of the compact base polytope maximizing the sum of the negative parts
  obtain ⟨x, hx, hmax⟩ := (isCompact_basePolytope f).exists_isMaxOn (basePolytope_nonempty hf h0)
    (by fun_prop : Continuous fun y : α → ℝ ↦ ∑ k, min (y k) 0).continuousOn
  have htight := hf.isSublattice_setOf_sum_eq (sum_le_of_mem_basePolytope hx)
  -- a tight set separating each negative coordinate from each positive one
  have hsep (i j : α) : ∃ T : Finset α, ∑ k ∈ T, x k = f T ∧
      (x i < 0 → 0 < x j → i ∈ T ∧ j ∉ T) := by
    by_cases h : x i < 0 ∧ 0 < x j
    · obtain ⟨T, hT, hiT, hjT⟩ := exists_tight_of_isMaxOn hx hmax h.1 h.2
      exact ⟨T, hT, fun _ _ ↦ ⟨hiT, hjT⟩⟩
    · exact ⟨univ, sum_eq_of_mem_basePolytope hx, fun hi hj ↦ absurd ⟨hi, hj⟩ h⟩
  choose T hT hTsep using hsep
  -- uniting over the negative coordinates the intersections over the positive ones gives a
  -- tight set containing every negative coordinate and no positive one
  set U : α → Finset α := fun i ↦ ({j | 0 < x j} : Finset α).inf (T i)
  set S : Finset α := ({i | x i < 0} : Finset α).sup U
  have hUt (i : α) : ∑ k ∈ U i, x k = f (U i) :=
    inf_induction (p := (· ∈ {S : Finset α | ∑ k ∈ S, x k = f S}))
      (sum_eq_of_mem_basePolytope hx) (fun _ h₁ _ h₂ ↦ htight.infClosed h₁ h₂)
      fun j _ ↦ hT i j
  have hSt : ∑ k ∈ S, x k = f S :=
    sup_induction (p := (· ∈ {S : Finset α | ∑ k ∈ S, x k = f S})) (by simp [h0])
      (fun _ h₁ _ h₂ ↦ htight.supClosed h₁ h₂) fun i _ ↦ hUt i
  have hneg (i : α) (hi : x i < 0) : i ∈ S := by
    refine le_sup (f := U) (mem_filter.2 ⟨mem_univ i, hi⟩) ?_
    exact mem_inf.2 fun j hj ↦ (hTsep i j hi (mem_filter.1 hj).2).1
  have hpos (j : α) (hj : 0 < x j) : j ∉ S := by
    intro hjS
    obtain ⟨i, hi, hjU⟩ := mem_sup.1 hjS
    exact (hTsep i j (mem_filter.1 hi).2 hj).2 (mem_inf.1 hjU j (mem_filter.2 ⟨mem_univ j, hj⟩))
  refine ⟨x, hx, S, ?_⟩
  rw [← hSt, ← sum_subset (subset_univ S) fun k _ hk ↦ min_eq_right (not_lt.1 (mt (hneg k) hk))]
  exact sum_congr rfl fun k hk ↦ min_eq_left (not_lt.1 (mt (hpos k) (not_not.2 hk)))

/-- **Edmonds' min–max theorem** for submodular set functions. For a submodular `f` with
`f ∅ = 0`, the least value of `f` is the greatest value of the sum of the negative parts
`x ↦ ∑ i, min (x i) 0` on the base polytope of `f`. -/
theorem isGreatest_image_sum_min_basePolytope [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (h0 : f ∅ = 0) {m : ℝ} (hm : IsLeast (Set.range f) m) :
    IsGreatest ((fun x : α → ℝ ↦ ∑ i, min (x i) 0) '' basePolytope f) m := by
  obtain ⟨⟨S₀, rfl⟩, hlow⟩ := hm
  obtain ⟨x, hx, S, hS⟩ := exists_mem_basePolytope_sum_min_eq hf h0
  refine ⟨⟨x, hx, le_antisymm (sum_min_le_of_mem_basePolytope hx S₀) ?_⟩, ?_⟩
  · exact (hlow ⟨S, rfl⟩).trans_eq hS.symm
  · rintro _ ⟨y, hy, rfl⟩
    exact sum_min_le_of_mem_basePolytope hy S₀

end Minimization

end TauCeti
