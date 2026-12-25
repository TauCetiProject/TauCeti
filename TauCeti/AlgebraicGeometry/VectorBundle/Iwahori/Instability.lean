/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Instability
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Twist
import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Map
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The instability of an Iwahori bundle of rank two

Let `E` be an Iwahori bundle of rank two on a normal curve `X` over a field `k`, along disjoint
rational points `Dᵢ`. For a finite set `S` of these points, the *half-twist* `E(D_S / 2)` is the
member of `E` obtained by one step in each direction `i ∈ S`. The *parabolic instability* of `E` is
the minimum of the instabilities of its half-twists.

One step changes the instability by exactly one. If the parabolic instability `N` is positive and is
the instability of `E(D / 2)`, then the instability of `E(D' / 2)` is `N + |D' ∆ D|` for every `D'`.
Indeed, consider the maximal line subbundle of `E(D / 2)`. As `N` is minimal, each single step from
`D` raises `deg M - deg (E / M)` for this line by one, and steps at different points are independent
of each other. So the same line of the generic fiber is maximal in every half-twist. In particular
`D` is unique, and `κ(E) = (D, N)` is an invariant of `E`.

## Main declarations

* `IwahoriBundle.halfTwist E S`: the half-twist `E(D_S / 2)`.
* `IwahoriBundle.parabolicInstability k E`: the parabolic instability of `E`.
* `IwahoriBundle.instability_halfTwist_symmDiff_singleton`: rotating one flag changes the
  instability by one.
* `IwahoriBundle.instability_halfTwist_eq_parabolicInstability_add_card_symmDiff`: the instabilities
  of all half-twists of a bundle of positive parabolic instability.
* `IwahoriBundle.existsUnique_line_instabilityAlong_eq`: the maximal line subbundles of all
  half-twists come from one line of the generic fiber.
* `IwahoriBundle.existsUnique_instability_halfTwist_eq`: the minimizing divisor is unique.
* `IwahoriBundle.InstabilityIndex`: pairs `(D, N)`, ordered by `(D, N) ≤ (D', N')` if
  `|D ∆ D'| ≤ N' - N`.
* `IwahoriBundle.instabilityIndex`: the index `κ(E)` of a bundle of positive parabolic instability,
  with `IwahoriBundle.instabilityIndex_le_iff_forall`, which describes `κ(E) ≤ κ` by inequalities.
* `IwahoriBundle.parabolicInstability_actionObj`: twisting by a line bundle does not change the
  parabolic instability.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.4, in
  particular Lemma 3.19 and Corollary 3.20.
-/

public section

open CategoryTheory Module MonoidalCategory MonoidalLeftAction
open scoped AlgebraicGeometry LinearAlgebra.Projectivization symmDiff

namespace TauCeti.AlgebraicGeometry.IwahoriBundle

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf FiniteLocallyFreeSheaf.FixedRank

universe w u

noncomputable section

variable {X : Scheme.{u}} {σ : Type w} {D : σ → X.IdealSheafData} {d d' d'' : σ →₀ ℤ}

/-! ### Lines in the generic fibers -/

section Line

variable [IsIntegral X] (E : IwahoriBundle D 2)

/-- For an Iwahori bundle of rank two, the map from the lines of the generic fiber of `E(d)` to
those of the generic fiber of `E(d')` given by the inclusion `E(d) ⟶ E(d')`. -/
def mapLine (f : d ⟶ d') :
    ℙ X.functionField ((genericFiber X).obj ((toFixedRank D 2 d).obj E).obj).obj →
      ℙ X.functionField ((genericFiber X).obj ((toFixedRank D 2 d').obj E).obj).obj :=
  Projectivization.map ((genericFiber X).map (E.toFixedRankMap f).hom).hom.hom
    (genericFiber_map_injective _)

/-- As subspaces, `mapLine` is the image under the map of generic fibers. -/
theorem submodule_mapLine (f : d ⟶ d')
    (L : ℙ X.functionField ((genericFiber X).obj ((toFixedRank D 2 d).obj E).obj).obj) :
    (E.mapLine f L).submodule =
      L.submodule.map ((genericFiber X).map (E.toFixedRankMap f).hom).hom.hom :=
  Projectivization.submodule_map _ _ _

/-- The maps of lines compose. -/
@[simp]
theorem mapLine_mapLine (f : d ⟶ d') (g : d' ⟶ d'')
    (L : ℙ X.functionField ((genericFiber X).obj ((toFixedRank D 2 d).obj E).obj).obj) :
    E.mapLine g (E.mapLine f L) = E.mapLine (f ≫ g) L := by
  refine Projectivization.submodule_injective ?_
  rw [submodule_mapLine, submodule_mapLine, submodule_mapLine, ← toFixedRankMap_comp,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ← Submodule.map_comp]
  rfl

/-- The inclusions of members of an Iwahori bundle identify the lines of the generic fibers. -/
theorem bijective_mapLine (f : d ⟶ d') : Function.Bijective (E.mapLine f) :=
  ⟨Projectivization.map_injective _ _, fun L ↦ (Projectivization.mem_range_map_iff _ L).mpr
    (le_top.trans_eq (LinearMap.range_eq_top.mpr (genericFiber_map_bijective _ (by
      rw [rank_apply, rank_apply])).2).symm)⟩

end Line

/-! ### One step -/

section Step

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X] (E :
IwahoriBundle D 2)

/-- A step at a rational point changes `deg M - deg (E(d) / M)`, for the line subbundle `M` given by
a line of the generic fiber, by one. -/
theorem instabilityAlong_mapLine_eq_add_one_or_sub_one (i : σ) (f : d ⟶ d')
    (h : d' = d + Finsupp.single i 1) [IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
    (L : ℙ X.functionField ((genericFiber X).obj ((toFixedRank D 2 d).obj E).obj).obj) :
    instabilityAlong k ((toFixedRank D 2 d').obj E) (E.mapLine f L) =
        instabilityAlong k ((toFixedRank D 2 d).obj E) L + 1 ∨
      instabilityAlong k ((toFixedRank D 2 d').obj E) (E.mapLine f L) =
        instabilityAlong k ((toFixedRank D 2 d).obj E) L - 1 :=
  instabilityAlong_map_eq_add_one_or_sub_one (E.toFixedRankMap f).hom
    (E.vectorBundleDegree_toFixedRank_obj_of_isIso k
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le i h) L

/-- Steps along disjoint divisors change `deg M - deg (E(d) / M)`, for the line subbundle `M` given
by a line of the generic fiber, independently of each other. -/
theorem instabilityAlong_add_instabilityAlong {i j : σ}
    (hD : Disjoint (D i).support (D j).support) {d₁ d₂ d₃ d₄ : σ →₀ ℤ}
    (t : d₁ ⟶ d₂) (l : d₁ ⟶ d₃) (r : d₂ ⟶ d₄) (b : d₃ ⟶ d₄)
    (h₂ : d₂ = d₁ + Finsupp.single i 1) (h₃ : d₃ = d₁ + Finsupp.single j 1)
    (h₄ : d₄ = d₁ + Finsupp.single i 1 + Finsupp.single j 1)
    (L : ℙ X.functionField ((genericFiber X).obj ((toFixedRank D 2 d₁).obj E).obj).obj) :
    instabilityAlong k _ L + instabilityAlong k _ (E.mapLine (t ≫ r) L) =
      instabilityAlong k _ (E.mapLine t L) + instabilityAlong k _ (E.mapLine l L) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have hsat := E.degree_saturatedSubbundle_add_degree_saturatedSubbundle k hX hD t l r b h₂ h₃ h₄
    (E.mapLine (t ≫ r) L).submodule
  have key {a : σ →₀ ℤ} (f : d₁ ⟶ a) (g : a ⟶ d₄) :
      (E.mapLine (t ≫ r) L).submodule.comap
          ((genericFiber X).map (E.toFixedRankMap g).hom).hom.hom =
        (E.mapLine f L).submodule := by
    rw [Subsingleton.elim (t ≫ r) (f ≫ g), ← mapLine_mapLine, submodule_mapLine E g]
    exact Submodule.comap_map_eq_of_injective (genericFiber_map_injective _) _
  rw [key t r, key l b, submodule_mapLine E (t ≫ r) L,
    Submodule.comap_map_eq_of_injective (genericFiber_map_injective _)] at hsat
  let s : Spec (.of k) := default
  have e₃ := E.vectorBundleDegree_toFixedRank_obj k hX j h₃ s
  have e₄ := E.vectorBundleDegree_toFixedRank_obj k hX j (h₂ ▸ h₄) s
  simp only [instabilityAlong_def k hX, submodule_mapLine E (t ≫ r)]
  linarith

end Step

/-! ### Modular functions on finite sets -/

/-- If the increments of `a` at distinct elements are independent of each other, then the increment
of `a` at `i` is the same at every finite set. -/
private theorem apply_insert_sub_apply [DecidableEq σ] {a : Finset σ → ℤ}
    (ha : ∀ ⦃S : Finset σ⦄ ⦃i j : σ⦄, i ∉ S → j ∉ S → i ≠ j →
      a S + a (insert j (insert i S)) = a (insert i S) + a (insert j S))
    (S : Finset σ) {i : σ} (hi : i ∉ S) : a (insert i S) - a S = a {i} - a ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert j S hj ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [← ih hi.2]
    linarith [ha hj hi.2 (Ne.symm hi.1)]

/-- If the increments of `a` at distinct elements are independent of each other, and `a` increases
by one whenever a single element is added to or removed from `S₀`, then it increases by `n` whenever
`n` elements are added or removed. -/
private theorem apply_eq_add_card_symmDiff [DecidableEq σ] {a : Finset σ → ℤ}
    (ha : ∀ ⦃S : Finset σ⦄ ⦃i j : σ⦄, i ∉ S → j ∉ S → i ≠ j →
      a S + a (insert j (insert i S)) = a (insert i S) + a (insert j S))
    {S₀ : Finset σ} (h₀ : ∀ i, a (S₀ ∆ {i}) = a S₀ + 1) (S : Finset σ) :
    a S = a S₀ + (S ∆ S₀).card := by
  have hsum (S : Finset σ) : a S = a ∅ + ∑ i ∈ S, (a {i} - a ∅) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      linarith [apply_insert_sub_apply ha S hi]
  have hout {i : σ} (hi : i ∉ S₀) : a {i} - a ∅ = 1 := by
    have h := h₀ i
    rw [(Finset.disjoint_singleton_right.mpr hi).symmDiff_eq_sup,
      Finset.union_comm, ← Finset.insert_eq] at h
    linarith [apply_insert_sub_apply ha S₀ hi]
  have hin {i : σ} (hi : i ∈ S₀) : a {i} - a ∅ = -1 := by
    have h := h₀ i
    rw [symmDiff_of_ge (Finset.singleton_subset_iff.mpr hi), ← Finset.erase_eq] at h
    have h' := apply_insert_sub_apply ha _ (Finset.notMem_erase i S₀)
    rw [Finset.insert_erase hi] at h'
    linarith
  have h := Finset.sum_sdiff_sub_sum_sdiff (s₁ := S) (s₂ := S₀) (f := fun i ↦ a {i} - a ∅)
  rw [Finset.sum_congr rfl fun i hi ↦ hout (Finset.mem_sdiff.mp hi).2,
    Finset.sum_congr rfl fun i hi ↦ hin (Finset.mem_sdiff.mp hi).1] at h
  have hcard : (S ∆ S₀).card = (S \ S₀).card + (S₀ \ S).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [hsum S, hsum S₀, hcard]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h
  push_cast
  linarith

/-- If adding an element to a finite set changes `a` by one, so does flipping an element. -/
private theorem apply_symmDiff_singleton [DecidableEq σ] {a : Finset σ → ℤ}
    (ha : ∀ ⦃S : Finset σ⦄ ⦃i : σ⦄, i ∉ S → a (insert i S) = a S + 1 ∨ a (insert i S) = a S - 1)
    (S : Finset σ) (i : σ) : a (S ∆ {i}) = a S + 1 ∨ a (S ∆ {i}) = a S - 1 := by
  by_cases hi : i ∈ S
  · have h := ha (Finset.notMem_erase i S)
    rw [Finset.insert_erase hi] at h
    rw [symmDiff_of_ge (Finset.singleton_subset_iff.mpr hi), ← Finset.erase_eq]
    omega
  · rw [(Finset.disjoint_singleton_right.mpr hi).symmDiff_eq_sup, Finset.union_comm,
      ← Finset.insert_eq]
    exact ha hi

/-! ### Half-twists -/

/-- The half-twist `E(D_S / 2)` of an Iwahori bundle `E` of rank two, where `D_S = ∑_{i ∈ S} Dᵢ` for
a finite set `S`: the member `E(d)` whose index `d` is the indicator function of `S`. -/
abbrev halfTwist (E : IwahoriBundle D 2) (S : Finset σ) : FixedRank X 2 :=
  (toFixedRank D 2 (∑ i ∈ S, Finsupp.single i 1)).obj E

private theorem sum_single_mono {S T : Finset σ} (h : S ⊆ T) :
    ∑ i ∈ S, Finsupp.single i (1 : ℤ) ≤ ∑ i ∈ T, Finsupp.single i 1 :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Finsupp.single_nonneg.mpr zero_le_one

private theorem sum_single_insert [DecidableEq σ] {S : Finset σ} {i : σ} (hi : i ∉ S) :
    ∑ j ∈ insert i S, Finsupp.single j (1 : ℤ) = ∑ j ∈ S, Finsupp.single j 1 + Finsupp.single i 1 :=
  (Finset.sum_insert hi).trans (add_comm _ _)

section HalfTwist

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X] (E :
IwahoriBundle D 2)

/-- For a line `L` of the generic fiber of `E(0)`, the value of `deg M - deg (E(D_S / 2) / M)` for
the line subbundle `M` of `E(D_S / 2)` corresponding to `L`, as a function of `S`. -/
private def index (L : ℙ X.functionField ((genericFiber X).obj (E.halfTwist ∅).obj).obj)
    (S : Finset σ) : ℤ :=
  instabilityAlong k (E.halfTwist S) (E.mapLine (homOfLE (sum_single_mono S.empty_subset)) L)

private theorem exists_index_eq (S : Finset σ) :
    ∃ L, index k E L S = instability k (E.halfTwist S) := by
  obtain ⟨L, hL⟩ := exists_instabilityAlong_eq k (E.halfTwist S)
  obtain ⟨L, rfl⟩ := (E.bijective_mapLine (homOfLE (sum_single_mono S.empty_subset))).2 L
  exact ⟨L, hL⟩

private theorem index_symmDiff [DecidableEq σ] [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
    (L) (S : Finset σ) (i : σ) :
    index k E L (S ∆ {i}) = index k E L S + 1 ∨ index k E L (S ∆ {i}) = index k E L S - 1 := by
  refine apply_symmDiff_singleton (fun S i hi ↦ ?_) S i
  have h := E.instabilityAlong_mapLine_eq_add_one_or_sub_one k i
    (homOfLE (sum_single_mono (S.subset_insert i))) (sum_single_insert hi)
    (E.mapLine (homOfLE (sum_single_mono S.empty_subset)) L)
  rwa [mapLine_mapLine] at h

private theorem index_add_index [DecidableEq σ]
    (hD : Pairwise (Function.onFun Disjoint fun i ↦ (D i).support)) (L)
    ⦃S : Finset σ⦄ ⦃i j : σ⦄ (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    index k E L S + index k E L (insert j (insert i S)) =
      index k E L (insert i S) + index k E L (insert j S) := by
  have hj' : j ∉ insert i S := by simp [hj, hij.symm]
  have h := E.instabilityAlong_add_instabilityAlong k (hD hij)
    (homOfLE (sum_single_mono (S.subset_insert i))) (homOfLE (sum_single_mono (S.subset_insert j)))
    (homOfLE (sum_single_mono ((insert i S).subset_insert j)))
    (homOfLE (sum_single_mono (Finset.insert_subset_insert j (S.subset_insert i))))
    (sum_single_insert hi) (sum_single_insert hj)
    ((sum_single_insert hj').trans (congrArg (· + _) (sum_single_insert hi)))
    (E.mapLine (homOfLE (sum_single_mono S.empty_subset)) L)
  rwa [mapLine_mapLine, mapLine_mapLine, mapLine_mapLine] at h

/-- **Rotating one flag changes the instability by one.** -/
theorem instability_halfTwist_symmDiff_singleton [DecidableEq σ]
    [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))] (S : Finset σ) (i : σ) :
    instability k (E.halfTwist (S ∆ {i})) = instability k (E.halfTwist S) + 1 ∨
      instability k (E.halfTwist (S ∆ {i})) = instability k (E.halfTwist S) - 1 :=
  apply_symmDiff_singleton (a := fun S ↦ instability k (E.halfTwist S)) (fun S i hi ↦
    instability_eq_add_one_or_sub_one
      (E.toFixedRankMap (homOfLE (sum_single_mono (S.subset_insert i)))).hom
      (E.vectorBundleDegree_toFixedRank_obj_of_isIso k
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le i (sum_single_insert hi))) S i

private theorem index_eq_add_card_symmDiff [DecidableEq σ]
    [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
    (hD : Pairwise (Function.onFun Disjoint fun i ↦ (D i).support)) {S₀ : Finset σ}
    (h₀ : 0 < instability k (E.halfTwist S₀))
    (hmin : ∀ i, instability k (E.halfTwist S₀) ≤ instability k (E.halfTwist (S₀ ∆ {i}))) {L}
    (hL : index k E L S₀ = instability k (E.halfTwist S₀)) (S : Finset σ) :
    index k E L S = instability k (E.halfTwist S₀) + (S ∆ S₀).card := by
  rw [← hL]
  refine apply_eq_add_card_symmDiff (index_add_index k E hD L) (fun i ↦ ?_) S
  refine (index_symmDiff k E L S₀ i).resolve_right fun h ↦ ?_
  -- Otherwise `L` still computes the instability after the flip, which has then decreased.
  have h' : instability k (E.halfTwist (S₀ ∆ {i})) = index k E L (S₀ ∆ {i}) :=
    instability_eq_of_nonneg (by change 0 ≤ index k E L (S₀ ∆ {i}); omega)
  have := hmin i
  omega

/-- **Instability of the half-twists around a positive local minimum.** If the half-twist by `S₀`
has positive instability and no single flip `S₀ ∆ {i}` has smaller instability, then the instability
of the half-twist by any `S` is that of the half-twist by `S₀` plus the number of elements of
`S ∆ S₀`. -/
theorem instability_halfTwist_eq_add_card_symmDiff [DecidableEq σ]
    [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
    (hD : Pairwise (Function.onFun Disjoint fun i ↦ (D i).support)) {S₀ : Finset σ}
    (h₀ : 0 < instability k (E.halfTwist S₀))
    (hmin : ∀ i, instability k (E.halfTwist S₀) ≤ instability k (E.halfTwist (S₀ ∆ {i})))
    (S : Finset σ) :
    instability k (E.halfTwist S) = instability k (E.halfTwist S₀) + (S ∆ S₀).card := by
  obtain ⟨L, hL⟩ := exists_index_eq k E S₀
  have h := index_eq_add_card_symmDiff k E hD h₀ hmin hL S
  rw [← h]
  exact instability_eq_of_nonneg (by change 0 ≤ index k E L S; omega)

/-- **The common maximal line.** Under the hypotheses of
`instability_halfTwist_eq_add_card_symmDiff`, the maximal line subbundles of all half-twists of `E`
come from one line of the generic fiber of `E(0)`. -/
theorem existsUnique_line_instabilityAlong_eq [DecidableEq σ]
    [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
    (hD : Pairwise (Function.onFun Disjoint fun i ↦ (D i).support)) {S₀ : Finset σ}
    (h₀ : 0 < instability k (E.halfTwist S₀))
    (hmin : ∀ i, instability k (E.halfTwist S₀) ≤ instability k (E.halfTwist (S₀ ∆ {i}))) :
    ∃! L : ℙ X.functionField ((genericFiber X).obj ((toFixedRank D 2 0).obj E).obj).obj,
      ∀ (S : Finset σ) (f : 0 ⟶ ∑ i ∈ S, Finsupp.single i 1),
        instabilityAlong k (E.halfTwist S) (E.mapLine f L) = instability k (E.halfTwist S) := by
  obtain ⟨L, hL⟩ := exists_index_eq k E S₀
  refine ⟨L, fun S f ↦ ?_, fun L' hL' ↦ ?_⟩
  · rw [instability_halfTwist_eq_add_card_symmDiff k E hD h₀ hmin S,
      ← index_eq_add_card_symmDiff k E hD h₀ hmin hL S]
    rfl
  · have f : (0 : σ →₀ ℤ) ⟶ ∑ i ∈ S₀, Finsupp.single i 1 :=
      homOfLE (sum_single_mono S₀.empty_subset)
    exact (E.bijective_mapLine f).1 ((existsUnique_instabilityAlong_eq h₀).unique (hL' S₀ f) hL)

variable {k E} in
/-- **Twisting by a line bundle does not change the instabilities of the half-twists.** -/
theorem instability_halfTwist_actionObj (N : InvertibleSheaf X) (S : Finset σ) :
    instability k ((N ⊙ₗ E : IwahoriBundle D 2).halfTwist S) = instability k (E.halfTwist S) := by
  rw [← instability_twist (E.halfTwist S) N]
  exact instability_congr (eqToIso (actionObj_obj_obj N E _) ≪≫ β_ _ _ ≪≫
    eqToIso (twist_obj_obj (E.halfTwist S) N).symm)

/-! ### The parabolic instability -/

variable [Fintype σ]

/-- The *parabolic instability* of an Iwahori bundle `E` of rank two on a normal curve, along
finitely many level points: the minimum of the instabilities of the half-twists `E(D_S / 2)` over
the sets `S` of level points. -/
def parabolicInstability : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : Finset σ ↦ instability k (E.halfTwist S)

/-- The parabolic instability is at most the instability of every half-twist. -/
theorem parabolicInstability_le (S : Finset σ) :
    parabolicInstability k E ≤ instability k (E.halfTwist S) :=
  Finset.inf'_le _ (Finset.mem_univ S)

/-- The minimum defining the parabolic instability is attained. -/
theorem exists_instability_halfTwist_eq :
    ∃ S, instability k (E.halfTwist S) = parabolicInstability k E := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun S : Finset σ ↦
    instability k (E.halfTwist S)
  exact ⟨S, hS.symm⟩

/-- Without level points, the parabolic instability is the instability of the underlying bundle. -/
theorem parabolicInstability_of_isEmpty [IsEmpty σ] :
    parabolicInstability k E = instability k ((toFixedRank D 2 0).obj E) := by
  obtain ⟨S, hS⟩ := exists_instability_halfTwist_eq k E
  rw [← hS, Finset.eq_empty_of_isEmpty S]
  rfl

variable {k E}

/-- **The instabilities of the half-twists of a purely unstable bundle.** If the parabolic
instability `N` of `E` is positive and is the instability of the half-twist by `S₀`, then the
instability of the half-twist by any `S` is `N + |S ∆ S₀|`. -/
theorem instability_halfTwist_eq_parabolicInstability_add_card_symmDiff [DecidableEq σ]
    [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
    (hD : Pairwise (Function.onFun Disjoint fun i ↦ (D i).support))
    (hE : 0 < parabolicInstability k E) {S₀ : Finset σ}
    (hS₀ : instability k (E.halfTwist S₀) = parabolicInstability k E) (S : Finset σ) :
    instability k (E.halfTwist S) = parabolicInstability k E + (S ∆ S₀).card := by
  rw [← hS₀] at hE ⊢
  exact instability_halfTwist_eq_add_card_symmDiff k E hD hE
    (fun i ↦ hS₀.trans_le (parabolicInstability_le k E _)) S

/-- **The minimizing divisor is unique**: if the parabolic instability of `E` is positive, then it
is the instability of exactly one half-twist of `E`. -/
theorem existsUnique_instability_halfTwist_eq
    [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
    (hD : Pairwise (Function.onFun Disjoint fun i ↦ (D i).support))
    (hE : 0 < parabolicInstability k E) :
    ∃! S, instability k (E.halfTwist S) = parabolicInstability k E := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_instability_halfTwist_eq k E
  refine ⟨S₀, hS₀, fun S hS ↦ ?_⟩
  have h := instability_halfTwist_eq_parabolicInstability_add_card_symmDiff hD hE hS₀ S
  rw [hS] at h
  exact symmDiff_eq_bot.mp (Finset.card_eq_zero.mp (by omega))

/-- Isomorphic Iwahori bundles have the same parabolic instability. -/
theorem parabolicInstability_congr {F : IwahoriBundle D 2} (e : E ≅ F) :
    parabolicInstability k E = parabolicInstability k F :=
  Finset.inf'_congr _ rfl fun _ _ ↦ instability_congr <|
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((isConstantRank X 2).ι.mapIso ((toFixedRank D 2 _).mapIso e))

/-- **The parabolic instability is an invariant of the associated `PGL₂`-bundle**: twisting by a
line bundle does not change it. -/
@[simp]
theorem parabolicInstability_actionObj (N : InvertibleSheaf X) :
    parabolicInstability k (N ⊙ₗ E : IwahoriBundle D 2) = parabolicInstability k E :=
  Finset.inf'_congr _ rfl fun S _ ↦ instability_halfTwist_actionObj N S

end HalfTwist

/-! ### The instability index -/

/-- An *instability index* `κ = (D, N)`: a set `D` of level points and a positive integer `N`. -/
@[ext]
structure InstabilityIndex (σ : Type w) where
  /-- The set of level points `D`. -/
  divisor : Finset σ
  /-- The instability `N`. -/
  value : ℤ
  /-- The instability is positive. -/
  value_pos : 0 < value

namespace InstabilityIndex

variable [DecidableEq σ]

/-- The order of instability indices: `(D, N) ≤ (D', N')` if `|D ∆ D'| ≤ N' - N`. -/
instance : PartialOrder (InstabilityIndex σ) where
  le κ κ' := ((κ.divisor ∆ κ'.divisor).card : ℤ) ≤ κ'.value - κ.value
  le_refl κ := by simp
  le_trans κ₁ κ₂ κ₃ h₁ h₂ := by
    have h := (Finset.card_le_card (symmDiff_triangle κ₁.divisor κ₂.divisor κ₃.divisor)).trans
      (Finset.card_union_le _ _)
    zify at h
    linarith
  le_antisymm κ κ' h h' := by
    have h₀ : (κ.divisor ∆ κ'.divisor).card = 0 := by omega
    exact InstabilityIndex.ext (symmDiff_eq_bot.mp (Finset.card_eq_zero.mp h₀)) (by omega)

/-- The defining inequality of the order of instability indices. -/
theorem le_iff {κ κ' : InstabilityIndex σ} :
    κ ≤ κ' ↔ ((κ.divisor ∆ κ'.divisor).card : ℤ) ≤ κ'.value - κ.value :=
  Iff.rfl

end InstabilityIndex

section Index

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X] {E :
IwahoriBundle D 2} [Fintype σ]

/-- The instability index `κ(E) = (D, N)` of a *purely unstable* Iwahori bundle `E` of rank two,
that is, one whose parabolic instability `N` is positive: `D` is the set of level points with `inst
E(D / 2) = N`, which is unique if the level points are disjoint and rational
(`instabilityIndex_eq_iff`). -/
def instabilityIndex (hE : 0 < parabolicInstability k E) : InstabilityIndex σ where
  divisor := (exists_instability_halfTwist_eq k E).choose
  value := parabolicInstability k E
  value_pos := hE

/-- The second entry of the instability index is the parabolic instability. -/
@[simp]
theorem value_instabilityIndex (hE : 0 < parabolicInstability k E) :
    (instabilityIndex hE).value = parabolicInstability k E :=
  (rfl)

/-- The parabolic instability is attained at the first entry of the instability index. -/
@[simp]
theorem instability_halfTwist_divisor_instabilityIndex (hE : 0 < parabolicInstability k E) :
    instability k (E.halfTwist (instabilityIndex hE).divisor) = parabolicInstability k E :=
  (exists_instability_halfTwist_eq k E).choose_spec

variable [∀ i, IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))]
  (hD : Pairwise (Function.onFun Disjoint fun i ↦ (D i).support))
  (hE : 0 < parabolicInstability k E) {κ : InstabilityIndex σ}
include hD

/-- The instability index of `E` is `(D, N)` exactly when `N` is the parabolic instability of `E`
and is attained at `D`. -/
theorem instabilityIndex_eq_iff :
    instabilityIndex hE = κ ↔ parabolicInstability k E = κ.value ∧
      instability k (E.halfTwist κ.divisor) = κ.value := by
  refine ⟨?_, fun ⟨h, h'⟩ ↦ InstabilityIndex.ext ?_ h⟩
  · rintro rfl
    simp
  · exact (existsUnique_instability_halfTwist_eq hD hE).unique (by simp) (h'.trans h.symm)

/-- The instability of any half-twist, in terms of the instability index. -/
theorem instability_halfTwist_eq_value_add_card_symmDiff [DecidableEq σ] (S : Finset σ) :
    instability k (E.halfTwist S) =
      (instabilityIndex hE).value + (S ∆ (instabilityIndex hE).divisor).card :=
  instability_halfTwist_eq_parabolicInstability_add_card_symmDiff hD hE (by simp) S

/-- The instability index of `E` is at most `(D, N)` exactly when `E(D / 2)` has instability at most
`N`. -/
theorem instabilityIndex_le_iff [DecidableEq σ] :
    instabilityIndex hE ≤ κ ↔ instability k (E.halfTwist κ.divisor) ≤ κ.value := by
  rw [instability_halfTwist_eq_value_add_card_symmDiff hD hE, InstabilityIndex.le_iff,
    symmDiff_comm, le_sub_iff_add_le']

/-- The instability index of `E` is at most `(D, N)` exactly when `inst E(D' / 2) ≤ N + |D' ∆ D|`
for every `D'`. These are the inequalities that bound a family of Iwahori bundles by an instability
index. -/
theorem instabilityIndex_le_iff_forall [DecidableEq σ] :
    instabilityIndex hE ≤ κ ↔ ∀ S : Finset σ,
      instability k (E.halfTwist S) ≤ κ.value + (S ∆ κ.divisor).card := by
  refine ⟨fun h S ↦ ?_, fun h ↦ (instabilityIndex_le_iff hD hE).mpr (by simpa using h κ.divisor)⟩
  have h₁ := (Finset.card_le_card (symmDiff_triangle S κ.divisor
    (instabilityIndex hE).divisor)).trans (Finset.card_union_le _ _)
  rw [InstabilityIndex.le_iff, symmDiff_comm] at h
  rw [instability_halfTwist_eq_value_add_card_symmDiff hD hE]
  zify at h₁
  linarith

end Index

end

end TauCeti.AlgebraicGeometry.IwahoriBundle
