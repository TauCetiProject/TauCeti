/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MoebiusAlgebra
import TauCeti.Order.CompleteLattice.Finset
import TauCeti.Topology.Separation.Hausdorff

/-!
# The convex ring and the additive extension of valuations

A *polyconvex set* is a finite union of convex bodies (compact convex sets), and the polyconvex
sets of a real topological vector space form the *convex ring*: it is closed under finite unions
and, in a Hausdorff space, under finite intersections. A functional `φ` on the convex bodies of a
Hausdorff space satisfies the *inclusion–exclusion principle*: for every finite family
`C₁, …, Cₘ` of convex bodies whose union is convex,
`φ (C₁ ∪ ⋯ ∪ Cₘ) = ∑_{∅ ≠ v ⊆ {1, …, m}} (-1)^(#v + 1) φ (⋂_{i ∈ v} Cᵢ)`
(the empty family giving `φ ∅ = 0`), if and only if `φ ∅ = 0` and `φ` agrees on convex bodies
with some additive functional on the convex ring. The extension is then unique, and its value on a
polyconvex set is the inclusion–exclusion sum over *any* representation of it as a finite union
of convex bodies. This is the combinatorial half of Groemer's extension theorem, whose analytic
half says that a valuation continuous for the Hausdorff metric satisfies the inclusion–exclusion
principle (Schneider–Weil, Theorem 14.4.2).

The algebra behind the theorem lives in the Möbius algebra `TauCeti.MoebiusAlgebra ℤ (Set α)` of
the meet-semilattice `(Set α, ∩)`, the integral monoid algebra of the monoid of subsets of `α`
under intersection.
In it every set `A` is an idempotent `[A]`, the inclusion–exclusion sum of a family is the image of
`1 - ∏ i, (1 - [Cᵢ])` under the additive map `[A] ↦ φ A`, and the identities relating the sums of
a union and of an intersection of two families become ring identities among commuting idempotents.

## Main definitions

* `TauCeti.inclusionExclusion φ s C`: the inclusion–exclusion sum
  `∑_{∅ ≠ t ⊆ s} (-1)^(#t + 1) φ (⋂_{i ∈ t} C i)` of a set functional over a finite family.
* `TauCeti.HasInclusionExclusion φ`: `φ` satisfies the inclusion–exclusion principle on convex
  bodies.
* `TauCeti.IsPolyconvex K`: `K` is a finite union of convex bodies.
* `TauCeti.convexRingExtension φ K`: the inclusion–exclusion sum of `φ` over a chosen
  representation of a polyconvex set `K`, and `0` off the convex ring.

## Main results

* `TauCeti.inclusionExclusion_insert`, `TauCeti.inclusionExclusion_image`: the recursion of the
  inclusion–exclusion sum, and its independence of repetitions in the family.
* `TauCeti.isPolyconvex_biUnion`, `TauCeti.isPolyconvex_biInter`: the convex ring is closed under
  finite unions and, in a Hausdorff space, under nonempty finite intersections.
* `TauCeti.convexRingExtension_congr`, `TauCeti.HasInclusionExclusion.congr`: the extension and
  the inclusion–exclusion principle only depend on the values of `φ` on convex bodies.
* `TauCeti.HasInclusionExclusion.inclusionExclusion_eq_of_biUnion_eq`: for `φ` satisfying the
  inclusion–exclusion principle, two finite families of convex bodies with the same union have the
  same inclusion–exclusion sum.
* `TauCeti.HasInclusionExclusion.convexRingExtension_biUnion`,
  `TauCeti.HasInclusionExclusion.convexRingExtension_iUnion`,
  `TauCeti.HasInclusionExclusion.convexRingExtension_eq`: the extension is the inclusion–exclusion
  sum over every representation, and agrees with `φ` on convex bodies.
* `TauCeti.HasInclusionExclusion.convexRingExtension_union_add_inter`: the extension is additive
  on the convex ring.
* `TauCeti.HasInclusionExclusion.eq_convexRingExtension`: it is the only additive functional on the
  convex ring that agrees with `φ` on convex bodies.
* `TauCeti.hasInclusionExclusion_iff_exists_additive_extension`: in a Hausdorff space, `φ`
  satisfies the inclusion–exclusion principle if and only if `φ ∅ = 0` and `φ` has an additive
  extension to the convex ring.
* `TauCeti.hasInclusionExclusion_measureReal`, `TauCeti.convexRingExtension_measureReal`: a measure
  finite on compact sets satisfies the principle, and its extension to the convex ring is the
  measure itself.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Section 14.4,
  pp. 617–620: the convex ring, (14.47), and the extension of additive functionals satisfying the
  inclusion–exclusion principle, Theorem 14.4.1.
* D. A. Klain and G.-C. Rota, *Introduction to Geometric Probability*, Cambridge University Press,
  1997, Chapter 2, for valuations on lattices of sets and their extension from intersectional
  families.
* G.-C. Rota, *On the foundations of combinatorial theory I: Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, for the Möbius algebra of a semilattice.
-/

public section

noncomputable section

open scoped Finset

namespace TauCeti

section InclusionExclusion

variable {α ι κ : Type*}

/-- The **inclusion–exclusion sum** of a set functional `φ` over the finite family `(C i)_{i ∈ s}`:
`∑_{∅ ≠ t ⊆ s} (-1)^(#t + 1) φ (⋂_{i ∈ t} C i)`. For `μ.real`, with `μ` a measure and the `C i`
measurable sets of finite measure, it is `μ.real (⋃_{i ∈ s} C i)`
(`MeasureTheory.measureReal_biUnion_eq_sum_powerset`). -/
def inclusionExclusion (φ : Set α → ℝ) (s : Finset ι) (C : ι → Set α) : ℝ :=
  ∑ t ∈ s.powerset with t.Nonempty, (-1) ^ (#t + 1) * φ (⋂ i ∈ t, C i)

theorem inclusionExclusion_def (φ : Set α → ℝ) (s : Finset ι) (C : ι → Set α) :
    inclusionExclusion φ s C =
      ∑ t ∈ s.powerset with t.Nonempty, (-1) ^ (#t + 1) * φ (⋂ i ∈ t, C i) :=
  (rfl)

/-! ### Inclusion–exclusion in the Möbius algebra of `(Set α, ∩)` -/

open MeetMonoid

/-- The basis element `[A]` of the integral Möbius algebra of `(Set α, ∩)`. -/
private def mob (A : Set α) : MoebiusAlgebra ℤ (Set α) :=
  MonoidAlgebra.single (toMeet A) 1

/-- `[A ∩ B] = [A] * [B]`, since on sets the meet `A ⊓ B` is the intersection `A ∩ B`
(`Set.inf_eq_inter` is a syntactic equality). -/
private theorem mob_inter (A B : Set α) : mob (A ∩ B) = mob A * mob B := by
  unfold mob
  exact MoebiusAlgebra.single_toMeet_inf A B

private theorem mob_univ : mob (Set.univ : Set α) = 1 := by
  unfold mob
  rw [← Set.top_eq_univ, MoebiusAlgebra.single_toMeet_top]

private theorem isIdempotentElem_mob (A : Set α) : IsIdempotentElem (mob A) := by
  unfold mob
  exact MoebiusAlgebra.isIdempotentElem_single_toMeet A

private theorem mob_biInter (t : Finset ι) (C : ι → Set α) :
    mob (⋂ i ∈ t, C i) = ∏ i ∈ t, mob (C i) := by
  unfold mob
  rw [← Finset.inf_set_eq_iInter, MoebiusAlgebra.single_toMeet_finset_inf]

/-- The additive map `[A] ↦ φ A` on the Möbius algebra. -/
private def evalMob (φ : Set α → ℝ) : MoebiusAlgebra ℤ (Set α) →+ ℝ :=
  MonoidAlgebra.liftNC (Int.castAddHom ℝ) fun A ↦ φ (ofMeet A)

private theorem evalMob_mob (φ : Set α → ℝ) (A : Set α) : evalMob φ (mob A) = φ A := by
  simp [evalMob, mob]

private theorem evalMob_neg_one_pow_mul (φ : Set α → ℝ) (n : ℕ) (y : MoebiusAlgebra ℤ (Set α)) :
    evalMob φ ((-1) ^ n * y) = (-1) ^ n * evalMob φ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, neg_one_mul, ih, map_neg, pow_succ]; ring

/-- The element `1 - ∏_{i ∈ s} (1 - [C i])` of the Möbius algebra, whose image under `evalMob φ`
is the inclusion–exclusion sum of `φ` over the family. -/
private def ieMob (s : Finset ι) (C : ι → Set α) : MoebiusAlgebra ℤ (Set α) :=
  1 - ∏ i ∈ s, (1 - mob (C i))

private theorem ieMob_eq_sum (s : Finset ι) (C : ι → Set α) :
    ieMob s C = ∑ t ∈ s.powerset with t.Nonempty, (-1) ^ (#t + 1) * mob (⋂ i ∈ t, C i) := by
  have hprod : ∏ i ∈ s, (1 - mob (C i)) =
      ∑ t ∈ s.powerset, (-1) ^ #t * mob (⋂ i ∈ t, C i) := by
    classical
    simp_rw [Finset.prod_sub (fun _ ↦ (1 : MoebiusAlgebra ℤ (Set α))), Finset.prod_const_one,
      mul_one, ← mob_biInter]
  have hempty : {t ∈ s.powerset | ¬t.Nonempty} = {∅} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact and_iff_right_of_imp fun h ↦ h ▸ s.empty_subset
  rw [ieMob, hprod, ← Finset.sum_filter_add_sum_filter_not s.powerset (·.Nonempty), hempty,
    Finset.sum_singleton]
  simp [mob_univ, pow_succ]

private theorem evalMob_ieMob (φ : Set α → ℝ) (s : Finset ι) (C : ι → Set α) :
    evalMob φ (ieMob s C) = inclusionExclusion φ s C := by
  simp_rw [ieMob_eq_sum, map_sum, evalMob_neg_one_pow_mul, evalMob_mob, inclusionExclusion]

private theorem isIdempotentElem_ieMob (s : Finset ι) (C : ι → Set α) :
    IsIdempotentElem (ieMob s C) := by
  refine IsIdempotentElem.one_sub ?_
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsIdempotentElem.one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (isIdempotentElem_mob _).one_sub.mul ih

private theorem ieMob_inter_right (s : Finset ι) (C : ι → Set α) (A : Set α) :
    ieMob s (fun i ↦ C i ∩ A) = mob A * ieMob s C := by
  simp_rw [ieMob, mob_inter, mul_comm (mob (C _)), (isIdempotentElem_mob A).prod_one_sub_mul]
  ring

/-- Inserting an index multiplies `∏_{i ∈ s} (1 - [C i])` by `1 - [C a]`, also when `a ∈ s`,
since `1 - [C a]` is idempotent. -/
private theorem prod_insert_one_sub_mob [DecidableEq ι] (s : Finset ι) (a : ι) (C : ι → Set α) :
    ∏ i ∈ insert a s, (1 - mob (C i)) = (1 - mob (C a)) * ∏ i ∈ s, (1 - mob (C i)) := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha, ← mul_assoc,
      (isIdempotentElem_mob (C a)).one_sub.eq]
  · rw [Finset.prod_insert ha]

private theorem ieMob_insert [DecidableEq ι] (s : Finset ι) (a : ι) (C : ι → Set α) :
    ieMob (insert a s) C = ieMob s C + mob (C a) - ieMob s (fun i ↦ C i ∩ C a) := by
  rw [ieMob_inter_right, ieMob, ieMob, prod_insert_one_sub_mob]
  ring

private theorem ieMob_image [DecidableEq (Set α)] (s : Finset ι) (C : ι → Set α) :
    ieMob (s.image C) id = ieMob s C := by
  classical
  rw [ieMob, ieMob, sub_right_inj]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.prod_insert ha, ← ih]
    exact prod_insert_one_sub_mob (s.image C) (C a) id

private theorem ieMob_disjSum (s : Finset ι) (u : Finset κ) (C : ι → Set α) (D : κ → Set α) :
    ieMob (s.disjSum u) (Sum.elim C D) = ieMob s C + ieMob u D - ieMob s C * ieMob u D := by
  simp only [ieMob, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr]
  ring

private theorem ieMob_product (s : Finset ι) (u : Finset κ) (C : ι → Set α) (D : κ → Set α) :
    ieMob (s ×ˢ u) (fun p ↦ C p.1 ∩ D p.2) = ieMob s C * ieMob u D := by
  have h (i : ι) : ∏ j ∈ u, (1 - mob (C i ∩ D j)) = 1 - ieMob u D * mob (C i) := by
    simp_rw [mob_inter, (isIdempotentElem_mob (C i)).prod_one_sub_mul, ieMob, mul_comm]
  rw [ieMob, Finset.prod_product, Finset.prod_congr rfl fun i _ ↦ h i,
    (isIdempotentElem_ieMob u D).prod_one_sub_mul]
  unfold ieMob
  ring

/-! ### Identities of the inclusion–exclusion sum -/

@[simp]
theorem inclusionExclusion_empty (φ : Set α → ℝ) (C : ι → Set α) :
    inclusionExclusion φ ∅ C = 0 := by
  rw [← evalMob_ieMob, ieMob, Finset.prod_empty, sub_self, map_zero]

@[simp]
theorem inclusionExclusion_singleton (φ : Set α → ℝ) (C : ι → Set α) (a : ι) :
    inclusionExclusion φ {a} C = φ (C a) := by
  rw [← evalMob_ieMob, ieMob, Finset.prod_singleton, sub_sub_cancel, evalMob_mob]

/-- The **recursion of the inclusion–exclusion sum**: adding a set `C a` to a family adds
`φ (C a)` and subtracts the inclusion–exclusion sum of the family intersected with `C a`. This
holds also when `a ∈ s`. -/
theorem inclusionExclusion_insert [DecidableEq ι] (s : Finset ι) (a : ι) (φ : Set α → ℝ)
    (C : ι → Set α) :
    inclusionExclusion φ (insert a s) C =
      inclusionExclusion φ s C + φ (C a) - inclusionExclusion φ s (fun i ↦ C i ∩ C a) := by
  rw [← evalMob_ieMob, ieMob_insert, map_sub, map_add, evalMob_ieMob, evalMob_mob,
    evalMob_ieMob]

/-- The inclusion–exclusion sum of a family depends only on the finite set of its members:
repeating a member does not change it. -/
theorem inclusionExclusion_image [DecidableEq (Set α)] (φ : Set α → ℝ) (s : Finset ι)
    (C : ι → Set α) : inclusionExclusion φ (s.image C) id = inclusionExclusion φ s C := by
  rw [← evalMob_ieMob, ieMob_image, evalMob_ieMob]

end InclusionExclusion

/-! ### Polyconvex sets and the inclusion–exclusion principle -/

section ConvexRing

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A set functional `φ` **satisfies the inclusion–exclusion principle on convex bodies** if for
every finite set `S` of compact convex sets whose union is convex, `φ (⋃₀ S)` is the
inclusion–exclusion sum of `φ` over `S`. The empty family gives `φ ∅ = 0`
(`TauCeti.HasInclusionExclusion.apply_empty`), and two-element families give additivity
(`TauCeti.HasInclusionExclusion.isConvexValuation`). -/
def HasInclusionExclusion (φ : Set E → ℝ) : Prop :=
  ∀ S : Finset (Set E), (∀ K ∈ S, IsCompact K ∧ Convex ℝ K) → Convex ℝ (⋃₀ (S : Set (Set E))) →
    φ (⋃₀ (S : Set (Set E))) = inclusionExclusion φ S id

theorem hasInclusionExclusion_def {φ : Set E → ℝ} :
    HasInclusionExclusion φ ↔ ∀ S : Finset (Set E), (∀ K ∈ S, IsCompact K ∧ Convex ℝ K) →
      Convex ℝ (⋃₀ (S : Set (Set E))) → φ (⋃₀ (S : Set (Set E))) = inclusionExclusion φ S id :=
  Iff.rfl

/-- A set is **polyconvex** if it is a finite union of compact convex sets. The polyconvex sets
form the *convex ring*. -/
def IsPolyconvex (K : Set E) : Prop :=
  ∃ S : Finset (Set E), (∀ C ∈ S, IsCompact C ∧ Convex ℝ C) ∧ ⋃₀ (S : Set (Set E)) = K

theorem isPolyconvex_def {K : Set E} :
    IsPolyconvex K ↔
      ∃ S : Finset (Set E), (∀ C ∈ S, IsCompact C ∧ Convex ℝ C) ∧ ⋃₀ (S : Set (Set E)) = K :=
  Iff.rfl

/-- A compact convex set is polyconvex. -/
theorem _root_.IsCompact.isPolyconvex {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) :
    IsPolyconvex K :=
  ⟨{K}, by simpa using ⟨hK, hKc⟩, by simp⟩

@[simp]
theorem isPolyconvex_empty : IsPolyconvex (∅ : Set E) :=
  ⟨∅, by simp, by simp⟩

/-- The convex ring is closed under unions. -/
theorem IsPolyconvex.union {K M : Set E} (hK : IsPolyconvex K) (hM : IsPolyconvex M) :
    IsPolyconvex (K ∪ M) := by
  classical
  obtain ⟨S, hS, rfl⟩ := hK
  obtain ⟨T, hT, rfl⟩ := hM
  refine ⟨S ∪ T, fun C hC ↦ ?_, by simp [Set.sUnion_union]⟩
  rcases Finset.mem_union.1 hC with hC | hC
  exacts [hS C hC, hT C hC]

/-- The convex ring is closed under finite unions. -/
theorem isPolyconvex_biUnion {s : Finset ι} {C : ι → Set E}
    (hC : ∀ i ∈ s, IsPolyconvex (C i)) : IsPolyconvex (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hC a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))

/-- The union of a family of polyconvex sets indexed by a finite type is polyconvex. -/
theorem isPolyconvex_iUnion [Finite ι] {C : ι → Set E} (hC : ∀ i, IsPolyconvex (C i)) :
    IsPolyconvex (⋃ i, C i) := by
  have := Fintype.ofFinite ι
  simpa using isPolyconvex_biUnion (s := Finset.univ) fun i _ ↦ hC i

/-- A set is polyconvex if and only if it is the union of finitely many compact convex sets
`C 0, …, C (m - 1)`. -/
theorem isPolyconvex_iff_exists_fin {K : Set E} :
    IsPolyconvex K ↔ ∃ (m : ℕ) (C : Fin m → Set E),
      (∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) ∧ ⋃ i, C i = K := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨#S, fun i ↦ S.equivFin.symm i, fun i ↦ hS _ (S.equivFin.symm i).property, ?_⟩
    rw [S.equivFin.symm.surjective.iUnion_comp (fun C : S ↦ (C : Set E))]
    ext x
    simp
  · rintro ⟨m, C, hC, rfl⟩
    exact isPolyconvex_iUnion fun i ↦ (hC i).1.isPolyconvex (hC i).2

private theorem sUnion_coe {α : Type*} (S : Finset (Set α)) :
    ⋃₀ (S : Set (Set α)) = ⋃ K ∈ S, id K := by
  simp [Set.sUnion_eq_biUnion]

/-- A polyconvex set is compact. -/
theorem IsPolyconvex.isCompact {K : Set E} (hK : IsPolyconvex K) : IsCompact K := by
  obtain ⟨S, hS, rfl⟩ := hK
  exact S.finite_toSet.isCompact_sUnion fun C hC ↦ (hS C hC).1

/-- In a Hausdorff space the convex ring is closed under intersections. -/
theorem IsPolyconvex.inter [T2Space E] {K M : Set E} (hK : IsPolyconvex K)
    (hM : IsPolyconvex M) : IsPolyconvex (K ∩ M) := by
  obtain ⟨S, hS, rfl⟩ := hK
  obtain ⟨T, hT, rfl⟩ := hM
  rw [sUnion_coe, sUnion_coe, ← Finset.set_biUnion_product_inter S T id id]
  refine isPolyconvex_biUnion fun p hp ↦ ?_
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.1 hp
  exact ((hS _ hp₁).1.inter (hT _ hp₂).1).isPolyconvex ((hS _ hp₁).2.inter (hT _ hp₂).2)

/-- In a Hausdorff space the convex ring is closed under nonempty finite intersections. -/
theorem isPolyconvex_biInter [T2Space E] {s : Finset ι} {C : ι → Set E} (hs : s.Nonempty)
    (hC : ∀ i ∈ s, IsPolyconvex (C i)) : IsPolyconvex (⋂ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hC a (Finset.mem_singleton_self a)
    · exact (hC a (Finset.mem_insert_self a s)).inter
        (ih hs' fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))

/-- Every intersection `⋂_{i ∈ t} C i` occurring in the inclusion–exclusion sum over a family of
compact convex sets is compact and convex. -/
private theorem isCompact_convex_biInter_of_mem [T2Space E] {s t : Finset ι} {C : ι → Set E}
    (hC : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) (ht : t ∈ {t ∈ s.powerset | t.Nonempty}) :
    IsCompact (⋂ i ∈ t, C i) ∧ Convex ℝ (⋂ i ∈ t, C i) := by
  obtain ⟨hts, htne⟩ := Finset.mem_filter.1 ht
  have hCt (i : ι) (hi : i ∈ t) := hC i (Finset.mem_powerset.1 hts hi)
  rw [← Finset.set_biInter_coe]
  exact ⟨isCompact_biInter (Finset.coe_nonempty.2 htne) fun i hi ↦ (hCt i hi).1,
    convex_iInter₂ fun i hi ↦ (hCt i hi).2⟩

/-- Two functionals that agree on compact convex sets have the same inclusion–exclusion sums over
finite families of compact convex sets. -/
theorem inclusionExclusion_congr_of_eq_on_convex [T2Space E] {φ ψ : Set E → ℝ}
    (hψφ : ∀ K, IsCompact K → Convex ℝ K → ψ K = φ K) {s : Finset ι} {C : ι → Set E}
    (hC : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) :
    inclusionExclusion ψ s C = inclusionExclusion φ s C := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hCt := isCompact_convex_biInter_of_mem hC ht
  rw [hψφ _ hCt.1 hCt.2]

namespace HasInclusionExclusion

variable {φ : Set E → ℝ}

/-- A functional satisfying the inclusion–exclusion principle vanishes on the empty set. -/
theorem apply_empty (hφ : HasInclusionExclusion φ) : φ ∅ = 0 := by
  simpa using hφ ∅ (by simp) (by simpa using convex_empty)

/-- The inclusion–exclusion principle for a finite indexed family of compact convex sets with
convex union. -/
theorem apply_biUnion (hφ : HasInclusionExclusion φ) {s : Finset ι} {C : ι → Set E}
    (hC : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) (hconv : Convex ℝ (⋃ i ∈ s, C i)) :
    φ (⋃ i ∈ s, C i) = inclusionExclusion φ s C := by
  classical
  have hU : ⋃₀ ((s.image C : Finset (Set E)) : Set (Set E)) = ⋃ i ∈ s, C i := by
    simp [Set.sUnion_image]
  rw [← inclusionExclusion_image, ← hU]
  refine hφ _ (fun K hK ↦ ?_) (hU ▸ hconv)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hK
  exact hC i hi

/-- A functional satisfying the inclusion–exclusion principle is additive on convex bodies. -/
theorem isConvexValuation (hφ : HasInclusionExclusion φ) : IsConvexValuation φ := by
  classical
  rw [isConvexValuation_def]
  intro K M hK hKc hM hMc hKM
  have h := hφ.apply_biUnion (s := {K, M}) (C := id) (by simp [*]) (by simpa using hKM)
  rw [inclusionExclusion_insert, inclusionExclusion_singleton,
    inclusionExclusion_singleton] at h
  simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, id] at h
  rw [h, Set.inter_comm M K]
  ring

/-- In a Hausdorff space the inclusion–exclusion principle only depends on the values of a
functional on compact convex sets. -/
theorem congr [T2Space E] (hφ : HasInclusionExclusion φ) {ψ : Set E → ℝ}
    (hψφ : ∀ K, IsCompact K → Convex ℝ K → ψ K = φ K) : HasInclusionExclusion ψ := by
  intro S hS hconv
  have hcomp : IsCompact (⋃₀ (S : Set (Set E))) :=
    S.finite_toSet.isCompact_sUnion fun C hC ↦ (hS C hC).1
  rw [hψφ _ hcomp hconv, hφ S hS hconv]
  exact (inclusionExclusion_congr_of_eq_on_convex (C := id) hψφ hS).symm

variable [T2Space E]

/-- If `φ` satisfies the inclusion–exclusion principle and the union of `(C i)_{i ∈ s}` is
covered by the union of `(D j)_{j ∈ u}`, all compact convex sets, then the image of the product
`ieMob s C * ieMob u D` in the Möbius algebra is the inclusion–exclusion sum of `φ` over `C`: each
intersection `⋂_{i ∈ t} C i` is the union of its intersections with the `D j`. -/
private theorem evalMob_ieMob_mul (hφ : HasInclusionExclusion φ) {s : Finset ι}
    {C : ι → Set E} (hC : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) {u : Finset κ}
    {D : κ → Set E} (hD : ∀ j ∈ u, IsCompact (D j) ∧ Convex ℝ (D j))
    (hsub : ⋃ i ∈ s, C i ⊆ ⋃ j ∈ u, D j) :
    evalMob φ (ieMob s C * ieMob u D) = inclusionExclusion φ s C := by
  rw [ieMob_eq_sum, Finset.sum_mul, map_sum, inclusionExclusion]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hCt := isCompact_convex_biInter_of_mem hC ht
  obtain ⟨hts, htne⟩ := Finset.mem_filter.1 ht
  have hU : ⋃ j ∈ u, D j ∩ ⋂ i ∈ t, C i = ⋂ i ∈ t, C i := by
    rw [← Set.iUnion₂_inter, Set.inter_eq_right]
    obtain ⟨i₀, hi₀⟩ := htne
    exact (Set.biInter_subset_of_mem hi₀).trans
      ((Set.subset_biUnion_of_mem (Finset.mem_powerset.1 hts hi₀)).trans hsub)
  have hφt : φ (⋂ i ∈ t, C i) = inclusionExclusion φ u fun j ↦ D j ∩ ⋂ i ∈ t, C i := by
    rw [← hφ.apply_biUnion (fun j hj ↦ ⟨(hD j hj).1.inter_right hCt.1.isClosed,
      (hD j hj).2.inter hCt.2⟩) (by rw [hU]; exact hCt.2), hU]
  rw [mul_assoc, evalMob_neg_one_pow_mul, ← ieMob_inter_right, evalMob_ieMob, hφt]

/-- **Independence of the representation.** If `φ` satisfies the inclusion–exclusion principle,
two finite families of compact convex sets with the same union have the same
inclusion–exclusion sum. -/
theorem inclusionExclusion_eq_of_biUnion_eq (hφ : HasInclusionExclusion φ) {s : Finset ι}
    {C : ι → Set E} (hC : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) {u : Finset κ}
    {D : κ → Set E} (hD : ∀ j ∈ u, IsCompact (D j) ∧ Convex ℝ (D j))
    (h : ⋃ i ∈ s, C i = ⋃ j ∈ u, D j) :
    inclusionExclusion φ s C = inclusionExclusion φ u D := by
  rw [← hφ.evalMob_ieMob_mul hC hD h.subset, ← hφ.evalMob_ieMob_mul hD hC h.symm.subset,
    mul_comm]

end HasInclusionExclusion

/-! ### The additive extension to the convex ring -/

open scoped Classical in
/-- The **additive extension** of a set functional `φ` to the convex ring: on a polyconvex set,
the inclusion–exclusion sum of `φ` over a chosen representation of it as a finite union of compact
convex sets, and `0` off the convex ring. When `φ` satisfies the inclusion–exclusion principle the
value does not depend on the representation
(`TauCeti.HasInclusionExclusion.convexRingExtension_biUnion`), agrees with `φ` on convex bodies,
and is additive on the convex ring. -/
def convexRingExtension (φ : Set E → ℝ) (K : Set E) : ℝ :=
  if h : IsPolyconvex K then inclusionExclusion φ h.choose id else 0

theorem convexRingExtension_of_not_isPolyconvex (φ : Set E → ℝ) {K : Set E}
    (hK : ¬IsPolyconvex K) : convexRingExtension φ K = 0 := by
  simp [convexRingExtension, hK]

/-- In a Hausdorff space the extension of a functional to the convex ring only depends on its
values on compact convex sets. -/
theorem convexRingExtension_congr [T2Space E] {φ ψ : Set E → ℝ}
    (hψφ : ∀ K, IsCompact K → Convex ℝ K → ψ K = φ K) :
    convexRingExtension ψ = convexRingExtension φ := by
  ext K
  by_cases hK : IsPolyconvex K
  · simp only [convexRingExtension, hK, ↓reduceDIte]
    exact inclusionExclusion_congr_of_eq_on_convex hψφ hK.choose_spec.1
  · simp [convexRingExtension, hK]

namespace HasInclusionExclusion

variable [T2Space E] {φ : Set E → ℝ}

/-- The extension of a functional satisfying the inclusion–exclusion principle is the
inclusion–exclusion sum over every representation of a polyconvex set. -/
theorem convexRingExtension_biUnion (hφ : HasInclusionExclusion φ) {s : Finset ι}
    {C : ι → Set E} (hC : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) :
    convexRingExtension φ (⋃ i ∈ s, C i) = inclusionExclusion φ s C := by
  have hK := isPolyconvex_biUnion fun i hi ↦ (hC i hi).1.isPolyconvex (hC i hi).2
  simp only [convexRingExtension, hK, ↓reduceDIte]
  obtain ⟨hS, hSK⟩ := hK.choose_spec
  exact hφ.inclusionExclusion_eq_of_biUnion_eq hS hC ((sUnion_coe _).symm.trans hSK)

/-- The extension of a functional satisfying the inclusion–exclusion principle is the
inclusion–exclusion sum over a family of compact convex sets indexed by a finite type. -/
theorem convexRingExtension_iUnion [Fintype ι] (hφ : HasInclusionExclusion φ) {C : ι → Set E}
    (hC : ∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) :
    convexRingExtension φ (⋃ i, C i) = inclusionExclusion φ Finset.univ C := by
  simpa using hφ.convexRingExtension_biUnion (s := Finset.univ) fun i _ ↦ hC i

/-- The extension of a functional satisfying the inclusion–exclusion principle agrees with it on
compact convex sets. -/
theorem convexRingExtension_eq (hφ : HasInclusionExclusion φ) {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) : convexRingExtension φ K = φ K := by
  simpa using hφ.convexRingExtension_biUnion (s := {K}) (C := id) (by simpa using ⟨hK, hKc⟩)

theorem convexRingExtension_empty (hφ : HasInclusionExclusion φ) :
    convexRingExtension φ ∅ = 0 := by
  rw [hφ.convexRingExtension_eq isCompact_empty convex_empty, hφ.apply_empty]

/-- **Additivity of the extension.** The extension of a functional satisfying the
inclusion–exclusion principle is additive on the convex ring. -/
theorem convexRingExtension_union_add_inter (hφ : HasInclusionExclusion φ) {K M : Set E}
    (hK : IsPolyconvex K) (hM : IsPolyconvex M) :
    convexRingExtension φ (K ∪ M) + convexRingExtension φ (K ∩ M) =
      convexRingExtension φ K + convexRingExtension φ M := by
  obtain ⟨S, hS, rfl⟩ := hK
  obtain ⟨T, hT, rfl⟩ := hM
  rw [sUnion_coe S, sUnion_coe T]
  have hST : ∀ x ∈ S.disjSum T, IsCompact (Sum.elim id id x) ∧ Convex ℝ (Sum.elim id id x) := by
    rintro (C | C) hx
    exacts [hS C (Finset.inl_mem_disjSum.1 hx), hT C (Finset.inr_mem_disjSum.1 hx)]
  have hSxT : ∀ p ∈ S ×ˢ T, IsCompact (id p.1 ∩ id p.2) ∧ Convex ℝ (id p.1 ∩ id p.2) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.1 hp
    exact ⟨(hS _ hp₁).1.inter (hT _ hp₂).1, (hS _ hp₁).2.inter (hT _ hp₂).2⟩
  have hU := hφ.convexRingExtension_biUnion hST
  have hI := hφ.convexRingExtension_biUnion hSxT
  rw [Finset.set_biUnion_disjSum] at hU
  simp only [Sum.elim_inl, Sum.elim_inr] at hU
  rw [Finset.set_biUnion_product_inter] at hI
  rw [hU, hI, hφ.convexRingExtension_biUnion (C := id) hS,
    hφ.convexRingExtension_biUnion (C := id) hT,
    ← evalMob_ieMob, ieMob_disjSum, ← evalMob_ieMob, ieMob_product, ← evalMob_ieMob,
    ← evalMob_ieMob, map_sub, map_add]
  ring

end HasInclusionExclusion

/-- An additive functional on the convex ring that vanishes on the empty set is, on the union of
a finite family of compact convex sets, the inclusion–exclusion sum of its values. -/
theorem apply_biUnion_eq_inclusionExclusion [T2Space E] {ψ : Set E → ℝ} (hψ0 : ψ ∅ = 0)
    (hψ : ∀ K M, IsPolyconvex K → IsPolyconvex M → ψ (K ∪ M) + ψ (K ∩ M) = ψ K + ψ M)
    {s : Finset ι} {C : ι → Set E} (hC : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i)) :
    ψ (⋃ i ∈ s, C i) = inclusionExclusion ψ s C := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty => simpa using hψ0
  | insert a s _ ih =>
    have hCs : ∀ i ∈ s, IsCompact (C i) ∧ Convex ℝ (C i) := fun i hi ↦
      hC i (Finset.mem_insert_of_mem hi)
    have hCa := hC a (Finset.mem_insert_self a s)
    have hinter : C a ∩ ⋃ i ∈ s, C i = ⋃ i ∈ s, (C i ∩ C a) := by
      rw [Set.inter_comm, Set.iUnion₂_inter]
    have h := hψ _ _ (hCa.1.isPolyconvex hCa.2)
      (isPolyconvex_biUnion fun i hi ↦ (hCs i hi).1.isPolyconvex (hCs i hi).2)
    rw [hinter, ih fun i hi ↦ ⟨(hCs i hi).1.inter hCa.1, (hCs i hi).2.inter hCa.2⟩,
      ih hCs] at h
    rw [Finset.set_biUnion_insert, inclusionExclusion_insert]
    linarith

namespace HasInclusionExclusion

variable [T2Space E] {φ : Set E → ℝ}

/-- **Uniqueness of the extension.** An additive functional on the convex ring that agrees with
`φ` on compact convex sets is the extension of `φ` on the convex ring. -/
theorem eq_convexRingExtension (hφ : HasInclusionExclusion φ) {ψ : Set E → ℝ}
    (hψ : ∀ K M, IsPolyconvex K → IsPolyconvex M → ψ (K ∪ M) + ψ (K ∩ M) = ψ K + ψ M)
    (hψφ : ∀ K, IsCompact K → Convex ℝ K → ψ K = φ K) {K : Set E} (hK : IsPolyconvex K) :
    ψ K = convexRingExtension φ K := by
  obtain ⟨S, hS, rfl⟩ := hK
  have hψ0 : ψ ∅ = 0 := by rw [hψφ ∅ isCompact_empty convex_empty, hφ.apply_empty]
  rw [sUnion_coe, hφ.convexRingExtension_biUnion (C := id) hS,
    apply_biUnion_eq_inclusionExclusion (C := id) hψ0 hψ hS]
  exact inclusionExclusion_congr_of_eq_on_convex hψφ hS

end HasInclusionExclusion

/-- **The inclusion–exclusion principle characterizes extendability.** A set functional `φ`
satisfies the inclusion–exclusion principle on convex bodies if and only if `φ ∅ = 0` and `φ`
agrees on compact convex sets with some functional additive on the convex ring. -/
theorem hasInclusionExclusion_iff_exists_additive_extension [T2Space E] {φ : Set E → ℝ} :
    HasInclusionExclusion φ ↔ φ ∅ = 0 ∧ ∃ ψ : Set E → ℝ,
      (∀ K M, IsPolyconvex K → IsPolyconvex M → ψ (K ∪ M) + ψ (K ∩ M) = ψ K + ψ M) ∧
        ∀ K, IsCompact K → Convex ℝ K → ψ K = φ K := by
  refine ⟨fun hφ ↦ ⟨hφ.apply_empty, convexRingExtension φ,
    fun K M hK hM ↦ hφ.convexRingExtension_union_add_inter hK hM,
    fun K hK hKc ↦ hφ.convexRingExtension_eq hK hKc⟩, ?_⟩
  rintro ⟨hφ0, ψ, hψ, hψφ⟩ S hS hconv
  have hψ0 : ψ ∅ = 0 := by rw [hψφ ∅ isCompact_empty convex_empty, hφ0]
  have hcomp : IsCompact (⋃₀ (S : Set (Set E))) :=
    S.finite_toSet.isCompact_sUnion fun C hC ↦ (hS C hC).1
  rw [← hψφ _ hcomp hconv, ← inclusionExclusion_congr_of_eq_on_convex (C := id) hψφ hS,
    sUnion_coe]
  exact apply_biUnion_eq_inclusionExclusion hψ0 hψ hS

/-! ### Measures -/

section Measure

open MeasureTheory

variable [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A measure finite on compact sets satisfies the inclusion–exclusion principle on convex
bodies. -/
theorem hasInclusionExclusion_measureReal (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    HasInclusionExclusion μ.real := by
  intro S hS _
  rw [Set.sUnion_eq_biUnion, Finset.set_biUnion_coe]
  exact measureReal_biUnion_eq_sum_powerset (fun K hK ↦ (hS K hK).1.isClosed.measurableSet)
    fun K hK ↦ (hS K hK).1.measure_lt_top.ne

/-- The extension of a measure finite on compact sets to the convex ring is the measure itself. -/
theorem convexRingExtension_measureReal (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {K : Set E} (hK : IsPolyconvex K) : convexRingExtension μ.real K = μ.real K :=
  ((hasInclusionExclusion_measureReal μ).eq_convexRingExtension
    (fun _ _ hK hM ↦ measureReal_union_add_inter₀ hM.isCompact.isClosed.nullMeasurableSet
      hK.isCompact.measure_lt_top.ne hM.isCompact.measure_lt_top.ne)
    (fun _ _ _ ↦ rfl) hK).symm

end Measure

end ConvexRing

end TauCeti
