/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.Category.QuiverTotal
public import TauCeti.Geometry.Manifold.Foliation.Holonomy.Germ
import TauCeti.Order.Filter.Germ

/-!
# Holonomy equivalence and the holonomy groupoid

Two leafwise paths `γ` and `γ'` of a foliation `F` with the same endpoints are **holonomy
equivalent** (`TauCeti.Foliation.HolonomyEquiv`) when the loop `γ'⁻¹ · γ` has the identity
holonomy germ at their common starting point on a transversal through it. On a manifold modelled on
a finite-dimensional real space without boundary, this condition is independent of the chosen
transversals: it holds exactly when `γ` and `γ'` have the same holonomy germ between any pair of
`C¹` transversals through their endpoints
(`TauCeti.Foliation.holonomyEquiv_iff_holonomyGerm_eq`), or equivalently when `γ'⁻¹ · γ` has the
identity holonomy germ on any `C¹` transversal through the starting point
(`TauCeti.Foliation.holonomyEquiv_iff_holonomyGerm_curveConcatIcc_reverse_eq_id`).

Holonomy equivalence is an equivalence relation on leafwise paths with fixed endpoints that is
compatible with concatenation and reversal, contains leafwise homotopy, and satisfies the groupoid
laws for concatenation and reversal. The **holonomy groupoid** `F.HolonomyGroupoid` has the points
of `M` as objects (wrapped in a structure so that its groupoid instance lives on a dedicated type)
and holonomy equivalence classes of leafwise paths from `x` to `y` as morphisms `x ⟶ y`, with
concatenation `f ≫ g` (first `f`, then `g`) as composition and path reversal as inversion. Holonomy
germs descend to morphisms (`TauCeti.Foliation.HolonomyGroupoid.holonomyGerm`) and separate them
(`TauCeti.Foliation.HolonomyGroupoid.holonomyGerm_inj`). Two objects are connected by a morphism
precisely when they lie on the same leaf (`TauCeti.Foliation.HolonomyGroupoid.range_anchor`), and
when every leafwise loop at `x` has trivial holonomy there is at most one morphism from `x` to any
object (`TauCeti.Foliation.HolonomyGroupoid.subsingleton_hom_of_holonomyGerm_loop_eq_id`); this
applies in particular to any foliation admitting a global foliation chart
(`TauCeti.Foliation.HolonomyGroupoid.subsingleton_hom_of_isFoliationChart_source_eq_univ`).

## Main definitions

* `TauCeti.Foliation.HolonomyEquiv F γ γ'`: holonomy equivalence of leafwise paths with common
  endpoints.
* `TauCeti.Foliation.HolonomyGroupoid F`: the holonomy groupoid of `F`, with its
  `CategoryTheory.Groupoid` instance.
* `TauCeti.Foliation.HolonomyGroupoid.homMk`: the holonomy class of a leafwise path.
* `TauCeti.Foliation.HolonomyGroupoid.holonomyGerm`: the holonomy germ of a morphism between
  transversals.

## References

* A. Connes, *A survey of foliations and operator algebras*, Proc. Sympos. Pure Math. 38, Part 1,
  Amer. Math. Soc. (1982), p. 16.
* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §3.1;
  arXiv:math/0504095v2, p. 23.
-/

public section

noncomputable section

open CategoryTheory Filter Module Set Topology
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti.Foliation

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}

/-- Two leafwise paths `γ` and `γ'` of `F` are **holonomy equivalent** if they share their
endpoints and the loop `curveConcatIcc γ (fun t ↦ γ' (1 - t))`, traversing `γ` and then `γ'` in
reverse, has the identity holonomy germ on some `C¹` transversal through their starting point.
On a manifold modelled on a finite-dimensional real space without boundary this does not depend on
the choice of transversal (`TauCeti.Foliation.holonomyEquiv_iff_holonomyGerm_eq`,
`TauCeti.Foliation.holonomyEquiv_iff_holonomyGerm_curveConcatIcc_reverse_eq_id`). -/
def HolonomyEquiv (F : Foliation I n M k) (γ γ' : ℝ → M) : Prop :=
  F.IsLeafwisePath γ ∧ F.IsLeafwisePath γ' ∧ γ 0 = γ' 0 ∧ γ 1 = γ' 1 ∧
    ∃ (U₀ : TopologicalSpace.Opens (Fin (finrank ℝ E - k) → ℝ)) (ι₀ : U₀ → M) (z₀ : U₀),
      F.IsTransversal 𝓘(ℝ, Fin (finrank ℝ E - k) → ℝ) 1 ι₀ ∧ γ 0 = ι₀ z₀ ∧
        F.holonomyGerm ι₀ ι₀ (curveConcatIcc γ fun t ↦ γ' (1 - t)) z₀ z₀ = (id : U₀ → U₀)

/-- The first path in a holonomy equivalence is leafwise. -/
theorem HolonomyEquiv.isLeafwisePath_left {γ γ' : ℝ → M} (h : F.HolonomyEquiv γ γ') :
    F.IsLeafwisePath γ :=
  h.1

/-- The second path in a holonomy equivalence is leafwise. -/
theorem HolonomyEquiv.isLeafwisePath_right {γ γ' : ℝ → M} (h : F.HolonomyEquiv γ γ') :
    F.IsLeafwisePath γ' :=
  h.2.1

/-- Holonomy-equivalent paths have the same starting point. -/
theorem HolonomyEquiv.zero_eq {γ γ' : ℝ → M} (h : F.HolonomyEquiv γ γ') : γ 0 = γ' 0 :=
  h.2.2.1

/-- Holonomy-equivalent paths have the same ending point. -/
theorem HolonomyEquiv.one_eq {γ γ' : ℝ → M} (h : F.HolonomyEquiv γ γ') : γ 1 = γ' 1 :=
  h.2.2.2.1

end Basic

section HolonomyEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ∞ω}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}

private theorem exists_isTransversal_fin (F : Foliation I n M k) (x : M) :
    ∃ (U : TopologicalSpace.Opens (Fin (finrank ℝ E - k) → ℝ)) (ι : U → M) (z : U),
      F.IsTransversal 𝓘(ℝ, Fin (finrank ℝ E - k) → ℝ) 1 ι ∧ ι z = x := by
  have hk : k ≤ finrank ℝ E := F.finrank_distribution x ▸ Submodule.finrank_le (F.distribution x)
  exact F.exists_isTransversal (Q := Fin (finrank ℝ E - k) → ℝ) (m := 1) le_rfl F.one_le
    (by rw [finrank_fin_fun, Nat.add_sub_of_le hk]) x

section Transversals

variable {G₀ G₁ G₀' G₁' H₀ H₁ H₀' H₁' N₀ N₁ N₀' N₁' : Type*}
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [TopologicalSpace H₀]
  {J₀ : ModelWithCorners ℝ G₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold J₀ 1 N₀]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ G₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ 1 N₁]
  [NormedAddCommGroup G₀'] [NormedSpace ℝ G₀'] [TopologicalSpace H₀']
  {J₀' : ModelWithCorners ℝ G₀' H₀'} [TopologicalSpace N₀'] [ChartedSpace H₀' N₀']
  [IsManifold J₀' 1 N₀']
  [NormedAddCommGroup G₁'] [NormedSpace ℝ G₁'] [TopologicalSpace H₁']
  {J₁' : ModelWithCorners ℝ G₁' H₁'} [TopologicalSpace N₁'] [ChartedSpace H₁' N₁']
  [IsManifold J₁' 1 N₁']

omit [NormedAddCommGroup G₀'] [NormedSpace ℝ G₀'] [TopologicalSpace H₀']
  [TopologicalSpace N₀'] [ChartedSpace H₀' N₀'] [IsManifold J₀' 1 N₀']
  [NormedAddCommGroup G₁'] [NormedSpace ℝ G₁'] [TopologicalSpace H₁']
  [TopologicalSpace N₁'] [ChartedSpace H₁' N₁'] [IsManifold J₁' 1 N₁'] in
private theorem holonomyGerm_eq_of_compTendsto'_reverse_eq_id
    {ι₀ : N₀ → M} {ι₁ : N₁ → M} {z₀ : N₀} {z₁ : N₁}
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hz₁ : J₁.IsInteriorPoint z₁)
    {γ γ' : ℝ → M} (hγ : F.IsLeafwisePath γ) (hγ' : F.IsLeafwisePath γ')
    (hγ₀ : γ 0 = ι₀ z₀) (hγ'₀ : γ' 0 = ι₀ z₀) (hγ₁ : γ 1 = ι₁ z₁) (hγ'₁ : γ' 1 = ι₁ z₁) :
    F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ' z₀ z₁ ↔
      F.holonomyGerm ι₀ ι₀ (curveConcatIcc γ fun t ↦ γ' (1 - t)) z₀ z₀ = (id : N₀ → N₀) := by
  have hcat := holonomyGerm_curveConcatIcc F.one_le hγ hγ'.reverse
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hγ₀ hι₁ hγ₁ hz₁ hι₀
    (by rw [sub_zero, hγ'₁]) (by rw [sub_self, hγ'₀]) hz₀
  rw [hcat]
  constructor
  · intro heq
    exact (Germ.compTendsto'_congr_right _ heq _ _).trans
      (holonomyGerm_reverse_compTendsto'_holonomyGerm F.one_le hγ' hι₀ hγ'₀ hz₀ hι₁ hγ'₁ hz₁)
  · intro hcomp
    have hrev := holonomyGerm_compTendsto'_holonomyGerm_reverse F.one_le hγ' hι₀ hγ'₀ hz₀ hι₁ hγ'₁
      hz₁
    exact (Germ.eq_of_compTendsto'_eq_id
      (tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing)
      (tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing) hrev hcomp).symm

omit [IsManifold J₀' 1 N₀'] in
private theorem holonomyGerm_change_both
    {α₀ : N₀ → M} {α₁ : N₁ → M} {a₀ : N₀} {a₁ : N₁}
    {β₀ : N₀' → M} {β₁ : N₁' → M} {b₀ : N₀'} {b₁ : N₁'}
    (hα₀ : F.IsTransversal J₀ 1 α₀) (ha₀ : J₀.IsInteriorPoint a₀)
    (hα₁ : F.IsTransversal J₁ 1 α₁) (ha₁ : J₁.IsInteriorPoint a₁)
    (hβ₀ : F.IsTransversal J₀' 1 β₀)
    (hβ₁ : F.IsTransversal J₁' 1 β₁) (hb₁ : J₁'.IsInteriorPoint b₁)
    {δ : ℝ → M} (hδ : F.IsLeafwisePath δ)
    (hδ₀ : δ 0 = α₀ a₀) (hδ₁ : δ 1 = α₁ a₁) (hδ₀b : δ 0 = β₀ b₀) (hδ₁b : δ 1 = β₁ b₁) :
    F.holonomyGerm β₀ β₁ δ b₀ b₁ =
      (F.holonomyGerm α₁ β₁ (fun _ ↦ δ 1) a₁ b₁).compTendsto'
        ((F.holonomyGerm α₀ α₁ δ a₀ a₁).compTendsto'
          (F.holonomyGerm β₀ α₀ (fun _ ↦ δ 0) b₀ a₀)
          (tendsto_holonomyGerm hα₀.isSmoothEmbedding.isEmbedding.isInducing))
        ((tendsto_holonomyGerm hα₁.isSmoothEmbedding.isEmbedding.isInducing).compTendsto'
          (tendsto_holonomyGerm hα₀.isSmoothEmbedding.isEmbedding.isInducing)) := by
  rw [holonomyGerm_eq_holonomyGerm_const_compTendsto' F.one_le hδ
      (Eventually.of_forall fun _ ↦ hβ₀.continuous.continuousAt) hδ₀b hα₁ hδ₁ ha₁ hβ₁ hδ₁b hb₁]
  exact Germ.compTendsto'_congr_right _
    (holonomyGerm_eq_compTendsto'_holonomyGerm_const F.one_le hδ hα₀ hδ₀ ha₀ hα₁ hδ₁ ha₁
      (Eventually.of_forall fun _ ↦ hβ₀.continuous.continuousAt) hδ₀b) _ _

omit [IsManifold J₀' 1 N₀'] in
private theorem holonomyGerm_eq_imp_of_transversals
    {α₀ : N₀ → M} {α₁ : N₁ → M} {a₀ : N₀} {a₁ : N₁}
    {β₀ : N₀' → M} {β₁ : N₁' → M} {b₀ : N₀'} {b₁ : N₁'}
    (hα₀ : F.IsTransversal J₀ 1 α₀) (ha₀ : J₀.IsInteriorPoint a₀)
    (hα₁ : F.IsTransversal J₁ 1 α₁) (ha₁ : J₁.IsInteriorPoint a₁)
    (hβ₀ : F.IsTransversal J₀' 1 β₀)
    (hβ₁ : F.IsTransversal J₁' 1 β₁) (hb₁ : J₁'.IsInteriorPoint b₁)
    {γ γ' : ℝ → M} (hγ : F.IsLeafwisePath γ) (hγ' : F.IsLeafwisePath γ')
    (h₀ : γ 0 = α₀ a₀) (h₀' : γ' 0 = α₀ a₀) (h₁ : γ 1 = α₁ a₁) (h₁' : γ' 1 = α₁ a₁)
    (h₀b : γ 0 = β₀ b₀) (h₁b : γ 1 = β₁ b₁)
    (heq : F.holonomyGerm α₀ α₁ γ a₀ a₁ = F.holonomyGerm α₀ α₁ γ' a₀ a₁) :
    F.holonomyGerm β₀ β₁ γ b₀ b₁ = F.holonomyGerm β₀ β₁ γ' b₀ b₁ := by
  have hc₀ : γ' 0 = γ 0 := h₀'.trans h₀.symm
  have hc₁ : γ' 1 = γ 1 := h₁'.trans h₁.symm
  rw [holonomyGerm_change_both hα₀ ha₀ hα₁ ha₁ hβ₀ hβ₁ hb₁ hγ h₀ h₁ h₀b h₁b,
    holonomyGerm_change_both hα₀ ha₀ hα₁ ha₁ hβ₀ hβ₁ hb₁ hγ' h₀' h₁'
      (hc₀.trans h₀b) (hc₁.trans h₁b)]
  congr 1
  · rw [hc₁]
  · simp_rw [heq, hc₀]

omit [NormedAddCommGroup G₀'] [NormedSpace ℝ G₀'] [TopologicalSpace H₀']
  [TopologicalSpace N₀'] [ChartedSpace H₀' N₀'] [IsManifold J₀' 1 N₀']
  [NormedAddCommGroup G₁'] [NormedSpace ℝ G₁'] [TopologicalSpace H₁']
  [TopologicalSpace N₁'] [ChartedSpace H₁' N₁'] [IsManifold J₁' 1 N₁'] in
/-- **Holonomy equivalence is independent of the transversals.** Two leafwise paths with the same
endpoints are holonomy equivalent exactly when they have the same holonomy germ between any pair of
`C¹` transversals through their endpoints. -/
theorem holonomyEquiv_iff_holonomyGerm_eq
    {ι₀ : N₀ → M} {ι₁ : N₁ → M} {z₀ : N₀} {z₁ : N₁}
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hz₁ : J₁.IsInteriorPoint z₁)
    {γ γ' : ℝ → M} (hγ : F.IsLeafwisePath γ) (hγ' : F.IsLeafwisePath γ')
    (hγ₀ : γ 0 = ι₀ z₀) (hγ'₀ : γ' 0 = ι₀ z₀) (hγ₁ : γ 1 = ι₁ z₁) (hγ'₁ : γ' 1 = ι₁ z₁) :
    F.HolonomyEquiv γ γ' ↔ F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ' z₀ z₁ := by
  constructor
  · rintro ⟨-, -, -, -, U₀, α₀, a₀, hα₀, hα₀eq, hloop⟩
    have hα₀' : γ' 0 = α₀ a₀ := (hγ'₀.trans hγ₀.symm).trans hα₀eq
    have heq₀ : F.holonomyGerm α₀ ι₁ γ a₀ z₁ = F.holonomyGerm α₀ ι₁ γ' a₀ z₁ :=
      (holonomyGerm_eq_of_compTendsto'_reverse_eq_id hα₀ BoundarylessManifold.isInteriorPoint
        hι₁ hz₁ hγ hγ' hα₀eq hα₀' hγ₁ hγ'₁).2 hloop
    exact holonomyGerm_eq_imp_of_transversals hα₀ BoundarylessManifold.isInteriorPoint hι₁ hz₁
      hι₀ hι₁ hz₁ hγ hγ' hα₀eq hα₀' hγ₁ hγ'₁ hγ₀ hγ₁ heq₀
  · intro heq
    obtain ⟨U₀, α₀, a₀, hα₀, hα₀eq⟩ := F.exists_isTransversal_fin (γ 0)
    have hα₀γ : γ 0 = α₀ a₀ := hα₀eq.symm
    have hα₀γ' : γ' 0 = α₀ a₀ := (hγ'₀.trans hγ₀.symm).trans hα₀γ
    have heq₀ : F.holonomyGerm α₀ ι₁ γ a₀ z₁ = F.holonomyGerm α₀ ι₁ γ' a₀ z₁ :=
      holonomyGerm_eq_imp_of_transversals hι₀ hz₀ hι₁ hz₁ hα₀
        hι₁ hz₁ hγ hγ' hγ₀ hγ'₀ hγ₁ hγ'₁ hα₀γ hγ₁ heq
    exact ⟨hγ, hγ', hγ₀.trans hγ'₀.symm, hγ₁.trans hγ'₁.symm, U₀, α₀, a₀, hα₀, hα₀γ,
      (holonomyGerm_eq_of_compTendsto'_reverse_eq_id hα₀ BoundarylessManifold.isInteriorPoint
        hι₁ hz₁ hγ hγ' hα₀γ hα₀γ' hγ₁ hγ'₁).1 heq₀⟩

omit [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [TopologicalSpace H₁]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ 1 N₁]
  [NormedAddCommGroup G₀'] [NormedSpace ℝ G₀'] [TopologicalSpace H₀']
  [TopologicalSpace N₀'] [ChartedSpace H₀' N₀'] [IsManifold J₀' 1 N₀']
  [NormedAddCommGroup G₁'] [NormedSpace ℝ G₁'] [TopologicalSpace H₁']
  [TopologicalSpace N₁'] [ChartedSpace H₁' N₁'] [IsManifold J₁' 1 N₁'] in
/-- **Loop characterization of holonomy equivalence.** Two leafwise paths with the same endpoints
are holonomy equivalent exactly when `γ'⁻¹ · γ` has the identity holonomy germ on any `C¹`
transversal through their starting point. -/
theorem holonomyEquiv_iff_holonomyGerm_curveConcatIcc_reverse_eq_id
    {ι₀ : N₀ → M} {z₀ : N₀} (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀)
    {γ γ' : ℝ → M} (hγ : F.IsLeafwisePath γ) (hγ' : F.IsLeafwisePath γ')
    (hγ₀ : γ 0 = ι₀ z₀) (hγ'₀ : γ' 0 = ι₀ z₀) (h₁ : γ 1 = γ' 1) :
    F.HolonomyEquiv γ γ' ↔
      F.holonomyGerm ι₀ ι₀ (curveConcatIcc γ fun t ↦ γ' (1 - t)) z₀ z₀ = (id : N₀ → N₀) := by
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁eq⟩ := F.exists_isTransversal_fin (γ 1)
  rw [holonomyEquiv_iff_holonomyGerm_eq hι₀ hz₀ hι₁ BoundarylessManifold.isInteriorPoint
      hγ hγ' hγ₀ hγ'₀ hz₁eq.symm (h₁.symm.trans hz₁eq.symm),
    holonomyGerm_eq_of_compTendsto'_reverse_eq_id hι₀ hz₀ hι₁ BoundarylessManifold.isInteriorPoint
      hγ hγ' hγ₀ hγ'₀ hz₁eq.symm (h₁.symm.trans hz₁eq.symm)]

omit [NormedAddCommGroup G₀'] [NormedSpace ℝ G₀'] [TopologicalSpace H₀']
  [TopologicalSpace N₀'] [ChartedSpace H₀' N₀'] [IsManifold J₀' 1 N₀']
  [NormedAddCommGroup G₁'] [NormedSpace ℝ G₁'] [TopologicalSpace H₁']
  [TopologicalSpace N₁'] [ChartedSpace H₁' N₁'] [IsManifold J₁' 1 N₁'] in
/-- Holonomy-equivalent paths have the same holonomy germ between any pair of `C¹` transversals
through their endpoints. -/
theorem HolonomyEquiv.holonomyGerm_eq
    {ι₀ : N₀ → M} {ι₁ : N₁ → M} {z₀ : N₀} {z₁ : N₁}
    {γ γ' : ℝ → M} (h : F.HolonomyEquiv γ γ')
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hz₁ : J₁.IsInteriorPoint z₁)
    (hγ₀ : γ 0 = ι₀ z₀) (hγ₁ : γ 1 = ι₁ z₁) :
    F.holonomyGerm ι₀ ι₁ γ z₀ z₁ = F.holonomyGerm ι₀ ι₁ γ' z₀ z₁ :=
  (holonomyEquiv_iff_holonomyGerm_eq hι₀ hz₀ hι₁ hz₁ h.isLeafwisePath_left h.isLeafwisePath_right
    hγ₀ (h.zero_eq.symm.trans hγ₀) hγ₁ (h.one_eq.symm.trans hγ₁)).1 h

end Transversals

namespace HolonomyEquiv

/-- Holonomy equivalence is reflexive on leafwise paths. -/
theorem refl {γ : ℝ → M} (hγ : F.IsLeafwisePath γ) : F.HolonomyEquiv γ γ := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  exact (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint hγ hγ hz₀.symm hz₀.symm hz₁.symm hz₁.symm).2 rfl

/-- Holonomy equivalence is symmetric. -/
theorem symm {γ γ' : ℝ → M} (h : F.HolonomyEquiv γ γ') : F.HolonomyEquiv γ' γ := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint h.isLeafwisePath_right h.isLeafwisePath_left
    (h.zero_eq.symm.trans hz₀.symm) hz₀.symm (h.one_eq.symm.trans hz₁.symm) hz₁.symm).2 ?_
  exact (h.holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint hz₀.symm hz₁.symm).symm

/-- Holonomy equivalence is transitive. -/
theorem trans {γ₁ γ₂ γ₃ : ℝ → M} (h₁ : F.HolonomyEquiv γ₁ γ₂)
    (h₂ : F.HolonomyEquiv γ₂ γ₃) : F.HolonomyEquiv γ₁ γ₃ := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ₁ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ₁ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint h₁.isLeafwisePath_left h₂.isLeafwisePath_right
    hz₀.symm ((h₁.zero_eq.trans h₂.zero_eq).symm.trans hz₀.symm)
    hz₁.symm ((h₁.one_eq.trans h₂.one_eq).symm.trans hz₁.symm)).2 ?_
  exact (h₁.holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint hz₀.symm hz₁.symm).trans
    (h₂.holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
      hι₁ BoundarylessManifold.isInteriorPoint
      (h₁.zero_eq.symm.trans hz₀.symm) (h₁.one_eq.symm.trans hz₁.symm))

/-- Leafwise homotopic paths are holonomy equivalent. -/
theorem of_isLeafwiseHomotopy {Ψ : ℝ → ℝ → M} {γ γ' : ℝ → M}
    (hΨ : F.IsLeafwiseHomotopy Ψ γ γ') : F.HolonomyEquiv γ γ' := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint hΨ.isLeafwisePath_left hΨ.isLeafwisePath_right
    hz₀.symm (hΨ.path_zero_eq.trans hz₀.symm) hz₁.symm (hΨ.path_one_eq.trans hz₁.symm)).2 ?_
  exact holonomyGerm_eq_of_isLeafwiseHomotopy F.one_le hΨ
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hz₀.symm hι₁ hz₁.symm
    BoundarylessManifold.isInteriorPoint

/-- Leafwise paths that agree on `[0, 1]` are holonomy equivalent. -/
theorem of_eqOn {γ γ' : ℝ → M} (hγ : F.IsLeafwisePath γ)
    (h : EqOn γ γ' (Icc 0 1)) : F.HolonomyEquiv γ γ' := by
  have hγ' : F.IsLeafwisePath γ' := hγ.congr h.symm
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint hγ hγ' hz₀.symm
    ((h (left_mem_Icc.2 zero_le_one)).symm.trans hz₀.symm) hz₁.symm
    ((h (right_mem_Icc.2 zero_le_one)).symm.trans hz₁.symm)).2 ?_
  exact holonomyGerm_congr_path h

/-- Holonomy equivalence is compatible with path concatenation. -/
theorem curveConcatIcc {γ₁ γ₁' γ₂ γ₂' : ℝ → M} (h₁ : F.HolonomyEquiv γ₁ γ₁')
    (h₂ : F.HolonomyEquiv γ₂ γ₂') (hmid : γ₁ 1 = γ₂ 0) :
    F.HolonomyEquiv (TauCeti.curveConcatIcc γ₁ γ₂) (TauCeti.curveConcatIcc γ₁' γ₂') := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ₁ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ₁ 1)
  obtain ⟨U₂, ι₂, z₂, hι₂, hz₂⟩ := F.exists_isTransversal_fin (γ₂ 1)
  have hz₁' : γ₂ 0 = ι₁ z₁ := hmid.symm.trans hz₁.symm
  have hz₁'' : γ₁' 1 = ι₁ z₁ := h₁.one_eq.symm.trans hz₁.symm
  have hz₁''' : γ₂' 0 = ι₁ z₁ := h₂.zero_eq.symm.trans hz₁'
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₂ BoundarylessManifold.isInteriorPoint
    (h₁.isLeafwisePath_left.curveConcatIcc h₂.isLeafwisePath_left hmid)
    (h₁.isLeafwisePath_right.curveConcatIcc h₂.isLeafwisePath_right
      (hz₁''.trans hz₁'''.symm))
    (curveConcatIcc_zero.trans hz₀.symm)
    (curveConcatIcc_zero.trans (h₁.zero_eq.symm.trans hz₀.symm))
    (curveConcatIcc_one.trans hz₂.symm)
    (curveConcatIcc_one.trans (h₂.one_eq.symm.trans hz₂.symm))).2 ?_
  rw [holonomyGerm_curveConcatIcc F.one_le h₁.isLeafwisePath_left h₂.isLeafwisePath_left
      (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hz₀.symm hι₁ hz₁.symm
      BoundarylessManifold.isInteriorPoint hι₂ hz₁' hz₂.symm BoundarylessManifold.isInteriorPoint,
    holonomyGerm_curveConcatIcc F.one_le h₁.isLeafwisePath_right h₂.isLeafwisePath_right
      (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) (h₁.zero_eq.symm.trans hz₀.symm)
      hι₁ hz₁'' BoundarylessManifold.isInteriorPoint hι₂ hz₁''' (h₂.one_eq.symm.trans hz₂.symm)
      BoundarylessManifold.isInteriorPoint,
    h₂.holonomyGerm_eq hι₁ BoundarylessManifold.isInteriorPoint
      hι₂ BoundarylessManifold.isInteriorPoint hz₁' hz₂.symm]
  exact Germ.compTendsto'_congr_right _
    (h₁.holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
      hι₁ BoundarylessManifold.isInteriorPoint hz₀.symm hz₁.symm) _ _

/-- Holonomy equivalence is compatible with path reversal. -/
theorem reverse {γ γ' : ℝ → M} (h : F.HolonomyEquiv γ γ') :
    F.HolonomyEquiv (fun t ↦ γ (1 - t)) (fun t ↦ γ' (1 - t)) := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  have hγ'₀ : γ' 0 = ι₀ z₀ := h.zero_eq.symm.trans hz₀.symm
  have hγ'₁ : γ' 1 = ι₁ z₁ := h.one_eq.symm.trans hz₁.symm
  have hrev := holonomyGerm_reverse_compTendsto'_holonomyGerm F.one_le h.isLeafwisePath_left
    hι₀ hz₀.symm BoundarylessManifold.isInteriorPoint hι₁ hz₁.symm
    BoundarylessManifold.isInteriorPoint
  have hcomp := holonomyGerm_compTendsto'_holonomyGerm_reverse F.one_le h.isLeafwisePath_right
    hι₀ hγ'₀ BoundarylessManifold.isInteriorPoint hι₁ hγ'₁ BoundarylessManifold.isInteriorPoint
  rw [← h.holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint hz₀.symm hz₁.symm] at hcomp
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₁ BoundarylessManifold.isInteriorPoint
    hι₀ BoundarylessManifold.isInteriorPoint h.isLeafwisePath_left.reverse
    h.isLeafwisePath_right.reverse
    (by rw [sub_zero, hz₁]) (by rw [sub_zero, hγ'₁])
    (by rw [sub_self, hz₀]) (by rw [sub_self, hγ'₀])).2 ?_
  exact Germ.eq_of_compTendsto'_eq_id
    (tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing)
    (tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing) hrev hcomp

/-- Prepending the constant path at the starting point gives a holonomy-equivalent path. -/
theorem curveConcatIcc_const_left {γ : ℝ → M} (hγ : F.IsLeafwisePath γ) :
    F.HolonomyEquiv (TauCeti.curveConcatIcc (fun _ ↦ γ 0) γ) γ := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint
    ((isLeafwisePath_const F (γ 0)).curveConcatIcc hγ rfl) hγ
    (curveConcatIcc_zero.trans hz₀.symm) hz₀.symm
    (curveConcatIcc_one.trans hz₁.symm) hz₁.symm).2 ?_
  exact holonomyGerm_curveConcatIcc_const_left F.one_le hγ
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hz₀.symm
    hι₁ hz₁.symm BoundarylessManifold.isInteriorPoint

/-- Appending the constant path at the ending point gives a holonomy-equivalent path. -/
theorem curveConcatIcc_const_right {γ : ℝ → M} (hγ : F.IsLeafwisePath γ) :
    F.HolonomyEquiv (TauCeti.curveConcatIcc γ fun _ ↦ γ 1) γ := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint
    (hγ.curveConcatIcc (isLeafwisePath_const F (γ 1)) rfl) hγ
    (curveConcatIcc_zero.trans hz₀.symm) hz₀.symm
    (curveConcatIcc_one.trans hz₁.symm) hz₁.symm).2 ?_
  exact holonomyGerm_curveConcatIcc_const_right F.one_le hγ
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hz₀.symm
    hι₁ hz₁.symm BoundarylessManifold.isInteriorPoint

/-- Concatenation of leafwise paths is associative up to holonomy equivalence. -/
theorem curveConcatIcc_assoc {γ₁ γ₂ γ₃ : ℝ → M}
    (hγ₁ : F.IsLeafwisePath γ₁) (hγ₂ : F.IsLeafwisePath γ₂) (hγ₃ : F.IsLeafwisePath γ₃)
    (h₁₂ : γ₁ 1 = γ₂ 0) (h₂₃ : γ₂ 1 = γ₃ 0) :
    F.HolonomyEquiv (TauCeti.curveConcatIcc (TauCeti.curveConcatIcc γ₁ γ₂) γ₃)
      (TauCeti.curveConcatIcc γ₁ (TauCeti.curveConcatIcc γ₂ γ₃)) := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ₁ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ₁ 1)
  obtain ⟨U₂, ι₂, z₂, hι₂, hz₂⟩ := F.exists_isTransversal_fin (γ₂ 1)
  obtain ⟨U₃, ι₃, z₃, hι₃, hz₃⟩ := F.exists_isTransversal_fin (γ₃ 1)
  have hL := (hγ₁.curveConcatIcc hγ₂ h₁₂).curveConcatIcc hγ₃ (curveConcatIcc_one.trans h₂₃)
  have hR := hγ₁.curveConcatIcc (hγ₂.curveConcatIcc hγ₃ h₂₃) (h₁₂.trans curveConcatIcc_zero.symm)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₃ BoundarylessManifold.isInteriorPoint hL hR
    (curveConcatIcc_zero.trans (curveConcatIcc_zero.trans hz₀.symm))
    (curveConcatIcc_zero.trans hz₀.symm)
    (curveConcatIcc_one.trans hz₃.symm)
    (curveConcatIcc_one.trans (curveConcatIcc_one.trans hz₃.symm))).2 ?_
  have hc1 := holonomyGerm_curveConcatIcc F.one_le (hγ₁.curveConcatIcc hγ₂ h₁₂) hγ₃
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt)
    (curveConcatIcc_zero.trans hz₀.symm) hι₂ (curveConcatIcc_one.trans hz₂.symm)
    BoundarylessManifold.isInteriorPoint hι₃ (h₂₃.symm.trans hz₂.symm) hz₃.symm
    BoundarylessManifold.isInteriorPoint
  have hc2 := holonomyGerm_curveConcatIcc F.one_le hγ₁ hγ₂
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hz₀.symm
    hι₁ hz₁.symm BoundarylessManifold.isInteriorPoint hι₂ (h₁₂.symm.trans hz₁.symm) hz₂.symm
    BoundarylessManifold.isInteriorPoint
  have hc3 := holonomyGerm_curveConcatIcc F.one_le hγ₁ (hγ₂.curveConcatIcc hγ₃ h₂₃)
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hz₀.symm
    hι₁ hz₁.symm BoundarylessManifold.isInteriorPoint hι₃
    (curveConcatIcc_zero.trans (h₁₂.symm.trans hz₁.symm))
    (curveConcatIcc_one.trans hz₃.symm) BoundarylessManifold.isInteriorPoint
  have hc4 := holonomyGerm_curveConcatIcc F.one_le hγ₂ hγ₃
    (Eventually.of_forall fun _ ↦ hι₁.continuous.continuousAt) (h₁₂.symm.trans hz₁.symm)
    hι₂ hz₂.symm BoundarylessManifold.isInteriorPoint hι₃ (h₂₃.symm.trans hz₂.symm) hz₃.symm
    BoundarylessManifold.isInteriorPoint
  rw [hc1, hc3, hc4]
  exact (Germ.compTendsto'_congr_right _ hc2 _ _).trans <|
    (Germ.compTendsto'_assoc _
      (tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing)
      (tendsto_holonomyGerm hι₂.isSmoothEmbedding.isEmbedding.isInducing)).symm

/-- Traversing a reversed leafwise path followed by the path is holonomy equivalent to the
constant path at its endpoint. -/
theorem reverse_curveConcatIcc {γ : ℝ → M} (hγ : F.IsLeafwisePath γ) :
    F.HolonomyEquiv (TauCeti.curveConcatIcc (fun t ↦ γ (1 - t)) γ) (fun _ ↦ γ 1) := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₁ BoundarylessManifold.isInteriorPoint
    hι₁ BoundarylessManifold.isInteriorPoint
    (hγ.reverse.curveConcatIcc hγ (by rw [sub_self])) (isLeafwisePath_const F (γ 1))
    (curveConcatIcc_zero.trans (by rw [sub_zero, hz₁])) hz₁.symm
    (curveConcatIcc_one.trans hz₁.symm) hz₁.symm).2 ?_
  rw [holonomyGerm_curveConcatIcc F.one_le hγ.reverse hγ
      (Eventually.of_forall fun _ ↦ hι₁.continuous.continuousAt)
      (by rw [sub_zero, hz₁]) hι₀ (by rw [sub_self, hz₀])
      BoundarylessManifold.isInteriorPoint hι₁ hz₀.symm hz₁.symm
      BoundarylessManifold.isInteriorPoint,
    holonomyGerm_compTendsto'_holonomyGerm_reverse F.one_le hγ hι₀ hz₀.symm
      BoundarylessManifold.isInteriorPoint hι₁ hz₁.symm BoundarylessManifold.isInteriorPoint,
    ← hz₁, holonomyGerm_const F.one_le hι₁ one_ne_zero z₁]

/-- Traversing a leafwise path followed by its reverse is holonomy equivalent to the constant path
at its starting point. -/
theorem curveConcatIcc_reverse {γ : ℝ → M} (hγ : F.IsLeafwisePath γ) :
    F.HolonomyEquiv (TauCeti.curveConcatIcc γ fun t ↦ γ (1 - t)) (fun _ ↦ γ 0) := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin (γ 0)
  obtain ⟨U₁, ι₁, z₁, hι₁, hz₁⟩ := F.exists_isTransversal_fin (γ 1)
  refine (holonomyEquiv_iff_holonomyGerm_eq hι₀ BoundarylessManifold.isInteriorPoint
    hι₀ BoundarylessManifold.isInteriorPoint
    (hγ.curveConcatIcc hγ.reverse (by rw [sub_zero])) (isLeafwisePath_const F (γ 0))
    (curveConcatIcc_zero.trans hz₀.symm) hz₀.symm
    (curveConcatIcc_one.trans (by rw [sub_self, hz₀])) hz₀.symm).2 ?_
  rw [holonomyGerm_curveConcatIcc F.one_le hγ hγ.reverse
      (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hz₀.symm
      hι₁ hz₁.symm BoundarylessManifold.isInteriorPoint hι₀
      (by rw [sub_zero, hz₁]) (by rw [sub_self, hz₀]) BoundarylessManifold.isInteriorPoint,
    holonomyGerm_reverse_compTendsto'_holonomyGerm F.one_le hγ hι₀ hz₀.symm
      BoundarylessManifold.isInteriorPoint hι₁ hz₁.symm BoundarylessManifold.isInteriorPoint,
    ← hz₀, holonomyGerm_const F.one_le hι₀ one_ne_zero z₀]

end HolonomyEquiv

end HolonomyEquiv

section HolonomyGroupoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]

/-- The **holonomy groupoid** `Hol(M, F)` of a foliation `F`: its objects are the points of `M`
(wrapped so that the groupoid instance lives on a dedicated type), and its morphisms `x ⟶ y` are
the holonomy equivalence classes of leafwise paths from `x.as` to `y.as`. -/
@[ext]
structure HolonomyGroupoid (F : Foliation I n M k) where
  /-- The underlying point of the foliated manifold. -/
  as : M

namespace HolonomyGroupoid

variable [FiniteDimensional ℝ E] [I.Boundaryless] {F : Foliation I n M k}

/-- The equivalence relation of holonomy equivalence on leafwise paths from `x` to `y`. -/
def homSetoid (F : Foliation I n M k) (x y : M) :
    Setoid {γ : ℝ → M // F.IsLeafwisePath γ ∧ γ 0 = x ∧ γ 1 = y} where
  r p q := F.HolonomyEquiv p.val q.val
  iseqv :=
    { refl := fun p ↦ HolonomyEquiv.refl p.property.1
      symm := HolonomyEquiv.symm
      trans := HolonomyEquiv.trans }

/-- The relation underlying `homSetoid` is `TauCeti.Foliation.HolonomyEquiv`. -/
@[simp]
theorem homSetoid_rel {x y : M}
    {p q : {γ : ℝ → M // F.IsLeafwisePath γ ∧ γ 0 = x ∧ γ 1 = y}} :
    (homSetoid F x y).r p q ↔ F.HolonomyEquiv p.val q.val :=
  Iff.rfl

/-- Morphisms of `F.HolonomyGroupoid`: holonomy equivalence classes of leafwise paths from `x.as`
to `y.as`. -/
@[ext]
structure Hom (x y : F.HolonomyGroupoid) : Type u where
  /-- The underlying quotient class of leafwise paths. -/
  toQuotient : Quotient (homSetoid F x.as y.as)

/-- The categorical groupoid structure on `F.HolonomyGroupoid`: morphisms `x ⟶ y` are holonomy
classes of leafwise paths from `x.as` to `y.as`, composition `f ≫ g` runs through `f` first and
then `g`, and inversion reverses the path. -/
instance instGroupoid : CategoryTheory.Groupoid.{u, u} F.HolonomyGroupoid where
  Hom x y := Hom x y
  id x := ⟨Quotient.mk (homSetoid F x.as x.as)
    ⟨fun _ ↦ x.as, isLeafwisePath_const F x.as, rfl, rfl⟩⟩
  comp {x y z} f g :=
    ⟨Quotient.liftOn₂ f.toQuotient g.toQuotient
      (fun p q ↦ Quotient.mk (homSetoid F x.as z.as)
        ⟨curveConcatIcc p.val q.val,
          p.property.1.curveConcatIcc q.property.1 (p.property.2.2.trans q.property.2.1.symm),
          curveConcatIcc_zero.trans p.property.2.1, curveConcatIcc_one.trans q.property.2.2⟩)
      fun p q _ _ hp hq ↦
        Quotient.sound <| (homSetoid_rel (F := F)).2 <|
          ((homSetoid_rel (F := F)).1 hp).curveConcatIcc ((homSetoid_rel (F := F)).1 hq)
            (p.property.2.2.trans q.property.2.1.symm)⟩
  inv {x y} f :=
    ⟨Quotient.liftOn f.toQuotient
      (fun p ↦ Quotient.mk (homSetoid F y.as x.as)
        ⟨fun t ↦ p.val (1 - t), p.property.1.reverse,
          by dsimp only; rw [sub_zero, p.property.2.2],
          by dsimp only; rw [sub_self, p.property.2.1]⟩)
      fun _ _ h ↦ Quotient.sound <|
        (homSetoid_rel (F := F)).2 ((homSetoid_rel (F := F)).1 h).reverse⟩
  id_comp {_ _} f := f.casesOn fun q ↦ Quotient.inductionOn q fun p ↦
    Hom.ext <| Quotient.sound <| (homSetoid_rel (F := F)).2 <| by
      simpa only [p.property.2.1] using HolonomyEquiv.curveConcatIcc_const_left p.property.1
  comp_id {_ _} f := f.casesOn fun q ↦ Quotient.inductionOn q fun p ↦
    Hom.ext <| Quotient.sound <| (homSetoid_rel (F := F)).2 <| by
      simpa only [p.property.2.2] using HolonomyEquiv.curveConcatIcc_const_right p.property.1
  assoc {_ _ _ _} f g h :=
    f.casesOn fun q₁ ↦ Quotient.inductionOn q₁ fun p₁ ↦
    g.casesOn fun q₂ ↦ Quotient.inductionOn q₂ fun p₂ ↦
    h.casesOn fun q₃ ↦ Quotient.inductionOn q₃ fun p₃ ↦
      Hom.ext <| Quotient.sound <| (homSetoid_rel (F := F)).2
        (HolonomyEquiv.curveConcatIcc_assoc p₁.property.1 p₂.property.1 p₃.property.1
          (p₁.property.2.2.trans p₂.property.2.1.symm) (p₂.property.2.2.trans p₃.property.2.1.symm))
  inv_comp {_ _} f := f.casesOn fun q ↦ Quotient.inductionOn q fun p ↦
    Hom.ext <| Quotient.sound <| (homSetoid_rel (F := F)).2
      (p.property.2.2 ▸ HolonomyEquiv.reverse_curveConcatIcc p.property.1)
  comp_inv {_ _} f := f.casesOn fun q ↦ Quotient.inductionOn q fun p ↦
    Hom.ext <| Quotient.sound <| (homSetoid_rel (F := F)).2
      (p.property.2.1 ▸ HolonomyEquiv.curveConcatIcc_reverse p.property.1)

/-- The holonomy class of a leafwise path from `x.as` to `y.as`. -/
def homMk {x y : F.HolonomyGroupoid} (γ : ℝ → M) (hγ : F.IsLeafwisePath γ)
    (h₀ : γ 0 = x.as) (h₁ : γ 1 = y.as) : x ⟶ y :=
  ⟨Quotient.mk (homSetoid F x.as y.as) ⟨γ, hγ, h₀, h₁⟩⟩

/-- Induction principle for morphisms of `F.HolonomyGroupoid`: every morphism is the holonomy
class of a leafwise path. -/
@[elab_as_elim]
theorem hom_ind {x y : F.HolonomyGroupoid} {motive : (x ⟶ y) → Prop} (f : x ⟶ y)
    (h : ∀ (γ : ℝ → M) (hγ : F.IsLeafwisePath γ) (h₀ : γ 0 = x.as) (h₁ : γ 1 = y.as),
      motive (homMk γ hγ h₀ h₁)) : motive f := by
  cases f with
  | mk q => exact Quotient.inductionOn q fun p ↦ h p.val p.property.1 p.property.2.1 p.property.2.2

/-- Two leafwise paths represent the same morphism in `F.HolonomyGroupoid` exactly when they are
holonomy equivalent. -/
theorem homMk_eq_iff {x y : F.HolonomyGroupoid} {γ γ' : ℝ → M}
    {hγ : F.IsLeafwisePath γ} {h₀ : γ 0 = x.as} {h₁ : γ 1 = y.as}
    {hγ' : F.IsLeafwisePath γ'} {h₀' : γ' 0 = x.as} {h₁' : γ' 1 = y.as} :
    homMk γ hγ h₀ h₁ = homMk γ' hγ' h₀' h₁' ↔ F.HolonomyEquiv γ γ' := by
  rw [Hom.ext_iff, homMk, homMk]
  exact (Quotient.eq (r := homSetoid F x.as y.as)).trans homSetoid_rel

/-- The constant leafwise path at `x` represents the identity morphism. -/
@[simp]
theorem homMk_const (x : F.HolonomyGroupoid) :
    homMk (fun _ ↦ x.as) (isLeafwisePath_const F x.as) rfl rfl = 𝟙 x :=
  (rfl)

/-- Composition of holonomy classes is given by path concatenation. -/
@[simp]
theorem homMk_comp_homMk {x y z : F.HolonomyGroupoid} {γ₁ γ₂ : ℝ → M}
    {hγ₁ : F.IsLeafwisePath γ₁} {h₁₀ : γ₁ 0 = x.as} {h₁₁ : γ₁ 1 = y.as}
    {hγ₂ : F.IsLeafwisePath γ₂} {h₂₀ : γ₂ 0 = y.as} {h₂₁ : γ₂ 1 = z.as} :
    homMk γ₁ hγ₁ h₁₀ h₁₁ ≫ homMk γ₂ hγ₂ h₂₀ h₂₁ =
      homMk (curveConcatIcc γ₁ γ₂) (hγ₁.curveConcatIcc hγ₂ (h₁₁.trans h₂₀.symm))
        (curveConcatIcc_zero.trans h₁₀) (curveConcatIcc_one.trans h₂₁) :=
  (rfl)

/-- Inversion of a holonomy class is given by path reversal. -/
@[simp]
theorem inv_homMk {x y : F.HolonomyGroupoid} {γ : ℝ → M}
    {hγ : F.IsLeafwisePath γ} {h₀ : γ 0 = x.as} {h₁ : γ 1 = y.as} :
    inv (homMk γ hγ h₀ h₁) =
      homMk (fun t ↦ γ (1 - t)) hγ.reverse (by rw [sub_zero, h₁]) (by rw [sub_self, h₀]) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- Leafwise homotopic paths represent the same morphism in `F.HolonomyGroupoid`. -/
theorem homMk_eq_of_isLeafwiseHomotopy {x y : F.HolonomyGroupoid} {Ψ : ℝ → ℝ → M}
    {γ γ' : ℝ → M} (hΨ : F.IsLeafwiseHomotopy Ψ γ γ')
    {hγ : F.IsLeafwisePath γ} {h₀ : γ 0 = x.as} {h₁ : γ 1 = y.as}
    {hγ' : F.IsLeafwisePath γ'} {h₀' : γ' 0 = x.as} {h₁' : γ' 1 = y.as} :
    homMk γ hγ h₀ h₁ = homMk γ' hγ' h₀' h₁' :=
  homMk_eq_iff.2 (HolonomyEquiv.of_isLeafwiseHomotopy hΨ)

section Germ

variable {G₀ G₁ G₂ H₀ H₁ H₂ N₀ N₁ N₂ : Type*}
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [TopologicalSpace H₀]
  {J₀ : ModelWithCorners ℝ G₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold J₀ 1 N₀]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ G₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ 1 N₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [TopologicalSpace H₂]
  {J₂ : ModelWithCorners ℝ G₂ H₂} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ 1 N₂]
  {ι₀ : N₀ → M} {ι₁ : N₁ → M} {ι₂ : N₂ → M} {z₀ : N₀} {z₁ : N₁} {z₂ : N₂}

/-- The holonomy germ of a morphism `f : x ⟶ y` of `F.HolonomyGroupoid` between `C¹` transversals
through `x.as` and `y.as`. -/
def holonomyGerm {x y : F.HolonomyGroupoid} (f : x ⟶ y)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    Germ (𝓝 z₀) N₁ :=
  Quotient.liftOn f.toQuotient (fun p ↦ F.holonomyGerm ι₀ ι₁ p.val z₀ z₁) fun p _ hpq ↦
    (homSetoid_rel.1 hpq).holonomyGerm_eq hι₀ hz₀ hι₁ hz₁ (p.property.2.1.trans hx)
      (p.property.2.2.trans hy)

/-- The holonomy germ of the class of a leafwise path is the holonomy germ of that path. -/
@[simp]
theorem holonomyGerm_homMk {x y : F.HolonomyGroupoid} {γ : ℝ → M}
    (hγ : F.IsLeafwisePath γ) (h₀ : γ 0 = x.as) (h₁ : γ 1 = y.as)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    holonomyGerm (homMk γ hγ h₀ h₁) hι₀ hx hz₀ hι₁ hy hz₁ = F.holonomyGerm ι₀ ι₁ γ z₀ z₁ :=
  (rfl)

/-- The holonomy germ of an identity morphism from a transversal to itself is the identity germ. -/
@[simp]
theorem holonomyGerm_id {x : F.HolonomyGroupoid}
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀) :
    holonomyGerm (𝟙 x) hι₀ hx hz₀ hι₀ hx hz₀ = (id : N₀ → N₀) := by
  rw [← homMk_const x, holonomyGerm_homMk, hx]
  exact holonomyGerm_const F.one_le hι₀ one_ne_zero z₀

/-- The holonomy germ of a morphism ending at `z₁` tends to `𝓝 z₁`. -/
theorem tendsto_holonomyGerm {x y : F.HolonomyGroupoid} (f : x ⟶ y)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    (holonomyGerm f hι₀ hx hz₀ hι₁ hy hz₁).Tendsto (𝓝 z₁) :=
  hom_ind f fun _ _ _ _ ↦
    Foliation.tendsto_holonomyGerm hι₁.isSmoothEmbedding.isEmbedding.isInducing

/-- Holonomy germs of morphisms compose covariantly: `hol(f ≫ g) = hol(g) ∘ hol(f)`. -/
theorem holonomyGerm_comp {x y z : F.HolonomyGroupoid} (f : x ⟶ y) (g : y ⟶ z)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁)
    (hι₂ : F.IsTransversal J₂ 1 ι₂) (hz : z.as = ι₂ z₂) (hz₂ : J₂.IsInteriorPoint z₂) :
    holonomyGerm (f ≫ g) hι₀ hx hz₀ hι₂ hz hz₂ =
      (holonomyGerm g hι₁ hy hz₁ hι₂ hz hz₂).compTendsto'
        (holonomyGerm f hι₀ hx hz₀ hι₁ hy hz₁)
        (tendsto_holonomyGerm f hι₀ hx hz₀ hι₁ hy hz₁) :=
  hom_ind f fun γ₁ hγ₁ h₁₀ h₁₁ ↦ hom_ind g fun γ₂ hγ₂ h₂₀ h₂₁ ↦ by
    simp only [homMk_comp_homMk, holonomyGerm_homMk]
    exact holonomyGerm_curveConcatIcc F.one_le hγ₁ hγ₂
      (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) (h₁₀.trans hx)
      hι₁ (h₁₁.trans hy) hz₁ hι₂ (h₂₀.trans hy) (h₂₁.trans hz) hz₂

/-- Holonomy germs separate morphisms of `F.HolonomyGroupoid`. -/
theorem holonomyGerm_inj {x y : F.HolonomyGroupoid} {f g : x ⟶ y}
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    holonomyGerm f hι₀ hx hz₀ hι₁ hy hz₁ = holonomyGerm g hι₀ hx hz₀ hι₁ hy hz₁ ↔ f = g :=
  hom_ind f fun _ hγ h₀ h₁ ↦ hom_ind g fun _ hγ' h₀' h₁' ↦ by
    rw [holonomyGerm_homMk, holonomyGerm_homMk, homMk_eq_iff]
    exact (holonomyEquiv_iff_holonomyGerm_eq hι₀ hz₀ hι₁ hz₁ hγ hγ'
      (h₀.trans hx) (h₀'.trans hx) (h₁.trans hy) (h₁'.trans hy)).symm

end Germ

/-- Two objects of `F.HolonomyGroupoid` are joined by a morphism exactly when their underlying
points lie on the same leaf. -/
theorem nonempty_hom_iff_sameLeaf (x y : F.HolonomyGroupoid) :
    Nonempty (x ⟶ y) ↔ F.SameLeaf x.as y.as := by
  rw [sameLeaf_iff_joinedByTangentCurve, joinedByTangentCurve_iff]
  constructor
  · rintro ⟨f⟩
    exact hom_ind f fun γ hγ h₀ h₁ ↦ ⟨γ, hγ, h₀, h₁⟩
  · rintro ⟨γ, hγ, h₀, h₁⟩
    exact ⟨homMk γ hγ h₀ h₁⟩

/-- The image of the source–target map on the arrows of `F.HolonomyGroupoid` is the leaf relation
on `M`. -/
theorem range_anchor :
    Set.range (fun a : Quiver.Total F.HolonomyGroupoid ↦ (a.left.as, a.right.as)) =
      {p : M × M | F.SameLeaf p.1 p.2} := by
  ext ⟨x, y⟩
  simp only [mem_range, Prod.mk.injEq, mem_ofPred_eq, ← nonempty_hom_iff_sameLeaf ⟨x⟩ ⟨y⟩]
  exact ⟨fun ⟨a, hx, hy⟩ ↦ hx ▸ hy ▸ ⟨a.hom⟩, fun ⟨f⟩ ↦ ⟨⟨⟨x⟩, ⟨y⟩, f⟩, rfl, rfl⟩⟩

/-- **Trivial holonomy collapses hom-sets.** If every leafwise loop at `x.as` has the identity
holonomy germ on a `C¹` transversal through `x.as`, then there is at most one morphism from `x` to
any object `y`. -/
theorem subsingleton_hom_of_holonomyGerm_loop_eq_id
    {G₀ H₀ N₀ : Type*}
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [TopologicalSpace H₀]
    {J₀ : ModelWithCorners ℝ G₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold J₀ 1 N₀]
    {ι₀ : N₀ → M} {z₀ : N₀} {x : F.HolonomyGroupoid}
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hloop : ∀ γ : ℝ → M, F.IsLeafwisePath γ → γ 0 = x.as → γ 1 = x.as →
      F.holonomyGerm ι₀ ι₀ γ z₀ z₀ = (id : N₀ → N₀))
    (y : F.HolonomyGroupoid) : Subsingleton (x ⟶ y) :=
  ⟨fun f g ↦ hom_ind f fun γ hγ h₀ h₁ ↦ hom_ind g fun γ' hγ' h₀' h₁' ↦
    homMk_eq_iff.2 <|
      (holonomyEquiv_iff_holonomyGerm_curveConcatIcc_reverse_eq_id hι₀ hz₀ hγ hγ'
        (h₀.trans hx) (h₀'.trans hx) (h₁.trans h₁'.symm)).2 <|
        hloop _ (hγ.curveConcatIcc hγ'.reverse (by rw [sub_zero, h₁, h₁']))
          (curveConcatIcc_zero.trans h₀) (curveConcatIcc_one.trans (by rw [sub_self, h₀']))⟩

/-- **Global foliation charts have trivial holonomy.** If `F` admits a `C^m` foliation chart
(`m ≠ 0`) whose domain is the whole manifold, then there is at most one morphism between any two
objects of `F.HolonomyGroupoid`. -/
theorem subsingleton_hom_of_isFoliationChart_source_eq_univ
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    (hsrc : φ.source = univ) (x y : F.HolonomyGroupoid) : Subsingleton (x ⟶ y) := by
  obtain ⟨U₀, ι₀, z₀, hι₀, hz₀⟩ := F.exists_isTransversal_fin x.as
  refine subsingleton_hom_of_holonomyGerm_loop_eq_id hι₀ hz₀.symm
    BoundarylessManifold.isInteriorPoint (fun γ hγ h₀ h₁ ↦ ?_) y
  obtain ⟨U, Γ, h, hs, hhz₀, he⟩ := exists_isSliding_holonomyGerm_eq F.one_le hγ
    (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) (h₀.trans hz₀.symm)
    hι₀ (h₁.trans hz₀.symm) BoundarylessManifold.isInteriorPoint
  rw [he]
  refine hφ.germ_eq_of_eventually_snd_eq hm hι₀ one_ne_zero
    ((hs.continuousOn hι₀.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
      (hs.isOpen.mem_nhds hs.mem))
    continuousAt_id hhz₀ (hsrc.symm ▸ mem_univ _) ?_
  filter_upwards [hs.isOpen.mem_nhds hs.mem] with z hzU
  have hsnd := hφ.snd_eq_of_isLeafwisePath hm (hs.isLeafwisePath z hzU) subset_rfl
    (fun _ _ ↦ hsrc.symm ▸ mem_univ _) zero_le_one
  rwa [hs.apply_zero z hzU, hs.apply_one z hzU, eq_comm] at hsnd

end HolonomyGroupoid

end HolonomyGroupoid

end TauCeti.Foliation
