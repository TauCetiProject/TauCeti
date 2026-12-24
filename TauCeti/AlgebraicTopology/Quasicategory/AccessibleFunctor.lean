/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalFilteredColimit
import Mathlib.Data.Set.Finite.Lattice

/-!
# Accessible maps of simplicial sets

A map `f : C ⟶ D` of simplicial sets, typically a functor of quasicategories, is *accessible*
(`SSet.IsAccessibleFunctor`) if it preserves `κ`-filtered colimits
(`SSet.PreservesCardinalFilteredColimits`) for some regular cardinal `κ` of the universe `w` of the
diagrams. This is the analogue for quasicategories of Mathlib's
`CategoryTheory.Functor.IsAccessible`. Like Mathlib's predicate, it asks nothing of the source,
whereas Lurie defines accessible functors on accessible quasicategories only. Accessibility is a
hypothesis of the adjoint functor theorem: a functor between presentable quasicategories has a left
adjoint exactly when it is accessible and preserves small limits.

As preserving `κ`-filtered colimits is monotone in `κ`, an accessible map preserves `κ`-filtered
colimits for arbitrarily large regular cardinals `κ`
(`SSet.IsAccessibleFunctor.exists_isRegular_gt`), so finitely many accessible maps preserve
`κ`-filtered colimits for a common `κ`. In particular accessible maps compose.

For nerves of preorders accessibility is automatic when the source is small: a `κ`-filtered diagram
in a preorder `P` with fewer than `κ` elements attains a greatest value, which every monotone map
preserves. So every map from the nerve of a `w`-small preorder to the nerve of a preorder is
accessible (`SSet.isAccessibleFunctor_nerve`). The cardinal matters, however. The monotone map
`(⊤ ≤ ·) : WithTop ℕ → Prop`, which sends only `⊤` to `True`, preserves `ℵ₁`-filtered colimits, as
its source is countable (`SSet.preservesCardinalFilteredColimits_aleph_one_nerve`), but not
`ℵ₀`-filtered colimits, as `⊤` is the colimit of the natural numbers
(`SSet.not_preservesCardinalFilteredColimits_aleph0_nerveMap_top_le`).

## Main declarations

* `SSet.IsAccessibleFunctor f`: the map `f` is accessible.
* `SSet.PreservesCardinalFilteredColimits.isAccessibleFunctor`: a map preserving `κ`-filtered
  colimits for some cardinal `κ`, regular or not, is accessible.
* `SSet.IsAccessibleFunctor.exists_isRegular_gt`: an accessible map preserves `κ`-filtered colimits
  for some regular `κ` above any given cardinal.
* `SSet.IsAccessibleFunctor.of_isIso`, `SSet.IsAccessibleFunctor.comp`,
  `SSet.IsAccessibleFunctor.of_isTerminal`: isomorphisms, composites of accessible maps, and maps to
  a terminal simplicial set are accessible.
* `SSet.preservesCardinalFilteredColimits_nerve_of_hasCardinalLT`: a map from the nerve of a
  preorder with fewer than `κ` elements to the nerve of a preorder preserves `κ`-filtered colimits.
* `SSet.isAccessibleFunctor_nerve`: a map from the nerve of a small preorder to the nerve of a
  preorder is accessible.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.4.2.5, Remark 5.4.2.6 and Corollary 5.5.2.9.
-/

public section

open CategoryTheory Limits Opposite Simplicial Cardinal

universe w u

namespace SSet

/-- A map `f : C ⟶ D` of simplicial sets is *accessible*, relative to a universe `w`, if it
preserves `κ`-filtered colimits for some regular cardinal `κ : Cardinal.{w}`. -/
@[univ_out_params, pp_with_univ]
class IsAccessibleFunctor {C D : SSet.{u}} (f : C ⟶ D) : Prop where
  exists_cardinal (f) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ PreservesCardinalFilteredColimits f κ

variable {C D E : SSet.{u}}

/-- A map that preserves `κ`-filtered colimits is accessible. The cardinal `κ` need not be regular,
since `f` then also preserves `κ'`-filtered colimits for every regular `κ' ≥ κ`. -/
lemma PreservesCardinalFilteredColimits.isAccessibleFunctor (f : C ⟶ D) (κ : Cardinal.{w})
    [PreservesCardinalFilteredColimits f κ] : IsAccessibleFunctor.{w} f where
  exists_cardinal := ⟨Order.succ (κ ⊔ ℵ₀), isRegular_succ le_sup_right,
    .of_le f (le_sup_left.trans (Order.le_succ (κ ⊔ ℵ₀)))⟩

namespace IsAccessibleFunctor

/-- An accessible map preserves `κ`-filtered colimits for some regular cardinal `κ` above any given
cardinal `μ`. -/
theorem exists_isRegular_gt (f : C ⟶ D) [IsAccessibleFunctor.{w} f] (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧ PreservesCardinalFilteredColimits f κ := by
  obtain ⟨κ, hκ, _⟩ := exists_cardinal.{w} f
  exact ⟨Order.succ (μ ⊔ κ), Order.lt_succ_of_le le_sup_left,
    isRegular_succ (hκ.aleph0_le.trans le_sup_right),
    .of_le f (le_sup_right.trans (Order.le_succ (μ ⊔ κ)))⟩

/-- Isomorphisms are accessible. -/
instance of_isIso (f : C ⟶ D) [IsIso f] : IsAccessibleFunctor.{w} f :=
  PreservesCardinalFilteredColimits.isAccessibleFunctor f ℵ₀

/-- The identity is accessible. -/
instance id : IsAccessibleFunctor.{w} (𝟙 C) :=
  of_isIso _

/-- A composite of accessible maps is accessible. -/
instance comp (f : C ⟶ D) (g : D ⟶ E) [IsAccessibleFunctor.{w} f] [IsAccessibleFunctor.{w} g] :
    IsAccessibleFunctor.{w} (f ≫ g) := by
  obtain ⟨κ, _, _⟩ := exists_cardinal.{w} f
  obtain ⟨κ', h, _, _⟩ := exists_isRegular_gt.{w} g κ
  have : PreservesCardinalFilteredColimits f κ' := .of_le f h.le
  exact PreservesCardinalFilteredColimits.isAccessibleFunctor (f ≫ g) κ'

/-- Every map to a terminal simplicial set, such as `Δ[0]`, is accessible. -/
lemma of_isTerminal (f : C ⟶ D) (hD : IsTerminal D) : IsAccessibleFunctor.{w} f :=
  have := PreservesCardinalFilteredColimits.of_isTerminal (κ := ℵ₀) f hD
  PreservesCardinalFilteredColimits.isAccessibleFunctor f ℵ₀

end IsAccessibleFunctor

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Pushing a cocone forward along a map `f` to the nerve of a preorder gives a colimit cocone
exactly when `f` sends the cone point to a least upper bound of its values on the vertices of the
diagram. -/
private lemma isColimit_map_iff_isLUB {K : SSet.{u}} {p : K ⟶ C} {q : K ⟶ nerve Q}
    (f : C ⟶ nerve Q) (h : 𝟙 K ≫ p ≫ f = q) (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit q ((coslice.map (𝟙 K) f h).app _ c) ↔
      IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (f.app _ (p.app _ k)))
        (nerveEquiv (f.app _ ((coslice.π p).app _ c))) := by
  have hπ := ConcreteCategory.congr_hom (congr_app (coslice.map_π (𝟙 K) f h) (op ⦋0⦌)) c
  simp only [comp_app, ConcreteCategory.comp_apply] at hπ
  obtain rfl : p ≫ f = q := by simpa using h
  rw [coslice.isColimit_iff_isLUB, hπ]
  simp only [comp_app, ConcreteCategory.comp_apply]

/-- Let `P` be a preorder with fewer than `κ` elements. Every map from the nerve of `P` to the nerve
of a preorder preserves `κ`-filtered colimits: a `κ`-filtered diagram in `P` attains a greatest
value, and monotone maps preserve greatest values. -/
theorem preservesCardinalFilteredColimits_nerve_of_hasCardinalLT {κ : Cardinal.{w}}
    (hP : HasCardinalLT P κ) (f : nerve P ⟶ nerve Q) : PreservesCardinalFilteredColimits f κ where
  isColimit_map K _ _ p q h c hc := by
    rw [coslice.isColimit_iff_isLUB] at hc
    rw [isColimit_map_iff_isLUB]
    -- Choose a vertex of `K` over each value of `p`; these vertices have edges to a common vertex.
    choose k hk using fun x : Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k) ↦ x.property
    obtain ⟨z, hz⟩ := IsCardinalFiltered.exists_edge (K := K)
      (hP.of_injective _ Subtype.val_injective) k
    -- So the value of `p` at `z` is the greatest one, and the cone point of `c` lies below it.
    have hcz : nerveEquiv ((coslice.π p).app _ c) ≤ nerveEquiv (p.app _ z) :=
      hc.2 fun x hx ↦ (hk ⟨x, hx⟩).symm.trans_le (nerve.le_of_edge p (hz ⟨x, hx⟩).some)
    -- The map `f` is monotone on vertices.
    have hf {a b : (nerve P) _⦋0⦌} (hab : nerveEquiv a ≤ nerveEquiv b) :
        nerveEquiv (f.app _ a) ≤ nerveEquiv (f.app _ b) :=
      nerve.le_of_edge f (nerve.homEquiv.symm (homOfLE hab))
    refine ⟨?_, fun b hb ↦ (hf hcz).trans (hb ⟨z, rfl⟩)⟩
    rintro _ ⟨y, rfl⟩
    exact hf (hc.1 ⟨y, rfl⟩)

/-- Every map from the nerve of a countable preorder to the nerve of a preorder preserves
`ℵ₁`-filtered colimits. -/
theorem preservesCardinalFilteredColimits_aleph_one_nerve [Countable P] (f : nerve P ⟶ nerve Q) :
    PreservesCardinalFilteredColimits f ℵ₁ :=
  preservesCardinalFilteredColimits_nerve_of_hasCardinalLT
    (by simp [HasCardinalLT, Cardinal.lt_aleph_one_iff]) f

/-- Every map from the nerve of a `w`-small preorder to the nerve of a preorder is accessible. -/
instance isAccessibleFunctor_nerve [Small.{w} P] (f : nerve P ⟶ nerve Q) :
    IsAccessibleFunctor.{w} f :=
  let ⟨κ, hκ, hP⟩ := HasCardinalLT.exists_regular_cardinal.{w} P
  ⟨κ, hκ, preservesCardinalFilteredColimits_nerve_of_hasCardinalLT hP f⟩

/-- An accessible map need not preserve `ℵ₀`-filtered colimits. The monotone map
`(⊤ ≤ ·) : WithTop ℕ → Prop`, which sends only `⊤` to `True`, induces a map of nerves that is
accessible by `SSet.isAccessibleFunctor_nerve`, but does not preserve the colimit `⊤` of the natural
numbers, which are all sent to `False`. -/
theorem not_preservesCardinalFilteredColimits_aleph0_nerveMap_top_le :
    ¬ PreservesCardinalFilteredColimits
      (nerveMap (monotone_le (x := (⊤ : WithTop ℕ))).functor) aleph0.{w} := by
  intro H
  -- On vertices, the map of nerves induced by a functor is the functor on objects.
  have hmap {A B : Type} [Preorder A] [Preorder B] (F : A ⥤ B) (x : (nerve A) _⦋0⦌) :
      nerveEquiv ((nerveMap F).app _ x) = F.obj (nerveEquiv x) := by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    rw [nerveMap_app_nerveEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- The diagram of the natural numbers in `WithTop ℕ`.
  let p : nerve ℕ ⟶ nerve (WithTop ℕ) := nerveMap WithTop.coe_mono.functor
  have : (nerve ℕ).IsCardinalFiltered aleph0.{w} := isCardinalFiltered_nerve_iff.2 fun s hs ↦
    Set.Finite.bddAbove ((hasCardinalLT_aleph0_iff s).1 hs)
  have (n : ℕ) : Countable ((nerve ℕ) _⦋n⦌) :=
    Function.Injective.countable (f := fun x : (nerve ℕ) _⦋n⦌ ↦ x.obj) fun _ _ ↦
      nerve.ext_of_isThin
  -- The top element is the least upper bound of the natural numbers.
  have hlub : IsLUB (Set.range fun k : (nerve ℕ) _⦋0⦌ ↦ nerveEquiv (p.app _ k)) ⊤ := by
    refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
    have hb' (n : ℕ) : (n : WithTop ℕ) ≤ b :=
      hb ⟨nerveEquiv.symm n, (hmap WithTop.coe_mono.functor _).trans (by simp)⟩
    induction b with
    | top => exact le_rfl
    | coe m => exact absurd (WithTop.coe_le_coe.1 (hb' (m + 1))) (by simp)
  obtain ⟨c, hc⟩ := (coslice.exists_isColimit_iff_exists_isLUB p).2 ⟨_, hlub⟩
  -- If the map preserved this colimit, `True` would be the least upper bound of copies of `False`.
  have hc' := (isColimit_map_iff_isLUB _ _ c).1 (H.isColimit_map (Category.id_comp _) hc)
  have htop := ((coslice.isColimit_iff_isLUB p c).1 hc).unique hlub
  simp only [p, hmap, htop, Monotone.functor_obj] at hc'
  have hle : ((⊤ : WithTop ℕ) ≤ ⊤) ≤ False :=
    (isLUB_le_iff hc').2 (by rintro _ ⟨k, rfl⟩; simp)
  exact hle le_rfl

end Preorder

end SSet
