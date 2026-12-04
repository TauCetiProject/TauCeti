/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Zorn

/-!
# Downward induction along filtered colimits on a preorder

For a functor `F : α ⥤ Type v` on a preorder `α`, Zorn's lemma gives a downward induction
principle: if every nonempty directed subset `c ⊆ α` admits a cocone along which a predicate `P`
descends from the vertex to some stage of `c`, and `P` holds at every `m` whenever it holds at all
`b > m`, then `P` holds everywhere (`CategoryTheory.Functor.prop_of_cocone_descent`).

Specializing to a natural transformation `π : G ⟶ K` between functors on `α` sending nonempty
directed subsets to colimit cocones yields downward-induction criteria for injectivity and
surjectivity, both in `Type v` and in `AddCommGrpCat.{v}`.

## Main results

* `Order.forall_gt_of_chain_counterexample`: Zorn downward induction on a preorder.
* `CategoryTheory.Functor.prop_of_cocone_descent`: downward induction along cocones for a
  predicate on elements of `F : α ⥤ Type v`.
* `CategoryTheory.Functor.injective_app_of_isColimit`,
  `CategoryTheory.Functor.surjective_app_of_isColimit`: downward induction for injectivity and
  surjectivity of a natural transformation of set-valued functors on a preorder.
* `CategoryTheory.Functor.injective_app_of_isColimit_of_map_eq_zero`,
  `CategoryTheory.Functor.surjective_app_of_isColimit_of_exists_lift`: the corresponding criteria
  for functors `α ⥤ AddCommGrpCat.{v}`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/ProperFunctors.lean` (declarations
  `New.Variety.forall_gt_of_chain_counterexample`, `New.Variety.prop_of_cocone_descent`,
  `New.Variety.injective_of_isFilteredColimit_of_map_eq_zero`,
  `New.Variety.surjective_of_isFilteredColimit_of_exists_lift`); Apache 2.0, Copyright 2026
  Anthropic, PBC. Adapted to Mathlib's `CategoryTheory.Limits.IsColimit` and generalized from
  partial orders and `AddCommGrpCat` to preorders and `Type v`.
-/

public section

open CategoryTheory Limits

universe u v

namespace Order

/-- Downward induction on a preorder via Zorn's lemma: if every nonempty chain of counterexamples
strictly above `a` has an upper bound that is a counterexample, and `P` holds at `m` whenever it
holds strictly above `m`, then `P` holds everywhere strictly above `a`. -/
theorem forall_gt_of_chain_counterexample {α : Type u} [Preorder α] {a : α}
    {P : ∀ b : α, a < b → Prop}
    (h_chain : ∀ c : Set α, (∀ b ∈ c, ∃ h : a < b, ¬P b h) → IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (m : α) (h : a < m), ¬P m h ∧ ∀ b ∈ c, b ≤ m)
    (h_step : ∀ (m : α) (h : a < m), (∀ (b : α) (hb : m < b), P b (h.trans hb)) → P m h)
    (b : α) (hb : a < b) : P b hb := by
  by_contra h_fail
  obtain ⟨m, -, h_max⟩ :
      ∃ m : α, b ≤ m ∧ Maximal (· ∈ {b : α | ∃ h : a < b, ¬P b h}) m := by
    refine zorn_le_nonempty₀ _ (fun c hc_sub hc_chain z hz ↦ ?_) b ⟨hb, h_fail⟩
    obtain ⟨ub, ha_ub, hub_fail, h_le_ub⟩ := h_chain c hc_sub hc_chain ⟨z, hz⟩
    exact ⟨ub, ⟨ha_ub, hub_fail⟩, h_le_ub⟩
  obtain ⟨ha_m, hm_fail⟩ := h_max.prop
  refine hm_fail (h_step m ha_m fun d hd ↦ ?_)
  by_contra hd_fail
  exact h_max.not_gt ⟨ha_m.trans hd, hd_fail⟩ hd

end Order

namespace CategoryTheory.Functor

/-- Downward induction along cocones for a predicate `P` on `F : α ⥤ Type v`. Suppose every
nonempty directed subset `c` of `α` has a cocone satisfying `Q c`, that `P` holding at the vertex
of such a cocone above `a` implies `P` at some member of `c`, and that `P` holds at `m` whenever it
holds strictly above `m`. Then `P` holds at `a`. -/
theorem prop_of_cocone_descent {α : Type u} [Preorder α] {F : α ⥤ Type v}
    {P : ∀ b : α, F.obj b → Prop} {a : α} {y : F.obj a}
    {Q : ∀ c : Set α, Cocone (Subtype.mono_coe (· ∈ c)).functor → Prop}
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c], ∃ m, Q c m)
    (h_desc : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c] (t) (_ : Q c t)
      (hc : ∀ b : c, a < b), ∀ hat : a < t.pt, P t.pt (F.map hat.le.hom y) →
        ∃ b : c, P b (F.map (hc b).le.hom y))
    (h_step : ∀ m u, (∀ b (hb : m < b), P b (F.map hb.le.hom u)) → P m u) : P a y := by
  refine h_step a y (Order.forall_gt_of_chain_counterexample
    (P := fun b hab ↦ P b (F.map hab.le.hom y)) ?_ ?_)
  · intro c hc_sub h_chain ⟨z, hz⟩
    have : IsDirectedOrder c := ⟨h_chain.directed⟩
    have : Nonempty c := ⟨⟨z, hz⟩⟩
    obtain ⟨t, ht⟩ := h_colim (c := c)
    have hc : ∀ b : c, a < b := fun b ↦ (hc_sub b b.property).choose
    have h_le_vertex : ∀ b ∈ c, b ≤ t.pt := fun b hb ↦ leOfHom (t.ι.app ⟨b, hb⟩)
    have hat : a < t.pt := (hc ⟨z, hz⟩).trans_le (h_le_vertex z hz)
    refine ⟨t.pt, hat, fun h_pt ↦ ?_, h_le_vertex⟩
    obtain ⟨d, hd⟩ := h_desc t ht hc hat h_pt
    exact (hc_sub d d.property).choose_spec hd
  · refine fun m ham hm ↦ h_step m (F.map ham.le.hom y) fun b hb ↦ ?_
    rw [← Functor.map_comp_apply]
    exact hm b hb

section TypeValued

variable {α : Type u} [Preorder α] {G K : α ⥤ Type v} {π : G ⟶ K}

/-- Downward induction for injectivity of a natural transformation `π : G ⟶ K` of set-valued
functors on a preorder `α`: if every nonempty directed subset has a cocone sent by `G` to a
colimit cocone, and any two elements in the same fibre of `π.app m` that become equal at all
`b > m` are already equal, then `π.app a` is injective. -/
theorem injective_app_of_isColimit
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor, Nonempty (IsColimit (G.mapCocone m)))
    (h_step : ∀ (m : α) (x₁ x₂ : G.obj m), π.app m x₁ = π.app m x₂ →
      (∀ (b : α) (hmb : m < b), G.map hmb.le.hom x₁ = G.map hmb.le.hom x₂) → x₁ = x₂)
    (a : α) : Function.Injective (π.app a) := by
  intro x₁ x₂ hx
  let GG : α ⥤ Type v :=
    { obj b := G.obj b × G.obj b
      map f := TypeCat.ofHom fun p ↦ (G.map f p.fst, G.map f p.snd) }
  refine prop_of_cocone_descent (F := GG)
    (P := fun b p ↦ π.app b p.fst = π.app b p.snd → p.fst = p.snd)
    (y := (x₁, x₂)) h_colim (fun {c} _ _ t ⟨ht⟩ hc hat h_eq ↦ ?_) (fun m p hm hp ↦ ?_) hx
  · have h_nat : π.app t.pt (G.map hat.le.hom x₁) = π.app t.pt (G.map hat.le.hom x₂) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx]
    have z : c := Classical.arbitrary c
    have h_pt : (G.mapCocone t).ι.app z (G.map (hc z).le.hom x₁) =
        (G.mapCocone t).ι.app z (G.map (hc z).le.hom x₂) := by
      dsimp only [mapCocone_ι_app]
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      exact h_eq h_nat
    obtain ⟨b, f, hb⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht _ _).mp h_pt
    refine ⟨b, fun _ ↦ ?_⟩
    exact (Functor.map_comp_apply G (hc z).le.hom
        ((Subtype.mono_coe (· ∈ c)).functor.map f) x₁).trans
      (hb.trans (Functor.map_comp_apply G (hc z).le.hom
        ((Subtype.mono_coe (· ∈ c)).functor.map f) x₂).symm)
  · exact h_step m p.fst p.snd hp fun b hb ↦ hm b hb (by
      dsimp only [GG, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hp])

/-- Downward induction for surjectivity of a natural transformation `π : G ⟶ K` of set-valued
functors on a preorder `α`: if every nonempty directed subset has a cocone sent by both `G` and `K`
to colimit cocones, and every `y : K.obj m` whose images in `K.obj b` lift along `π.app b` for all
`b > m` already lifts along `π.app m`, then `π.app a` is surjective. -/
theorem surjective_app_of_isColimit
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor,
        Nonempty (IsColimit (G.mapCocone m)) ∧ Nonempty (IsColimit (K.mapCocone m)))
    (h_step : ∀ (m : α) (y : K.obj m),
      (∀ (b : α) (hmb : m < b), ∃ x : G.obj b, π.app b x = K.map hmb.le.hom y) →
      ∃ x : G.obj m, π.app m x = y)
    (a : α) : Function.Surjective (π.app a) := by
  intro y
  refine prop_of_cocone_descent (F := K) (P := fun b u ↦ ∃ x : G.obj b, π.app b x = u) (y := y)
    h_colim (fun {c} _ _ t ⟨⟨htG⟩, ⟨htK⟩⟩ hc hat ⟨x₀, hx₀⟩ ↦ ?_) h_step
  obtain ⟨b, x, rfl⟩ := Types.jointly_surjective_of_isColimit htG x₀
  have h_pt : (K.mapCocone t).ι.app b (π.app b x) =
      (K.mapCocone t).ι.app b (K.map (hc b).le.hom y) :=
    (NatTrans.naturality_apply π (t.ι.app b) x).symm.trans
      (hx₀.trans (Functor.map_comp_apply K (hc b).le.hom (t.ι.app b) y))
  obtain ⟨d, f, hd⟩ := (Types.FilteredColimit.isColimit_eq_iff' htK _ _).mp h_pt
  refine ⟨d, G.map ((Subtype.mono_coe (· ∈ c)).functor.map f) x,
    (NatTrans.naturality_apply π ((Subtype.mono_coe (· ∈ c)).functor.map f) x).trans ?_⟩
  exact hd.trans
    (Functor.map_comp_apply K (hc b).le.hom ((Subtype.mono_coe (· ∈ c)).functor.map f) y).symm

end TypeValued

section AddCommGrp

variable {α : Type u} [Preorder α] [UnivLE.{u, v}]
  {G K : α ⥤ AddCommGrpCat.{v}} {π : G ⟶ K}

/-- Downward induction for injectivity of a natural transformation `π : G ⟶ K` of abelian-group
functors on a preorder `α`: if every nonempty directed subset has a cocone sent by `G` to a
colimit cocone, and every element of `ker (π.app m)` that vanishes at all `b > m` is zero, then
`π.app a` is injective. -/
theorem injective_app_of_isColimit_of_map_eq_zero
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor, Nonempty (IsColimit (G.mapCocone m)))
    (h_step : ∀ (m : α) (x : G.obj m), π.app m x = 0 →
      (∀ (b : α) (hmb : m < b), G.map hmb.le.hom x = 0) → x = 0)
    (a : α) : Function.Injective (π.app a) := by
  refine injective_app_of_isColimit (π := whiskerRight π (forget AddCommGrpCat.{v}))
    (fun {c} _ _ ↦ ?_) (fun m x₁ x₂ hx h_gt ↦ ?_) a
  · have : PreservesColimitsOfShape c (forget AddCommGrpCat.{v}) :=
      (preservesFilteredColimitsOfSize_of_univLE.{v, v, u, u}
        (forget AddCommGrpCat.{v})).preserves_filtered_colimits c
    obtain ⟨m, ⟨hm⟩⟩ := h_colim (c := c)
    exact ⟨m, ⟨isColimitOfPreserves (forget AddCommGrpCat.{v}) hm⟩⟩
  · let x₁' : G.obj m := x₁
    let x₂' : G.obj m := x₂
    have h0 : x₁' = x₂' := sub_eq_zero.mp (h_step m (x₁' - x₂')
      (by rw [map_sub, sub_eq_zero]; exact hx)
      fun b hb ↦ by rw [map_sub, sub_eq_zero]; exact h_gt b hb)
    exact h0

/-- Downward induction for surjectivity of a natural transformation `π : G ⟶ K` of abelian-group
functors on a preorder `α`: if every nonempty directed subset has a cocone sent by `G` and `K`
to colimit cocones, and every `y : K.obj m` whose images in `K.obj b` lift along `π.app b` for all
`b > m` already lifts along `π.app m`, then `π.app a` is surjective. -/
theorem surjective_app_of_isColimit_of_exists_lift
    (h_colim : ∀ {c : Set α} [IsDirectedOrder c] [Nonempty c],
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor,
        Nonempty (IsColimit (G.mapCocone m)) ∧ Nonempty (IsColimit (K.mapCocone m)))
    (h_step : ∀ (m : α) (y : K.obj m),
      (∀ (b : α) (hmb : m < b), ∃ x : G.obj b, π.app b x = K.map hmb.le.hom y) →
      ∃ x : G.obj m, π.app m x = y)
    (a : α) : Function.Surjective (π.app a) := by
  refine surjective_app_of_isColimit (π := whiskerRight π (forget AddCommGrpCat.{v}))
    (fun {c} _ _ ↦ ?_) h_step a
  have : PreservesColimitsOfShape c (forget AddCommGrpCat.{v}) :=
    (preservesFilteredColimitsOfSize_of_univLE.{v, v, u, u}
      (forget AddCommGrpCat.{v})).preserves_filtered_colimits c
  obtain ⟨m, ⟨hmG⟩, ⟨hmK⟩⟩ := h_colim (c := c)
  exact ⟨m, ⟨isColimitOfPreserves (forget AddCommGrpCat.{v}) hmG⟩,
    ⟨isColimitOfPreserves (forget AddCommGrpCat.{v}) hmK⟩⟩

end AddCommGrp

end CategoryTheory.Functor
