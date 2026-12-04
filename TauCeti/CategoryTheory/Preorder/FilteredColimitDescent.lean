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
import TauCeti.Order.Zorn

/-!
# Downward induction along filtered colimits on a preorder

For a functor `F : α ⥤ Type v` on a preorder `α`, Zorn's lemma gives a downward induction
principle: if every nonempty chain `c ⊆ α` admits a cocone along which a predicate `motive`
descends from the vertex to some stage of `c`, and `motive` holds at every `m` whenever it holds
at all `b > m`, then `motive` holds everywhere (`CategoryTheory.Functor.induction_of_cocone`).

Specializing to a natural transformation `π : G ⟶ K` between functors on `α` sending nonempty
chains to colimit cocones yields downward-induction criteria for injectivity and surjectivity,
both in `Type v` and in `AddCommGrpCat.{v}`.

## Main results

* `CategoryTheory.Functor.induction_of_cocone`: downward induction along cocones for a predicate
  on elements of `F : α ⥤ Type v`.
* `CategoryTheory.Functor.isColimit_mapCocone_forget`: preservation of colimit cocones along
  nonempty directed subsets of a preorder under `forget AddCommGrpCat.{v}` (assuming `UnivLE`).
* `CategoryTheory.NatTrans.injective_app_of_isColimit_of_forall_gt`,
  `CategoryTheory.NatTrans.surjective_app_of_isColimit_of_exists_lift`: downward induction for
  injectivity and surjectivity of a natural transformation of set-valued functors on a preorder.
* `CategoryTheory.NatTrans.injective_app_of_isColimit_of_map_eq_zero`,
  `CategoryTheory.NatTrans.surjective_app_of_isColimit_of_exists_lift_addCommGrp`: the
  corresponding criteria for functors `α ⥤ AddCommGrpCat.{v}`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/ProperFunctors.lean` (declarations
  `New.Variety.prop_of_cocone_descent`,
  `New.Variety.injective_of_isFilteredColimit_of_map_eq_zero`,
  `New.Variety.surjective_of_isFilteredColimit_of_exists_lift`); Apache 2.0, Copyright 2026
  Anthropic, PBC. Adapted to Mathlib's `CategoryTheory.Limits.IsColimit` and generalized from
  partial orders and `AddCommGrpCat` to preorders and `Type v`.
-/

public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.Functor

/-- Downward induction along cocones for a predicate `motive` on `F : α ⥤ Type v`. Suppose every
nonempty chain `c` in `α` has a cocone satisfying `Q c`, that `motive` holding at the vertex of
such a cocone above `a` implies `motive` at some member of `c`, and that `motive` holds at `m`
whenever it holds strictly above `m`. Then `motive` holds at `a`. -/
theorem induction_of_cocone {α : Type u} [Preorder α] {F : α ⥤ Type v}
    {motive : ∀ b : α, F.obj b → Prop} {a : α} {y : F.obj a}
    {Q : ∀ c : Set α, Cocone (Subtype.mono_coe (· ∈ c)).functor → Prop}
    (h_colim : ∀ {c : Set α}, IsChain (· ≤ ·) c → c.Nonempty → ∃ m, Q c m)
    (h_desc : ∀ {c : Set α}, IsChain (· ≤ ·) c → c.Nonempty → ∀ (t) (_ : Q c t)
      (hc : ∀ b : c, a < b), ∀ hat : a < t.pt, motive t.pt (F.map hat.le.hom y) →
        ∃ b : c, motive b (F.map (hc b).le.hom y))
    (h_step : ∀ m u, (∀ b (hb : m < b), motive b (F.map hb.le.hom u)) → motive m u) :
    motive a y := by
  refine h_step a y (Order.forall_gt_of_chain_counterexample
    (P := fun b hab ↦ motive b (F.map hab.le.hom y)) ?_ ?_)
  · intro c hc_sub h_chain hne
    obtain ⟨z, hz⟩ := hne
    obtain ⟨t, ht⟩ := h_colim h_chain ⟨z, hz⟩
    have hc : ∀ b : c, a < b := fun b ↦ (hc_sub b b.property).choose
    have h_le_vertex : ∀ b ∈ c, b ≤ t.pt := fun b hb ↦ leOfHom (t.ι.app ⟨b, hb⟩)
    have hat : a < t.pt := (hc ⟨z, hz⟩).trans_le (h_le_vertex z hz)
    refine ⟨t.pt, hat, fun h_pt ↦ ?_, h_le_vertex⟩
    obtain ⟨d, hd⟩ := h_desc h_chain ⟨z, hz⟩ t ht hc hat h_pt
    exact (hc_sub d d.property).choose_spec hd
  · refine fun m ham hm ↦ h_step m (F.map ham.le.hom y) fun b hb ↦ ?_
    rw [← Functor.map_comp_apply]
    exact hm b hb

/-- The forgetful functor `forget AddCommGrpCat.{v}` preserves colimit cocones indexed by a
nonempty directed subset `c` of a `u`-small preorder `α` under `UnivLE.{u, v}`. -/
noncomputable def isColimit_mapCocone_forget {α : Type u} [Preorder α] [UnivLE.{u, v}]
    (F : α ⥤ AddCommGrpCat.{v}) {c : Set α} [IsDirectedOrder c] [Nonempty c]
    {m : Cocone (Subtype.mono_coe (· ∈ c)).functor} (hm : IsColimit (F.mapCocone m)) :
    IsColimit ((F ⋙ forget AddCommGrpCat.{v}).mapCocone m) := by
  have : PreservesColimitsOfShape c (forget AddCommGrpCat.{v}) :=
    (preservesFilteredColimitsOfSize_of_univLE.{v, v, u, u}
      (forget AddCommGrpCat.{v})).preserves_filtered_colimits c
  exact isColimitOfPreserves (forget AddCommGrpCat.{v}) hm

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

section TypeValued

variable {α : Type u} [Preorder α] {G K : α ⥤ Type v} (π : G ⟶ K)

/-- Downward induction for injectivity of a natural transformation `π : G ⟶ K` of set-valued
functors on a preorder `α`: if every nonempty chain has a cocone sent by `G` to a colimit cocone,
and any two elements in the same fibre of `π.app m` that become equal at all `b > m` are already
equal, then `π.app a` is injective. -/
theorem injective_app_of_isColimit_of_forall_gt
    (h_colim : ∀ {c : Set α}, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor, Nonempty (IsColimit (G.mapCocone m)))
    (h_step : ∀ (m : α) (x₁ x₂ : G.obj m), π.app m x₁ = π.app m x₂ →
      (∀ (b : α) (hmb : m < b), G.map hmb.le.hom x₁ = G.map hmb.le.hom x₂) → x₁ = x₂)
    (a : α) : Function.Injective (π.app a) := by
  intro x₁ x₂ hx
  let GG : α ⥤ Type v :=
    { obj b := G.obj b × G.obj b
      map f := TypeCat.ofHom fun p ↦ (G.map f p.fst, G.map f p.snd) }
  refine Functor.induction_of_cocone (F := GG)
    (motive := fun b p ↦ π.app b p.fst = π.app b p.snd → p.fst = p.snd)
    (y := (x₁, x₂)) h_colim (fun {c} h_chain hne t ⟨ht⟩ hc hat h_eq ↦ ?_)
    (fun m p hm hp ↦ ?_) hx
  · have : IsDirectedOrder c := ⟨h_chain.directed⟩
    have : Nonempty c := hne.to_subtype
    have h_nat : π.app t.pt (G.map hat.le.hom x₁) = π.app t.pt (G.map hat.le.hom x₂) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx]
    obtain ⟨z, hz⟩ := hne
    have h_pt : (G.mapCocone t).ι.app ⟨z, hz⟩ (G.map (hc ⟨z, hz⟩).le.hom x₁) =
        (G.mapCocone t).ι.app ⟨z, hz⟩ (G.map (hc ⟨z, hz⟩).le.hom x₂) := by
      dsimp only [Functor.mapCocone_ι_app]
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      exact h_eq h_nat
    obtain ⟨b, f, hb⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht _ _).mp h_pt
    refine ⟨b, fun _ ↦ ?_⟩
    simp only [Functor.comp_map, ← Functor.map_comp_apply] at hb
    exact hb
  · exact h_step m p.fst p.snd hp fun b hb ↦ hm b hb (by
      dsimp only [GG, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hp])

/-- Downward induction for surjectivity of a natural transformation `π : G ⟶ K` of set-valued
functors on a preorder `α`: if every nonempty chain has a cocone sent by both `G` and `K` to
colimit cocones, and every `y : K.obj m` whose images in `K.obj b` lift along `π.app b` for all
`b > m` already lifts along `π.app m`, then `π.app a` is surjective. -/
theorem surjective_app_of_isColimit_of_exists_lift
    (h_colim : ∀ {c : Set α}, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor,
        Nonempty (IsColimit (G.mapCocone m)) ∧ Nonempty (IsColimit (K.mapCocone m)))
    (h_step : ∀ (m : α) (y : K.obj m),
      (∀ (b : α) (hmb : m < b), ∃ x : G.obj b, π.app b x = K.map hmb.le.hom y) →
      ∃ x : G.obj m, π.app m x = y)
    (a : α) : Function.Surjective (π.app a) := by
  intro y
  refine Functor.induction_of_cocone (F := K) (motive := fun b u ↦ ∃ x : G.obj b, π.app b x = u)
    (y := y) h_colim (fun {c} h_chain hne t ⟨⟨htG⟩, ⟨htK⟩⟩ hc hat ⟨x₀, hx₀⟩ ↦ ?_) h_step
  have : IsDirectedOrder c := ⟨h_chain.directed⟩
  have : Nonempty c := hne.to_subtype
  obtain ⟨b, x, rfl⟩ := Types.jointly_surjective_of_isColimit htG x₀
  have h_pt : (K.mapCocone t).ι.app b (π.app b x) =
      (K.mapCocone t).ι.app b (K.map (hc b).le.hom y) := by
    dsimp only [Functor.mapCocone_ι_app]
    rw [← Functor.map_comp_apply]
    simp only [Functor.mapCocone_ι_app, NatTrans.naturality_apply] at hx₀
    exact hx₀
  obtain ⟨d, f, hd⟩ := (Types.FilteredColimit.isColimit_eq_iff' htK _ _).mp h_pt
  refine ⟨d, G.map ((Subtype.mono_coe (· ∈ c)).functor.map f) x, ?_⟩
  rw [NatTrans.naturality_apply]
  simp only [Functor.comp_map, ← Functor.map_comp_apply] at hd
  exact hd

end TypeValued

section AddCommGrp

variable {α : Type u} [Preorder α] [UnivLE.{u, v}]
  {G K : α ⥤ AddCommGrpCat.{v}} (π : G ⟶ K)

/-- Downward induction for injectivity of a natural transformation `π : G ⟶ K` of abelian-group
functors on a preorder `α`: if every nonempty chain has a cocone sent by `G` to a colimit cocone,
and every element of `ker (π.app m)` that vanishes at all `b > m` is zero, then `π.app a` is
injective. -/
theorem injective_app_of_isColimit_of_map_eq_zero
    (h_colim : ∀ {c : Set α}, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor, Nonempty (IsColimit (G.mapCocone m)))
    (h_step : ∀ (m : α) (x : G.obj m), π.app m x = 0 →
      (∀ (b : α) (hmb : m < b), G.map hmb.le.hom x = 0) → x = 0)
    (a : α) : Function.Injective (π.app a) := by
  refine (Functor.whiskerRight π (forget AddCommGrpCat.{v})).injective_app_of_isColimit_of_forall_gt
    (fun {c} h_chain hne ↦ ?_) (fun m (x₁ x₂ : G.obj m) hx h_gt ↦ ?_) a
  · have : IsDirectedOrder c := ⟨h_chain.directed⟩
    have : Nonempty c := hne.to_subtype
    obtain ⟨m, ⟨hm⟩⟩ := h_colim h_chain hne
    exact ⟨m, ⟨G.isColimit_mapCocone_forget hm⟩⟩
  · dsimp only [Functor.comp_obj, forget_obj]
    exact sub_eq_zero.mp (h_step m (x₁ - x₂)
      (by rw [map_sub, sub_eq_zero]; simpa using hx)
      fun b hb ↦ by rw [map_sub, sub_eq_zero]; simpa using h_gt b hb)

/-- Downward induction for surjectivity of a natural transformation `π : G ⟶ K` of abelian-group
functors on a preorder `α`: if every nonempty chain has a cocone sent by `G` and `K` to colimit
cocones, and every `y : K.obj m` whose images in `K.obj b` lift along `π.app b` for all `b > m`
already lifts along `π.app m`, then `π.app a` is surjective. -/
theorem surjective_app_of_isColimit_of_exists_lift_addCommGrp
    (h_colim : ∀ {c : Set α}, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ m : Cocone (Subtype.mono_coe (· ∈ c)).functor,
        Nonempty (IsColimit (G.mapCocone m)) ∧ Nonempty (IsColimit (K.mapCocone m)))
    (h_step : ∀ (m : α) (y : K.obj m),
      (∀ (b : α) (hmb : m < b), ∃ x : G.obj b, π.app b x = K.map hmb.le.hom y) →
      ∃ x : G.obj m, π.app m x = y)
    (a : α) : Function.Surjective (π.app a) := by
  refine (Functor.whiskerRight π
    (forget AddCommGrpCat.{v})).surjective_app_of_isColimit_of_exists_lift
    (fun {c} h_chain hne ↦ ?_) h_step a
  have : IsDirectedOrder c := ⟨h_chain.directed⟩
  have : Nonempty c := hne.to_subtype
  obtain ⟨m, ⟨hmG⟩, ⟨hmK⟩⟩ := h_colim h_chain hne
  exact ⟨m, ⟨G.isColimit_mapCocone_forget hmG⟩, ⟨K.isColimit_mapCocone_forget hmK⟩⟩

end AddCommGrp

end CategoryTheory.NatTrans
