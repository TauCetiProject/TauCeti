/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Paste
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.HornSupport

/-!
# Admissibility on a partial interval diagram

Right cancellation reduces admissibility to the edges from intervals to their
upper endpoints. These only involve two labels, so all are prescribed in an
inner horn in dimension at least three.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet.properIntervals

variable {α : Type} [LinearOrder α] {i j l k : α}

/-- A horizontal edge with fixed upper endpoint. -/
def step (h : i ≤ j) (e : j ≤ l) : Δ[1] ⟶ nerve (Poset.{u} α) where
  app _ := ↾fun s ↦ (show Monotone (fun a ↦ pt (pair h (s.down.toOrderHom a)) l
    (((pair h).monotone (Fin.le_last _)).trans e)) from
      fun _ _ w ↦ ⟨(pair h).monotone (s.down.toOrderHom.monotone w), le_rfl⟩).functor
  naturality _ _ _ := rfl

/-- The horizontal pair of a cospan of intervals. -/
lemma Bounds.horizontal (h : i ≤ j) (e : j ≤ l) (f : l ≤ k) :
    horn₂₂.ι₁₂ ≫ square.cospan (box.{u} h e f) = step h e := by
  rw [show horn₂₂.ι₁₂.{u} = horn.ι 2 0 (by decide) from rfl,
    square.ι_zero_comp_cospan]
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  rfl

/-- Admissibility and the pullback conditions on every coordinate edge and
rectangle already contained in the domain. -/
structure Valid {A C : SSet.{u}} (E : Set (C _⦋1⦌)) (u : A ⟶ nerve (Poset α))
    (f : A ⟶ C) : Prop where
  /-- Horizontal edges are admissible. -/
  mem ⦃i j l : α⦄ (h : i ≤ j) (e : j ≤ l) (t : Δ[1] ⟶ A) :
    t ≫ u = step h e → yonedaEquiv (t ≫ f) ∈ E
  /-- Coordinate squares are pullbacks. -/
  square ⦃i j k l : α⦄ (h : i ≤ j) (e : j ≤ k) (g : k ≤ l) (s : Δ[1] ⊗ Δ[1] ⟶ A) :
    s ≫ u = box h e g → IsPullbackSquare (s ≫ f)

variable {C A : SSet.{u}} {E : Set (C _⦋1⦌)} {u : A ⟶ nerve (Poset α)} {f : A ⟶ C}
  {p : nerve (Poset α) ⟶ C}

private def triangle (h : i ≤ j) (e : j ≤ l) : Δ[2] ⟶ nerve (Poset.{u} α) :=
  let t : Fin 3 →o α := ⟨fun a ↦ if a = 0 then i else if a = 1 then j else l, by
    intro x y hxy
    dsimp only
    split_ifs <;> grind⟩
  { app := fun _ ↦ ↾fun s ↦ (show Monotone (fun a ↦ pt (t (s.down.toOrderHom a)) l
      (t.monotone (Fin.le_last _))) from fun _ _ w ↦
        ⟨t.monotone (s.down.toOrderHom.monotone w), le_rfl⟩).functor
    naturality := by intros; rfl }

/-- It suffices to check the canonical right leg of every span. -/
theorem step_mem [Quasicategory C] (hE : IsGeometricSetup C E)
    (hp : ∀ ⦃i l : α⦄ (g : i ≤ l), yonedaEquiv (step g le_rfl ≫ p) ∈ E)
    (h : i ≤ j) (e : j ≤ l) : yonedaEquiv (step h e ≫ p) ∈ E := by
  have a : stdSimplex.δ 2 ≫ triangle.{u} h e = step h e := by
    refine nerve.hom_ext_of_preorder fun v ↦ ?_
    obtain ⟨w, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases w <;> rfl
  have b : stdSimplex.δ 1 ≫ triangle.{u} h e = step (h.trans e) le_rfl := by
    refine nerve.hom_ext_of_preorder fun v ↦ ?_
    obtain ⟨w, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases w <;> rfl
  have c : stdSimplex.δ 0 ≫ triangle.{u} h e = step e le_rfl := by
    refine nerve.hom_ext_of_preorder fun v ↦ ?_
    obtain ⟨w, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases w <;> rfl
  obtain ⟨_, _, _, _, _, _, t, ht⟩ :=
    Edge.CompStruct.exists_of_simplex (yonedaEquiv (triangle h e ≫ p))
  rw [← a, Category.assoc, stdSimplex.yonedaEquiv_δ_comp, ← ht, t.d₂]
  apply hE.mem_of_postcomp t
  · rw [← t.d₀, ht, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, c]
    exact hp e
  · rw [← t.d₁, ht, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, b]
    exact hp _

variable [BoundedOrder α]

/-- Every proper rectangle lies in the punctured base. -/
lemma range_box_le_base (h : i ≤ j) (e : j ≤ k) (g : k ≤ l)
    (hh : i ≠ ⊥ ∨ l ≠ ⊤) : Subcomplex.range (box.{u} h e g) ≤ base α := by
  rintro ⟨⟨n⟩⟩ _ ⟨s, rfl⟩
  apply (nerveCone.mem_base _ _).mpr
  intro a ha
  have hn : pt i l (h.trans (e.trans g)) ≤ ((box.{u} h e g).app _ s).obj a :=
    ⟨(pair h).monotone (Fin.zero_le _), (pair g).monotone (Fin.le_last _)⟩
  rw [ha] at hn
  exact hh.elim (fun hi ↦ hi (le_antisymm hn.1 bot_le))
    (fun hl ↦ hl (le_antisymm le_top hn.2))

/-- The prescribed data determine all of the Cartesian conditions off the
apex, independently of the chosen extension. -/
lemma Valid.cartesianAway (H : Valid E u f) (a : (base α : SSet) ⟶ A)
    (ha : a ≫ u = (base α).ι) (hp : (base α).ι ≫ p = a ≫ f) :
    CartesianAway p := by
  intro i j k l h e g hh
  let t := Subcomplex.lift _ (range_box_le_base.{u} h e g hh)
  have ht : t ≫ a ≫ u = box h e g := by rw [ha, Subcomplex.lift_ι]
  have hs := H.square h e g (t ≫ a) (by rw [Category.assoc, ht])
  rw [Category.assoc, ← hp, Subcomplex.lift_ι_assoc] at hs
  exact hs

/-- Two endpoints cannot exhaust the three distinct available omitted labels. -/
lemma range_step_le_hornSupport [Nonempty (Interior k)] (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤)
    (h : i ≤ l) : Subcomplex.range (step.{u} h le_rfl) ≤ hornSupport k := by
  obtain ⟨r, hr₀, hr₁, hrk⟩ := ‹Nonempty (Interior k)›
  have ex : ∃ t, t ≠ k ∧ i ≠ t ∧ l ≠ t := by
    by_cases hi : i = ⊥
    · by_cases hl : l = ⊤
      · exact ⟨r, hrk, hi ▸ Ne.symm hr₀, hl ▸ Ne.symm hr₁⟩
      · exact ⟨⊤, Ne.symm hk₁, hi ▸ (fun e ↦ hk₀ (le_antisymm
          (le_top.trans_eq e.symm) bot_le)), hl⟩
    · exact ⟨⊥, Ne.symm hk₀, hi, fun e ↦ hi (le_antisymm (h.trans_eq e) bot_le)⟩
  obtain ⟨t, ht, hi, hl⟩ := ex
  rintro _ _ ⟨s, rfl⟩
  refine ⟨t, ht, fun a ↦ ⟨?_, hl⟩⟩
  change pair h (s.down.toOrderHom a) ≠ t
  change (if s.down.toOrderHom a = 0 then i else l) ≠ t
  split <;> assumption

/-- Every extension of a valid higher horn already has admissible horizontal edges. -/
theorem Valid.step_mem [Quasicategory C] [Mono u] [Nonempty (Interior k)]
    (H : Valid E u f) (hE : IsGeometricSetup C E) (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤)
    (hu : hornSupport k ≤ Subcomplex.range u) (hp : u ≫ p = f)
    (h : i ≤ j) (e : j ≤ l) : yonedaEquiv (step h e ≫ p) ∈ E := by
  refine properIntervals.step_mem hE ?_ h e
  intro i l g
  obtain ⟨s, hs⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr
    ((range_step_le_hornSupport hk₀ hk₁ g).trans hu)
  rw [← hs, Category.assoc, hp]
  exact H.mem _ _ _ hs

end SSet.properIntervals
