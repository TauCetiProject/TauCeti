/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Fraisse.StrongAmalgamation
public import TauCeti.ModelTheory.Order

/-!
# Strong amalgamation of linear orders

Linear orders have strong amalgamation. Given two linear orders that extend a common linear order,
the amalgam is their disjoint union with the common base identified. A point is compared first by
the set of base elements weakly below it. In a common cut, new points of the first factor precede
new points of the second; this choice is construction data. The amalgam of finite linear orders is
finite.

## Main definitions

* `FirstOrder.Language.linearOrderAmalgamLE`: the order on the amalgam of two linear orders.
* `FirstOrder.Language.linearOrderAmalgamInr`: the map of the second factor into the amalgam.

## Main results

* `FirstOrder.Language.linearOrderAmalgamLE_inl_inl` and
  `FirstOrder.Language.linearOrderAmalgamLE_inr_inr`: the amalgam restricts to the given orders.
* `FirstOrder.Language.strongAmalgamation_finiteLinearOrders`: finite linear orders have strong
  amalgamation.
-/

public section

universe w

open CategoryTheory Set

namespace FirstOrder.Language

variable {A B C : Type w} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  [Language.order.Structure A] [Language.order.Structure B] [Language.order.Structure C]
  [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C]

/-- The carrier of the strong amalgam of two linear orders over a common base: the first factor
together with the points of the second factor outside the base. -/
abbrev linearOrderAmalgamCarrier (g : A ↪[Language.order] C) : Type w :=
  B ⊕ {c : C // c ∉ range g}

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.Structure B] in
/-- The carrier of the strong amalgam is the sum of the first factor and the new points of the second. -/
theorem linearOrderAmalgamCarrier_def (g : A ↪[Language.order] C) :
    linearOrderAmalgamCarrier (B := B) g = (B ⊕ {c : C // c ∉ range g}) :=
  (rfl)

variable (f : A ↪[Language.order] B) (g : A ↪[Language.order] C)

open Classical in
/-- The image of a point of the second factor in the amalgam carrier: base points are sent to the
corresponding points of the first factor, and all other points are kept. -/
noncomputable def linearOrderAmalgamInr (c : C) : linearOrderAmalgamCarrier (B := B) g :=
  if h : c ∈ range g then .inl (f (Classical.choose (mem_range.1 h))) else .inr ⟨c, h⟩

/-- The base elements weakly below a point of the amalgam, read in the factor that contains it. -/
def linearOrderAmalgamPred (q : linearOrderAmalgamCarrier (B := B) g) : Set A :=
  match q with
  | .inl b => {a | f a ≤ b}
  | .inr c => {a | g a ≤ (c : C)}

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
    [Language.order.OrderedStructure C] in
/-- The base elements below a point of the amalgam, by cases on the factor. -/
theorem linearOrderAmalgamPred_def (q : linearOrderAmalgamCarrier (B := B) g) :
    linearOrderAmalgamPred f g q =
      match q with
      | .inl b => {a | f a ≤ b}
      | .inr c => {a | g a ≤ (c : C)} :=
  (rfl)

/-- Comparison within a cut of the base: the original orders are used within each factor, and the
first factor precedes the second. -/
def tieLE (q r : linearOrderAmalgamCarrier (B := B) g) : Prop :=
  match q, r with
  | .inl b, .inl b' => b ≤ b'
  | .inr c, .inr c' => (c : C) ≤ c'
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

omit [LinearOrder A] [Language.order.Structure B] [Language.order.OrderedStructure A]
    [Language.order.OrderedStructure C] in
/-- The comparison within a cut, by cases on the two factors. -/
theorem tieLE_def (q r : linearOrderAmalgamCarrier (B := B) g) :
    tieLE g q r =
      match q, r with
      | .inl b, .inl b' => b ≤ b'
      | .inr c, .inr c' => (c : C) ≤ c'
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False :=
  (rfl)

/-- Comparison of two amalgam points by cuts of the base. Within one factor the original order is
used when the cuts agree; between different factors the first factor precedes the second. -/
def linearOrderAmalgamLE (q r : linearOrderAmalgamCarrier (B := B) g) : Prop :=
  linearOrderAmalgamPred f g q ⊂ linearOrderAmalgamPred f g r ∨
    linearOrderAmalgamPred f g q = linearOrderAmalgamPred f g r ∧ tieLE g q r

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
    [Language.order.OrderedStructure C] in
/-- The amalgam comparison: strictly nested cuts, or equal cuts compared within the factor. -/
theorem linearOrderAmalgamLE_def (q r : linearOrderAmalgamCarrier (B := B) g) :
    linearOrderAmalgamLE f g q r ↔
      linearOrderAmalgamPred f g q ⊂ linearOrderAmalgamPred f g r ∨
        linearOrderAmalgamPred f g q = linearOrderAmalgamPred f g r ∧ tieLE g q r :=
  Iff.rfl

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamPred_inl (b : B) :
    linearOrderAmalgamPred f g (.inl b) = {a | f a ≤ b} := by
  rw [linearOrderAmalgamPred]

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamPred_inr (c : {c : C // c ∉ range g}) :
    linearOrderAmalgamPred f g (.inr c) = {a | g a ≤ (c : C)} := by
  rw [linearOrderAmalgamPred]

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamInr_apply_self (a : A) :
    linearOrderAmalgamInr f g (g a) = .inl (f a) := by
  classical
  have h : g a ∈ range g := mem_range_self a
  rw [linearOrderAmalgamInr, dite_eq_left h]
  -- The recovered base point is `a`, since `g` is injective.
  exact congrArg Sum.inl (congrArg f (g.injective (Classical.choose_spec (mem_range.1 h))))

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
@[simp]
theorem linearOrderAmalgamInr_of_notMem {c : C} (hc : c ∉ range g) :
    linearOrderAmalgamInr f g c = .inr ⟨c, hc⟩ := by
  classical
  rw [linearOrderAmalgamInr, dite_eq_right hc]

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
theorem linearOrderAmalgamInr_injective :
    Function.Injective (linearOrderAmalgamInr f g) := by
  intro c d h
  by_cases hc : c ∈ range g <;> by_cases hd : d ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    obtain ⟨b, rfl⟩ := hd
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamInr_apply_self] at h
    exact congrArg g (f.injective (Sum.inl_injective h))
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamInr_of_notMem f g hd] at h
    cases h
  · obtain ⟨b, rfl⟩ := hd
    rw [linearOrderAmalgamInr_of_notMem f g hc, linearOrderAmalgamInr_apply_self] at h
    cases h
  · rw [linearOrderAmalgamInr_of_notMem f g hc, linearOrderAmalgamInr_of_notMem f g hd] at h
    exact congrArg Subtype.val (Sum.inr_injective h)

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
/-- The first factor and the image of the second factor meet exactly in the image of the base. -/
theorem range_inl_inter_range_linearOrderAmalgamInr :
    range (Sum.inl : B → linearOrderAmalgamCarrier (B := B) g) ∩
        range (linearOrderAmalgamInr f g) =
      range (fun a => (Sum.inl (f a) : linearOrderAmalgamCarrier (B := B) g)) := by
  ext x
  constructor
  · rintro ⟨⟨b, rfl⟩, ⟨c, hc⟩⟩
    by_cases h : c ∈ range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, (linearOrderAmalgamInr_apply_self f g a).symm.trans hc⟩
    · rw [linearOrderAmalgamInr_of_notMem f g h] at hc
      cases hc
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, rfl⟩, ⟨g a, linearOrderAmalgamInr_apply_self f g a⟩⟩

/-- The cut of the image of a point of the second factor is its cut in that factor. -/
@[simp]
theorem linearOrderAmalgamPred_linearOrderAmalgamInr (c : C) :
    linearOrderAmalgamPred f g (linearOrderAmalgamInr f g c) = {a | g a ≤ c} := by
  by_cases hc : c ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamPred_inl]
    ext a'
    exact (HomClass.strictMono f).le_iff_le.trans (HomClass.strictMono g).le_iff_le.symm
  · rw [linearOrderAmalgamInr_of_notMem f g hc, linearOrderAmalgamPred_inr]

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C] in
private theorem amalgamLE_iff (q r : linearOrderAmalgamCarrier (B := B) g) :
    linearOrderAmalgamLE f g q r ↔
      linearOrderAmalgamPred f g q ⊂ linearOrderAmalgamPred f g r ∨
        linearOrderAmalgamPred f g q = linearOrderAmalgamPred f g r ∧ tieLE g q r := by
  rw [linearOrderAmalgamLE]

omit [LinearOrder A] [Language.order.Structure A] [Language.order.OrderedStructure A] in
/-- Comparing monotone cuts is equivalent to the original comparison. -/
private theorem cut_iff {X : Type*} [LinearOrder X] (p : X → Set A) (hp : Monotone p)
    (x y : X) :
    (p x ⊂ p y ∨ p x = p y ∧ x ≤ y) ↔ x ≤ y := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · by_contra hxy
      exact h.2 (hp (le_of_not_ge hxy))
    · exact h
  · intro h
    rcases (hp h).eq_or_ssubset with he | hl
    · exact .inr ⟨he, h⟩
    · exact .inl hl

omit [LinearOrder A] [Language.order.OrderedStructure A]
  [Language.order.OrderedStructure B] [Language.order.OrderedStructure C] in
/-- The order of the amalgam restricts to the order of the first factor. -/
@[simp]
theorem linearOrderAmalgamLE_inl_inl (b b' : B) :
    linearOrderAmalgamLE f g (.inl b) (.inl b') ↔ b ≤ b' := by
  rw [amalgamLE_iff]
  refine cut_iff (fun b : B => linearOrderAmalgamPred f g (.inl b)) ?_ b b'
  intro x y h a ha
  simp only [linearOrderAmalgamPred_inl, mem_ofPred_eq] at ha ⊢
  exact le_trans ha h

/-- The order of the amalgam restricts to the order of the second factor. -/
@[simp]
theorem linearOrderAmalgamLE_inr_inr (c c' : C) :
    linearOrderAmalgamLE f g (linearOrderAmalgamInr f g c) (linearOrderAmalgamInr f g c') ↔
      c ≤ c' := by
  let p : C → Set A := fun c => {a | g a ≤ c}
  have hmono : Monotone p := fun _ _ h _ ha => le_trans ha h
  have hp := linearOrderAmalgamPred_linearOrderAmalgamInr f g
  rw [amalgamLE_iff, hp, hp]
  by_cases hc : c ∈ range g <;> by_cases hc' : c' ∈ range g
  · obtain ⟨a, rfl⟩ := hc
    obtain ⟨a', rfl⟩ := hc'
    have h : linearOrderAmalgamLE f g (.inl (f a)) (.inl (f a')) ↔ f a ≤ f a' :=
      linearOrderAmalgamLE_inl_inl f g (f a) (f a')
    rw [← linearOrderAmalgamInr_apply_self f g a,
      ← linearOrderAmalgamInr_apply_self f g a', amalgamLE_iff, hp, hp] at h
    exact h.trans ((HomClass.strictMono f).le_iff_le.trans
      (HomClass.strictMono g).le_iff_le.symm)
  · obtain ⟨a, rfl⟩ := hc
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamInr_of_notMem f g hc']
    dsimp only [tieLE]
    constructor
    · rintro (h | ⟨h, _⟩) <;> by_contra hle
      · exact h.2 (hmono (lt_of_not_ge hle).le)
      · have ha : a ∈ ({z | g z ≤ c'} : Set A) := by
          rw [← h]
          exact le_refl (g a)
        exact hle ha
    · intro h
      rcases (hmono h).eq_or_ssubset with he | hl
      · exact .inr ⟨he, True.intro⟩
      · exact .inl hl
  · obtain ⟨a', rfl⟩ := hc'
    rw [linearOrderAmalgamInr_apply_self, linearOrderAmalgamInr_of_notMem f g hc]
    dsimp only [tieLE]
    constructor
    · rintro (h | ⟨_, h⟩)
      · by_contra hle
        exact h.2 (hmono (lt_of_not_ge hle).le)
      · exact h.elim
    · intro h
      left
      refine ⟨hmono h, fun hs => ?_⟩
      have ha : a' ∈ p c := hs (le_refl (g a'))
      exact hc ⟨a', le_antisymm ha h⟩
  · rw [linearOrderAmalgamInr_of_notMem f g hc, linearOrderAmalgamInr_of_notMem f g hc']
    dsimp only [tieLE]
    exact cut_iff p hmono c c'

omit [LinearOrder A] [Language.order.OrderedStructure A] [Language.order.OrderedStructure B]
  [Language.order.OrderedStructure C] in
/-- When two points from different factors outside the base determine the same cut, the point of
the first factor precedes the point of the second. -/
theorem linearOrderAmalgamLE_inl_inr_of_pred_eq {b : B} {c : {c : C // c ∉ range g}}
    (h : linearOrderAmalgamPred f g (.inl b) = linearOrderAmalgamPred f g (.inr c)) :
    linearOrderAmalgamLE f g (.inl b) (.inr c) ∧
      ¬ linearOrderAmalgamLE f g (.inr c) (.inl b) := by
  rw [amalgamLE_iff, amalgamLE_iff, h]
  dsimp only [tieLE]
  simp

omit [Language.order.Structure A] [Language.order.OrderedStructure A] in
/-- The cuts of the base determined by two linear extensions are nested. -/
private theorem cuts_nested {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (u : A → X) (v : A → Y) (hu : Monotone u) (hv : Monotone v) (x : X) (y : Y) :
    {a | u a ≤ x} ⊆ {a | v a ≤ y} ∨ {a | v a ≤ y} ⊆ {a | u a ≤ x} := by
  classical
  by_contra h
  rw [not_or, not_subset, not_subset] at h
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h
  rcases le_total a b with hab | hba
  · exact ha' (le_trans (hv hab) hb)
  · exact hb' (le_trans (hu hba) ha)

private theorem pred_nested (q r : linearOrderAmalgamCarrier (B := B) g) :
    linearOrderAmalgamPred f g q ⊆ linearOrderAmalgamPred f g r ∨
      linearOrderAmalgamPred f g r ⊆ linearOrderAmalgamPred f g q := by
  rcases q with b | c <;> rcases r with b' | c' <;>
    simp only [linearOrderAmalgamPred_inl, linearOrderAmalgamPred_inr]
  · exact cuts_nested f f (HomClass.monotone f) (HomClass.monotone f) b b'
  · exact cuts_nested f g (HomClass.monotone f) (HomClass.monotone g) b c'
  · exact cuts_nested g f (HomClass.monotone g) (HomClass.monotone f) c b'
  · exact cuts_nested g g (HomClass.monotone g) (HomClass.monotone g) c c'


/-- The linear order on the amalgam of the linear orders `B` and `C` along embeddings of the
linear order `A` into both. The relation is `linearOrderAmalgamLE`. -/
@[instance_reducible]
noncomputable def linearOrderAmalgam :
    LinearOrder (linearOrderAmalgamCarrier (B := B) g) := by
  classical
  refine
    { le := linearOrderAmalgamLE f g
      lt := fun q r => linearOrderAmalgamLE f g q r ∧ ¬ linearOrderAmalgamLE f g r q
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := ?_
      le_trans := ?_
      le_antisymm := ?_
      le_total := ?_
      toDecidableLE := Classical.decRel _ }
  · intro q
    refine (amalgamLE_iff f g q q).2 (.inr ⟨rfl, ?_⟩)
    rcases q with q | q <;> dsimp only [tieLE] <;> exact le_rfl
  · intro q r s hqr hrs
    rw [amalgamLE_iff] at hqr hrs ⊢
    let p := linearOrderAmalgamPred f g
    have h1 : p q ⊆ p r := hqr.elim (fun h => h.1) (fun h => h.1.le)
    have h2 : p r ⊆ p s := hrs.elim (fun h => h.1) (fun h => h.1.le)
    rcases (h1.trans h2).eq_or_ssubset with he | hl
    · right
      have e1 : p q = p r := h1.antisymm (he ▸ h2)
      have e2 : p r = p s := h2.antisymm (he ▸ h1)
      have t1 : tieLE g q r := hqr.elim (fun h => (h.2 e1.ge).elim) And.right
      have t2 : tieLE g r s := hrs.elim (fun h => (h.2 e2.ge).elim) And.right
      refine ⟨he, ?_⟩
      cases q with
      | inl q =>
        cases r with
        | inl r =>
          cases s with
          | inl s => exact le_trans t1 t2
          | inr s => exact True.intro
        | inr r =>
          cases s with
          | inl s => exact False.elim t2
          | inr s => exact True.intro
      | inr q =>
        cases r with
        | inl r => exact False.elim t1
        | inr r =>
          cases s with
          | inl s => exact False.elim t2
          | inr s => exact le_trans t1 t2
    · exact .inl hl
  · intro q r hqr hrq
    rw [amalgamLE_iff] at hqr hrq
    rcases hqr with h | ⟨he, h⟩
    · exact (h.2 (hrq.elim (fun h => h.1) (fun h => h.1.le))).elim
    · rcases hrq with h' | ⟨_, h'⟩
      · exact (h'.2 he.le).elim
      · cases q with
        | inl b =>
          cases r with
          | inl b' => exact congrArg Sum.inl (le_antisymm h h')
          | inr c' => exact False.elim h'
        | inr c =>
          cases r with
          | inl b' => exact False.elim h
          | inr c' => exact congrArg Sum.inr (Subtype.ext (le_antisymm h h'))
  · intro q r
    rw [amalgamLE_iff, amalgamLE_iff]
    have key : ∀ q r : linearOrderAmalgamCarrier (B := B) g,
        linearOrderAmalgamPred f g q = linearOrderAmalgamPred f g r →
        tieLE g q r ∨ tieLE g r q := by
      intro q r _
      rcases q with q | q <;> rcases r with r | r <;> dsimp only [tieLE]
      · exact le_total q r
      · exact .inl True.intro
      · exact .inr True.intro
      · exact le_total (q : C) r
    rcases pred_nested f g q r with h | h
    · rcases h.eq_or_ssubset with he | hl
      · exact (key q r he).elim (fun t => .inl (.inr ⟨he, t⟩))
          (fun t => .inr (.inr ⟨he.symm, t⟩))
      · exact .inl (.inl hl)
    · rcases h.eq_or_ssubset with he | hl
      · exact (key q r he.symm).elim (fun t => .inl (.inr ⟨he.symm, t⟩))
          (fun t => .inr (.inr ⟨he, t⟩))
      · exact .inr (.inl hl)

/-- The order of the amalgam is the amalgam comparison. -/
theorem linearOrderAmalgam_eq (q r : linearOrderAmalgamCarrier (B := B) g) :
    @LE.le _ (linearOrderAmalgam f g).toLE q r = linearOrderAmalgamLE f g q r :=
  (rfl)

@[simp]
theorem linearOrderAmalgam_le (q r : linearOrderAmalgamCarrier (B := B) g) :
    @LE.le _ (linearOrderAmalgam f g).toLE q r ↔ linearOrderAmalgamLE f g q r := by
  unfold linearOrderAmalgam
  -- The order is constructed with the amalgam comparison as its comparison field.
  exact Iff.rfl

/-- The first-order structure on the amalgam given by its linear order. This order differs from
the canonical ordering of a sum, which puts every left summand before every right summand. -/
@[instance_reducible]
noncomputable def linearOrderAmalgamStructure :
    Language.order.Structure (linearOrderAmalgamCarrier (B := B) g) :=
  @orderStructure _ (linearOrderAmalgam f g).toLE

/-- The structure on the amalgam is the order structure of `linearOrderAmalgam`. -/
theorem linearOrderAmalgamStructure_def :
    linearOrderAmalgamStructure f g = @orderStructure _ (linearOrderAmalgam f g).toLE :=
  (rfl)

private theorem amalgamStructure_relMap (q r : linearOrderAmalgamCarrier (B := B) g) :
    @Structure.RelMap _ _ (linearOrderAmalgamStructure f g) 2 (leSymb : Language.order.Relations 2)
      ![q, r] ↔ linearOrderAmalgamLE f g q r := by
  unfold linearOrderAmalgamStructure
  -- The order symbol is interpreted by the comparison supplied to the order structure.
  exact linearOrderAmalgam_le f g q r

/-- Embed an ordered structure into the amalgam along an injection preserving and reflecting
its comparison. -/
private def amalgamEmbeddingOfMap {X : Type w} [LinearOrder X] [Language.order.Structure X]
    [Language.order.OrderedStructure X] (u : X → linearOrderAmalgamCarrier (B := B) g)
    (hu : Function.Injective u)
    (hle : ∀ x y, linearOrderAmalgamLE f g (u x) (u y) ↔ x ≤ y) :
    letI := linearOrderAmalgamStructure f g
    X ↪[Language.order] linearOrderAmalgamCarrier (B := B) g :=
  letI := linearOrderAmalgamStructure f g
  { toFun := u
    inj' := hu
    map_fun' := fun fn => isEmptyElim fn
    map_rel' := by
      intro n r x
      cases r
      have hx : x = ![x 0, x 1] := by
        funext i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simp
        | 1, _ => simp
      rw [hx]
      have hcomp : u ∘ ![x 0, x 1] = ![u (x 0), u (x 1)] := by
        funext i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simp
        | 1, _ => simp
      rw [hcomp]
      have hr : Structure.RelMap (leSymb : Language.order.Relations 2) ![x 0, x 1] ↔
          x 0 ≤ x 1 := by
        simp only [relMap_leSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (amalgamStructure_relMap f g (u (x 0)) (u (x 1))).trans
        ((hle (x 0) (x 1)).trans hr.symm) }

private theorem amalgamEmbeddingOfMap_apply {X : Type w} [LinearOrder X]
    [Language.order.Structure X] [Language.order.OrderedStructure X]
    (u : X → linearOrderAmalgamCarrier (B := B) g) (hu : Function.Injective u)
    (hle : ∀ x y, linearOrderAmalgamLE f g (u x) (u y) ↔ x ≤ y) (x : X) :
    letI := linearOrderAmalgamStructure f g
    amalgamEmbeddingOfMap f g u hu hle x = u x := by
  let := linearOrderAmalgamStructure f g
  rw [amalgamEmbeddingOfMap]
  -- The constructed embedding has the given function as its underlying function.
  rfl

/-- The embedding of the first factor into the amalgam, with the amalgam's linear order. -/
noncomputable def linearOrderAmalgamEmbeddingInl :
    letI := linearOrderAmalgamStructure f g
    B ↪[Language.order] linearOrderAmalgamCarrier (B := B) g :=
  letI := linearOrderAmalgamStructure f g
  amalgamEmbeddingOfMap f g Sum.inl Sum.inl_injective (linearOrderAmalgamLE_inl_inl f g)

/-- The embedding of the second factor into the amalgam, with the amalgam's linear order. -/
noncomputable def linearOrderAmalgamEmbeddingInr :
    letI := linearOrderAmalgamStructure f g
    C ↪[Language.order] linearOrderAmalgamCarrier (B := B) g :=
  letI := linearOrderAmalgamStructure f g
  amalgamEmbeddingOfMap f g (linearOrderAmalgamInr f g) (linearOrderAmalgamInr_injective f g)
    (linearOrderAmalgamLE_inr_inr f g)

@[simp]
theorem linearOrderAmalgamEmbeddingInl_apply (b : B) :
    letI := linearOrderAmalgamStructure f g
    linearOrderAmalgamEmbeddingInl f g b = .inl b := by
  let := linearOrderAmalgamStructure f g
  rw [linearOrderAmalgamEmbeddingInl, amalgamEmbeddingOfMap_apply]

@[simp]
theorem linearOrderAmalgamEmbeddingInr_apply (c : C) :
    letI := linearOrderAmalgamStructure f g
    linearOrderAmalgamEmbeddingInr f g c = linearOrderAmalgamInr f g c := by
  let := linearOrderAmalgamStructure f g
  rw [linearOrderAmalgamEmbeddingInr, amalgamEmbeddingOfMap_apply]

/-- The two embeddings into the linear order amalgam agree on the base. -/
theorem linearOrderAmalgamEmbedding_comp :
    letI := linearOrderAmalgamStructure f g
    (linearOrderAmalgamEmbeddingInl f g).comp f =
      (linearOrderAmalgamEmbeddingInr f g).comp g := by
  let := linearOrderAmalgamStructure f g
  apply Embedding.ext
  intro a
  simp

/-- The images of the two embeddings into the linear order amalgam meet exactly in the image of
the base. -/
theorem range_linearOrderAmalgam_inter :
    letI := linearOrderAmalgamStructure f g
    range (linearOrderAmalgamEmbeddingInl f g) ∩ range (linearOrderAmalgamEmbeddingInr f g) =
      range ((linearOrderAmalgamEmbeddingInl f g).comp f) := by
  let := linearOrderAmalgamStructure f g
  have h1 : ⇑(linearOrderAmalgamEmbeddingInl f g) =
      (Sum.inl : B → linearOrderAmalgamCarrier (B := B) g) :=
    funext (linearOrderAmalgamEmbeddingInl_apply f g)
  have h2 : ⇑(linearOrderAmalgamEmbeddingInr f g) = linearOrderAmalgamInr f g :=
    funext (linearOrderAmalgamEmbeddingInr_apply f g)
  have h3 : ⇑((linearOrderAmalgamEmbeddingInl f g).comp f) =
      (fun a => (Sum.inl (f a) : linearOrderAmalgamCarrier (B := B) g)) :=
    funext fun a => (Embedding.comp_apply _ _ a).trans
      (linearOrderAmalgamEmbeddingInl_apply f g (f a))
  rw [h1, h2, h3]
  exact range_inl_inter_range_linearOrderAmalgamInr f g

end FirstOrder.Language

namespace FirstOrder.Language

open CategoryTheory Set

/-- A generic type with an explicitly given linear order models the theory of linear orders
under the corresponding order structure. -/
private theorem orderStructure_model_of_linearOrder {X : Type w} (lo : LinearOrder X) :
    @Theory.Model _ X (@orderStructure X lo.toLE) Language.order.linearOrderTheory := by
  let := lo
  let := orderStructure X
  infer_instance

/-- **Finite linear orders have strong amalgamation.** Any two embeddings of a finite linear order
into finite linear orders extend to a finite linear order in which the images meet exactly in the
image of the base. -/
theorem strongAmalgamation_finiteLinearOrders :
    StrongAmalgamation {M : Bundled.{w} Language.order.Structure |
      Finite M ∧ M ⊨ Language.order.linearOrderTheory} := by
  classical
  rw [strongAmalgamation_iff]
  intro M N P f g hM hN hP
  rw [mem_ofPred_eq] at hM hN hP
  obtain ⟨_, hMs⟩ := hM
  obtain ⟨hNf, hNs⟩ := hN
  obtain ⟨hPf, hPs⟩ := hP
  let := Language.order.linearOrderOfModels M
  let := Language.order.linearOrderOfModels N
  let := Language.order.linearOrderOfModels P
  let := linearOrderAmalgamStructure f g
  refine ⟨@Bundled.of _ (linearOrderAmalgamCarrier (B := N) g)
    (linearOrderAmalgamStructure f g),
    linearOrderAmalgamEmbeddingInl f g, linearOrderAmalgamEmbeddingInr f g,
    ?_, linearOrderAmalgamEmbedding_comp f g, range_linearOrderAmalgam_inter f g⟩
  rw [mem_ofPred_eq]
  have hm := orderStructure_model_of_linearOrder (linearOrderAmalgam f g)
  -- The amalgam structure is the order structure of the amalgam linear order.
  exact ⟨inferInstanceAs (Finite (linearOrderAmalgamCarrier (B := N) g)), hm⟩

end FirstOrder.Language
