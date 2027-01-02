/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Computing Yoneda products with projective presentations

A chain of length `n` records the first `n` projective presentations of an object `X`,
ending at a specified syzygy `U`. No projectivity of `U` is required. In an abelian
category, pushing the spliced extension forward along a map `U ⟶ Y` gives a class
in `Ext X Y n`. When the last projective admits only the zero map to `Y`, this gives
a linear equivalence. For two representatives in successive chains,
`boundary_comp_of_ladder` computes their product by lifting the first map and then
applying the second one.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
We iterate the dimension shift of `TauCeti.precomp_extClass_bijective` using the
Yoneda composition convention of Mathlib's `CategoryTheory.Abelian.Ext.comp`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti

universe w v u t

/-- A finite chain of short exact sequences with projective middle terms, indexed by
its length, the object being resolved and the final syzygy. -/
inductive ProjectivePresentationChain (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    ℕ → C → C → Type (max u v) where
  /-- A chain of length zero ends at its starting object. -/
  | nil (X : C) : ProjectivePresentationChain C 0 X X
  /-- Adjoin a projective presentation of the current syzygy. -/
  | snoc {n : ℕ} {X : C} {S : ShortComplex C} (T : ProjectivePresentationChain C n X S.X₃)
      (hs : S.ShortExact) (hp : Projective S.X₂) : ProjectivePresentationChain C (n + 1) X S.X₁

namespace ProjectivePresentationChain

variable {C : Type u} [Category.{v} C] {n p q : ℕ} {X U V Y Z : C}

section

variable [HasZeroMorphisms C]

/-- Concatenate two chains at their common syzygy. -/
def append (T : ProjectivePresentationChain C p X U) :
    {q : ℕ} → {Y : C} → ProjectivePresentationChain C q U Y →
      ProjectivePresentationChain C (p + q) X Y
  | _, _, .nil _ => T
  | _, _, .snoc B hs hp => .snoc (append T B) hs hp

@[simp] theorem append_nil (T : ProjectivePresentationChain C p X U) :
    T.append (.nil U) = T := (rfl)

@[simp] theorem append_snoc (T : ProjectivePresentationChain C p X U) {S : ShortComplex C}
    (B : ProjectivePresentationChain C q U S.X₃) (hs : S.ShortExact) (hp : Projective S.X₂) :
    T.append (B.snoc hs hp) = (T.append B).snoc hs hp := (rfl)

/-- A commuting ladder of projective presentations with prescribed endpoint maps. -/
inductive Ladder : {n : ℕ} → {X U Y V : C} → ProjectivePresentationChain C n X U →
    ProjectivePresentationChain C n Y V → (X ⟶ Y) → (U ⟶ V) → Prop where
  /-- At length zero the endpoint maps coincide. -/
  | nil {X Y : C} (f : X ⟶ Y) : Ladder (.nil X) (.nil Y) f f
  /-- Extend a ladder by one morphism of short exact sequences. -/
  | snoc {n : ℕ} {X Y : C} {S S' : ShortComplex C}
      {T : ProjectivePresentationChain C n X S.X₃} {B : ProjectivePresentationChain C n Y S'.X₃}
      {f : X ⟶ Y} (l : S ⟶ S') (L : Ladder T B f l.τ₃)
      {hs : S.ShortExact} {hp : Projective S.X₂} {hs' : S'.ShortExact} {hp' : Projective S'.X₂} :
      Ladder (.snoc T hs hp) (.snoc B hs' hp') f l.τ₁

end

variable [Abelian C] [HasExt.{w} C]

/-- Splice the extension classes of the successive presentations, starting at the identity. -/
def extension : {n : ℕ} → {X U : C} → ProjectivePresentationChain C n X U → Ext.{w} X U n
  | _, _, _, .nil X => Ext.mk₀ (𝟙 X)
  | _, _, _, .snoc T hs _ => (extension T).comp hs.extClass rfl

@[simp] theorem extension_nil (X : C) : (nil X).extension = Ext.mk₀ (𝟙 X) := (rfl)

@[simp] theorem extension_snoc {S : ShortComplex C} (T : ProjectivePresentationChain C n X S.X₃)
    (hs : S.ShortExact) (hp : Projective S.X₂) :
    (T.snoc hs hp).extension = T.extension.comp hs.extClass rfl := (rfl)

/-- Push out the spliced extension along a morphism from its last syzygy. -/
def boundary (T : ProjectivePresentationChain C n X U) (f : U ⟶ Y) : Ext.{w} X Y n :=
  T.extension.comp (Ext.mk₀ f) (add_zero _)

theorem boundary_def (T : ProjectivePresentationChain C n X U) (f : U ⟶ Y) :
    T.boundary f = T.extension.comp (Ext.mk₀ f) (add_zero _) := (rfl)

@[simp] theorem boundary_nil (f : X ⟶ Y) : (nil X).boundary f = Ext.mk₀ f := by
  simp [boundary_def]

/-- The boundary of a one-step chain at `f : S.X₁ ⟶ Y` is the Ext class of its short exact
sequence pushed out along `f`. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.boundary_snoc_nil
    {S : ShortComplex C} (hs : S.ShortExact) (hp : Projective S.X₂) (f : S.X₁ ⟶ Y) :
    (snoc (nil S.X₃) hs hp).boundary f = hs.extClass.comp (Ext.mk₀ f) (add_zero 1) := by
  simp only [boundary_def, extension_snoc, extension_nil, Ext.mk₀_id_comp]

@[simp] theorem boundary_comp_mk₀ (T : ProjectivePresentationChain C n X U)
    (f : U ⟶ Y) (g : Y ⟶ Z) :
    (T.boundary f).comp (Ext.mk₀ g) (add_zero _) = T.boundary (f ≫ g) := by
  simp only [boundary_def, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- Concatenation gives Yoneda composition, with the first chain acting first. -/
@[simp] theorem extension_append (T : ProjectivePresentationChain C p X U)
    (B : ProjectivePresentationChain C q U V) :
    (T.append B).extension = T.extension.comp B.extension rfl := by
  induction B with
  | nil => simp
  | snoc B hs hp ih =>
    rw [append_snoc, extension_snoc, extension_snoc, ih]
    exact Ext.comp_assoc _ _ _ rfl rfl rfl

/-- Pushout at the last syzygy equals pullback at the starting object of a ladder. -/
theorem Ladder.naturality {T : ProjectivePresentationChain C n X U}
    {B : ProjectivePresentationChain C n Y V} {f : X ⟶ Y} {g : U ⟶ V}
    (L : Ladder T B f g) :
    T.extension.comp (Ext.mk₀ g) (add_zero n) =
      (Ext.mk₀ f).comp B.extension (zero_add n) := by
  induction L with
  | nil f => simp
  | @snoc n X Y S S' T B f l _ hs hp hs' hp' ih =>
    simp only [extension_snoc, Ext.comp_assoc_of_third_deg_zero, hs.extClass_naturality hs' l]
    rw [← Ext.comp_assoc_of_second_deg_zero, ih, Ext.comp_assoc_of_first_deg_zero]

/-- The product rule uses just a commuting square of extension classes. This also
covers a final short exact sequence whose middle object need not be projective. -/
theorem boundary_comp_of_naturality (T : ProjectivePresentationChain C p X U)
    {D : C} {a : Ext.{w} U V q} {b : Ext.{w} Y D q} {f : U ⟶ Y} {l : V ⟶ D}
    (h : a.comp (Ext.mk₀ l) (add_zero q) = (Ext.mk₀ f).comp b (zero_add q)) (g : D ⟶ Z) :
    (T.boundary f).comp (b.comp (Ext.mk₀ g) (add_zero q)) rfl =
      T.extension.comp (a.comp (Ext.mk₀ (l ≫ g)) (add_zero q)) rfl := by
  rw [← Ext.comp_assoc_of_third_deg_zero, T.boundary_def,
    Ext.comp_assoc_of_second_deg_zero, ← h]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- To multiply representatives, lift the first along the second chain and compose
the resulting morphism of syzygies with the second representative. -/
theorem boundary_comp_of_ladder (T : ProjectivePresentationChain C p X U)
    {B : ProjectivePresentationChain C q U V} {D : C}
    {B' : ProjectivePresentationChain C q Y D} {f : U ⟶ Y} {l : V ⟶ D}
    (L : Ladder B B' f l) (g : D ⟶ Z) :
    (T.boundary f).comp (B'.boundary g) rfl = (T.append B).boundary (l ≫ g) := by
  rw [B'.boundary_def, T.boundary_comp_of_naturality L.naturality,
    boundary_def, extension_append, Ext.comp_assoc_of_third_deg_zero]

/-- Composition with a chain of length `n` implements dimension shifting in every
strictly positive degree. -/
theorem precomp_extension_bijective (T : ProjectivePresentationChain C n X U)
    (Y : C) (m r : ℕ) (h : n + (m + 1) = r) :
    Function.Bijective (fun e : Ext.{w} U Y (m + 1) => T.extension.comp e h) := by
  induction T generalizing m r with
  | nil =>
    obtain rfl : r = m + 1 := by omega
    simp only [extension_nil, Ext.mk₀_id_comp]
    exact Function.bijective_id
  | @snoc n X S T hs hp ih =>
    have hr : n + (m + 2) = r := by omega
    have hm : 1 + (m + 1) = m + 2 := by omega
    have he := (ih (m + 1) r hr).comp (precomp_extClass_bijective hs Y m)
    simpa only [Function.comp_def, Ext.precomp, Ext.bilinearComp_apply_apply, extension_snoc,
      Ext.comp_assoc T.extension hs.extClass _ rfl hm h] using he

/-- Splice one more short exact sequence onto a projective chain and push out.
Only surjectivity of this map will require projectivity in the final step. -/
def boundaryOfShortExact (R : Type t) [Ring R] [Linear R C] {S : ShortComplex C}
    (T : ProjectivePresentationChain C n X S.X₃) (hs : S.ShortExact) (Y : C) :
    (S.X₁ ⟶ Y) →ₗ[R] Ext.{w} X Y (n + 1) where
  toFun f := T.extension.comp (homBoundary R hs Y f) rfl
  map_add' := by simp [Ext.mk₀_add]
  map_smul' := by simp

@[simp] theorem boundaryOfShortExact_apply (R : Type t) [Ring R] [Linear R C] {S : ShortComplex C}
    (T : ProjectivePresentationChain C n X S.X₃) (hs : S.ShortExact) (Y : C) (f : S.X₁ ⟶ Y) :
    T.boundaryOfShortExact R hs Y f = T.extension.comp (homBoundary R hs Y f) rfl := (rfl)

/-- If maps from the last middle term vanish, the final pushout detects representatives. -/
theorem boundaryOfShortExact_injective (R : Type t) [Ring R] [Linear R C] {S : ShortComplex C}
    (T : ProjectivePresentationChain C n X S.X₃) (hs : S.ShortExact)
    (Y : C) [Subsingleton (S.X₂ ⟶ Y)] :
    Function.Injective (T.boundaryOfShortExact R hs Y) := by
  refine (T.precomp_extension_bijective Y 0 _ rfl).1.comp (f := homBoundary R hs Y) ?_
  rw [← LinearMap.ker_eq_bot, ker_homBoundary, LinearMap.range_eq_bot]
  exact Subsingleton.elim _ _

/-- If the last projective admits only the zero map to the target, the last syzygy
represents the whole Ext group via pushout of the spliced class. -/
def boundaryEquiv (R : Type t) [Ring R] [Linear R C] {S : ShortComplex C}
    (T : ProjectivePresentationChain C n X S.X₃) (hs : S.ShortExact)
    [hp : Projective S.X₂] (Y : C) [Subsingleton (S.X₂ ⟶ Y)] :
    (S.X₁ ⟶ Y) ≃ₗ[R] Ext.{w} X Y (n + 1) := by
  apply LinearEquiv.ofBijective (T.boundaryOfShortExact R hs Y)
  exact ⟨T.boundaryOfShortExact_injective R hs Y,
    (T.precomp_extension_bijective Y 0 _ rfl).2.comp (homBoundary_surjective R hs Y)⟩

/-- The linear equivalence evaluates by pushing out the spliced extension. -/
@[simp] theorem boundaryEquiv_apply (R : Type t) [Ring R] [Linear R C] {S : ShortComplex C}
    (T : ProjectivePresentationChain C n X S.X₃) (hs : S.ShortExact)
    [hp : Projective S.X₂] (Y : C) [Subsingleton (S.X₂ ⟶ Y)] (f : S.X₁ ⟶ Y) :
    boundaryEquiv R T hs Y f = (T.snoc hs hp).boundary f := by
  unfold boundaryEquiv
  refine (LinearEquiv.ofBijective_apply _ _).trans ?_
  rw [boundaryOfShortExact_apply, homBoundary_apply,
    boundary_def, extension_snoc, Ext.comp_assoc_of_third_deg_zero]

end ProjectivePresentationChain

end TauCeti
