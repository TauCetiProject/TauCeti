/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Descent.IsStack

/-!
# Descent along a square with one monomorphic leg

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a prestack for a Grothendieck topology `J`, and consider a
cartesian square
```
E --b--> Z
|        |
a        j
v        v
X --f--> Y
```
in which `j` is a monomorphism. A *triple* consists of an object `M` of `F` over `X`, an object `N`
over `Z` and an isomorphism `φ : a^* M ≅ b^* N` over `E`. Every descent datum for the pair `{f, j}`
has an underlying triple, given by its two objects and its transition over `E`. This file shows
that descent data for `{f, j}` are the same as triples, provided that `X ×_Y X` is covered by the
arrows which equalise the two projections or lie over `Z` (`CategoryTheory.Sieve.eqOrFactorsThru`).
For instance, this holds if the diagonal `X ⟶ X ×_Y X` and the morphism `E ×_Z E ⟶ X ×_Y X`
generate a covering sieve.

The morphism `f` need not be a monomorphism, so a descent datum also has a transition over
`X ×_Y X`, which a triple does not mention. It is glued, using the prestack condition, from the
identity on the diagonal and from `φ` followed by its inverse over `Z`. If `f` is a monomorphism as
well, then `X ×_Y X` is `X` and there is nothing to glue. In this case descent data are the same as
triples for every pseudofunctor, because the results apply to the topology `⊥`.

The example to have in mind is an abstract blowup square of schemes, where `j` is a closed immersion
and `f` is proper and an isomorphism away from `Z`: a vector bundle on `Y` is to be constructed from
a vector bundle on `X`, one on `Z` and an isomorphism between their restrictions to the exceptional
locus `E`. An elementary distinguished square for the Nisnevich topology, where `j` is an open
immersion and `f` is étale, is another example. The case of two monomorphisms contains the union
`Y` of two closed subschemes `X` and `Z` with intersection `E`.

## Main definitions

* `CategoryTheory.Limits.pairArrows`: the family of two arrows `{f, j}`.
* `CategoryTheory.Sieve.eqOrFactorsThru`: the sieve on `P` of the arrows which equalise two maps
  `p₁ p₂ : P ⟶ X`, or whose composite with `q : P ⟶ Y` factors through `j : Z ⟶ Y`.
* `CategoryTheory.Pseudofunctor.DescentData.ofSquare`: the descent datum for `{f, j}` of a triple.
* `CategoryTheory.Pseudofunctor.DescentData.isoOfSquare`: every descent datum for `{f, j}` is
  isomorphic to the descent datum of its triple.

## Main results

* `CategoryTheory.Pseudofunctor.DescentData.comm_of_isPullback_of_square`: morphisms between the
  objects of two descent data for `{f, j}` which are compatible with the transitions over `E` are
  compatible with all transitions.
* `CategoryTheory.Pseudofunctor.DescentData.exists_hom_iff_of_square`: morphisms of descent data for
  `{f, j}` are the same as morphisms of triples.
* `CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_of_square`: a descent datum
  for `{f, j}` is effective if its triple is the restriction of an object over `Y`.
* `CategoryTheory.Pseudofunctor.DescentData.isStackFor_pairArrows_iff_of_square`: if `{f, j}` is
  covering, then `F` has effective descent for `{f, j}` if and only if every triple is the
  restriction of an object over `Y`.
* `CategoryTheory.Presieve.IsSheaf.isPullback_map_of_square`: if `{f, j}` is covering, then every
  sheaf of sets sends the square to a pullback square. This is the case of discrete categories.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 2, for the reduction of descent along an abstract blowup square
  to agreement over `E` in the case of sheaves of sets and of spaces.
-/

public section

open CategoryTheory Limits Opposite

universe u v u' v' w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Limits

open WalkingPair

variable {S U V : C}

/-- The family of arrows on a walking pair, with components `f` and `g`. -/
@[expose]
def pairArrows (f : U ⟶ S) (g : V ⟶ S) : ∀ j, pairFunction U V j ⟶ S :=
  fun j ↦ WalkingPair.casesOn j f g

/-- The left arrow of the pair is its first map. -/
@[simp] lemma pairArrows_left (f : U ⟶ S) (g : V ⟶ S) : pairArrows f g left = f := rfl

/-- The right arrow of the pair is its second map. -/
@[simp] lemma pairArrows_right (f : U ⟶ S) (g : V ⟶ S) : pairArrows f g right = g := rfl

end Limits

namespace Sieve

variable {P X Y Z : C}

/-- The sieve on `P` of the arrows `g` which equalise `p₁` and `p₂`, or for which `g ≫ q`
factors through `j`. -/
def eqOrFactorsThru (p₁ p₂ : P ⟶ X) (q : P ⟶ Y) (j : Z ⟶ Y) : Sieve P where
  arrows T g := g ≫ p₁ = g ≫ p₂ ∨ ∃ z : T ⟶ Z, z ≫ j = g ≫ q
  downward_closed := by
    rintro T T' g (h | ⟨z, hz⟩) k
    · exact Or.inl (by rw [Category.assoc, Category.assoc, h])
    · exact Or.inr ⟨k ≫ z, by rw [Category.assoc, Category.assoc, hz]⟩

/-- An arrow `g` belongs to `Sieve.eqOrFactorsThru` if and only if it equalises `p₁` and `p₂` or
`g ≫ q` factors through `j`. -/
@[simp]
lemma eqOrFactorsThru_apply (p₁ p₂ : P ⟶ X) (q : P ⟶ Y) (j : Z ⟶ Y) {T : C} (g : T ⟶ P) :
    eqOrFactorsThru p₁ p₂ q j g ↔ g ≫ p₁ = g ≫ p₂ ∨ ∃ z : T ⟶ Z, z ≫ j = g ≫ q :=
  Iff.rfl

/-- If `p₁ = p₂`, then `Sieve.eqOrFactorsThru` is the maximal sieve. -/
@[simp]
lemma eqOrFactorsThru_self (p : P ⟶ X) (q : P ⟶ Y) (j : Z ⟶ Y) : eqOrFactorsThru p p q j = ⊤ :=
  top_unique fun _ _ _ ↦ Or.inl rfl

/-- The sieve generated by an arrow `δ` equalising `p₁` and `p₂` and an arrow `w` lying over `Z` is
contained in `Sieve.eqOrFactorsThru`. So the latter is covering if the former is. For
`P = X ×_Y X` one can take for `δ` the diagonal of `X` and for `w` the morphism from the
self-product over `Z` of `X ×_Y Z`. -/
lemma ofTwoArrows_le_eqOrFactorsThru {p₁ p₂ : P ⟶ X} {q : P ⟶ Y} {j : Z ⟶ Y}
    {D W : C} (δ : D ⟶ P) (hδ : δ ≫ p₁ = δ ≫ p₂) (w : W ⟶ P) (z : W ⟶ Z) (hz : z ≫ j = w ≫ q) :
    Sieve.ofTwoArrows δ w ≤ eqOrFactorsThru p₁ p₂ q j := by
  rw [Sieve.ofTwoArrows, Sieve.ofArrows, Sieve.generate_le_iff]
  rintro T g ⟨i⟩
  cases i
  · exact Or.inl hδ
  · exact Or.inr ⟨z, hz⟩

end Sieve

namespace Pseudofunctor.DescentData

open LocallyDiscreteOpToCat WalkingPair

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {X Y Z E P : C} {f : X ⟶ Y} {j : Z ⟶ Y} {a : E ⟶ X} {b : E ⟶ Z} (H : IsPullback a b f j)

section Construction

variable {M : F.obj (.mk (op X))} {N : F.obj (.mk (op Z))}
  (φ : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N)

/-- The pullback of `φ.hom` along the map to `E` with components `c` and `z`. -/
private noncomputable def toOver ⦃T : C⦄ (c : T ⟶ X) (z : T ⟶ Z) (h : c ≫ f = z ≫ j) :
    (F.map c.op.toLoc).toFunctor.obj M ⟶ (F.map z.op.toLoc).toFunctor.obj N :=
  pullHom φ.hom (H.lift c z h) c z (H.lift_fst c z h) (H.lift_snd c z h)

/-- The pullback of `φ.inv` along the map to `E` with components `c` and `z`. -/
private noncomputable def fromOver ⦃T : C⦄ (z : T ⟶ Z) (c : T ⟶ X) (h : c ≫ f = z ≫ j) :
    (F.map z.op.toLoc).toFunctor.obj N ⟶ (F.map c.op.toLoc).toFunctor.obj M :=
  pullHom φ.inv (H.lift c z h) z c (H.lift_snd c z h) (H.lift_fst c z h)

private lemma toOver_fromOver ⦃T : C⦄ (c : T ⟶ X) (z : T ⟶ Z) (h : c ≫ f = z ≫ j) :
    toOver H φ c z h ≫ fromOver H φ z c h = 𝟙 _ := by
  rw [toOver, fromOver, ← pullHom_comp, Iso.hom_inv_id, pullHom_id_self]

@[reassoc]
private lemma fromOver_toOver ⦃T : C⦄ (c : T ⟶ X) (z : T ⟶ Z) (h : c ≫ f = z ≫ j) :
    fromOver H φ z c h ≫ toOver H φ c z h = 𝟙 _ := by
  rw [toOver, fromOver, ← pullHom_comp, Iso.inv_hom_id, pullHom_id_self]

private lemma toOver_self (h : a ≫ f = b ≫ j) : toOver H φ a b h = φ.hom :=
  (pullHom_congr φ.hom (H.hom_ext (by simp) (by simp)) _ _ _ _).trans (pullHom_id φ.hom)

private lemma pullHom_toOver ⦃T : C⦄ (c : T ⟶ X) (z : T ⟶ Z) (h : c ≫ f = z ≫ j) ⦃T' : C⦄
    (g : T' ⟶ T) (c' : T' ⟶ X) (z' : T' ⟶ Z) (hc : g ≫ c = c') (hz : g ≫ z = z')
    (h' : c' ≫ f = z' ≫ j) :
    pullHom (toOver H φ c z h) g c' z' hc hz = toOver H φ c' z' h' := by
  rw [toOver, toOver, pullHom_pullHom]
  congr 1
  apply H.hom_ext <;> simp [hc, hz]

private lemma pullHom_fromOver ⦃T : C⦄ (c : T ⟶ X) (z : T ⟶ Z) (h : c ≫ f = z ≫ j) ⦃T' : C⦄
    (g : T' ⟶ T) (c' : T' ⟶ X) (z' : T' ⟶ Z) (hc : g ≫ c = c') (hz : g ≫ z = z')
    (h' : c' ≫ f = z' ≫ j) :
    pullHom (fromOver H φ z c h) g z' c' hz hc = fromOver H φ z' c' h' := by
  rw [fromOver, fromOver, pullHom_pullHom]
  congr 1
  apply H.hom_ext <;> simp [hc, hz]

open Classical in
/-- The transition between the two pullbacks of `M` along maps `c₁`, `c₂` to `X` which are equal
or lie over `Z`: the identity in the first case, and `φ` followed by its inverse otherwise. -/
private noncomputable def localHom ⦃T : C⦄ (c₁ c₂ : T ⟶ X)
    (h : c₁ = c₂ ∨ ∃ z : T ⟶ Z, c₁ ≫ f = z ≫ j ∧ c₂ ≫ f = z ≫ j) :
    (F.map c₁.op.toLoc).toFunctor.obj M ⟶ (F.map c₂.op.toLoc).toFunctor.obj M :=
  if h₀ : c₁ = c₂ then eqToHom (by rw [h₀]) else
    toOver H φ c₁ (h.resolve_left h₀).choose (h.resolve_left h₀).choose_spec.1 ≫
      fromOver H φ (h.resolve_left h₀).choose c₂ (h.resolve_left h₀).choose_spec.2

private lemma localHom_self ⦃T : C⦄ (c : T ⟶ X)
    (h : c = c ∨ ∃ z : T ⟶ Z, c ≫ f = z ≫ j ∧ c ≫ f = z ≫ j) :
    localHom H φ c c h = 𝟙 _ := by
  rw [localHom, dite_eq_left rfl, eqToHom_refl]

variable [Mono j]

private lemma localHom_eq ⦃T : C⦄ (c₁ c₂ : T ⟶ X)
    (h : c₁ = c₂ ∨ ∃ z : T ⟶ Z, c₁ ≫ f = z ≫ j ∧ c₂ ≫ f = z ≫ j) (z : T ⟶ Z)
    (h₁ : c₁ ≫ f = z ≫ j) (h₂ : c₂ ≫ f = z ≫ j) :
    localHom H φ c₁ c₂ h = toOver H φ c₁ z h₁ ≫ fromOver H φ z c₂ h₂ := by
  by_cases h₀ : c₁ = c₂
  · subst h₀
    rw [localHom_self, toOver_fromOver]
  · have key : ∀ (z' : T ⟶ Z) (h₁' : c₁ ≫ f = z' ≫ j) (h₂' : c₂ ≫ f = z' ≫ j),
        toOver H φ c₁ z' h₁' ≫ fromOver H φ z' c₂ h₂' =
          toOver H φ c₁ z h₁ ≫ fromOver H φ z c₂ h₂ := by
      intro z' h₁' h₂'
      obtain rfl : z' = z := (cancel_mono j).1 (h₁'.symm.trans h₁)
      rfl
    rw [localHom, dite_eq_right h₀]
    exact key _ _ _

private lemma pullHom_localHom ⦃T : C⦄ (c₁ c₂ : T ⟶ X)
    (h : c₁ = c₂ ∨ ∃ z : T ⟶ Z, c₁ ≫ f = z ≫ j ∧ c₂ ≫ f = z ≫ j) ⦃T' : C⦄ (g : T' ⟶ T)
    (c₁' c₂' : T' ⟶ X) (h₁ : g ≫ c₁ = c₁') (h₂ : g ≫ c₂ = c₂')
    (h' : c₁' = c₂' ∨ ∃ z : T' ⟶ Z, c₁' ≫ f = z ≫ j ∧ c₂' ≫ f = z ≫ j) :
    pullHom (localHom H φ c₁ c₂ h) g c₁' c₂' h₁ h₂ = localHom H φ c₁' c₂' h' := by
  by_cases h₀ : c₁ = c₂
  · subst h₀
    obtain rfl : c₁' = c₂' := h₁.symm.trans h₂
    rw [localHom_self, localHom_self, pullHom_id_self]
  · obtain ⟨z, hz₁, hz₂⟩ := h.resolve_left h₀
    have hz₁' : c₁' ≫ f = (g ≫ z) ≫ j := by rw [← h₁, Category.assoc, hz₁, Category.assoc]
    have hz₂' : c₂' ≫ f = (g ≫ z) ≫ j := by rw [← h₂, Category.assoc, hz₂, Category.assoc]
    rw [localHom_eq H φ c₁ c₂ h z hz₁ hz₂, localHom_eq H φ c₁' c₂' h' (g ≫ z) hz₁' hz₂',
      pullHom_comp _ _ g c₁' (g ≫ z) c₂' h₁ rfl h₂,
      pullHom_toOver H φ c₁ z hz₁ g c₁' (g ≫ z) h₁ rfl hz₁',
      pullHom_fromOver H φ c₂ z hz₂ g c₂' (g ≫ z) h₂ rfl hz₂']

variable {p₁ p₂ : P ⟶ X} (hP : IsPullback p₁ p₂ f f)
  {J : GrothendieckTopology C} [F.IsPrestack J]
  (hR : Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j ∈ J P)

omit [Mono j] in
include hP in
private lemma eqOrFactorsThru_iff ⦃T : C⦄ (g : T ⟶ P) (c₁ c₂ : T ⟶ X) (h₁ : g ≫ p₁ = c₁)
    (h₂ : g ≫ p₂ = c₂) :
    Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j g ↔
      c₁ = c₂ ∨ ∃ z : T ⟶ Z, c₁ ≫ f = z ≫ j ∧ c₂ ≫ f = z ≫ j := by
  subst h₁ h₂
  refine or_congr Iff.rfl ⟨fun ⟨z, hz⟩ ↦ ⟨z, ?_, ?_⟩, fun ⟨z, hz, _⟩ ↦ ⟨z, ?_⟩⟩
  · rw [hz, Category.assoc]
  · rw [hz, Category.assoc, hP.w]
  · rw [← hz, Category.assoc]

/-- The descent isomorphism on `X ×_Y X`, glued from the identity on the diagonal and from
`φ` followed by its inverse over `Z`. -/
private noncomputable def squareHom :
    (F.map p₁.op.toLoc).toFunctor.obj M ⟶ (F.map p₂.op.toLoc).toFunctor.obj M :=
  IsPrestack.glue hR
    (fun _ g c₁ c₂ h₁ h₂ hg ↦ localHom H φ c₁ c₂ ((eqOrFactorsThru_iff hP g c₁ c₂ h₁ h₂).1 hg))
    (fun _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ ↦ pullHom_localHom H φ _ _ _ h _ _ _ _ _)

/-- The transition between the pullbacks of `M` along two maps to `X` with the same composite
to `Y`. -/
private noncomputable def transition ⦃T : C⦄ (c d : T ⟶ X) (h : c ≫ f = d ≫ f) :
    (F.map c.op.toLoc).toFunctor.obj M ⟶ (F.map d.op.toLoc).toFunctor.obj M :=
  pullHom (squareHom H φ hP hR) (hP.lift c d h) c d (hP.lift_fst c d h) (hP.lift_snd c d h)

private lemma pullHom_transition ⦃T : C⦄ (c d : T ⟶ X) (h : c ≫ f = d ≫ f) ⦃T' : C⦄
    (g : T' ⟶ T) (c' d' : T' ⟶ X) (hc : g ≫ c = c') (hd : g ≫ d = d') (h' : c' ≫ f = d' ≫ f) :
    pullHom (transition H φ hP hR c d h) g c' d' hc hd = transition H φ hP hR c' d' h' := by
  rw [transition, transition, pullHom_pullHom]
  congr 1
  apply hP.hom_ext <;> simp [hc, hd]

private lemma transition_eq_localHom ⦃T : C⦄ (c d : T ⟶ X) (h : c ≫ f = d ≫ f)
    (h' : c = d ∨ ∃ z : T ⟶ Z, c ≫ f = z ≫ j ∧ d ≫ f = z ≫ j) :
    transition H φ hP hR c d h = localHom H φ c d h' :=
  IsPrestack.pullHom_glue hR _ _ (hP.lift c d h) c d (hP.lift_fst c d h) (hP.lift_snd c d h)
    ((eqOrFactorsThru_iff hP _ c d (hP.lift_fst c d h) (hP.lift_snd c d h)).2 h')

private lemma transition_self ⦃T : C⦄ (c : T ⟶ X) :
    transition H φ hP hR c c rfl = 𝟙 _ := by
  rw [transition_eq_localHom H φ hP hR c c rfl (Or.inl rfl), localHom_self]

private lemma transition_eq ⦃T : C⦄ (c d : T ⟶ X) (h : c ≫ f = d ≫ f) (z : T ⟶ Z)
    (h₁ : c ≫ f = z ≫ j) (h₂ : d ≫ f = z ≫ j) :
    transition H φ hP hR c d h = toOver H φ c z h₁ ≫ fromOver H φ z d h₂ := by
  rw [transition_eq_localHom H φ hP hR c d h (Or.inr ⟨z, h₁, h₂⟩), localHom_eq H φ c d _ z h₁ h₂]

private lemma transition_comp_of_mem ⦃T : C⦄ (c₁ c₂ c₃ : T ⟶ X) (h₁₂ : c₁ ≫ f = c₂ ≫ f)
    (h₂₃ : c₂ ≫ f = c₃ ≫ f)
    (m₁₂ : c₁ = c₂ ∨ ∃ z : T ⟶ Z, c₁ ≫ f = z ≫ j ∧ c₂ ≫ f = z ≫ j)
    (m₂₃ : c₂ = c₃ ∨ ∃ z : T ⟶ Z, c₂ ≫ f = z ≫ j ∧ c₃ ≫ f = z ≫ j) :
    transition H φ hP hR c₁ c₂ h₁₂ ≫ transition H φ hP hR c₂ c₃ h₂₃ =
      transition H φ hP hR c₁ c₃ (h₁₂.trans h₂₃) := by
  have key : ∀ z : T ⟶ Z, c₂ ≫ f = z ≫ j →
      transition H φ hP hR c₁ c₂ h₁₂ ≫ transition H φ hP hR c₂ c₃ h₂₃ =
        transition H φ hP hR c₁ c₃ (h₁₂.trans h₂₃) := by
    intro z hz
    rw [transition_eq H φ hP hR c₁ c₂ h₁₂ z (h₁₂.trans hz) hz,
      transition_eq H φ hP hR c₂ c₃ h₂₃ z hz (h₂₃.symm.trans hz),
      transition_eq H φ hP hR c₁ c₃ _ z (h₁₂.trans hz) (h₂₃.symm.trans hz), Category.assoc,
      fromOver_toOver_assoc]
  obtain rfl | ⟨z, -, hz⟩ := m₁₂
  · obtain rfl | ⟨z, hz, -⟩ := m₂₃
    · rw [transition_self, Category.id_comp]
    · exact key z hz
  · exact key z hz

private lemma transition_comp ⦃T : C⦄ (c₁ c₂ c₃ : T ⟶ X) (h₁₂ : c₁ ≫ f = c₂ ≫ f)
    (h₂₃ : c₂ ≫ f = c₃ ≫ f) :
    transition H φ hP hR c₁ c₂ h₁₂ ≫ transition H φ hP hR c₂ c₃ h₂₃ =
      transition H φ hP hR c₁ c₃ (h₁₂.trans h₂₃) := by
  refine IsPrestack.pullHom_ext (J.intersection_covering
    (J.pullback_stable (hP.lift c₁ c₂ h₁₂) hR) (J.pullback_stable (hP.lift c₂ c₃ h₂₃) hR))
    fun T' g hg ↦ ?_
  rw [pullHom_comp _ _ g (g ≫ c₁) (g ≫ c₂) (g ≫ c₃) rfl rfl rfl,
    pullHom_transition H φ hP hR c₁ c₂ h₁₂ g _ _ rfl rfl (by simp [h₁₂]),
    pullHom_transition H φ hP hR c₂ c₃ h₂₃ g _ _ rfl rfl (by simp [h₂₃]),
    pullHom_transition H φ hP hR c₁ c₃ _ g _ _ rfl rfl (by simp [h₁₂, h₂₃])]
  exact transition_comp_of_mem H φ hP hR _ _ _ _ _
    ((eqOrFactorsThru_iff hP _ _ _ (by simp) (by simp)).1 hg.1)
    ((eqOrFactorsThru_iff hP _ _ _ (by simp) (by simp)).1 hg.2)

private lemma transition_toOver ⦃T : C⦄ (c d : T ⟶ X) (h : c ≫ f = d ≫ f) (z : T ⟶ Z)
    (h₁ : c ≫ f = z ≫ j) (h₂ : d ≫ f = z ≫ j) :
    transition H φ hP hR c d h ≫ toOver H φ d z h₂ = toOver H φ c z h₁ := by
  rw [transition_eq H φ hP hR c d h z h₁ h₂, Category.assoc, fromOver_toOver, Category.comp_id]

private lemma fromOver_transition ⦃T : C⦄ (z : T ⟶ Z) (c d : T ⟶ X) (h : c ≫ f = d ≫ f)
    (h₁ : c ≫ f = z ≫ j) (h₂ : d ≫ f = z ≫ j) :
    fromOver H φ z c h₁ ≫ transition H φ hP hR c d h = fromOver H φ z d h₂ := by
  rw [transition_eq H φ hP hR c d h z h₁ h₂, fromOver_toOver_assoc]

variable (M N) in
/-- The objects of the descent datum of a triple: `M` over `X` and `N` over `Z`. -/
private abbrev squareObj : ∀ i, F.obj (.mk (op (pairFunction X Z i)))
  | left => M
  | right => N

/-- The transitions of the descent datum of a triple. -/
private noncomputable def squareTransition ⦃T : C⦄ :
    ∀ ⦃i₁ i₂ : WalkingPair⦄ (c : T ⟶ pairFunction X Z i₁) (d : T ⟶ pairFunction X Z i₂)
      (_ : c ≫ pairArrows f j i₁ = d ≫ pairArrows f j i₂),
      (F.map c.op.toLoc).toFunctor.obj (squareObj M N i₁) ⟶
        (F.map d.op.toLoc).toFunctor.obj (squareObj M N i₂)
  | left, left, c, d, h => transition H φ hP hR c d h
  | left, right, c, d, h => toOver H φ c d h
  | right, left, c, d, h => fromOver H φ c d h.symm
  | right, right, _, _, h =>
    eqToHom (congrArg (fun k : T ⟶ Z ↦ (F.map k.op.toLoc).toFunctor.obj N) ((cancel_mono j).1 h))

private lemma pullHom_squareTransition ⦃T : C⦄ ⦃i₁ i₂ : WalkingPair⦄
    (c : T ⟶ pairFunction X Z i₁) (d : T ⟶ pairFunction X Z i₂)
    (h : c ≫ pairArrows f j i₁ = d ≫ pairArrows f j i₂) ⦃T' : C⦄ (g : T' ⟶ T)
    (c' : T' ⟶ pairFunction X Z i₁) (d' : T' ⟶ pairFunction X Z i₂) (hc : g ≫ c = c')
    (hd : g ≫ d = d') (h' : c' ≫ pairArrows f j i₁ = d' ≫ pairArrows f j i₂) :
    pullHom (squareTransition H φ hP hR c d h) g c' d' hc hd =
      squareTransition H φ hP hR c' d' h' := by
  cases i₁ <;> cases i₂
  · exact pullHom_transition H φ hP hR c d h g c' d' hc hd h'
  · exact pullHom_toOver H φ c d h g c' d' hc hd h'
  · exact pullHom_fromOver H φ d c h.symm g d' c' hd hc h'.symm
  · obtain rfl : c = d := (cancel_mono j).1 h
    obtain rfl : c' = d' := hc.symm.trans hd
    exact pullHom_id_self c g c' hc

private lemma squareTransition_self ⦃T : C⦄ ⦃i : WalkingPair⦄ (c : T ⟶ pairFunction X Z i) :
    squareTransition H φ hP hR c c rfl = 𝟙 _ := by
  cases i
  · exact transition_self H φ hP hR c
  · rfl

private lemma squareTransition_comp ⦃T : C⦄ ⦃i₁ i₂ i₃ : WalkingPair⦄
    (c₁ : T ⟶ pairFunction X Z i₁) (c₂ : T ⟶ pairFunction X Z i₂) (c₃ : T ⟶ pairFunction X Z i₃)
    (h₁₂ : c₁ ≫ pairArrows f j i₁ = c₂ ≫ pairArrows f j i₂)
    (h₂₃ : c₂ ≫ pairArrows f j i₂ = c₃ ≫ pairArrows f j i₃) :
    squareTransition H φ hP hR c₁ c₂ h₁₂ ≫ squareTransition H φ hP hR c₂ c₃ h₂₃ =
      squareTransition H φ hP hR c₁ c₃ (h₁₂.trans h₂₃) := by
  cases i₁ <;> cases i₂ <;> cases i₃
  · exact transition_comp H φ hP hR c₁ c₂ c₃ h₁₂ h₂₃
  · exact transition_toOver H φ hP hR c₁ c₂ h₁₂ c₃ (h₁₂.trans h₂₃) h₂₃
  · exact (transition_eq H φ hP hR c₁ c₃ (h₁₂.trans h₂₃) c₂ h₁₂ h₂₃.symm).symm
  · obtain rfl : c₂ = c₃ := (cancel_mono j).1 h₂₃
    exact Category.comp_id _
  · exact fromOver_transition H φ hP hR c₁ c₂ c₃ h₂₃ h₁₂.symm (h₁₂.trans h₂₃).symm
  · obtain rfl : c₁ = c₃ := (cancel_mono j).1 (h₁₂.trans h₂₃)
    exact fromOver_toOver H φ c₂ c₁ h₂₃
  · obtain rfl : c₁ = c₂ := (cancel_mono j).1 h₁₂
    exact Category.id_comp _
  · obtain rfl : c₁ = c₂ := (cancel_mono j).1 h₁₂
    exact Category.id_comp _

/-- The descent datum for `{f, j}` attached to a triple `(M, N, φ)`: an object `M` over `X`, an
object `N` over `Z`, and an isomorphism `φ` between their pullbacks to `E = X ×_Y Z`. The
transition over `X ×_Y X` is glued from the identity on the diagonal and from `φ` followed by its
inverse over `Z`, which is where the covering hypothesis `hR` and the prestack condition are
used. -/
noncomputable def ofSquare (M : F.obj (.mk (op X))) (N : F.obj (.mk (op Z)))
    (φ : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N) :
    F.DescentData (pairArrows f j) where
  obj := squareObj M N
  hom _ _ _ _ c d hc hd := squareTransition H φ hP hR c d (hc.trans hd.symm)
  pullHom_hom _ _ g _ _ _ _ _ c d _ _ c' d' hc' hd' :=
    pullHom_squareTransition H φ hP hR c d _ g c' d' hc' hd' _
  hom_self _ _ _ c _ := squareTransition_self H φ hP hR c
  hom_comp _ _ _ _ _ c₁ c₂ c₃ _ _ _ := squareTransition_comp H φ hP hR c₁ c₂ c₃ _ _

end Construction

section Triple

variable [Mono j] {p₁ p₂ : P ⟶ X} (hP : IsPullback p₁ p₂ f f)
  {J : GrothendieckTopology C} [F.IsPrestack J]
  (hR : Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j ∈ J P)
  (M : F.obj (.mk (op X))) (N : F.obj (.mk (op Z)))
  (φ : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N)

/-- The object over `X` of the descent datum of a triple. -/
@[simp]
theorem ofSquare_obj_left : (ofSquare H hP hR M N φ).obj left = M := by rfl

/-- The object over `Z` of the descent datum of a triple. -/
@[simp]
theorem ofSquare_obj_right : (ofSquare H hP hR M N φ).obj right = N := by rfl

/-- The transition of the descent datum of a triple from `X` to `Z`, over `E`, is the given
isomorphism. -/
@[simp]
theorem ofSquare_hom_left_right (q : E ⟶ Y) (ha : a ≫ f = q) (hb : b ≫ j = q) :
    (ofSquare H hP hR M N φ).hom q (i₁ := left) (i₂ := right) a b ha hb =
      eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj (ofSquare_obj_left H hP hR M N φ)) ≫
        φ.hom ≫ eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj
          (ofSquare_obj_right H hP hR M N φ).symm) := by
  -- Both object equalities are reflexive inside the definition of `ofSquare`.
  have hl : eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj
      (ofSquare_obj_left H hP hR M N φ)) = 𝟙 ((F.map a.op.toLoc).toFunctor.obj M) := by rfl
  have hr : eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj
      (ofSquare_obj_right H hP hR M N φ).symm) = 𝟙 ((F.map b.op.toLoc).toFunctor.obj N) := by rfl
  rw [hl, hr]
  exact (toOver_self H φ (ha.trans hb.symm)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The bundled transition of the descent datum of a triple from `X` to `Z`, over `E`, is the
given isomorphism. -/
@[simp]
theorem ofSquare_iso_left_right (q : E ⟶ Y) (ha : a ≫ f = q) (hb : b ≫ j = q) :
    (ofSquare H hP hR M N φ).iso q (i₁ := left) (i₂ := right) a b ha hb =
      eqToIso (congrArg (F.map a.op.toLoc).toFunctor.obj (ofSquare_obj_left H hP hR M N φ)) ≪≫
        φ ≪≫ eqToIso (congrArg (F.map b.op.toLoc).toFunctor.obj
          (ofSquare_obj_right H hP hR M N φ).symm) :=
  Iso.ext (ofSquare_hom_left_right H hP hR M N φ q ha hb)

/-- The transition of the descent datum of a triple from `Z` to `X`, over `E`, is the inverse
of the given isomorphism. -/
@[simp]
theorem ofSquare_hom_right_left (q : E ⟶ Y) (ha : a ≫ f = q) (hb : b ≫ j = q) :
    (ofSquare H hP hR M N φ).hom q (i₁ := right) (i₂ := left) b a hb ha =
      eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj (ofSquare_obj_right H hP hR M N φ)) ≫
        φ.inv ≫ eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj
          (ofSquare_obj_left H hP hR M N φ).symm) := by
  rw [← (ofSquare H hP hR M N φ).iso_inv q (i₁ := left) (i₂ := right) a b ha hb,
    ofSquare_iso_left_right]
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]
  -- The two equality transports differ only in their proof terms.
  rfl

end Triple

section Comparison

variable [Mono j] {p₁ p₂ : P ⟶ X} (hP : IsPullback p₁ p₂ f f)
  {J : GrothendieckTopology C} [F.IsPrestack J]
  (hR : Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j ∈ J P)

include H hP hR in
/-- Morphisms between the objects of two descent data for `{f, j}` which commute with the
transitions over `E = X ×_Y Z` commute with all transitions. Thus a descent datum for `{f, j}`
is determined by its triple. -/
theorem comm_of_isPullback_of_square {D D' : F.DescentData (pairArrows f j)}
    (s : ∀ i, D.obj i ⟶ D'.obj i)
    (hs : (F.map a.op.toLoc).toFunctor.map (s left) ≫
        D'.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
        (F.map b.op.toLoc).toFunctor.map (s right)) :
    ∀ ⦃T : C⦄ (q : T ⟶ Y) ⦃i k : WalkingPair⦄
      (c : T ⟶ pairFunction X Z i) (d : T ⟶ pairFunction X Z k)
      (hc : c ≫ pairArrows f j i = q) (hd : d ≫ pairArrows f j k = q),
      (F.map c.op.toLoc).toFunctor.map (s i) ≫ D'.hom q c d hc hd =
        D.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (s k) := by
  -- The transitions from `X` to `Z` are pullbacks of the transition over `E`.
  have hLR ⦃T : C⦄ (q : T ⟶ Y) (c : T ⟶ X) (d : T ⟶ Z) (hc : c ≫ f = q) (hd : d ≫ j = q) :
      (F.map c.op.toLoc).toFunctor.map (s left) ≫
          D'.hom q (i₁ := left) (i₂ := right) c d hc hd =
        D.hom q (i₁ := left) (i₂ := right) c d hc hd ≫
          (F.map d.op.toLoc).toFunctor.map (s right) :=
    comm_of_comp s (a ≫ f) (i := left) (k := right) a b rfl H.w.symm hs
      (H.lift c d (hc.trans hd.symm)) q c d (H.lift_fst ..) (H.lift_snd ..) hc hd
  -- Locally on `X ×_Y X`, the two maps to `X` are equal or lie over `Z`.
  have hLL ⦃T : C⦄ (q : T ⟶ Y) (c d : T ⟶ X) (hc : c ≫ f = q) (hd : d ≫ f = q) :
      (F.map c.op.toLoc).toFunctor.map (s left) ≫
          D'.hom q (i₁ := left) (i₂ := left) c d hc hd =
        D.hom q (i₁ := left) (i₂ := left) c d hc hd ≫
          (F.map d.op.toLoc).toFunctor.map (s left) := by
    refine comm_of_mem s q (i := left) (k := left) c d hc hd
      (J.pullback_stable (hP.lift c d (hc.trans hd.symm)) hR) fun T' g hg ↦ ?_
    obtain h | ⟨z, hz⟩ := hg
    · exact comm_of_eq s (g ≫ q) (i := left) (g ≫ c) (g ≫ d) _ _ (by simpa using h)
    · have hz' : z ≫ j = g ≫ q := by simpa [hc] using hz
      exact comm_trans s (g ≫ q) (i := left) (k := right) (l := left) (g ≫ c) z (g ≫ d) _ hz' _
        (hLR (g ≫ q) (g ≫ c) z _ hz')
        (comm_symm s (g ≫ q) (i := left) (k := right) (g ≫ d) z _ hz'
          (hLR (g ≫ q) (g ≫ d) z _ hz'))
  intro T q i k c d hc hd
  cases i <;> cases k
  · exact hLL q c d hc hd
  · exact hLR q c d hc hd
  · exact comm_symm s q (i := left) (k := right) d c hd hc (hLR q d c hd hc)
  · exact comm_of_eq s q (i := right) c d hc hd ((cancel_mono j).1 (hc.trans hd.symm))

include H hP hR in
/-- Let `D` and `D'` be descent data for `{f, j}`. A morphism `s` between their objects over `X` and
a morphism `t` between their objects over `Z` are the components of a morphism of descent data if
and only if they are a morphism of triples, that is, if their pullbacks to `E = X ×_Y Z` commute
with the transitions over `E`. -/
theorem exists_hom_iff_of_square {D D' : F.DescentData (pairArrows f j)}
    (s : D.obj left ⟶ D'.obj left) (t : D.obj right ⟶ D'.obj right) :
    (∃ θ : D ⟶ D', θ.hom left = s ∧ θ.hom right = t) ↔
      (F.map a.op.toLoc).toFunctor.map s ≫
          D'.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
        D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
          (F.map b.op.toLoc).toFunctor.map t := by
  refine ⟨?_, fun h ↦ ⟨⟨fun | left => s | right => t,
    comm_of_isPullback_of_square H hP hR _ h⟩, rfl, rfl⟩⟩
  rintro ⟨θ, rfl, rfl⟩
  exact θ.comm (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm

/-- Every descent datum for `{f, j}` is isomorphic to the descent datum of its triple. -/
noncomputable def isoOfSquare (D : F.DescentData (pairArrows f j)) :
    D ≅ ofSquare H hP hR (D.obj left) (D.obj right)
      (D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm) :=
  -- The objects of `ofSquare` are those of `D` by definition, and its transition over `E` is
  -- `toOver` for the identity of `E`. The equations are terms because `rw` does not see this.
  isoMk (fun | left => Iso.refl _ | right => Iso.refl _)
    (comm_of_isPullback_of_square H hP hR _
      ((congrArg₂ (· ≫ ·) (Functor.map_id _ _) (toOver_self H _ H.w)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (Functor.map_id _ _).symm)))))

/-- The component over `X` of the isomorphism between a descent datum and the descent datum of
its triple is the identity. -/
@[simp]
theorem isoOfSquare_hom_hom_left (D : F.DescentData (pairArrows f j)) :
    (isoOfSquare H hP hR D).hom.hom left = eqToHom (ofSquare_obj_left H hP hR _ _ _).symm := by
  rfl

/-- The component over `Z` of the isomorphism between a descent datum and the descent datum of
its triple is the identity. -/
@[simp]
theorem isoOfSquare_hom_hom_right (D : F.DescentData (pairArrows f j)) :
    (isoOfSquare H hP hR D).hom.hom right = eqToHom (ofSquare_obj_right H hP hR _ _ _).symm := by
  rfl

include hP hR in
/-- A descent datum `D` for `{f, j}` is effective as soon as its triple is the restriction of an
object `Q` over `Y`: it suffices to give isomorphisms from the pullbacks of `Q` to the objects of
`D` over `X` and over `Z` which, over `E = X ×_Y Z`, are compatible with the transition of `D` and
the canonical isomorphism between the two pullbacks of `Q`. -/
theorem essImage_toDescentData_of_square (D : F.DescentData (pairArrows f j))
    (Q : F.obj (.mk (op Y))) (α : (F.map f.op.toLoc).toFunctor.obj Q ≅ D.obj left)
    (β : (F.map j.op.toLoc).toFunctor.obj Q ≅ D.obj right)
    (h : (F.map a.op.toLoc).toFunctor.map α.hom ≫
        D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      (F.mapComp' f.op.toLoc a.op.toLoc (a ≫ f).op.toLoc).inv.toNatTrans.app Q ≫
        (F.mapComp' j.op.toLoc b.op.toLoc (a ≫ f).op.toLoc
          (by rw [H.w]; rfl)).hom.toNatTrans.app Q ≫
          (F.map b.op.toLoc).toFunctor.map β.hom) :
    (F.toDescentData (pairArrows f j)).essImage D := by
  let e : ∀ i, ((F.toDescentData (pairArrows f j)).obj Q).obj i ≅ D.obj i
    | left => α
    | right => β
  exact ⟨Q, ⟨isoMk e (comm_of_isPullback_of_square H hP hR (fun i ↦ (e i).hom)
    (h.trans (Category.assoc _ _ _).symm))⟩⟩

include hP hR in
/-- **Descent along a square with one monomorphic leg.** Let `F` be a prestack, `j : Z ⟶ Y` a
monomorphism and `f : X ⟶ Y` a morphism, with `E = X ×_Y Z`. Assume that `{f, j}` is covering and
that `X ×_Y X` is covered by the arrows which equalise the two projections or lie over `Z`. Then `F`
has effective descent for `{f, j}` if and only if every triple `(M, N, φ)`, consisting of an object
`M` over `X`, an object `N` over `Z` and an isomorphism `φ` between their pullbacks to `E`, is the
restriction of an object `Q` over `Y`: there are isomorphisms `α : f^* Q ≅ M` and `β : j^* Q ≅ N`
which over `E` are compatible with `φ` and the canonical isomorphism between the two pullbacks of
`Q`. -/
theorem isStackFor_pairArrows_iff_of_square (hfj : Sieve.ofTwoArrows f j ∈ J Y) :
    F.IsStackFor (Presieve.ofArrows _ (pairArrows f j)) ↔
      ∀ (M : F.obj (.mk (op X))) (N : F.obj (.mk (op Z)))
        (φ : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N),
        ∃ (Q : F.obj (.mk (op Y))) (α : (F.map f.op.toLoc).toFunctor.obj Q ≅ M)
          (β : (F.map j.op.toLoc).toFunctor.obj Q ≅ N),
          (F.map a.op.toLoc).toFunctor.map α.hom ≫ φ.hom =
            (F.mapComp' f.op.toLoc a.op.toLoc (a ≫ f).op.toLoc).inv.toNatTrans.app Q ≫
              (F.mapComp' j.op.toLoc b.op.toLoc (a ≫ f).op.toLoc
                (by rw [H.w]; rfl)).hom.toNatTrans.app Q ≫
                (F.map b.op.toLoc).toFunctor.map β.hom := by
  rw [isStackFor_ofArrows_iff]
  refine ⟨fun hF M N φ ↦ ?_, fun h ↦ ?_⟩
  · -- The transition of `ofSquare` over `E` is `toOver` for the identity of `E`, that is, `φ`.
    obtain ⟨Q, ⟨e⟩⟩ := hF.essSurj.mem_essImage (ofSquare H hP hR M N φ)
    exact ⟨Q, isoApp e left, isoApp e right,
      ((congrArg (_ ≫ ·) (toOver_self H φ H.w)).symm.trans
        (isoApp_hom_comm e (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm)).trans
        (Category.assoc _ _ _)⟩
  · obtain ⟨hff⟩ := (F.isPrestackFor_ofArrows_iff (pairArrows f j)).1
      ((F.IsPrestackFor_generate_iff _).1 (F.isPrestackFor' _ hfj))
    have := hff.full
    have := hff.faithful
    have : (F.toDescentData (pairArrows f j)).EssSurj := ⟨fun D ↦ by
      obtain ⟨Q, α, β, hQ⟩ := h (D.obj left) (D.obj right)
        (D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm)
      exact essImage_toDescentData_of_square H hP hR D Q α β hQ⟩
    exact { }

/-- If `f` is an isomorphism, then `{f, j}` generates the maximal sieve. The theorem therefore
applies to every pseudofunctor and says that all triples are restrictions of objects over `Y`. -/
example [IsIso f] (M : F.obj (.mk (op X))) (N : F.obj (.mk (op Z)))
    (φ : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N) :
    ∃ (Q : F.obj (.mk (op Y))) (α : (F.map f.op.toLoc).toFunctor.obj Q ≅ M)
      (β : (F.map j.op.toLoc).toFunctor.obj Q ≅ N),
      (F.map a.op.toLoc).toFunctor.map α.hom ≫ φ.hom =
        (F.mapComp' f.op.toLoc a.op.toLoc (a ≫ f).op.toLoc).inv.toNatTrans.app Q ≫
          (F.mapComp' j.op.toLoc b.op.toLoc (a ≫ f).op.toLoc
            (by rw [H.w]; rfl)).hom.toNatTrans.app Q ≫
            (F.map b.op.toLoc).toFunctor.map β.hom :=
  have hfj : Sieve.ofTwoArrows f j ∈ (⊥ : GrothendieckTopology C) Y :=
    GrothendieckTopology.bot_covering.2 (Sieve.generate_of_contains_isSplitEpi f (.mk left))
  (isStackFor_pairArrows_iff_of_square H (IsKernelPair.id_of_mono f)
    (Sieve.eqOrFactorsThru_self _ _ j ▸ GrothendieckTopology.top_mem _ _) hfj).1
    ((F.IsStackFor_generate_iff _).1 (F.isStackFor' _ hfj)) M N φ

end Comparison

end Pseudofunctor.DescentData

open Pseudofunctor.DescentData Pseudofunctor.ofPresheaf in
/-- **Sheaves of sets on a square with one monomorphic leg.** Let `j : Z ⟶ Y` be a monomorphism and
`f : X ⟶ Y` a morphism, with `E = X ×_Y Z`. Assume that `{f, j}` is covering and that `X ×_Y X` is
covered by the arrows which equalise the two projections or lie over `Z`. Then every sheaf of sets
sends the square to a pullback square: a section over `Y` is a pair of sections over `X` and `Z`
which agree over `E`. This is `isStackFor_pairArrows_iff_of_square` for the pseudofunctor of
discrete categories attached to the sheaf. -/
theorem Presieve.IsSheaf.isPullback_map_of_square {X Y Z E P : C} {f : X ⟶ Y} {j : Z ⟶ Y}
    {a : E ⟶ X} {b : E ⟶ Z} [Mono j] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ Type w}
    (hG : Presieve.IsSheaf J G) (H : IsPullback a b f j) {p₁ p₂ : P ⟶ X}
    (hP : IsPullback p₁ p₂ f f) (hR : Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j ∈ J P)
    (hfj : Sieve.ofTwoArrows f j ∈ J Y) :
    IsPullback (G.map f.op) (G.map j.op) (G.map a.op) (G.map b.op) := by
  have hS : Presieve.IsSheafFor G (Presieve.ofArrows _ (pairArrows f j)) :=
    (Presieve.isSheafFor_iff_generate _).2 (hG _ hfj)
  have : (Pseudofunctor.ofPresheaf.{w} G).IsPrestack J :=
    (Pseudofunctor.isPrestack_ofPresheaf_iff G J).2 hG.isSeparated
  refine (Types.isPullback_iff ..).2 ⟨?_, fun s t h ↦ hS.isSeparatedFor.ext ?_, fun x y hxy ↦ ?_⟩
  · rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, H.w]
  · rintro _ _ ⟨i⟩
    cases i
    exacts [h.1, h.2]
  · obtain ⟨Q, α, β, -⟩ := (isStackFor_pairArrows_iff_of_square H hP hR hfj).1
      ((Pseudofunctor.isStackFor_ofPresheaf_iff.{w} _).2 hS) ((objEquiv _).symm x)
      ((objEquiv _).symm y) (isoMk hxy)
    exact ⟨objEquiv _ Q, eq_of_hom α.hom, eq_of_hom β.hom⟩

end CategoryTheory
