/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Elements
public import TauCeti.CategoryTheory.ComposableArrows.Basic
public import TauCeti.CategoryTheory.FiberedCategory.HomLift

/-!
# Arrows and faces of simplices of the nerve, and the images of its degeneracies

An `n`-simplex of the nerve `CategoryTheory.nerve C` of a category is a string
`F : ComposableArrows C n` of composable arrows. For positions `i ≤ j` its arrow from the `i`-th
to the `j`-th object, viewed as a total arrow of `C`, is `F.totalArrow i j hij` (defined in
`TauCeti.CategoryTheory.ComposableArrows.Basic`), and the simplicial operators of the nerve
reindex these arrows (`CategoryTheory.ComposableArrows.totalArrow_whiskerLeft`, stated for the
nerve, together with its effect on objects and vertices, as `CategoryTheory.nerve.totalArrow_map`,
`CategoryTheory.nerve.map_obj` and `CategoryTheory.nerve.map_const`).

An `n + 1`-simplex of the nerve lies in the image of the `i`-th degeneracy exactly when its
`i`-th arrow is an identity arrow (`CategoryTheory.nerve.mem_range_σ_iff`, in `Set.range` form
`CategoryTheory.nerve.range_σ_eq_preimage`). This generalizes, and adapts the proof of, Mathlib's
`PartialOrder.mem_range_nerve_σ_iff` from partial orders to arbitrary categories.

Prepending an arrow `b` to a string commutes with deleting any vertex but the first two, and
deleting the second vertex composes `b` with the first arrow of the string
(`CategoryTheory.nerve.δ_succ_precomp`); it commutes with repeating any vertex but the first one
(`CategoryTheory.nerve.σ_succ_precomp`). Dually, appending an arrow `g : σ.right ⟶ Y` with
`CategoryTheory.ComposableArrows.postcomp` is retracted by the final face
(`CategoryTheory.nerve.δ_last_postcomp`), and on simplices of positive dimension (`n + 1`, strings
of at least one arrow) deleting any earlier vertex deletes that vertex of `σ` and composes `g` with
the arrow from the new final vertex of `(nerve C).δ k σ` to `σ.right`
(`CategoryTheory.nerve.δ_castSucc_postcomp`, `CategoryTheory.nerve.δ_zero_postcomp`).

A `3`-simplex of the nerve is a sequence of three composable morphisms `ComposableArrows.mk₃ f g h`.
Its faces are the `2`-simplices obtained by dropping a vertex, whose arrows are composites of
consecutive arrows among `f`, `g` and `h`. This extends Mathlib's description of the faces of
`2`-simplices (`CategoryTheory.nerve.δ₀_mk₂_eq`, …).

We also record basic functoriality and identifications of nerves: `TauCeti.nerveMap_injective` shows
that `nerveMap` is injective on functors (in arbitrary object and morphism universes),
`TauCeti.nerveMap_const` identifies the nerve map of a constant functor with `SSet.const`,
`TauCeti.nerveMap_id` and `CategoryTheory.Functor.nerveMap_comp` record that `nerveMap` is
functorial, and `CategoryTheory.nerve.isDiscreteIso` identifies the nerve of a discrete category
with a constant simplicial set.

## Main declarations

* `CategoryTheory.nerve.σ_δ_castSucc_eq_self`: a string whose `i`-th arrow is an identity is the
  `i`-th degeneracy of its `i`-th face.
* `CategoryTheory.nerve.mem_range_σ_iff`: the image of the `i`-th degeneracy consists of the
  strings whose `i`-th arrow is an identity.
* `CategoryTheory.nerve.bijOn_δ_succ`: in a groupoid, deleting a later vertex is bijective on the
  strings with a given first face.
* `CategoryTheory.nerve.δ_succ_precomp`, `CategoryTheory.nerve.σ_succ_precomp`: the faces and
  degeneracies of a string with a prepended arrow.
* `CategoryTheory.nerve.map_obj`, `CategoryTheory.nerve.totalArrow_map`,
  `CategoryTheory.nerve.map_const`: the objects, arrows and vertices of a reindexed simplex.
* `CategoryTheory.nerve.totalArrow_unop_val`: the arrows of the source of a map of simplices of the
  nerve, as arrows of its target.
* `CategoryTheory.nerve.totalArrow_δ`, `CategoryTheory.nerve.δ_last_postcomp`,
  `CategoryTheory.nerve.δ_castSucc_postcomp`, `CategoryTheory.nerve.δ_zero_postcomp`: the arrows
  of a face and the faces of a string with an appended arrow.
* `CategoryTheory.nerve.δ₀_mk₃_eq`, …, `CategoryTheory.nerve.δ₃_mk₃_eq`: the faces of the
  `3`-simplex of the nerve given by three composable morphisms.
* `CategoryTheory.nerve.exists_mk₂_of_horn₃₀`: a common arrow presentation of three compatible
  faces of an outer `3`-horn.
* `CategoryTheory.nerve.objEquiv`, `CategoryTheory.nerve.isDiscreteIso`: simplex equivalence for
  `nerve C` and nerve of a discrete category.
* `CategoryTheory.Functor.mono_nerveMap`: the nerve of a faithful functor that is injective on
  objects is a monomorphism.
* `CategoryTheory.ObjectProperty.mono_nerveMap_ιOfLE`: the inclusion of a full subcategory in a
  larger one induces a monomorphism of nerves.
* `TauCeti.nerveMap_injective`, `TauCeti.nerveMap_const`: injectivity of `nerveMap` (extending
  `CategoryTheory.nerveFunctor.faithful` from `Cat.{u, u}` to `Cat.{v, u}`) and action on constant
  functors.
* `TauCeti.nerveMap_id`, `CategoryTheory.Functor.nerveMap_comp`: `nerveMap` preserves identities
  and composites.
* `CategoryTheory.nerveMap_app_nerveEquiv_symm`: the map of nerves induced by a functor sends the
  vertex of an object to the vertex of its image.
* `CategoryTheory.nerveEquiv_nerveMap_app`: on vertices, identified with objects, it is the functor
  on objects.
* `CategoryTheory.nerveMap_app_mk₂`: it sends the `2`-simplex of a composable pair to the
  `2`-simplex of the image pair.
* `CategoryTheory.nerve.nonempty_compStruct_of_homEquiv_comp`: edges whose morphisms compose
  bound a triangle.
* `CategoryTheory.nerve.homEquiv_map_nerveMap`, `CategoryTheory.nerve.edgeMk_map_nerveMap`: it
  sends the edge of a morphism to the edge of its image.
* `CategoryTheory.nerve.edge_eq_edgeMk_homEquiv`,
  `CategoryTheory.nerve.morphismProperty_homEquiv_congr`: the `1`-simplex of an edge is the one of
  its morphism, so a property of the morphism of an edge only depends on the `1`-simplex.
-/

public section

open CategoryTheory Opposite Simplicial

universe w v u

namespace CategoryTheory.nerve

variable {C : Type u} [Category.{v} C]

/-- A string of composable arrows whose `i`-th arrow is an identity arrow is the `i`-th degeneracy
of its face deleting the `i`-th object. -/
theorem σ_δ_castSucc_eq_self {n : ℕ} (s : ComposableArrows C (n + 1)) {i : Fin (n + 1)}
    {h : s.obj i.castSucc = s.obj i.succ} (hi : s.map (homOfLE i.castSucc_le_succ) = eqToHom h) :
    (nerve C).σ i ((nerve C).δ i.castSucc s) = s := by
  -- Removing the `i`-th object and then repeating the next one reindexes the string along `Φ`,
  -- which moves position `i.castSucc` to `i.succ` and fixes every other position.
  let Φ (j : Fin (n + 2)) : Fin (n + 2) := i.castSucc.succAbove (i.predAbove j)
  have hmono : Monotone Φ :=
    (Fin.strictMono_succAbove _).monotone.comp (Fin.predAbove_right_monotone i)
  -- By definition the nerve acts on strings by whiskering (on objects this is `nerve.σ_obj` and
  -- `nerve.δ_obj`), so the degeneracy of the face is `s` whiskered by `Φ`.
  have hσδ : (nerve C).σ i ((nerve C).δ i.castSucc s) = s.whiskerLeft hmono.functor := rfl
  have hΦ (j : Fin (n + 2)) : (j = i.castSucc ∧ Φ j = i.succ) ∨ Φ j = j := by
    obtain rfl | h := eq_or_ne j i.castSucc
    · simp [Φ]
    · exact .inr (Fin.succAbove_predAbove h)
  -- Each object of the string is joined to its new position by an identity arrow.
  have key (j : Fin (n + 2)) :
      ∃ e : s.obj j = s.obj (Φ j), ∀ hj : j ≤ Φ j, s.map (homOfLE hj) = eqToHom e := by
    have := hΦ j
    generalize Φ j = k at this ⊢
    rcases this with ⟨rfl, rfl⟩ | rfl
    · exact ⟨_, fun _ ↦ hi⟩
    · exact ⟨rfl, fun _ ↦ by simp⟩
  choose e he using key
  have hle (j : Fin (n + 2)) : j ≤ Φ j := by
    rcases hΦ j with ⟨rfl, h⟩ | h
    · exact h ▸ i.castSucc_le_succ
    · exact h.ge
  rw [hσδ]
  refine Functor.ext (fun j ↦ (e j).symm) fun j k f ↦ ?_
  simp only [ComposableArrows.whiskerLeft, Functor.comp_map]
  rw [← eqToHom_comp_iff (e j), ← he j (hle j), ← he k (hle k), ← s.map_comp, ← s.map_comp]
  exact congrArg s.map (Subsingleton.elim _ _)

/-- A simplex of the nerve lies in the image of the `i`-th degeneracy exactly when its `i`-th
arrow is an identity arrow. This generalizes Mathlib's `PartialOrder.mem_range_nerve_σ_iff`
(in `Mathlib/AlgebraicTopology/SimplicialSet/NerveNondegenerate.lean`) from partial orders to
arbitrary categories. -/
theorem mem_range_σ_iff {n : ℕ} (s : ComposableArrows C (n + 1)) (i : Fin (n + 1)) :
    s ∈ Set.range ((nerve C).σ i) ↔
      s.totalArrow i.castSucc i.succ i.castSucc_le_succ ∈
        Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C) := by
  constructor
  · -- The `i`-th degeneracy repeats the `i`-th object, so its `i`-th arrow is an identity.
    rintro ⟨t, rfl⟩
    refine ⟨t.obj i, ((t.totalArrow_whiskerLeft _ _ _ _).trans ?_).symm⟩
    -- The degeneracy reindexes along `SimplexCategory.toCat.map (SimplexCategory.σ i)`, whose
    -- object map is `i.predAbove` by definition (as in Mathlib's `nerve.σ_obj`). Simp only unfolds
    -- that functor into a chain of forgetful functors, so `change` states the reduced positions.
    change t.totalArrow (i.predAbove i.castSucc) (i.predAbove i.succ) _ = _
    simp only [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    exact ComposableArrows.totalArrow_self (n := n) t i
  · -- Adapting Mathlib's proof, exhibit the simplex as the degeneracy of its face
    -- (`σ_δ_castSucc_eq_self`).
    rintro ⟨x, hx⟩
    rw [ComposableArrows.totalArrow_def] at hx
    obtain ⟨rfl, hr, hh⟩ := Quiver.Total.ext_iff.1 hx
    dsimp only at hr hh
    exact ⟨_, σ_δ_castSucc_eq_self s (h := hr)
      (by simpa [comp_eqToHom_iff] using ((conj_eqToHom_iff_heq _ _ rfl hr).2 hh).symm)⟩

/-- The image of the `i`-th degeneracy is the set of strings whose `i`-th arrow is an identity
arrow: the `Set.range` form of `mem_range_σ_iff`. -/
theorem range_σ_eq_preimage {n : ℕ} (i : Fin (n + 1)) :
    Set.range ((nerve C).σ i) =
      (fun s : ComposableArrows C (n + 1) ↦ s.totalArrow i.castSucc i.succ i.castSucc_le_succ) ⁻¹'
        Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C) :=
  Set.ext fun s ↦ mem_range_σ_iff s i

/-- Deleting a vertex other than the first one from a string with a prepended arrow `b` deletes
the corresponding vertex of the original string. If that vertex was the first one, the prepended
arrow is composed with the deleted arrow, so in all cases `b` is followed by the arrow from the
first vertex to the new second vertex. -/
theorem δ_succ_precomp {n : ℕ} (j : Fin (n + 2)) (σ : ComposableArrows C (n + 1)) {y : C}
    (b : y ⟶ σ.left) :
    (nerve C).δ j.succ (σ.precomp b) =
      ((nerve C).δ j σ).precomp (b ≫ σ.map (homOfLE (Fin.zero_le (j.succAbove 0)))) := by
  refine ComposableArrows.ext_succ_of_totalArrow
    ((nerve C).δ_comp_δ_apply (Fin.zero_le j) (σ.precomp b)) ?_
  -- The face reindexes along `j.succ.succAbove`, which fixes `0` and sends `1` to the
  -- successor of `j.succAbove 0`.
  refine ((σ.precomp b).totalArrow_whiskerLeft _ 0 1 (Fin.zero_le _)).trans ?_
  -- The reindexing functor acts on objects by `j.succ.succAbove` by definition (as in
  -- `nerve.δ_obj`); `simp` only unfolds it into forgetful functors, so `change` states this.
  change (σ.precomp b).totalArrow (j.succ.succAbove 0) (j.succ.succAbove 1) _ = _
  simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_one,
    ComposableArrows.totalArrow_precomp_zero_succ]
  -- By definition of `precomp`, the first arrow of the right-hand side is the prepended one.
  rw [ComposableArrows.totalArrow_def]
  rfl

/-- In a groupoid, deleting a vertex other than the first one carries the strings whose first face
is a given string `σ` bijectively onto the strings whose first face is the corresponding face
of `σ`: both sets are parametrized by the arrows into the first vertex. -/
theorem bijOn_δ_succ [IsGroupoid C] {n : ℕ} (j : Fin (n + 2)) (σ : ComposableArrows C (n + 1)) :
    Set.BijOn (fun τ : ComposableArrows C (n + 2) ↦ (nerve C).δ j.succ τ)
      ((fun τ : ComposableArrows C (n + 2) ↦ τ.δ₀) ⁻¹' {σ})
      ((fun τ : ComposableArrows C (n + 1) ↦ τ.δ₀) ⁻¹' {(nerve C).δ j σ}) := by
  -- Every arrow `e` is invertible, so postcomposition with `e` is bijective.
  have hcomp {X Y Z : C} (e : Y ⟶ Z) : Function.Bijective fun b : X ⟶ Y ↦ b ≫ e :=
    have := IsGroupoid.all_isIso e
    (asIso e).homToEquiv.bijective
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨F, x, a, rfl⟩ := ComposableArrows.precomp_surjective τ
    obtain rfl : F = σ := (ComposableArrows.precomp_δ₀ F a).symm.trans hτ
    exact (congrArg ComposableArrows.δ₀ (δ_succ_precomp j F a)).trans
      (ComposableArrows.precomp_δ₀ _ _)
  · intro τ hτ τ' hτ' h
    obtain ⟨F, x, a, rfl⟩ := ComposableArrows.precomp_surjective τ
    obtain rfl : F = σ := (ComposableArrows.precomp_δ₀ F a).symm.trans hτ
    obtain ⟨F', x', a', rfl⟩ := ComposableArrows.precomp_surjective τ'
    obtain rfl : F' = F := (ComposableArrows.precomp_δ₀ F' a').symm.trans hτ'
    replace h : (nerve C).δ j.succ (F'.precomp a) = (nerve C).δ j.succ (F'.precomp a') := h
    rw [δ_succ_precomp, δ_succ_precomp] at h
    obtain ⟨rfl, hb⟩ := Sigma.mk.inj (((nerve C).δ j F').precomp_injective
      (a₁ := ⟨x, a ≫ _⟩) (a₂ := ⟨x', a' ≫ _⟩) h)
    rw [(hcomp _).injective (eq_of_heq hb)]
  · intro τ hτ
    obtain ⟨F, x, a, rfl⟩ := ComposableArrows.precomp_surjective τ
    obtain rfl : F = (nerve C).δ j σ := (ComposableArrows.precomp_δ₀ F a).symm.trans hτ
    obtain ⟨b, hb⟩ := (hcomp (σ.map (homOfLE (Fin.zero_le (j.succAbove 0))))).surjective a
    exact ⟨σ.precomp b, ComposableArrows.precomp_δ₀ σ b,
      (δ_succ_precomp j σ b).trans (congrArg _ hb)⟩

section Map

/-! The nerve reindexes a string along `f : ⦋m⦌ ⟶ ⦋n⦌` by whiskering with the functor
`SimplexCategory.toCat.map f`, which acts on objects by `f.toOrderHom`. The lemmas below state
this once, for objects, arrows and vertices. -/

/-- Reindexing a simplex of the nerve along `f` reindexes its objects along `f`. -/
lemma map_obj {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : ComposableArrows C n) (i : Fin (m + 1)) :
    ((nerve C).map f.op s).obj i = s.obj (f.toOrderHom i) :=
  rfl

/-- Reindexing a simplex of the nerve along `f` reindexes its arrows along `f`. -/
lemma totalArrow_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : ComposableArrows C n) (i j : Fin (m + 1))
    (hij : i ≤ j) :
    ((nerve C).map f.op s).totalArrow i j hij =
      s.totalArrow (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom.monotone hij) :=
  s.totalArrow_whiskerLeft _ i j hij

/-- A map `(m, x) ⟶ (n, y)` over `α : ⦋m⦌ ⟶ ⦋n⦌` of the category of simplices of the nerve
identifies the arrows of the string `x` with arrows of the string `y`, by reindexing along `α`. -/
lemma totalArrow_unop_val {x y : (nerve C).Elementsᵒᵖ} (g : x ⟶ y)
    (i j : Fin (x.unop.obj.unop.len + 1)) (hij : i ≤ j) :
    ComposableArrows.totalArrow x.unop.val i j hij =
      ComposableArrows.totalArrow y.unop.val (g.unop.hom.unop.toOrderHom i)
        (g.unop.hom.unop.toOrderHom j) (g.unop.hom.unop.toOrderHom.monotone hij) := by
  obtain ⟨⟨x⟩⟩ := x
  obtain ⟨⟨g, hg⟩⟩ := g
  dsimp only at g
  obtain rfl : (nerve C).map g y.unop.val = x := hg
  exact totalArrow_map _ _ _ _ _

/-- The `k`-th face of a simplex of the nerve reindexes its arrows along `k.succAbove`. -/
@[simp]
theorem totalArrow_δ {n : ℕ} (k : Fin (n + 2)) (σ : ComposableArrows C (n + 1))
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    ((nerve C).δ k σ).totalArrow i j hij =
      σ.totalArrow (k.succAbove i) (k.succAbove j) ((Fin.strictMono_succAbove k).monotone hij) :=
  totalArrow_map (SimplexCategory.δ k) σ i j hij

/-- The `i`-th vertex of a simplex `s` of the nerve is the `0`-simplex given by `s.obj i`. -/
lemma map_const {n : ℕ} (s : ComposableArrows C n) (i : Fin (n + 1)) :
    (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s = nerveEquiv.symm (s.obj i) :=
  ComposableArrows.ext₀ rfl

end Map

/-- Repeating a vertex other than the first one of a string with a prepended arrow `b` repeats the
corresponding vertex of the original string, keeping `b` as the first arrow. -/
theorem σ_succ_precomp {n : ℕ} (i : Fin (n + 1)) (σ : ComposableArrows C n) {y : C}
    (b : y ⟶ σ.left) :
    (nerve C).σ i.succ (σ.precomp b) = ((nerve C).σ i σ).precomp b := by
  refine ComposableArrows.ext_succ_of_totalArrow
    ((nerve C).δ_comp_σ_of_le_apply (Fin.zero_le _) (σ.precomp b)) ?_
  refine (totalArrow_map (SimplexCategory.σ i.succ) (σ.precomp b) 0 1 (Fin.zero_le _)).trans ?_
  -- The degeneracy `σ i.succ` fixes the vertices `0` and `1`; rewriting the indices changes the
  -- dependent proof of `0 ≤ 1`, so `key` transports along them by `subst`.
  have key (j k : Fin (n + 2)) (hjk : j ≤ k) (hj : j = 0) (hk : k = 1) :
      (σ.precomp b).totalArrow j k hjk = (σ.precomp b).totalArrow 0 1 (Fin.zero_le _) := by
    subst hj hk
    rfl
  refine (key _ _ _ (by simp [SimplexCategory.σ]) ?_).trans ?_
  · simp [SimplexCategory.σ, Fin.predAbove, Fin.lt_def]
  -- By definition of `precomp`, both first arrows are `b`.
  rw [ComposableArrows.totalArrow_def, ComposableArrows.totalArrow_def]
  rfl

/-- Deleting the last vertex of `σ.postcomp g` recovers `σ`. -/
@[simp] theorem δ_last_postcomp {n : ℕ} (σ : ComposableArrows C n) {Y : C} (g : σ.right ⟶ Y) :
    (nerve C).δ (Fin.last (n + 1)) (σ.postcomp g) = σ := by
  refine ComposableArrows.ext_of_totalArrow (n := n) fun i j hij ↦ ?_
  rw [totalArrow_δ]; simpa only [Fin.succAbove_last] using σ.totalArrow_postcomp_castSucc g i j hij

/-- On a positive-dimensional simplex `σ : ComposableArrows C (n + 1)` (at least one arrow), any
non-last face `δ k.castSucc` of `σ.postcomp g` deletes vertex `k` of `σ` and composes `g` with the
arrow of `σ` from `k.succAbove (Fin.last n)` to `σ.right`, dual to `δ_succ_precomp`. -/
@[simp] theorem δ_castSucc_postcomp {n : ℕ} (k : Fin (n + 2)) (σ : ComposableArrows C (n + 1))
    {Y : C} (g : σ.right ⟶ Y) : (nerve C).δ k.castSucc (σ.postcomp g) = ((nerve C).δ k σ).postcomp
      (σ.map (homOfLE (Fin.le_last (k.succAbove (Fin.last n)))) ≫ g) :=
  -- By definition, a face of the nerve reindexes along the functor of the coface map.
  σ.whiskerLeft_postcomp g (SimplexCategory.δ k).toOrderHom.monotone.functor
    (SimplexCategory.δ k.castSucc).toOrderHom.monotone.functor
    (fun _ ↦ Fin.castSucc_succAbove_castSucc)
    (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last k).ne)

/-- On positive-dimensional `σ : ComposableArrows C (n + 1)`, `δ 0` commutes with `postcomp g`. -/
@[simp] theorem δ_zero_postcomp {n : ℕ} (σ : ComposableArrows C (n + 1)) {Y : C}
    (g : σ.right ⟶ Y) : (nerve C).δ 0 (σ.postcomp g) = ((nerve C).δ 0 σ).postcomp g := by
  have h := δ_castSucc_postcomp 0 σ g; rw [Fin.castSucc_zero] at h
  refine h.trans (congrArg (((nerve C).δ 0 σ).postcomp) ?_)
  have hid := (congrArg σ.map (Subsingleton.elim
    (homOfLE (Fin.le_last ((0 : Fin (n + 2)).succAbove (Fin.last n))))
    (𝟙 (Fin.last (n + 1))))).trans (σ.map_id _)
  exact (congrArg (· ≫ g) hid).trans (Category.id_comp g)

section Faces

variable {X₀ X₁ X₂ X₃ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃)

/-! The arrows of each face of `mk₃ f g h` are, by definition of `mk₃`, composites of consecutive
arrows among `f`, `g` and `h`, so the faces are determined by `ComposableArrows.ext₂_of_arrow`. -/

/-- The face of `mk₃ f g h` opposite to the vertex `0`. -/
@[simp]
theorem δ₀_mk₃_eq :
    (nerve C).δ 0 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ g h :=
  ComposableArrows.ext₂_of_arrow rfl rfl

/-- The face of `mk₃ f g h` opposite to the vertex `1`. -/
@[simp]
theorem δ₁_mk₃_eq :
    (nerve C).δ 1 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ (f ≫ g) h :=
  ComposableArrows.ext₂_of_arrow rfl rfl

/-- The face of `mk₃ f g h` opposite to the vertex `2`. -/
@[simp]
theorem δ₂_mk₃_eq :
    (nerve C).δ 2 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ f (g ≫ h) :=
  ComposableArrows.ext₂_of_arrow rfl rfl

/-- The face of `mk₃ f g h` opposite to the vertex `3`. -/
@[simp]
theorem δ₃_mk₃_eq :
    (nerve C).δ 3 (ComposableArrows.mk₃ f g h) = ComposableArrows.mk₂ f g :=
  ComposableArrows.ext₂_of_arrow rfl rfl

/-- Three compatible faces `1`, `2` and `3` of a nerve `3`-horn can be written as the
triangles `(f ≫ g, h)`, `(f, k)` and `(f, g)`. Their remaining compatibility is
`f ≫ k = f ≫ g ≫ h`; cancelling `f` is precisely what makes the missing face commute. -/
lemma exists_mk₂_of_horn₃₀ (y₁ y₂ y₃ : (nerve C) _⦋2⦌)
    (h₁₂ : (nerve C).δ 1 y₁ = (nerve C).δ 1 y₂)
    (h₁₃ : (nerve C).δ 2 y₁ = (nerve C).δ 1 y₃)
    (h₂₃ : (nerve C).δ 2 y₂ = (nerve C).δ 2 y₃) :
    ∃ (a b c d : C) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : b ⟶ d),
      y₁ = ComposableArrows.mk₂ (f ≫ g) h ∧ y₂ = ComposableArrows.mk₂ f k ∧
        y₃ = ComposableArrows.mk₂ f g ∧ f ≫ k = f ≫ g ≫ h := by
  obtain ⟨_, _, _, p, q, rfl⟩ := ComposableArrows.mk₂_surjective y₁
  obtain ⟨_, _, _, r, s, rfl⟩ := ComposableArrows.mk₂_surjective y₂
  obtain ⟨_, _, _, f, g, rfl⟩ := ComposableArrows.mk₂_surjective y₃
  rw [δ₁_mk₂_eq, δ₁_mk₂_eq] at h₁₂
  rw [δ₂_mk₂_eq, δ₁_mk₂_eq] at h₁₃
  rw [δ₂_mk₂_eq, δ₂_mk₂_eq] at h₂₃
  obtain ⟨rfl, rfl, hr⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 h₂₃)
  cases hr
  obtain ⟨rfl, rfl, hp⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 h₁₃)
  cases hp
  obtain ⟨_, rfl, hs⟩ := Comma.mk.inj (ComposableArrows.mk₁_eq_mk₁_iff.1 h₁₂)
  exact ⟨_, _, _, _, r, g, q, s, rfl, rfl, rfl, (eq_of_heq hs).symm.trans (Category.assoc _ _ _)⟩

end Faces

/-- Equivalence `(nerve C) _⦋n⦌ ≃ ComposableArrows C n` on `n`-simplices of `nerve C`, mirroring
`SSet.stdSimplex.objEquiv` under `implicit` transparency. -/
def objEquiv {C : Type u} [Category.{v} C] {n : ℕ} : (nerve C) _⦋n⦌ ≃ ComposableArrows C n :=
  Equiv.refl _

theorem objEquiv_eq {n : ℕ} (s : (nerve C) _⦋n⦌) : objEquiv s = (s : ComposableArrows C n) := (rfl)

theorem objEquiv_symm_eq {n : ℕ} (s : ComposableArrows C n) :
    objEquiv.symm s = (s : (nerve C) _⦋n⦌) := (rfl)

@[simp] theorem objEquiv_nerveMap_app {D : Type u} [Category.{v} D] (F : C ⥤ D) {n : ℕ}
    (s : (nerve C) _⦋n⦌) :
    objEquiv ((nerveMap F).app (op ⦋n⦌) s) = (F.mapComposableArrows n).obj (objEquiv s) := (rfl)

/-- The nerve of a functor `F` applies `F` to each object of a chain. -/
@[simp] theorem nerveMap_app_obj {D : Type u} [Category.{v} D] (F : C ⥤ D) {n : SimplexCategoryᵒᵖ}
    (s : (nerve C).obj n) (i : Fin (n.unop.len + 1)) :
    ((nerveMap F).app n s).obj i = F.obj (s.obj i) := (rfl)

@[simp] theorem nerveMap_app_objEquiv_symm {D : Type u} [Category.{v} D] (F : C ⥤ D) {n : ℕ}
    (s : ComposableArrows C n) :
    (nerveMap F).app (op ⦋n⦌) (objEquiv.symm s) = objEquiv.symm ((F.mapComposableArrows n).obj s) :=
  (rfl)

@[simp] theorem objEquiv_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (nerve C) _⦋n⦌) :
    objEquiv ((nerve C).map f.op s) =
      (objEquiv s).whiskerLeft (SimplexCategory.toCat.map f).toFunctor := (rfl)

@[simp] theorem map_objEquiv_symm {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : ComposableArrows C n) :
    (nerve C).map f.op (objEquiv.symm s) =
      objEquiv.symm (s.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) := (rfl)

@[simp] theorem objEquiv_δ {n : ℕ} (i : Fin (n + 2)) (s : (nerve C) _⦋n + 1⦌) :
    objEquiv ((nerve C).δ i s) =
      (objEquiv s).whiskerLeft (Fin.strictMono_succAbove i).monotone.functor := (rfl)

@[simp] theorem δ_objEquiv_symm {n : ℕ} (i : Fin (n + 2)) (s : ComposableArrows C (n + 1)) :
    (nerve C).δ i (objEquiv.symm s) =
      objEquiv.symm (s.whiskerLeft (Fin.strictMono_succAbove i).monotone.functor) := (rfl)

@[simp] theorem objEquiv_σ {n : ℕ} (i : Fin (n + 1)) (s : (nerve C) _⦋n⦌) :
    objEquiv ((nerve C).σ i s) =
      (objEquiv s).whiskerLeft (Fin.predAbove_right_monotone i).functor := (rfl)

@[simp] theorem σ_objEquiv_symm {n : ℕ} (i : Fin (n + 1)) (s : ComposableArrows C n) :
    (nerve C).σ i (objEquiv.symm s) =
      objEquiv.symm (s.whiskerLeft (Fin.predAbove_right_monotone i).functor) := (rfl)

theorem _root_.CategoryTheory.nerveEquiv_symm_eq_mk₀ (X : C) :
    nerveEquiv.symm X = ComposableArrows.mk₀ X := (rfl)

theorem _root_.CategoryTheory.nerveEquiv_symm_eq_const (X : C) :
    nerveEquiv.symm X = (Functor.const (Fin 1)).obj X :=
  ComposableArrows.ext (fun _ ↦ rfl) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)

@[simp] theorem _root_.CategoryTheory.nerveEquiv_symm_obj (X : C) (i : Fin 1) :
    (nerveEquiv.symm X).obj i = X := (rfl)

/-- Applying a functor `F` to the `0`-simplex `nerveEquiv.symm X` gives
`nerveEquiv.symm (F.obj X)`. -/
@[simp] theorem _root_.CategoryTheory.Functor.mapComposableArrows_obj_nerveEquiv_symm
    {D : Type*} [Category* D] (F : C ⥤ D) (X : C) :
    (F.mapComposableArrows 0).obj (nerveEquiv.symm X) = nerveEquiv.symm (F.obj X) := by
  rw [nerveEquiv_symm_eq_mk₀, Functor.mapComposableArrows_obj_mk₀, ← nerveEquiv_symm_eq_mk₀]

/-- The nerve of any discrete category `C` (`[IsDiscrete C]`) is isomorphic to the constant
simplicial set on `ULift.{v} C`. -/
def isDiscreteIso (C : Type u) [Category.{v} C] [IsDiscrete C] :
    nerve C ≅ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{v} C) where
  hom :=
    { app _ := ↾fun F ↦ ULift.up (F.obj 0)
      naturality m₁ m₂ f := ConcreteCategory.hom_ext _ _ fun F ↦ by
        rcases m₁ with ⟨⟨m₁⟩⟩; rcases m₂ with ⟨⟨m₂⟩⟩
        have hF : (objEquiv ((nerve C).map f F)).obj 0 = F.obj (f.unop.toOrderHom 0) :=
          congrArg (·.obj 0) (objEquiv_map f.unop F)
        -- `isDiscreteIso.hom.app` evaluates `ULift.up (·.obj 0)` at `((nerve C).map f F)` and `F`.
        change ULift.up ((objEquiv ((nerve C).map f F)).obj 0) = ULift.up (F.obj 0)
        exact ULift.ext (hF.trans (IsDiscrete.eq_of_hom (F.map (homOfLE (Fin.zero_le _)))).symm) }
  inv := { app m := ↾fun x ↦ (Functor.const (Fin (m.unop.len + 1))).obj x.down }
  hom_inv_id := by
    ext ⟨⟨n⟩⟩ F : 4
    exact ComposableArrows.ext (fun i ↦ IsDiscrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i))))
      (fun _ _ ↦ Subsingleton.elim _ _)

@[simp] lemma isDiscreteIso_hom_app {C : Type u} [Category.{v} C] [IsDiscrete C] {n : ℕ}
    (s : (nerve C) _⦋n⦌) :
    dsimp% (isDiscreteIso C).hom.app (op ⦋n⦌) s = ULift.up ((objEquiv s).obj 0) := (rfl)

@[simp] lemma isDiscreteIso_inv_app {C : Type u} [Category.{v} C] [IsDiscrete C] {n : ℕ}
    (x : ULift.{v} C) :
    dsimp% (isDiscreteIso C).inv.app (op ⦋n⦌) x =
      objEquiv.symm ((Functor.const (Fin (n + 1))).obj x.down) := (rfl)

end CategoryTheory.nerve

namespace TauCeti

/-- `nerveMap` is injective on functors in arbitrary object and morphism universes, extending
`CategoryTheory.nerveFunctor.faithful` from `Cat.{u, u}` to `Cat.{v, u}`. -/
theorem nerveMap_injective {C D : Type u} [Category.{v} C] [Category.{v} D] :
    Function.Injective (nerveMap : (C ⥤ D) → (nerve C ⟶ nerve D)) := fun F G h ↦ by
  have h₁ {X Y : C} (f : X ⟶ Y) : Arrow.mk (F.map f) = Arrow.mk (G.map f) := by
    rw [← ComposableArrows.mk₁_eq_mk₁_iff, ← nerveMap_app_mk₁, ← nerveMap_app_mk₁, h]
  refine CategoryTheory.Functor.ext (fun X ↦ congr($(h₁ (𝟙 X)).left)) fun X Y f ↦ ?_
  obtain ⟨_, _, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h₁ f); exact hf

/-- `nerveFunctor` is faithful in arbitrary object and morphism universes. -/
instance : nerveFunctor.{v, u}.Faithful where
  map_injective h := Cat.Hom.ext (nerveMap_injective h)

/-- The nerve map of `(Functor.const C).obj Y` is the constant simplicial map at `Y`. -/
@[simp] theorem nerveMap_const (C D : Type u) [Category.{v} C] [Category.{v} D] (Y : D) :
    nerveMap ((Functor.const C).obj Y) = SSet.const (nerve.objEquiv.symm (nerveEquiv.symm Y)) :=
  SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    nerve.objEquiv.injective <| ComposableArrows.ext_of_totalArrow fun _ _ _ ↦ by
      simp [SSet.const_app, nerveEquiv_symm_eq_mk₀, ComposableArrows.totalArrow_def,
        ComposableArrows.mk₀, ComposableArrows.whiskerLeft]

/-- The nerve map of the identity functor is the identity map. -/
@[simp] theorem nerveMap_id (C : Type u) [Category.{v} C] : nerveMap (𝟭 C) = 𝟙 (nerve C) :=
  rfl

end TauCeti

namespace CategoryTheory.Functor

/-- The nerve map of a composite functor is the composite of the nerve maps. -/
@[simp] theorem nerveMap_comp {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) : nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  rfl

/-- The nerve of a faithful functor that is injective on objects is a monomorphism. -/
theorem mono_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) [F.Faithful]
    (hF : Function.Injective F.obj) : Mono (nerveMap F) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦ (mono_iff_injective _).2 fun s t h ↦ ?_
  replace h := congrArg nerve.objEquiv h
  rw [nerve.objEquiv_nerveMap_app, nerve.objEquiv_nerveMap_app] at h
  refine nerve.objEquiv.injective (CategoryTheory.Functor.ext
    (fun i ↦ hF (by simpa using CategoryTheory.Functor.congr_obj h i))
    fun i j f ↦ F.map_injective ?_)
  simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h f

end CategoryTheory.Functor

/-- The inclusion between the full subcategories of two object properties `P ≤ Q` induces a
monomorphism of nerves. -/
instance CategoryTheory.ObjectProperty.mono_nerveMap_ιOfLE {C : Type u} [Category.{v} C]
    {P Q : ObjectProperty C} (h : P ≤ Q) : Mono (nerveMap (ιOfLE h)) :=
  (ιOfLE h).mono_nerveMap fun _ _ e ↦
    FullSubcategory.ext (congrArg (FullSubcategory.obj (P := Q)) e)

namespace CategoryTheory

/-- The map of nerves induced by a functor `F` sends the vertex of an object `X` to the vertex of
`F.obj X`: Mathlib's `nerveMap_app_mk₀`, stated for vertices written with `nerveEquiv`. -/
@[simp]
lemma nerveMap_app_nerveEquiv_symm {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    (X : C) : (nerveMap F).app (Opposite.op ⦋0⦌) (nerveEquiv.symm X) = nerveEquiv.symm (F.obj X) :=
  nerveMap_app_mk₀ F X

/-- On vertices, identified with objects by `nerveEquiv`, the map of nerves induced by a functor `F`
is `F` on objects. -/
@[simp]
lemma nerveEquiv_nerveMap_app {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    (x : (nerve C) _⦋0⦌) :
    nerveEquiv ((nerveMap F).app (Opposite.op ⦋0⦌) x) = F.obj (nerveEquiv x) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  rw [nerveMap_app_nerveEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The map of nerves induced by a functor `F` sends the `2`-simplex `mk₂ f g` to
`mk₂ (F.map f) (F.map g)`, as Mathlib's `nerveMap_app_mk₁` does for edges. -/
@[simp]
lemma nerveMap_app_mk₂ {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (nerveMap F).app (Opposite.op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₂ (F.map f) (F.map g) :=
  ComposableArrows.ext₂_of_arrow rfl rfl

/-- Three edges of a nerve bound a triangle when their morphisms compose. -/
lemma nerve.nonempty_compStruct_of_homEquiv_comp {C : Type u} [Category.{v} C]
    {x y z : (nerve C) _⦋0⦌} {e₀₁ : (nerve C).Edge x y} {e₁₂ : (nerve C).Edge y z}
    {e₀₂ : (nerve C).Edge x z} (h : homEquiv e₀₁ ≫ homEquiv e₁₂ = homEquiv e₀₂) :
    Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := edgeMk_surjective e₀₁
  obtain ⟨g, rfl⟩ := edgeMk_surjective e₁₂
  obtain ⟨k, rfl⟩ := edgeMk_surjective e₀₂
  exact (nonempty_compStruct_iff f g k).2 (by
    simp only [homEquiv_edgeMk] at h
    exact h)

/-- The map of nerves induced by a functor `F` sends an edge given by a morphism `f` to the edge
given by `F.map f`. -/
@[simp]
lemma nerve.homEquiv_map_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap f F

/-- The `1`-simplex of the image of an edge `e` under the map of nerves induced by `F` is the
`1`-simplex of the morphism `F.map (nerve.homEquiv e)`. -/
lemma nerve.edge_map_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    (e.map (nerveMap F)).edge = ComposableArrows.mk₁ (F.map (nerve.homEquiv e)) := by
  rw [← nerve.homEquiv_map_nerveMap]
  exact ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).symm

/-- The morphism represented by an edge of a nerve lifts a base morphism exactly when its image
edge is the `1`-simplex of that morphism, allowing arbitrary endpoints in the base. -/
lemma Functor.isHomLift_nerveHomEquiv_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) {R S : D} (f : R ⟶ S) {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    F.IsHomLift f (nerve.homEquiv e) ↔ (e.map (nerveMap F)).edge = ComposableArrows.mk₁ f := by
  rw [isHomLift_iff_arrow_mk_eq, nerve.edge_map_nerveMap]
  exact ComposableArrows.mk₁_eq_mk₁_iff.symm

/-- The map of nerves induced by a functor `F` sends the edge of a morphism `f` to the edge of
`F.map f`, with endpoints identified by `nerveMap_app_nerveEquiv_symm`. -/
lemma nerve.edgeMk_map_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {X Y : C} (f : X ⟶ Y) :
    (nerve.edgeMk f).map (nerveMap F) =
      (nerve.edgeMk (F.map f)).ofEq (nerveMap_app_nerveEquiv_symm F X).symm
        (nerveMap_app_nerveEquiv_symm F Y).symm :=
  SSet.Edge.ext <| (SSet.Edge.map_edge _ _).trans <|
    (congrArg ((nerveMap F).app _) (nerve.edgeMk_edge f)).trans <|
      (nerveMap_app_mk₁ F f).trans <|
        (nerve.edgeMk_edge (F.map f)).symm.trans (SSet.Edge.ofEq_edge _ _ _).symm

/-- An edge of the nerve of a category between the vertices of `a` and `b` is the edge of a
morphism `a ⟶ b`. -/
lemma nerve.exists_edge_eq_edgeMk {C : Type u} [Category.{v} C] {x y : (nerve C) _⦋0⦌}
    (e : SSet.Edge x y) {a b : C} (hx : x = nerveEquiv.symm a) (hy : y = nerveEquiv.symm b) :
    ∃ f : a ⟶ b, e.edge = (edgeMk f).edge := by
  subst hx hy
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  exact ⟨f, rfl⟩

/-- A property of morphisms holds for the morphism of an edge of the nerve which is the edge of
`f` exactly when it holds for `f`. -/
lemma nerve.morphismProperty_edge_hom_iff {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    {x y : (nerve C) _⦋0⦌} {e : SSet.Edge x y} {a b : C} {f : a ⟶ b}
    (h : e.edge = (edgeMk f).edge) : W e.edge.hom ↔ W f := by
  -- `(edgeMk f).edge` is `ComposableArrows.mk₁ f` by `edgeMk_edge`, whose arrow is `f`.
  rw [h]
  exact Iff.rfl

/-- The `1`-simplex of an edge of the nerve is the `1`-simplex of its morphism. -/
lemma nerve.edge_eq_edgeMk_homEquiv {C : Type u} [Category.{v} C] {x y : (nerve C) _⦋0⦌}
    (e : SSet.Edge x y) : e.edge = (edgeMk (homEquiv e)).edge :=
  ((mk₁_homEquiv_apply e).trans (ComposableArrows.mk₁_hom e.edge)).symm.trans
    (edgeMk_edge (homEquiv e)).symm

/-- A property of the morphism of an edge of the nerve only depends on the `1`-simplex of the
edge. -/
lemma nerve.morphismProperty_homEquiv_congr {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    {x y x' y' : (nerve C) _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (h : e.edge = e'.edge) : W (homEquiv e) ↔ W (homEquiv e') :=
  (morphismProperty_edge_hom_iff W (edge_eq_edgeMk_homEquiv e)).symm.trans
    (morphismProperty_edge_hom_iff W (h.trans (edge_eq_edgeMk_homEquiv e')))

/-- In the nerve of a category, the long edge of a composition triangle whose short edges are the
edges of `f` and `g` is the edge of `f ≫ g`. -/
lemma nerve.edge_eq_edgeMk_comp_of_compStruct {C : Type u} [Category.{v} C] {a b c : C}
    {f : a ⟶ b} {g : b ⟶ c} {x₀ x₁ x₂ : (nerve C) _⦋0⦌} {e₀₁ : SSet.Edge x₀ x₁}
    {e₁₂ : SSet.Edge x₁ x₂} {e₀₂ : SSet.Edge x₀ x₂} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (h₀₁ : e₀₁.edge = (edgeMk f).edge) (h₁₂ : e₁₂.edge = (edgeMk g).edge) :
    e₀₂.edge = (edgeMk (f ≫ g)).edge := by
  obtain rfl : x₀ = nerveEquiv.symm a := by rw [← e₀₁.src_eq, h₀₁, (edgeMk f).src_eq]
  obtain rfl : x₁ = nerveEquiv.symm b := by rw [← e₀₁.tgt_eq, h₀₁, (edgeMk f).tgt_eq]
  obtain rfl : x₂ = nerveEquiv.symm c := by rw [← e₁₂.tgt_eq, h₁₂, (edgeMk g).tgt_eq]
  obtain rfl : e₀₁ = edgeMk f := SSet.Edge.ext h₀₁
  obtain rfl : e₁₂ = edgeMk g := SSet.Edge.ext h₁₂
  obtain ⟨k, rfl⟩ := edgeMk_surjective e₀₂
  rw [(nonempty_compStruct_iff f g k).1 ⟨h⟩]

end CategoryTheory
