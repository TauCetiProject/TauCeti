/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Objects and spans in the simplicial set of correspondences

A vertex is an object of the ambient quasicategory. An edge is precisely a span whose
right leg belongs to the specified class. In this dimension every coordinate rectangle
has a constant coordinate and hence gives a pullback.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}

lemma horizontal_const_mem (hE : IsGeometricSetup C E) (s : shape.obj n ⟶ C)
    (i j : Fin (n.len + 1)) (h : i ≤ j) :
    yonedaEquiv (horizontal (SimplexCategory.const ⦋1⦌ n i) j h ≫ s) ∈ E := by
  let x : (shape.obj n) _⦋0⦌ := ComposableArrows.mk₀ (interval i j h)
  have e : horizontal (SimplexCategory.const ⦋1⦌ n i) j h ≫ s = const (s.app _ x) := by
    rw [← const_comp x s]
    rfl
  rw [e, ← σ_zero_eq_yonedaEquiv_const]
  exact hE.mem_of_isEquivalence _ (Edge.isEquivalence_id _)

lemma cartesian_of_const_fst [Quasicategory C] (s : shape.obj n ⟶ C)
    (i : Fin (n.len + 1)) (b : ⦋1⦌ ⟶ n) (h : i ≤ b.toOrderHom 0) :
    IsPullbackSquare (rect (SimplexCategory.const ⦋1⦌ n i) b h ≫ s) :=
  square.isPullbackSquare_snd_comp
    (lift (const (stdSimplex.const 1 0 _)) (𝟙 _) ≫
      rect (SimplexCategory.const ⦋1⦌ n i) b h ≫ s)

lemma cartesian_of_const_snd [Quasicategory C] (s : shape.obj n ⟶ C)
    (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (h : a.toOrderHom 1 ≤ j) :
    IsPullbackSquare (rect a (SimplexCategory.const ⦋1⦌ n j) h ≫ s) :=
  (square.isPullbackSquare_flip_iff _).1
    (square.isPullbackSquare_snd_comp (horizontal a j h ≫ s))

/-- The degree-one admissibility condition only tests the right leg. -/
lemma isSimplex_one_iff [Quasicategory C] (hE : IsGeometricSetup C E)
    (s : shape.obj ⦋1⦌ ⟶ C) : IsSimplex E s ↔ yonedaEquiv (right ≫ s) ∈ E := by
  refine ⟨fun hs ↦ hs.mem (𝟙 _) 1 le_rfl, fun h ↦ ⟨?_, ?_⟩⟩
  · intro a j e
    rcases SimplexCategory.eq_of_one_to_one a with ⟨i, rfl⟩ | rfl
    · exact horizontal_const_mem hE s i j e
    · obtain rfl : j = 1 := le_antisymm (Fin.le_last _) e
      exact h
  · intro a b e
    rcases SimplexCategory.eq_of_one_to_one a with ⟨i, rfl⟩ | rfl
    · exact cartesian_of_const_fst s i b e
    rcases SimplexCategory.eq_of_one_to_one b with ⟨j, rfl⟩ | rfl
    · exact cartesian_of_const_snd s _ j e
    · exact False.elim (by revert e; decide)

/-- The underlying object of a correspondence vertex. -/
def obj (x : (corr C E) _⦋0⦌) : C _⦋0⦌ :=
  x.val.app _ (ComposableArrows.mk₀ (interval 0 0 le_rfl))

/-- A vertex diagram is constant at its underlying object. -/
lemma val_eq_const (x : (corr C E) _⦋0⦌) : x.val = const (obj x) := by
  let v : (shape.obj ⦋0⦌) _⦋0⦌ := ComposableArrows.mk₀ (interval 0 0 le_rfl)
  have h : 𝟙 (shape.obj ⦋0⦌) = const v := by
    refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    have : Subsingleton (Index.{u} ⦋0⦌) := by
      change Subsingleton (ULift.{u} (NonemptyInterval (Fin 1))ᵒᵈ)
      infer_instance
    exact CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact (Category.id_comp x.val).symm.trans
    ((congrArg (fun f ↦ f ≫ x.val) h).trans (const_comp v x.val))

lemma obj_injective : Function.Injective (obj (E := E)) := by
  intro x y h
  exact Subtype.ext (by rw [val_eq_const x, val_eq_const y, h])

/-- The vertices of the simplicial set of correspondences are the objects of `C`. -/
def objEquiv [Quasicategory C] (hE : IsGeometricSetup C E) :
    (corr C E) _⦋0⦌ ≃ C _⦋0⦌ where
  toFun := obj
  invFun x := ⟨const x, {
    mem := fun _ _ _ ↦ by
      rw [comp_const, ← σ_zero_eq_yonedaEquiv_const]
      exact hE.mem_of_isEquivalence _ (Edge.isEquivalence_id _)
    cartesian := fun _ _ _ ↦ by
      rw [comp_const]
      exact square.isPullbackSquare_snd_comp (const x) }⟩
  left_inv x := Subtype.ext (val_eq_const x).symm
  right_inv x := by
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    simp

/-- The left leg, pointing to the source. -/
def fstLeg (s : (corr C E) _⦋1⦌) : C _⦋1⦌ := yonedaEquiv (left ≫ s.val)

/-- The admissible leg, pointing to the target. -/
def sndLeg (s : (corr C E) _⦋1⦌) : C _⦋1⦌ := yonedaEquiv (right ≫ s.val)

lemma sndLeg_mem (s : (corr C E) _⦋1⦌) : sndLeg s ∈ E :=
  s.property.mem (𝟙 _) 1 le_rfl

lemma src_fstLeg (s : (corr C E) _⦋1⦌) : C.δ 1 (fstLeg s) = C.δ 1 (sndLeg s) := by
  rw [fstLeg, sndLeg, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg (s.val.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

lemma tgt_fstLeg (s : (corr C E) _⦋1⦌) :
    C.δ 0 (fstLeg s) = obj ((corr C E).δ 1 s) := by
  rw [fstLeg, ← stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg (s.val.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

lemma tgt_sndLeg (s : (corr C E) _⦋1⦌) :
    C.δ 0 (sndLeg s) = obj ((corr C E).δ 0 s) := by
  rw [sndLeg, ← stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg (s.val.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The two legs determine the correspondence. -/
lemma edge_ext {s t : (corr C E) _⦋1⦌} (hl : fstLeg s = fstLeg t)
    (hr : sndLeg s = sndLeg t) : s = t :=
  Subtype.ext (leg_ext (yonedaEquiv.injective hl) (yonedaEquiv.injective hr))

/-- A span of edges with specified endpoints and admissible right leg. -/
@[ext]
structure Span (E : Set (C _⦋1⦌)) (x y : C _⦋0⦌) where
  /-- The edge to the source. -/
  fst : C _⦋1⦌
  /-- The edge to the target. -/
  snd : C _⦋1⦌
  /-- The two legs start at the same apex. -/
  apex_eq : C.δ 1 fst = C.δ 1 snd
  /-- The left leg has the prescribed endpoint. -/
  fst_eq : C.δ 0 fst = x
  /-- The right leg has the prescribed endpoint. -/
  snd_eq : C.δ 0 snd = y
  /-- Admissibility of the right leg. -/
  mem : snd ∈ E

variable {x y : (corr C E) _⦋0⦌}

/-- The span corresponding to an edge. -/
def span (f : (corr C E).Edge x y) : Span E (obj x) (obj y) where
  fst := fstLeg f.edge
  snd := sndLeg f.edge
  apex_eq := src_fstLeg _
  fst_eq := (tgt_fstLeg _).trans (congrArg obj f.src_eq)
  snd_eq := (tgt_sndLeg _).trans (congrArg obj f.tgt_eq)
  mem := sndLeg_mem _

/-- Every span with admissible right leg gives an edge with the specified endpoints. -/
lemma span_bijective [Quasicategory C] (hE : IsGeometricSetup C E) :
    Function.Bijective (span (x := x) (y := y)) := by
  refine ⟨fun f g h ↦ Edge.ext (edge_ext (congrArg Span.fst h) (congrArg Span.snd h)), ?_⟩
  intro t
  have h : stdSimplex.δ 1 ≫ yonedaEquiv.symm t.fst =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm t.snd := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, t.apex_eq]
  obtain ⟨s, hl, hr⟩ := exists_diagram h
  have hl' := (yonedaEquiv.eq_symm_apply).1 hl
  have hr' := (yonedaEquiv.eq_symm_apply).1 hr
  let e : (corr C E) _⦋1⦌ := ⟨s, (isSimplex_one_iff hE s).2 (hr' ▸ t.mem)⟩
  have hs : (corr C E).δ 1 e = x :=
    obj_injective ((tgt_fstLeg e).symm.trans (by rw [show fstLeg e = _ from hl', t.fst_eq]))
  have ht : (corr C E).δ 0 e = y :=
    obj_injective ((tgt_sndLeg e).symm.trans (by rw [show sndLeg e = _ from hr', t.snd_eq]))
  exact ⟨Edge.mk e hs ht, Span.ext hl' hr'⟩

/-- Edges between given objects identify with spans, without quotienting by isomorphism. -/
noncomputable def spanEquiv [Quasicategory C] (hE : IsGeometricSetup C E)
    (x y : (corr C E) _⦋0⦌) : (corr C E).Edge x y ≃ Span E (obj x) (obj y) :=
  Equiv.ofBijective _ (span_bijective hE)

end SSet.corr
