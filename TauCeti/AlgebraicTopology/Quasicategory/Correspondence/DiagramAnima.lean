/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.FixedRestriction
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# The anima of diagrams with a prescribed restriction

Take the fibre of the map between cores of functor categories, and impose
a predicate on the diagrams by taking a full subcategory. The result is Kan
for restriction along a monomorphism. Families in this anima are diagrams
constant on the prescribed subdiagram, taking parameter edges pointwise to
equivalences and satisfying the predicate at each parameter vertex.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SSet

variable {A X C K L : SSet.{u}} (i : A ⟶ X) (a : A ⟶ C) (P : (X ⟶ C) → Prop)

/-- The fibre of restriction between the maximal subgroupoids of the functor categories. -/
noncomputable abbrev restrictionFiber :=
  fiber (core.map ((pre i).app C)) ⟨(ihomObj₀Equiv A C).symm a, mem_core_obj_zero _⟩

/-- The anima of diagrams with prescribed restriction and a condition on objects. -/
noncomputable abbrev diagramAnima : SSet.{u} :=
  (restrictionFiber i a : SSet).fullEnhancedSubcategory
    (fun x ↦ P (ihomObj₀Equiv X C x.val.val))

namespace diagramAnima

instance [Quasicategory C] [Mono i] : KanComplex (diagramAnima i a P) := by
  unfold diagramAnima
  exact Quasicategory.kanComplex_of_forall_isEquivalence fun e ↦
    (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ (Edge.mk' e)).1
      (Edge.isEquivalence_of_kanComplex _)

/-- The inclusion in the functor category. -/
noncomputable def ι : diagramAnima i a P ⟶ (ihom X).obj C :=
  ((restrictionFiber i a : SSet).fullEnhancedSubcategory
    (fun x ↦ P (ihomObj₀Equiv X C x.val.val))).ι ≫
    (restrictionFiber i a).ι ≫ ((ihom X).obj C).core.ι

instance : Mono (ι i a P) := by unfold ι; infer_instance

private lemma range_iff (v : K ⟶ ((ihom X).obj C).core) :
    Subcomplex.range v ≤ restrictionFiber i a ↔
      Subcomplex.range (v ≫ ((ihom X).obj C).core.ι) ≤ fixedRestriction i a := by
  rw [fixedRestriction_eq_fiber, restrictionFiber, range_le_fiber_iff, range_le_fiber_iff,
    ← cancel_mono ((ihom A).obj C).core.ι, Category.assoc, core.map_ι, const_comp,
    Category.assoc]
  rfl

/-- A family factors through the anima iff it lies in the core, fixes the prescribed
restriction and satisfies the predicate on each vertex. -/
lemma exists_lift_iff (v : K ⟶ (ihom X).obj C) :
    (∃ f : K ⟶ diagramAnima i a P, f ≫ ι i a P = v) ↔
      Subcomplex.range v ≤ ((ihom X).obj C).core ∧
      Subcomplex.range v ≤ fixedRestriction i a ∧
      ∀ k, P (ihomObj₀Equiv X C (v.app _ k)) := by
  let R := restrictionFiber i a
  let Q := fun x : (R : SSet) _⦋0⦌ ↦ P (ihomObj₀Equiv X C x.val.val)
  let B := (R : SSet).fullEnhancedSubcategory Q
  constructor
  · rintro ⟨f, rfl⟩
    let u : K ⟶ R := f ≫ B.ι
    refine ⟨?_, (range_iff i a (u ≫ R.ι)).1 ?_, ?_⟩
    · exact (Subfunctor.range_comp_le (u ≫ R.ι) _).trans (Subfunctor.range_ι _).le
    · exact (Subfunctor.range_comp_le u _).trans (Subfunctor.range_ι _).le
    · exact (range_le_fullEnhancedSubcategory_iff Q u).1 ((Subfunctor.range_comp_le f _).trans
        (Subfunctor.range_ι B).le)
  · rintro ⟨h, h', hP⟩
    let u := Subcomplex.lift v h
    have hu := (range_iff i a u).2 (by simpa [u] using h')
    let b := Subcomplex.lift u hu
    have hb : Subcomplex.range b ≤ B :=
      (range_le_fullEnhancedSubcategory_iff Q b).2 hP
    exact ⟨Subcomplex.lift b hb, rfl⟩

/-- An invertible family of diagrams with prescribed restriction and object condition. -/
structure IsFamily (s : X ⊗ K ⟶ C) : Prop where
  fixed : i ▷ K ≫ s = fst A K ≫ a
  objects : ∀ k : K _⦋0⦌, P (lift (𝟙 X) (const k) ≫ s)
  invertible : ∀ (x : X _⦋0⦌) (k : K _⦋1⦌),
    (Edge.mk' (s.app _ ((const x).app _ k, k))).IsEquivalence

variable [Quasicategory C]

/-- Test a family directly on the uncurried map. -/
lemma exists_uncurry_iff (s : X ⊗ K ⟶ C) :
    (∃ f : K ⟶ diagramAnima i a P, uncurry (f ≫ ι i a P) = s) ↔ IsFamily i a P s := by
  simp only [← eq_curry_iff, exists_lift_iff, range_le_core_iff,
    range_le_fixedRestriction_iff, uncurry_curry, ihomObj₀Equiv_app,
    Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  have hw (k : K _⦋1⦌) (x : X _⦋0⦌) :=
    Edge.isEquivalence_iff_of_edge_eq
      (e := (Edge.mk' ((curry s).app _ k)).map (evalAt x C))
      (e' := Edge.mk' (s.app _ ((const x).app _ k, k))) (evalAt_app_curry_app x s k)
  exact ⟨fun ⟨h, h₁, h₂⟩ ↦ ⟨h₁, h₂, fun x k ↦ (hw k x).1 (h k x)⟩,
    fun h ↦ ⟨fun k x ↦ (hw k x).2 (h.invertible x k), h.fixed, h.objects⟩⟩

/-- Maps into the anima are precisely the invertible families. -/
noncomputable def homEquiv :
    (K ⟶ diagramAnima i a P) ≃ {s : X ⊗ K ⟶ C // IsFamily i a P s} :=
  Equiv.ofBijective (fun f ↦ ⟨_, (exists_uncurry_iff i a P _).1 ⟨f, rfl⟩⟩)
    ⟨fun _ _ h ↦ (cancel_mono (ι i a P)).1 (uncurry_injective (congrArg Subtype.val h)),
      fun s ↦ by
        obtain ⟨f, h⟩ := (exists_uncurry_iff i a P s.val).2 s.property
        exact ⟨f, Subtype.ext h⟩⟩

lemma homEquiv_apply (f : K ⟶ diagramAnima i a P) :
    (homEquiv i a P f).val = uncurry (f ≫ ι i a P) := rfl

lemma homEquiv_comp (g : L ⟶ K) (f : K ⟶ diagramAnima i a P) :
    (homEquiv i a P (g ≫ f)).val = X ◁ g ≫ (homEquiv i a P f).val := by
  rw [homEquiv_apply, homEquiv_apply, Category.assoc, uncurry_natural_left]

end diagramAnima

end SSet
