/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Reduced
public import TauCeti.AlgebraicGeometry.RationalPoint.Dense
public import TauCeti.AlgebraicGeometry.RationalPoint.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Geometrically.Reduced

/-!
# Restricting algebraic actions to invariant closed subschemes

Let a monoid scheme `G` over a field act on `X`, and let `i : Y ⟶ X` be a closed immersion.
If `G × Y` is reduced and dense sets of rational points of `G` and `Y` are carried into `Y`
by the action, the action restricts uniquely to `Y`. The resulting action is algebraic and
its inclusion is equivariant on points of every test scheme, including nonreduced ones.

Over an algebraically closed field, reduced locally finite-type `G` and `Y` satisfy the
reducedness and density conditions automatically. Thus invariance on ground-field points
is sufficient. This applies to the action of a reduced projective stabilizer on an invariant
closed curve in projective space.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, Section 2, second lemma, for the action on an invariant projective curve.
* J. S. Milne, *Algebraic Groups* (2017), Sections 7.c–7.f.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace CategoryTheory.Over.Hom

variable {k : Type u} [Field k] {G X Y : Over (Spec (.of k))}
  [MonObj G] [ModObj G X] (i : Y ⟶ X) [IsClosedImmersion i.left]

/-- If the product `G × Y` is reduced, invariance on dense sets of rational points makes the
ambient action factor uniquely through the closed immersion `i`. -/
theorem existsUnique_smulLift_of_dense [IsReduced (G ⊗ Y).left]
    {s : Set (𝟙_ (Over (Spec (.of k))) ⟶ G)}
    {t : Set (𝟙_ (Over (Spec (.of k))) ⟶ Y)}
    (hs : Dense (Over.pointValue '' s)) (ht : Dense (Over.pointValue '' t))
    (h : ∀ g ∈ s, ∀ y ∈ t, Over.pointValue (g • (y ≫ i)) ∈ Set.range i.left) :
    ∃! a : G ⊗ Y ⟶ Y, a ≫ i = G ◁ i ≫ γ[G, X] := by
  have : Mono i := Over.mono_of_mono_left _
  obtain ⟨a, ha⟩ := IsClosedImmersion.exists_comp_eq_of_dense i.left
    (G ◁ i ≫ γ[G, X]).left (Over.dense_image_lift_of_dense hs ht) (by
      rintro _ ⟨_, ⟨⟨g, y⟩, ⟨hg, hy⟩, rfl⟩, rfl⟩
      simpa only [← Over.pointValue_comp, Category.assoc, lift_whiskerLeft_assoc,
        ← Hom.smul_def] using h g hg y hy)
  let a' : G ⊗ Y ⟶ Y := Over.homMk a (by
    rw [← i.w, ← Category.assoc, ha]
    exact (G ◁ i ≫ γ[G, X]).w)
  have ha' : a' ≫ i = G ◁ i ≫ γ[G, X] := Over.OverMorphism.ext ha
  exact ⟨a', ha', fun b hb ↦ (cancel_mono i).mp (hb.trans ha'.symm)⟩

variable [IsReduced (G ⊗ Y).left]
  {s : Set (𝟙_ (Over (Spec (.of k))) ⟶ G)}
  {t : Set (𝟙_ (Over (Spec (.of k))) ⟶ Y)}
  (hs : Dense (Over.pointValue '' s)) (ht : Dense (Over.pointValue '' t))
  (h : ∀ g ∈ s, ∀ y ∈ t, Over.pointValue (g • (y ≫ i)) ∈ Set.range i.left)

/-- The algebraic action on a closed subscheme invariant on dense sets of rational points.
Reducedness of `G × Y` promotes the pointwise condition to scheme-theoretic invariance. -/
@[instance_reducible]
def modObjOfInvariantPoints : ModObj G Y := by
  have : Mono i := Over.mono_of_mono_left _
  exact TauCeti.CategoryTheory.ModObj.ofMono i
    (i.existsUnique_smulLift_of_dense hs ht h).exists.choose
    (i.existsUnique_smulLift_of_dense hs ht h).exists.choose_spec

/-- The closed immersion is equivariant for the action restricted using dense rational points. -/
theorem isModHom_modObjOfInvariantPoints :
    letI := i.modObjOfInvariantPoints hs ht h
    IsModHom G i := by
  have : Mono i := Over.mono_of_mono_left _
  exact TauCeti.CategoryTheory.ModObj.isModHom_ofMono (M := G) i _ _

/-- There is exactly one algebraic action on the invariant closed subscheme for which its
inclusion is equivariant. -/
theorem existsUnique_modObj_of_invariantPoints
    (hs : Dense (Over.pointValue '' s)) (ht : Dense (Over.pointValue '' t))
    (h : ∀ g ∈ s, ∀ y ∈ t, Over.pointValue (g • (y ≫ i)) ∈ Set.range i.left) :
    ∃! a : ModObj G Y, letI := a; IsModHom G i := by
  have : Mono i := Over.mono_of_mono_left _
  refine ⟨i.modObjOfInvariantPoints hs ht h,
    i.isModHom_modObjOfInvariantPoints hs ht h, ?_⟩
  intro a ha
  apply ModObj.ext
  apply (cancel_mono i).mp
  exact ha.smul_hom.trans (i.isModHom_modObjOfInvariantPoints hs ht h).smul_hom.symm

end CategoryTheory.Over.Hom

namespace CategoryTheory.Over.Hom

variable {k : Type u} [Field k] [IsAlgClosed k] {G X Y : Over (Spec (.of k))}
  [MonObj G] [ModObj G X] (i : Y ⟶ X) [IsClosedImmersion i.left]
  [IsReduced G.left] [IsReduced Y.left]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType Y.hom]

/-- Over an algebraically closed field, a reduced locally finite-type closed subscheme admits
a unique restricted algebraic action of a reduced locally finite-type monoid exactly when
its rational points are invariant. The ambient scheme need not be reduced. -/
theorem existsUnique_modObj_iff_invariantPoints_of_isAlgClosed :
    (∃! a : ModObj G Y, letI := a; IsModHom G i) ↔
      ∀ (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
        (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y),
        Over.pointValue (g • (y ≫ i)) ∈ Set.range i.left := by
  constructor
  · rintro ⟨a, ha, -⟩ g y
    let := a
    let := ha
    exact ⟨Over.pointValue (g • y), by
      rw [← Over.pointValue_comp, IsModHom.map_smul]⟩
  · intro h
    have : IsReduced (G ⊗ Y).left := by
      rw [Over.tensorObj_left]
      infer_instance
    have hd (A : Over (Spec (.of k))) [LocallyOfFiniteType A.hom] :
        Dense (Over.pointValue '' (Set.univ : Set (𝟙_ (Over (Spec (.of k))) ⟶ A))) := by
      have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
      have hc : Dense (closedPoints A.left) := by
        rw [dense_iff_closure_eq]
        exact closure_closedPoints
      apply hc.mono
      intro x hx
      exact ⟨TauCeti.RationalPoint.pointOfClosedPoint x hx, Set.mem_univ _,
        TauCeti.RationalPoint.pointOfClosedPoint_apply x hx _⟩
    exact i.existsUnique_modObj_of_invariantPoints (hd G) (hd Y) (fun g _ y _ ↦ h g y)

end CategoryTheory.Over.Hom
