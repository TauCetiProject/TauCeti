/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.Henselian
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.Henselian.Basic

/-!
# Torsors at the places of a function field

Let `X` be a curve over a finite field `k` with function field `F = k(X)`, and let `G` be a smooth
group scheme over `X` with connected fibres. This file shows that every `G`-torsor over `X` is
trivial at every place `P` of `F`.

The generic point `Spec F ⟶ X` extends to the valuation ring `𝒪_P`, by the valuative criterion, and
so gives a morphism `Spec 𝒪̂_P ⟶ X` from the spectrum of the completed valuation ring. That ring is
henselian with finite residue field, so by Lang's theorem and Hensel's lemma
(`TauCeti.GroupScheme.exists_comp_hom_eq_of_finite_residueField`) every `G`-torsor has a point over
it, hence over the completion `F̂_P`.

The classes in `H¹(F, G)` that are trivial over all the completions `F̂_P` form the pointed set
`TauCeti.GroupScheme.locallyTrivialClasses`, usually written `ker¹(F, G)`. So for `G` affine the
class of the generic fibre of a `G`-torsor over `X` lies in `ker¹(F, G)`.

## Main declarations

* `TauCeti.GroupScheme.exists_comp_hom_eq_completionIntegers` and
  `TauCeti.GroupScheme.exists_comp_hom_eq_completion`: a torsor under a smooth group scheme over `S`
  has points over `𝒪̂_P` and over `F̂_P`, for a morphism `Spec 𝒪_P ⟶ S`, if the residue field of `P`
  is finite and the fibre of `G` over the image of the closed point is connected.
* `TauCeti.GroupScheme.exists_comp_hom_eq_completionIntegers_functionField` and
  `TauCeti.GroupScheme.exists_comp_hom_eq_completion_functionField`: the case of a torsor over a
  curve over a finite field, at every place of its function field.
* `TauCeti.GroupScheme.locallyTrivialClasses`: the classes in `H¹(F, G)` that are trivial over every
  completion of `F`. By `TauCeti.GroupScheme.torsorClass_mem_locallyTrivialClasses_iff` a torsor
  under an affine group scheme has such a class if and only if it has a point over every completion.
* `TauCeti.GroupScheme.restrict_mem_locallyTrivialClasses`: the generic fibre of a torsor under
  a smooth affine group scheme with connected fibres over a curve over a finite field has such a
  class.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719-891, for the role of `ker¹(F, G)` in the description of the
  points of the stack of `G`-bundles on a curve.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing
open scoped MonObj

universe w u

namespace TauCeti.GroupScheme

section Lift

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} [ModObj G.X X]
  {k F : Type u} [Field k] [Field F] [Algebra k F] (P : Place k F) [Finite P.ResidueField]

/-- **Triviality of torsors over the completed valuation ring of a place.** Let `X` be a torsor
under a smooth group scheme `G` over `S`, for a topology coarser than the fpqc topology, and let `P`
be a place with finite residue field. For a morphism `l : Spec 𝒪_P ⟶ S` such that the fibre of `G`
over the image of the closed point is connected, the composite `Spec 𝒪̂_P ⟶ Spec 𝒪_P ⟶ S` lifts to
`X`. -/
theorem exists_comp_hom_eq_completionIntegers (l : Spec (.of P.integers) ⟶ S) [Smooth G.X.hom]
    [hG : ConnectedSpace (G.X.hom.fiber (l (closedPoint P.integers)))]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) :
    ∃ s : Spec (.of P.completionPlace.integers) ⟶ X.left,
      s ≫ X.hom = Spec.map (CommRingCat.ofHom P.completionIntegersEmbedding.toRingHom) ≫ l := by
  have : Finite (ResidueField P.completionPlace.integers) :=
    .of_equiv _ P.residueFieldEquivCompletion.toEquiv
  have : IsLocalHom P.completionIntegersEmbedding.toRingHom :=
    isLocalHom_toRingHom P.completionIntegersEmbedding
  let f := Spec.map (CommRingCat.ofHom P.completionIntegersEmbedding.toRingHom)
  have hf : (f ≫ l) (closedPoint P.completionPlace.integers) = l (closedPoint P.integers) :=
    (f.comp_apply l _).trans (congrArg l Spec_closedPoint)
  have : ConnectedSpace (G.X.hom.fiber ((f ≫ l) (closedPoint P.completionPlace.integers))) :=
    hf ▸ hG
  exact exists_comp_hom_eq_of_finite_residueField (.of P.completionPlace.integers) (f ≫ l) hJ h

omit [ModObj G.X X] [Finite P.ResidueField] in
/-- A lift to `X` over `Spec 𝒪̂_P` restricts to a lift over `Spec F̂_P`. -/
private lemma exists_comp_hom_eq_completion_of_completionIntegers {l : Spec (.of P.integers) ⟶ S}
    (h : ∃ s : Spec (.of P.completionPlace.integers) ⟶ X.left,
      s ≫ X.hom = Spec.map (CommRingCat.ofHom P.completionIntegersEmbedding.toRingHom) ≫ l) :
    ∃ s : Spec (.of P.Completion) ⟶ X.left,
      s ≫ X.hom = Spec.map (CommRingCat.ofHom P.completionEmbedding.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap P.integers F)) ≫ l := by
  obtain ⟨s, hs⟩ := h
  have hc : (algebraMap P.completionPlace.integers P.Completion).comp
      P.completionIntegersEmbedding.toRingHom =
        P.completionEmbedding.toRingHom.comp (algebraMap P.integers F) := by
    ext x
    simp [ValuationSubring.algebraMap_apply]
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap P.completionPlace.integers P.Completion)) ≫ s, ?_⟩
  rw [Category.assoc, hs, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, hc]

/-- **Triviality of torsors over the completion at a place.** In the situation of
`exists_comp_hom_eq_completionIntegers`, the composite `Spec F̂_P ⟶ Spec F ⟶ Spec 𝒪_P ⟶ S` lifts
to `X`. -/
theorem exists_comp_hom_eq_completion (l : Spec (.of P.integers) ⟶ S) [Smooth G.X.hom]
    [ConnectedSpace (G.X.hom.fiber (l (closedPoint P.integers)))]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) :
    ∃ s : Spec (.of P.Completion) ⟶ X.left,
      s ≫ X.hom = Spec.map (CommRingCat.ofHom P.completionEmbedding.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap P.integers F)) ≫ l :=
  exists_comp_hom_eq_completion_of_completionIntegers P
    (exists_comp_hom_eq_completionIntegers P l hJ h)

end Lift

section Curve

variable (k : Type u) [Field k] [Finite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k]

/-- **Torsors over a curve over a finite field are trivial over every completed valuation ring.**
Let `X` be a curve over a finite field `k` and `Y` a torsor over `X` under a smooth group scheme
with connected fibres, for a topology coarser than the fpqc topology. For every place `P` of the
function field `F` of `X`, the generic point `Spec F ⟶ X` extends to a morphism
`l : Spec 𝒪_P ⟶ X`, and the composite `Spec 𝒪̂_P ⟶ Spec 𝒪_P ⟶ X` lifts to `Y`. -/
theorem exists_comp_hom_eq_completionIntegers_functionField {G : Grp (Over X)} [Smooth G.X.hom]
    [∀ x : X, ConnectedSpace (G.X.hom.fiber x)] {Y : Over X} [ModObj G.X Y]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over X).IsTorsor G Y) (P : Place k X.functionField) :
    ∃ l : Spec (.of P.integers) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap P.integers X.functionField)) ≫ l =
        AlgebraicGeometry.Scheme.fromSpecFunctionField X ∧
      ∃ s : Spec (.of P.completionPlace.integers) ⟶ Y.left,
        s ≫ Y.hom =
          Spec.map (CommRingCat.ofHom P.completionIntegersEmbedding.toRingHom) ≫ l := by
  have := P.finiteDimensional_residueField (Scheme.IsCurveOver.isFunctionField (X := X))
  have : Finite P.ResidueField := Module.finite_of_finite k
  obtain ⟨l, hl⟩ := AlgebraicGeometry.exists_lift_fromSpecFunctionField
    (Scheme.IsCurveOver.valuativeCriterion_existence k X) P
  exact ⟨l, hl, exists_comp_hom_eq_completionIntegers P l hJ h⟩

/-- **Torsors over a curve over a finite field are trivial at every place.** In the situation of
`exists_comp_hom_eq_completionIntegers_functionField`, the composite `Spec F̂_P ⟶ Spec F ⟶ X` lifts
to `Y`. -/
theorem exists_comp_hom_eq_completion_functionField {G : Grp (Over X)} [Smooth G.X.hom]
    [∀ x : X, ConnectedSpace (G.X.hom.fiber x)] {Y : Over X} [ModObj G.X Y]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over X).IsTorsor G Y) (P : Place k X.functionField) :
    ∃ s : Spec (.of P.Completion) ⟶ Y.left,
      s ≫ Y.hom = Spec.map (CommRingCat.ofHom P.completionEmbedding.toRingHom) ≫
        AlgebraicGeometry.Scheme.fromSpecFunctionField X := by
  obtain ⟨l, hl, hs⟩ := exists_comp_hom_eq_completionIntegers_functionField k hJ h P
  exact hl ▸ exists_comp_hom_eq_completion_of_completionIntegers P hs

end Curve

section LocallyTrivial

variable {S : Scheme.{u}} (G : Grp (Over S)) (k : Type u) {F : Type u} [Field k] [Field F]
  [Algebra k F] (g : Spec (.of F) ⟶ S)

variable {k} in
/-- The morphism `Spec F̂_P ⟶ Spec F` for a place `P` of `F`, as a morphism over `S`, where `Spec F`
lies over `S` by `g`. -/
noncomputable def completionOverHom (P : Place k F) :
    Over.mk (Spec.map (CommRingCat.ofHom P.completionEmbedding.toRingHom) ≫ g) ⟶ Over.mk g :=
  Over.homMk (Spec.map (CommRingCat.ofHom P.completionEmbedding.toRingHom))

variable {k} in
@[simp]
lemma completionOverHom_left (P : Place k F) :
    (completionOverHom g P).left =
      Spec.map (CommRingCat.ofHom P.completionEmbedding.toRingHom) :=
  (rfl)

/-- **The everywhere locally trivial classes**, usually written `ker¹(F, G)`: the classes in
`H¹(F, G)` that become trivial in `H¹(F̂_P, G)` for every place `P` of `F` over `k`. Here `G` is a
group scheme over `S`, the point `g : Spec F ⟶ S` is fixed, and cohomology is that of the sheaf of
points of `G` on slices of the big fppf site of `S`. -/
def locallyTrivialClasses : Set (Sheaf.NonabelianH1
    (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over (Over.mk g))) :=
  {c | ∀ P : Place k F, Sheaf.NonabelianH1.restrict ((Scheme.fppfTopology.over S).over _)
    (Over.map (completionOverHom g P)) c = 1}

variable {G k g} in
/-- A class is everywhere locally trivial if and only if its restriction to every completion is
trivial. -/
@[simp]
lemma mem_locallyTrivialClasses_iff {c : Sheaf.NonabelianH1
    (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over (Over.mk g))} :
    c ∈ locallyTrivialClasses G k g ↔ ∀ P : Place k F,
      Sheaf.NonabelianH1.restrict ((Scheme.fppfTopology.over S).over _)
        (Over.map (completionOverHom g P)) c = 1 :=
  .rfl

/-- The trivial class is everywhere locally trivial. -/
-- High priority, so that `simp` applies this before `mem_locallyTrivialClasses_iff` unfolds the
-- membership.
@[simp high]
lemma one_mem_locallyTrivialClasses : 1 ∈ locallyTrivialClasses.{w} G k g :=
  fun _ ↦ Sheaf.NonabelianH1.restrict_one _ _

variable {k g} in
/-- For `G` affine, the class of a torsor over `F` is everywhere locally trivial if and only if the
torsor has a point over every completion of `F`. -/
theorem torsorClass_mem_locallyTrivialClasses_iff [IsAffineHom G.X.hom]
    (E : (torsorPseudofunctor G).obj (.mk (op (Over.mk g)))) :
    torsorPseudofunctor.torsorClass G E ∈ locallyTrivialClasses G k g ↔
      ∀ P : Place k F, ∃ s : Spec (.of P.Completion) ⟶ E.obj.X.left,
        s ≫ E.obj.X.hom = Spec.map (CommRingCat.ofHom P.completionEmbedding.toRingHom) :=
  -- The scheme morphism underlying `completionOverHom g P` is `Spec F̂_P ⟶ Spec F` by definition
  -- (`completionOverHom_left`).
  mem_locallyTrivialClasses_iff.trans <| forall_congr' fun P ↦
    torsorPseudofunctor.restrict_torsorClass_eq_one_iff_exists_lift G (completionOverHom g P) E

/-- **The generic fibre of a torsor over a curve is everywhere locally trivial.** Let `X` be a curve
over a finite field `k` with function field `F`, let `f : X ⟶ S` be a morphism, for instance the
identity, and let `G` be a smooth affine group scheme over `S` whose fibres over the image of `f`
are connected. Restriction to the generic point maps `H¹(X, G)` into `ker¹(F, G)`. -/
theorem restrict_mem_locallyTrivialClasses [Finite k] [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k] (f : X ⟶ S)
    [∀ x : X, ConnectedSpace (G.X.hom.fiber (f x))]
    (c : Sheaf.NonabelianH1
      (((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G).over (Over.mk f))) :
    Sheaf.NonabelianH1.restrict ((Scheme.fppfTopology.over S).over _)
        (Over.map (Over.homMk (AlgebraicGeometry.Scheme.fromSpecFunctionField X) :
          Over.mk (AlgebraicGeometry.Scheme.fromSpecFunctionField X ≫ f) ⟶ Over.mk f)) c ∈
      locallyTrivialClasses G k (AlgebraicGeometry.Scheme.fromSpecFunctionField X ≫ f) := by
  refine mem_locallyTrivialClasses_iff.2 fun P ↦ ?_
  obtain ⟨E, rfl⟩ := torsorPseudofunctor.torsorClass_surjective G _ c
  -- `E` is a torsor under the base change `G'` of `G` to `X`. The scheme underlying `G'` is by
  -- definition the pullback of `G ⟶ S` along `f`, so it is again smooth with connected fibres.
  let G' := (Over.pullback f).mapGrp.obj G
  have : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom f))
  have (x : X) : ConnectedSpace (G'.X.hom.fiber x) :=
    connectedSpace_fiber_pullback_snd_of_section (Over.w η[G.X]) f x
  -- The sheaf of points on the slice over `Spec F` is the restriction of that on the slice over `X`
  -- by definition, so that restriction in two steps is restriction along the composite.
  let a : Over.mk (AlgebraicGeometry.Scheme.fromSpecFunctionField X ≫ f) ⟶ Over.mk f :=
    Over.homMk (AlgebraicGeometry.Scheme.fromSpecFunctionField X)
  obtain ⟨s, hs⟩ := exists_comp_hom_eq_completion_functionField (X := X) (G := G') k
    Scheme.fppfTopology_le_fpqcTopology E.property P
  -- The scheme morphism underlying `completionOverHom _ P ≫ a` is by definition the composite
  -- `Spec F̂_P ⟶ Spec F ⟶ X` in `hs` (`Over.comp_left`, `completionOverHom_left`).
  exact (Sheaf.NonabelianH1.restrict_overMap_restrict_overMap (Scheme.fppfTopology.over S)
    ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G) a (completionOverHom _ P) _).trans
      ((torsorPseudofunctor.restrict_torsorClass_eq_one_iff_exists_lift G
        (completionOverHom _ P ≫ a) E).2 ⟨s, hs⟩)

end LocallyTrivial

end TauCeti.GroupScheme
