/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Rigidity.Fiber
import TauCeti.AlgebraicGeometry.AbelianScheme.GlobalSections
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.CategoryTheory.Comma.Over

/-!
# Fibrewise rigidity of homomorphisms of abelian schemes

The points where two homomorphisms agree on the residue fibre form a clopen set. Two homomorphisms
agree if they agree on one fibre in each connected component of the base. In particular, over a
connected base restriction to any field-valued fibre is injective. The base need not be reduced:
the proof uses that the structure morphism `π : A ⟶ S` satisfies `𝒪_S ≅ π_*𝒪_A`
(`AbelianScheme.isIso_app`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S : Scheme.{u}} {A B : AbelianScheme S}

private theorem baseChange_map_eq_iff_fiberι_comp_eq (f g : A ⟶ B) (s : S) :
    (baseChangeFunctor (S.fromSpecResidueField s)).map f =
      (baseChangeFunctor (S.fromSpecResidueField s)).map g ↔
    A.toOver.hom.fiberι s ≫ (toOverHom f).left = A.toOver.hom.fiberι s ≫ (toOverHom g).left := by
  let p := S.fromSpecResidueField s
  let m (h : A ⟶ B) := (Over.pullback p).map (toOverHom h)
  have hfst (h : A ⟶ B) :
      (m h).left ≫ B.toOver.hom.fiberι s = A.toOver.hom.fiberι s ≫ (toOverHom h).left :=
    (Over.isPullback_pullback_map_left p (toOverHom h)).w
  constructor
  · intro h
    rw [← hfst f, ← hfst g]
    exact congrArg (fun k ↦ (toOverHom k).left ≫ B.toOver.hom.fiberι s) h
  · intro h
    apply hom_ext
    simp only [toOverHom_baseChangeFunctor_map]
    apply pullback.hom_ext
    · exact (hfst f).trans (h.trans (hfst g).symm)
    · exact (Over.w (m f)).trans (Over.w (m g)).symm

private theorem fiberι_comp_div_eq_section_iff (f g : A ⟶ B) (s : S) :
    A.toOver.hom.fiberι s ≫ (toOverHom f / toOverHom g).left =
      A.toOver.hom.fiberι s ≫ A.toOver.hom ≫ η[B.toOver].left ↔
    (baseChangeFunctor (S.fromSpecResidueField s)).map f =
      (baseChangeFunctor (S.fromSpecResidueField s)).map g := by
  let W := Over.mk (A.toOver.hom.fiberι s ≫ A.toOver.hom)
  let i : W ⟶ A.toOver := Over.homMk (A.toOver.hom.fiberι s)
  have hone : (1 : W ⟶ B.toOver).left =
      A.toOver.hom.fiberι s ≫ A.toOver.hom ≫ η[B.toOver].left := by
    simp [W, Hom.one_def]
  have hleft (k : A.toOver ⟶ B.toOver) :
      (i ≫ k).left = A.toOver.hom.fiberι s ≫ k.left := by
    simp only [Over.comp_left, i, Over.homMk_left]
  rw [baseChange_map_eq_iff_fiberι_comp_eq, ← hone, ← hleft, ← hleft, ← hleft]
  have h : (i ≫ (toOverHom f / toOverHom g) = 1) ↔ i ≫ toOverHom f = i ≫ toOverHom g := by
    rw [GrpObj.comp_div, div_eq_one]
  exact ⟨fun he ↦ congrArg Over.Hom.left (h.mp (Over.OverMorphism.ext he)),
    fun he ↦ congrArg Over.Hom.left (h.mpr (Over.OverMorphism.ext he))⟩

private theorem one_comp_toOverHom_div (f g : A ⟶ B) :
    η[A.toOver] ≫ (toOverHom f / toOverHom g) = η[B.toOver] := by
  simp only [GrpObj.comp_div, one_hom, div_self', Hom.one_def, toUnit_unit, Category.id_comp]

private theorem eq_of_toOverHom_div_eq {f g : A ⟶ B}
    (h : toOverHom f / toOverHom g = toUnit A.toOver ≫ η[B.toOver]) : f = g :=
  toOverHom_injective (div_eq_one.mp (by simpa only [Hom.one_def] using h))

/-- The locus on which two homomorphisms of abelian schemes agree on the residue fibre is
open and closed, over any base. -/
theorem isClopen_setOf_baseChange_eq (f g : A ⟶ B) :
    IsClopen {s : S | (baseChangeFunctor (S.fromSpecResidueField s)).map f =
      (baseChangeFunctor (S.fromSpecResidueField s)).map g} := by
  simpa only [fiberι_comp_div_eq_section_iff] using
    Over.isClopen_setOf_fiber_eq_section A.toOver.hom.isOpenMap
      (toOverHom f / toOverHom g) η[A.toOver] η[B.toOver] (one_comp_toOverHom_div f g)

/-- Two homomorphisms of abelian schemes agree if they agree on one residue fibre in each connected
component of the base. -/
theorem eq_of_baseChange_eq_on_connectedComponents (f g : A ⟶ B)
    (h : ∀ s : S, ∃ t ∈ connectedComponent s,
      (baseChangeFunctor (S.fromSpecResidueField t)).map f =
        (baseChangeFunctor (S.fromSpecResidueField t)).map g) : f = g :=
  eq_of_toOverHom_div_eq (Over.eq_comp_section_of_fiber_eq_on_connectedComponents_of_isIso_app
    (fun V ↦ A.isIso_app V) A.toOver.hom.isOpenMap (toOverHom f / toOverHom g) η[A.toOver]
    η[B.toOver] (one_comp_toOverHom_div f g)
    (by simpa only [fiberι_comp_div_eq_section_iff] using h))

/-- Over a preconnected base, restriction to a residue fibre is injective on
homomorphisms of abelian schemes. -/
theorem injective_baseChange_map_residueField [PreconnectedSpace S] (s : S) :
    Function.Injective ((baseChangeFunctor (S.fromSpecResidueField s)).map :
      (A ⟶ B) → _) :=
  fun f g h ↦ eq_of_baseChange_eq_on_connectedComponents f g fun t ↦
    ⟨s, by simp [PreconnectedSpace.connectedComponent_eq_univ], h⟩

/-- Two homomorphisms of abelian schemes agree on the fibre at a field-valued point `x` of the base
if and only if they agree on the residue fibre at the image of `x`. -/
theorem baseChangeFunctor_map_eq_iff_fromSpecResidueField {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ S) (f g : A ⟶ B) :
    (baseChangeFunctor x).map f = (baseChangeFunctor x).map g ↔
      (baseChangeFunctor (S.fromSpecResidueField (x (IsLocalRing.closedPoint K)))).map f =
        (baseChangeFunctor (S.fromSpecResidueField (x (IsLocalRing.closedPoint K)))).map g := by
  have h {T : Scheme.{u}} (t : T ⟶ S) : (baseChangeFunctor t).map f = (baseChangeFunctor t).map g ↔
      (Over.pullback t).map (toOverHom f) = (Over.pullback t).map (toOverHom g) := by
    rw [← toOverHom_baseChangeFunctor_map, ← toOverHom_baseChangeFunctor_map]
    exact ⟨congrArg toOverHom, fun h ↦ toOverHom_injective h⟩
  rw [h, h]
  exact x.pullback_map_eq_iff_fromSpecResidueField _ _

/-- Over a preconnected base, restriction to a field-valued fibre is injective on
homomorphisms of abelian schemes. In particular, geometric fibres can test equality. -/
theorem injective_baseChange_map_of_field [PreconnectedSpace S]
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ S) :
    Function.Injective ((baseChangeFunctor x).map : (A ⟶ B) → _) :=
  fun _ _ h ↦ injective_baseChange_map_residueField _ <|
    (baseChangeFunctor_map_eq_iff_fromSpecResidueField x _ _).mp h

end TauCeti.AlgebraicGeometry.AbelianScheme
