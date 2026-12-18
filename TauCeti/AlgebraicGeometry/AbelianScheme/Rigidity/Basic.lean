/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Rigidity.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.CategoryTheory.Comma.Over

/-!
# Fibrewise rigidity of homomorphisms of abelian schemes

The points where two homomorphisms agree on the residue fibre form a clopen set. Over a reduced
base, the homomorphisms agree if they agree on one fibre in each connected component. In
particular, over a connected reduced base restriction to any field-valued fibre is injective.
The same conclusions hold over a base that need not be reduced when `𝒪_S ≅ π_*𝒪_A`.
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

/-- The locus on which two homomorphisms of abelian schemes agree on the residue fibre is
open and closed, over any base. -/
theorem isClopen_setOf_baseChange_eq (f g : A ⟶ B) :
    IsClopen {s : S | (baseChangeFunctor (S.fromSpecResidueField s)).map f =
      (baseChangeFunctor (S.fromSpecResidueField s)).map g} := by
  have hunit : η[A.toOver] ≫ (toOverHom f / toOverHom g) = η[B.toOver] := by
    simp only [GrpObj.comp_div, one_hom, div_self', Hom.one_def, toUnit_unit, Category.id_comp]
  simpa only [fiberι_comp_div_eq_section_iff] using
    Over.isClopen_setOf_fiber_eq_section A.toOver.hom.isOpenMap
      (toOverHom f / toOverHom g) η[A.toOver] η[B.toOver] hunit

/-- Over a reduced base, two homomorphisms of abelian schemes agree if they agree on one
residue fibre in each connected component. -/
theorem eq_of_baseChange_eq_on_connectedComponents [IsReduced S] (f g : A ⟶ B)
    (h : ∀ s : S, ∃ t ∈ connectedComponent s,
      (baseChangeFunctor (S.fromSpecResidueField t)).map f =
        (baseChangeFunctor (S.fromSpecResidueField t)).map g) : f = g := by
  have : IsReduced A.toScheme := A.toOver.hom.isReduced_of_smooth
  have hunit : η[A.toOver] ≫ (toOverHom f / toOverHom g) = η[B.toOver] := by
    simp only [GrpObj.comp_div, one_hom, div_self', Hom.one_def, toUnit_unit, Category.id_comp]
  apply toOverHom_injective
  apply div_eq_one.mp
  simpa only [Hom.one_def] using Over.eq_comp_section_of_fiber_eq_on_connectedComponents
    A.toOver.hom.isOpenMap (toOverHom f / toOverHom g) η[A.toOver] η[B.toOver] hunit (by
      simpa only [fiberι_comp_div_eq_section_iff] using h)

/-- Over a preconnected reduced base, restriction to a residue fibre is injective on
homomorphisms of abelian schemes. -/
theorem injective_baseChange_map_residueField [IsReduced S] [PreconnectedSpace S] (s : S) :
    Function.Injective ((baseChangeFunctor (S.fromSpecResidueField s)).map :
      (A ⟶ B) → _) :=
  fun f g h ↦ eq_of_baseChange_eq_on_connectedComponents f g fun t ↦
    ⟨s, by simp [PreconnectedSpace.connectedComponent_eq_univ], h⟩

/-- Two homomorphisms of abelian schemes agree if they agree on one residue fibre in each
connected component of the base, provided `𝒪_S ≅ π_*𝒪_A` over affine opens. Unlike
`eq_of_baseChange_eq_on_connectedComponents`, the base need not be reduced. -/
theorem eq_of_baseChange_eq_on_connectedComponents_of_isIso_app
    (hA : ∀ V : S.affineOpens, IsIso (A.toOver.hom.app V)) (f g : A ⟶ B)
    (h : ∀ s : S, ∃ t ∈ connectedComponent s,
      (baseChangeFunctor (S.fromSpecResidueField t)).map f =
        (baseChangeFunctor (S.fromSpecResidueField t)).map g) : f = g := by
  have hunit : η[A.toOver] ≫ (toOverHom f / toOverHom g) = η[B.toOver] := by
    simp only [GrpObj.comp_div, one_hom, div_self', Hom.one_def, toUnit_unit, Category.id_comp]
  apply toOverHom_injective
  apply div_eq_one.mp
  simpa only [Hom.one_def] using
    Over.eq_comp_section_of_fiber_eq_on_connectedComponents_of_isIso_app hA
      A.toOver.hom.isOpenMap (toOverHom f / toOverHom g) η[A.toOver] η[B.toOver] hunit (by
        simpa only [fiberι_comp_div_eq_section_iff] using h)

/-- Two homomorphisms of abelian schemes that agree after base change to a field-valued point
agree after base change to the residue field at its image. -/
private theorem baseChange_map_fromSpecResidueField_eq_of_baseChange_map_eq {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ S) {f g : A ⟶ B}
    (h : (baseChangeFunctor x).map f = (baseChangeFunctor x).map g) :
    (baseChangeFunctor (S.fromSpecResidueField (x (IsLocalRing.closedPoint K)))).map f =
      (baseChangeFunctor (S.fromSpecResidueField (x (IsLocalRing.closedPoint K)))).map g := by
  let s := x (IsLocalRing.closedPoint K)
  let q := Spec.map (S.descResidueField (S.stalkClosedPointTo x))
  have hq : q ≫ S.fromSpecResidueField s = x :=
    S.descResidueField_stalkClosedPointTo_fromSpecResidueField K x
  have : Surjective q := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have : Flat q := inferInstanceAs (Flat (Spec.map (S.descResidueField (S.stalkClosedPointTo x))))
  have : QuasiCompact q :=
    inferInstanceAs (QuasiCompact (Spec.map (S.descResidueField (S.stalkClosedPointTo x))))
  apply toOverHom_injective
  simp only [toOverHom_baseChangeFunctor_map]
  apply (Over.pullback q).map_injective
  let e := Over.pullbackComp q (S.fromSpecResidueField s)
  have h' : (Over.pullback (q ≫ S.fromSpecResidueField s)).map (toOverHom f) =
      (Over.pullback (q ≫ S.fromSpecResidueField s)).map (toOverHom g) := by
    rw [hq]
    exact (toOverHom_baseChangeFunctor_map x f).symm.trans
      ((congrArg (fun k ↦ toOverHom k) h).trans (toOverHom_baseChangeFunctor_map x g))
  apply (cancel_epi (e.hom.app A.toOver)).mp
  exact (e.hom.naturality (toOverHom f)).symm.trans
    ((congrArg (· ≫ e.hom.app B.toOver) h').trans (e.hom.naturality (toOverHom g)))

/-- Over a preconnected reduced base, restriction to a field-valued fibre is injective on
homomorphisms of abelian schemes. In particular, geometric fibres can test equality. -/
theorem injective_baseChange_map_of_field [IsReduced S] [PreconnectedSpace S]
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ S) :
    Function.Injective ((baseChangeFunctor x).map : (A ⟶ B) → _) :=
  fun _ _ h ↦ injective_baseChange_map_residueField _
    (baseChange_map_fromSpecResidueField_eq_of_baseChange_map_eq x h)

/-- Over a preconnected base, restriction to a field-valued fibre is injective on homomorphisms
of abelian schemes, provided `𝒪_S ≅ π_*𝒪_A` over affine opens. In particular, geometric fibres
can test equality. Unlike `injective_baseChange_map_of_field`, the base need not be reduced. -/
theorem injective_baseChange_map_of_field_of_isIso_app [PreconnectedSpace S]
    (hA : ∀ V : S.affineOpens, IsIso (A.toOver.hom.app V)) {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ S) :
    Function.Injective ((baseChangeFunctor x).map : (A ⟶ B) → _) :=
  fun f g h ↦ eq_of_baseChange_eq_on_connectedComponents_of_isIso_app hA f g fun _ ↦
    ⟨_, by simp [PreconnectedSpace.connectedComponent_eq_univ],
      baseChange_map_fromSpecResidueField_eq_of_baseChange_map_eq x h⟩

end TauCeti.AlgebraicGeometry.AbelianScheme
