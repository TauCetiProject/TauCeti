/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.Criterion
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
import TauCeti.AlgebraicGeometry.Limits.Affine.Integral
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ContractedCurve
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Numerical triviality and nefness under field extension

On a separated scheme locally of finite type over a field, nefness can be tested
by asking whether every proper scheme on which the inverse class becomes ample is finite
over the field. A curve of negative degree is itself a counterexample. In particular a proper
scheme carrying a class that is both ample and numerically trivial is finite over the field
(`NumericallyTrivial.isFinite_of_isAmple`). The test behaves well under extension of the
ground field even when a test curve becomes reducible or nonreduced.

For ascent, spread a proper test scheme, its map to the ambient scheme and ampleness of
the inverse class out to a finitely generated subalgebra. A nonfinite proper morphism
contracts a curve over a closed point. That curve is proper over the original field, so
nefness rules it out. Applying the result to both a class and its inverse gives invariance
of numerical triviality. The induced map `numericalPullback` on integral
numerical classes respects field towers and is injective for cartesian squares.
On the fibres of a proper morphism this gives
tests for relative numerical triviality and nefness after base change, and compares the fibre at a
field-valued point of the base with the fibre at its image
(`CategoryTheory.IsPullback.isNef_pullback_iff_isNef_pullback_fiberι`).

The proof uses the curve ampleness criterion (`isAmple_of_eulerDegree_pos` and
`IsAmple.intersectionNumber_pos`, Stacks Project, §33.44) and the limit theorems
`IsLimit.exists_isPullback_of_isProper`,
`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`
and `IsLimit.exists_isAmple_pullback`. The limit of the models uses
`IsLimit.pullbackOverOfIsPullback`, shared with `TauCeti.AlgebraicGeometry.Limits.Descent`.
The residue-field comparison follows
`isAmple_pullback_fiberι_iff_of_isPullback` in `LineBundle.RelativelyAmple.AmpleLocus`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}} {x : X ⟶ Spec (.of k)}
  {a : LineBundleClass X}

/-- If the inverse of a nef class pulls back to an ample class on a proper family over a
finite type base, the family is finite over that base. -/
theorem IsNef.isFinite_of_isAmple_pullback_inv [IsSeparated x] [LocallyOfFiniteType x]
    (ha : IsNef k x a) {T S : Scheme.{u}} [CompactSpace S] (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (p : T ⟶ S) [IsProper p] (g : T ⟶ X) (hg : g ≫ x = p ≫ s)
    (h : (LineBundleClass.pullback g a⁻¹).IsAmple) : IsFinite p := by
  by_contra hp
  obtain ⟨z, hz, C, i, hi, hC, hdim⟩ := p.exists_curve_in_fiber_of_not_isFinite hp
  have : IsClosedImmersion (p.fiberι z) := p.isClosedImmersion_fiberι hz
  -- The residue field of the closed point is finite over the ground field.
  have := isClosed_singleton_iff_isClosedImmersion.mp hz
  have : IsFinite (S.fromSpecResidueField z ≫ s) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let j := i ≫ p.fiberι z
  let : C.Over (Spec (.of k)) := ⟨(j ≫ g) ≫ x⟩
  have : IsProper (C ↘ Spec (.of k)) := by
    -- Expand the chosen structure map to factor it through the residue field.
    change IsProper (((i ≫ p.fiberι z) ≫ g) ≫ x)
    rw [Category.assoc, hg, Category.assoc, ← Category.assoc (p.fiberι z), p.fiber_fac,
      Category.assoc]
    infer_instance
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨hC, inferInstance, hdim⟩
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have hpos := h.intersectionNumber_pos (k := k) j hdim
  rw [intersectionNumber_pullback, intersectionNumber_inv_of_isIntegral] at hpos
  exact (not_lt_of_ge (ha.intersectionNumber_nonneg_of_isCurveOver (j ≫ g) rfl))
    (neg_pos.mp hpos)

/-- A proper scheme over a field carrying a class that is both numerically trivial and ample is
finite over the field: a curve in it would have positive degree. -/
theorem NumericallyTrivial.isFinite_of_isAmple [IsProper x] (ha : NumericallyTrivial k x a)
    (h : a.IsAmple) : IsFinite x := by
  refine ha.inv.isNef.isFinite_of_isAmple_pullback_inv (𝟙 _) x (𝟙 X) (by simp) ?_
  rwa [inv_inv, pullback_id]

/-- A class is nef if all proper test schemes on which its inverse is ample are finite
over the ground field. A negative degree integral curve would violate this condition. -/
theorem isNef_of_isFinite_of_isAmple_pullback_inv
    (h : ∀ {T : Scheme.{u}} (p : T ⟶ Spec (.of k)) [IsProper p] (g : T ⟶ X),
      g ≫ x = p → (pullback g a⁻¹).IsAmple → IsFinite p) : IsNef k x a := by
  refine (isNef_iff k x a).mpr fun C _ _ _ i _ hi hdim ↦ ?_
  by_contra! hneg
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdim⟩
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have hamp : (pullback i a⁻¹).IsAmple := by
    apply isAmple_of_eulerDegree_pos k
    rw [← intersectionNumber_def, intersectionNumber_inv_of_isIntegral]
    exact neg_pos.mpr hneg
  have := h _ i hi.symm hamp
  have hzero := (relativeDimensionLE_iff_of_field (d := 0) (C ↘ Spec (.of k))).mp inferInstance
  rw [hdim] at hzero
  exact absurd hzero (by decide)

/- Over a limit of compact finite type bases, a proper finitely presented family
with ample inverse pullback is finite. The map to X and ampleness can descend at
different stages. -/
private theorem isFinite_of_isAmple_pullback_inv_of_limit
    [IsSeparated x] [LocallyOfFiniteType x] (ha : IsNef k x a)
    {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) {T : Scheme.{u}} (q : T ⟶ c.pt) [IsProper q]
    [LocallyOfFinitePresentation q]
    (s : D ⟶ (Functor.const _).obj (Spec (.of k))) (hs : ∀ j, LocallyOfFiniteType (s.app j))
    (g : T ⟶ X) (hg : ∀ j, q ≫ c.π.app j ≫ s.app j = g ≫ x)
    (h : (pullback g a⁻¹).IsAmple) : IsFinite q := by
  obtain ⟨i, Z, p, hp, _, b, sq⟩ := hc.exists_isPullback_of_isProper
    (Classical.choice IsCofiltered.nonempty) q
  -- Work over the stages mapping to i, with the given test scheme as the limit.
  let E := D.pullbackOver p
  let d := c.pullbackOverOfIsPullback sq
  have hd := hc.pullbackOverOfIsPullback sq
  let t : E ⟶ (Functor.const _).obj (Spec (.of k)) :=
    { app j := pullback.fst (D.map j.hom) p ≫ s.app j.left
      naturality j l f := by
        simp only [E, Functor.pullbackOver_map_fst_assoc, s.naturality, Functor.const_obj_map,
          Functor.const_obj_obj, Category.comp_id] }
  have : LocallyOfFinitePresentation x :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨j, u, hu, hu'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    E t x d hd g (by
      ext l
      exact ((c.isPullback_pullbackOverOfIsPullback_π_app sq l).w_assoc
        (s.app l.left)).trans (hg l.left))
  rw [← hu, ← pullback_comp] at h
  obtain ⟨l, f, hf⟩ := hd.exists_isAmple_pullback h
  rw [pullback_comp] at hf
  -- At stage l the closed-fibre argument applies. Finiteness persists up to the limit.
  have hfin : IsFinite (pullback.fst (D.map l.hom) p) := by
    have := hs l.left
    apply ha.isFinite_of_isAmple_pullback_inv (s.app l.left) _ (E.map f ≫ u) _ hf
    simp only [Category.assoc, hu', t.naturality, Functor.const_obj_map,
      Functor.const_obj_obj, Category.comp_id]
    rfl
  exact MorphismProperty.of_isPullback (c.isPullback_pullbackOverOfIsPullback_π_app sq l) hfin

variable [Algebra k K] {π : Y ⟶ X} {y : Y ⟶ Spec (.of K)}

/-- Pullback of a nef class along a morphism over a field extension is nef.
The target need only be separated and locally of finite type over the original field. -/
theorem IsNef.pullback_of_comp_eq [IsSeparated x] [LocallyOfFiniteType x] (ha : IsNef k x a)
    (hπ : π ≫ x = y ≫ Spec.algebraMap k K) : IsNef K y (LineBundleClass.pullback π a) := by
  classical
  apply isNef_of_isFinite_of_isAmple_pullback_inv
  intro T q hq g hg h
  rw [← pullback_inv, pullback_comp] at h
  have hfp : LocallyOfFinitePresentation q :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let c := CommRingCat.specAdjoinFinsetCone (.of k) K
  have hc : IsLimit c := CommRingCat.isLimitSpecAdjoinFinsetCone (.of k) K
  have hAff {i j : (Finset K)ᵒᵖ} (f : i ⟶ j) :=
    CommRingCat.isAffineHom_specAdjoinFinsetDiagram_map (.of k) K f
  have hComp := CommRingCat.compactSpace_specAdjoinFinsetDiagram_obj (.of k) K
  have hQS := CommRingCat.quasiSeparatedSpace_specAdjoinFinsetDiagram_obj (.of k) K
  -- Supply the two instances at the cone point, whose definition reduces to Spec K.
  have : IsProper (Y := c.pt) q := hq
  have : LocallyOfFinitePresentation (Y := c.pt) q := hfp
  refine isFinite_of_isAmple_pullback_inv_of_limit ha hc q
    (CommRingCat.specAdjoinFinsetDiagramToSpec (.of k) K) ?_ (g ≫ π) ?_ h
  · intro j
    rw [CommRingCat.specAdjoinFinsetDiagramToSpec_app]
    exact LocallyOfFiniteType.Spec_algebraMap_iff.mpr
      ((Subalgebra.fg_iff_finiteType _).mp ⟨j.unop, rfl⟩)
  · intro j
    exact (congrArg (q ≫ ·) (CommRingCat.specAdjoinFinsetCone_fac (.of k) K j)).trans
      (by rw [Category.assoc, hπ, ← Category.assoc, hg])

/-- Nefness is invariant under arbitrary extension of the ground field. -/
theorem isNef_pullback_iff_of_isPullback [IsSeparated x] [LocallyOfFiniteType x]
    (sq : IsPullback π y x (Spec.algebraMap k K)) :
    IsNef K y (pullback π a) ↔ IsNef k x a := by
  refine ⟨fun ha ↦ isNef_of_isFinite_of_isAmple_pullback_inv ?_,
    fun ha ↦ ha.pullback_of_comp_eq sq.w⟩
  intro T p hp g hg h
  have : IsSeparated y := MorphismProperty.of_isPullback sq inferInstance
  have : LocallyOfFiniteType y := MorphismProperty.of_isPullback sq inferInstance
  let r := Spec.algebraMap k K
  let b := pullback.fst p r
  let q := pullback.snd p r
  have hw : (b ≫ g) ≫ x = q ≫ r := by rw [Category.assoc, hg]; exact pullback.condition
  let u := sq.lift (b ≫ g) q hw
  have hu : u ≫ π = b ≫ g := sq.lift_fst _ _ _
  have hu' : u ≫ y = q ≫ 𝟙 _ := by rw [Category.comp_id]; exact sq.lift_snd _ _ _
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @IsFinite) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := r)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  apply ha.isFinite_of_isAmple_pullback_inv (𝟙 _) q u hu'
  rw [← pullback_inv, pullback_comp, hu, ← pullback_comp]
  have : IsAffineHom r := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom b := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p r).flip this
  exact h.pullback b

/-- A numerically trivial class on a separated scheme locally of finite type over a field
pulls back to a numerically trivial class on a proper scheme over any extension field. -/
theorem NumericallyTrivial.pullback_of_comp_eq [IsSeparated x] [LocallyOfFiniteType x] [IsProper y]
    (ha : NumericallyTrivial k x a) (hπ : π ≫ x = y ≫ Spec.algebraMap k K) :
    NumericallyTrivial K y (LineBundleClass.pullback π a) := by
  rw [numericallyTrivial_iff_isNef_and_isNef_inv, ← pullback_inv]
  have hinv : IsNef k x a⁻¹ := by
    refine (isNef_iff k x _).mpr fun C _ _ _ i _ hi hC ↦ ?_
    have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).2 hC.le
    rw [intersectionNumber_inv_of_isIntegral, ha.intersectionNumber_eq_zero i hi hC, neg_zero]
  exact ⟨ha.isNef.pullback_of_comp_eq hπ, hinv.pullback_of_comp_eq hπ⟩

/-- **Numerical triviality is invariant under extension of the ground field** for every
proper scheme, including those with nonreduced or reducible geometric fibres. -/
theorem numericallyTrivial_pullback_iff_of_isPullback [IsProper x]
    (sq : IsPullback π y x (Spec.algebraMap k K)) :
    NumericallyTrivial K y (pullback π a) ↔ NumericallyTrivial k x a := by
  have : IsProper y := MorphismProperty.of_isPullback sq inferInstance
  rw [numericallyTrivial_iff_isNef_and_isNef_inv, ← pullback_inv,
    isNef_pullback_iff_of_isPullback sq, isNef_pullback_iff_of_isPullback sq,
    numericallyTrivial_iff_isNef_and_isNef_inv]

section NumericalClasses

variable [IsProper x] [IsProper y]

/-- Pullback of integral numerical classes along a morphism over a field extension. -/
noncomputable def numericalPullback (sq : CommSq π y x (Spec.algebraMap k K)) :
    LineBundleClass X ⧸ numericallyTrivialClasses k x →*
      LineBundleClass Y ⧸ numericallyTrivialClasses K y :=
  QuotientGroup.map _ _ (pullbackHom π) fun _ ha ↦ by
    rw [Subgroup.mem_comap, pullbackHom_apply, mem_numericallyTrivialClasses]
    exact (mem_numericallyTrivialClasses.mp ha).pullback_of_comp_eq sq.w

/-- The numerical class of a line bundle extends to the class of its pullback. -/
@[simp]
theorem numericalPullback_mk (sq : CommSq π y x (Spec.algebraMap k K))
    (a : LineBundleClass X) :
    numericalPullback sq a =
      (pullback π a : LineBundleClass Y ⧸ numericallyTrivialClasses K y) := by
  rw [numericalPullback, QuotientGroup.map_mk, pullbackHom_apply]

/-- For a cartesian square the map on integral numerical classes is injective. -/
theorem numericalPullback_injective (sq : IsPullback π y x (Spec.algebraMap k K)) :
    Function.Injective (numericalPullback sq.toCommSq) := by
  refine (QuotientGroup.map_injective_iff _ _ _ _).mpr fun a ha ↦ ?_
  rw [Subgroup.mem_comap, pullbackHom_apply, mem_numericallyTrivialClasses,
    numericallyTrivial_pullback_iff_of_isPullback sq] at ha
  exact mem_numericallyTrivialClasses.mpr ha

variable (x) in
/-- The identity square induces the identity on numerical classes. -/
@[simp]
theorem numericalPullback_id :
    numericalPullback (π := 𝟙 X) (y := x) (x := x)
      ⟨by simp [Spec.algebraMap]⟩ = MonoidHom.id _ := by
  ext a
  simp [pullback_id]

/-- Pullback of numerical classes is functorial in towers of field extensions. -/
theorem numericalPullback_comp {F : Type u} [Field F] [Algebra K F] [Algebra k F]
    [IsScalarTower k K F] {Z : Scheme.{u}} {z : Z ⟶ Spec (.of F)} [IsProper z] {ρ : Z ⟶ Y}
    (sq : CommSq π y x (Spec.algebraMap k K))
    (sq' : CommSq ρ z y (Spec.algebraMap K F)) :
    numericalPullback (π := ρ ≫ π) (y := z) (x := x)
        (by simpa only [Spec.algebraMap_comp_algebraMap] using sq'.horiz_comp sq) =
      (numericalPullback sq').comp (numericalPullback sq) := by
  ext a
  simp

end NumericalClasses

section Relative

variable {S S' : Scheme.{u}} {f : X ⟶ S} {f' : Y ⟶ S'} {g : S' ⟶ S}

/-- The nefness test on a fibre after base change is equivalent to the test on the fibre
over its image, even when the residue field extension is transcendental. -/
theorem isNef_pullback_fiberι_iff_of_isPullback [IsSeparated f] [LocallyOfFiniteType f]
    (sq : IsPullback π f' f g) (s' : S') :
    IsNef (S'.residueField s') (f'.fiberToSpecResidueField s')
        (pullback (f'.fiberι s') (pullback π a)) ↔
      IsNef (S.residueField (g s')) (f.fiberToSpecResidueField (g s'))
        (pullback (f.fiberι (g s')) a) := by
  let _ : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  rw [pullback_comp, ← sq.toCommSq.fiberBaseChangeMap_comp_fiberι s', ← pullback_comp]
  exact isNef_pullback_iff_of_isPullback (k := S.residueField (g s')) (K := S'.residueField s')
    (sq.isPullback_fiberBaseChangeMap s')

/-- Numerical triviality on a single fibre is invariant under base change to the residue
field of a point above it. -/
theorem numericallyTrivial_pullback_fiberι_iff_of_isPullback [IsProper f]
    (sq : IsPullback π f' f g) (s' : S') :
    NumericallyTrivial (S'.residueField s') (f'.fiberToSpecResidueField s')
        (pullback (f'.fiberι s') (pullback π a)) ↔
      NumericallyTrivial (S.residueField (g s')) (f.fiberToSpecResidueField (g s'))
        (pullback (f.fiberι (g s')) a) := by
  have : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
  rw [numericallyTrivial_iff_isNef_and_isNef_inv, ← pullback_inv, ← pullback_inv,
    isNef_pullback_fiberι_iff_of_isPullback sq, isNef_pullback_fiberι_iff_of_isPullback sq,
    numericallyTrivial_iff_isNef_and_isNef_inv, pullback_inv]

/-- Pullback along a morphism of families preserves relative nefness. -/
theorem IsRelNef.pullback_of_commSq [IsSeparated f] [LocallyOfFiniteType f] (ha : IsRelNef f a)
    (sq : CommSq π f' f g) : IsRelNef f' (LineBundleClass.pullback π a) := by
  refine (isRelNef_iff _ _).mpr fun s' ↦ ?_
  let _ : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  rw [pullback_comp, ← sq.fiberBaseChangeMap_comp_fiberι s', ← pullback_comp]
  exact ((isRelNef_iff _ _).mp ha (g s')).pullback_of_comp_eq
    (sq.fiberBaseChangeMap_comp_fiberToSpecResidueField s')

/-- Surjective base change detects relative nefness. -/
theorem isRelNef_pullback_iff_of_isPullback [IsSeparated f] [LocallyOfFiniteType f]
    [Surjective g] (sq : IsPullback π f' f g) : IsRelNef f' (pullback π a) ↔ IsRelNef f a := by
  rw [isRelNef_iff, isRelNef_iff f, g.surjective.forall]
  exact forall_congr' (isNef_pullback_fiberι_iff_of_isPullback sq)

/-- Pullback along a morphism of proper families preserves relative numerical triviality. -/
theorem RelNumericallyTrivial.pullback_of_commSq [IsProper f] [IsProper f']
    (ha : RelNumericallyTrivial f a) (sq : CommSq π f' f g) :
    RelNumericallyTrivial f' (LineBundleClass.pullback π a) := by
  rw [relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv] at ha ⊢
  rw [← pullback_inv]
  exact ⟨ha.1.pullback_of_commSq sq, ha.2.pullback_of_commSq sq⟩

/-- Surjective base change detects relative numerical triviality. -/
theorem relNumericallyTrivial_pullback_iff_of_isPullback [IsProper f] [Surjective g]
    (sq : IsPullback π f' f g) : RelNumericallyTrivial f' (pullback π a) ↔
      RelNumericallyTrivial f a := by
  rw [relNumericallyTrivial_iff, relNumericallyTrivial_iff f, g.surjective.forall]
  exact forall_congr' (numericallyTrivial_pullback_fiberι_iff_of_isPullback sq)

variable (Ω : S → Type u) [∀ s, Field (Ω s)] [∀ s, Algebra (S.residueField s) (Ω s)]

/-- Relative nefness may be tested after choosing one extension of each residue field,
for instance an algebraic closure at each point. -/
theorem isRelNef_iff_forall_isNef_fiber_baseChange [IsSeparated f] [LocallyOfFiniteType f] :
    IsRelNef f a ↔ ∀ s : S,
      let r := Spec.algebraMap (S.residueField s) (Ω s)
      let p := f.fiberToSpecResidueField s
      IsNef (Ω s) (pullback.snd p r) (pullback (pullback.fst p r ≫ f.fiberι s) a) := by
  rw [isRelNef_iff]
  refine forall_congr' fun s ↦ ?_
  dsimp only
  rw [← pullback_comp, isNef_pullback_iff_of_isPullback (.of_hasPullback _ _)]

/-- Relative numerical triviality may be tested on geometric fibres, or more generally
on the fibres over any chosen extensions of the residue fields. -/
theorem relNumericallyTrivial_iff_forall_numericallyTrivial_fiber_baseChange [IsProper f] :
    RelNumericallyTrivial f a ↔ ∀ s : S,
      let r := Spec.algebraMap (S.residueField s) (Ω s)
      let p := f.fiberToSpecResidueField s
      NumericallyTrivial (Ω s) (pullback.snd p r) (pullback (pullback.fst p r ≫ f.fiberι s) a) := by
  rw [relNumericallyTrivial_iff]
  refine forall_congr' fun s ↦ ?_
  dsimp only
  rw [← pullback_comp, numericallyTrivial_pullback_iff_of_isPullback (.of_hasPullback _ _)]

end Relative

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace CategoryTheory.IsPullback

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {K : Type u} [Field K] {X Y S : Scheme.{u}} {f : X ⟶ S} {π : Y ⟶ X}
  {y : Y ⟶ Spec (.of K)} {u : Spec (.of K) ⟶ S} {s : S} {a : LineBundleClass X}

/-- **Nefness at a field-valued point.** Let `Y` be the base change of `f : X ⟶ S` along a point
`u : Spec K ⟶ S` with values in a field and with image `s`, and suppose that the fibre of `f` over
`s` is separated and locally of finite type over `κ(s)`, for instance that `f` is separated and
locally of finite type. A class on `X` is nef on `Y` exactly when it is nef on the fibre of `f`
over `s`. -/
theorem isNef_pullback_iff_isNef_pullback_fiberι [IsSeparated (f.fiberToSpecResidueField s)]
    [LocallyOfFiniteType (f.fiberToSpecResidueField s)] (sq : IsPullback π y f u)
    (hs : u (IsLocalRing.closedPoint K) = s) :
    IsNef K y (a.pullback π) ↔
      IsNef (S.residueField s) (f.fiberToSpecResidueField s) (a.pullback (f.fiberι s)) := by
  subst hs
  obtain ⟨l, rfl, hl⟩ := sq.exists_isPullback_fiberToSpecResidueField
  let _ : Algebra (S.residueField (u (IsLocalRing.closedPoint K))) K :=
    (S.descResidueField (Scheme.stalkClosedPointTo u)).hom.toAlgebra
  rw [← pullback_comp]
  exact isNef_pullback_iff_of_isPullback
    (k := S.residueField (u (IsLocalRing.closedPoint K))) hl

/-- **Numerical triviality at a field-valued point.** Let `Y` be the base change of `f : X ⟶ S`
along a point `u : Spec K ⟶ S` with values in a field and with image `s`, and suppose that the fibre
of `f` over `s` is proper over `κ(s)`, for instance that `f` is proper. A class on `X` is
numerically trivial on `Y` exactly when it is numerically trivial on the fibre of `f` over `s`. -/
theorem numericallyTrivial_pullback_iff_numericallyTrivial_pullback_fiberι
    [IsProper (f.fiberToSpecResidueField s)] (sq : IsPullback π y f u)
    (hs : u (IsLocalRing.closedPoint K) = s) :
    NumericallyTrivial K y (a.pullback π) ↔
      NumericallyTrivial (S.residueField s) (f.fiberToSpecResidueField s)
        (a.pullback (f.fiberι s)) := by
  have : IsProper y := by
    subst hs
    obtain ⟨_, -, hl⟩ := sq.exists_isPullback_fiberToSpecResidueField
    exact MorphismProperty.of_isPullback hl inferInstance
  rw [numericallyTrivial_iff_isNef_and_isNef_inv, numericallyTrivial_iff_isNef_and_isNef_inv,
    ← pullback_inv, ← pullback_inv, sq.isNef_pullback_iff_isNef_pullback_fiberι hs,
    sq.isNef_pullback_iff_isNef_pullback_fiberι hs]

end CategoryTheory.IsPullback
