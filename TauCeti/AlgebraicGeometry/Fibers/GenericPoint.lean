/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
import TauCeti.AlgebraicGeometry.Fibers.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.Topology.Sober

/-!
# Generic points of fibres

A point `x` of a scheme `X` is a *generic point of its fibre* under `f : X ⟶ Y`
(`AlgebraicGeometry.Scheme.Hom.IsFiberGenericPoint f x`) when it is the generic point of an
irreducible component of the fibre `f⁻¹(f x)`, as a subspace of `X`. The pullback of algebraic
cycles along `f` is supported on these points, and its local finiteness comes from there being
finitely many of them in each fibre over a Noetherian open. For a morphism over a field `k`, of
pure relative dimension `n`, between schemes locally of finite type over `k`, the closure of such
a point has dimension that of the closure of its image plus `n`
(`TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint`). These are the uses in
`TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic` and
`TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.IsFiberGenericPoint f x`: `x` is the generic point of an
  irreducible component of its fibre.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_iff_asFiber_mem_genericPoints` and
  `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_iff_forall_specializes`: the same condition
  read in the scheme-theoretic fibre, and as having no proper generization in the fibre.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_fiberToSpecResidueField_iff`: a point of the
  scheme-theoretic fibre is generic over the residue field exactly when it is generic in its fibre
  in the total space.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_of_isPreimmersion` and
  `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_comp_iff_of_isOpenImmersion`: behaviour under
  preimmersions and restriction to open subschemes.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_iff_of_isPullback`: generic points of fibres
  under base change along a preimmersion.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_of_injective`: if `f` is injective on points,
  every point is a generic point of its fibre.
* `AlgebraicGeometry.Scheme.Hom.exists_isFiberGenericPoint_specializes`: every point is a
  specialization of a generic point of its fibre.
* `AlgebraicGeometry.Scheme.Hom.IsFiberGenericPoint.eq_fiberι_genericPoint`: an irreducible fibre
  has only one generic point.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_fiberι_genericPoint`: the generic point of an
  irreducible fibre is one.
* `AlgebraicGeometry.Scheme.Hom.IsFiberGenericPoint.specializes`: the generic point of an
  irreducible fibre specializes to every point of the fibre.
* `AlgebraicGeometry.Scheme.Hom.continuous_fiberι_genericPoint`: for an open morphism with
  irreducible fibres, the generic point of the fibre depends continuously on the point of the base.
* `AlgebraicGeometry.Scheme.Hom.IsFiberGenericPoint.closure_singleton_eq_preimage`: for `f`
  generalizing, the closure of the generic point `x` of an irreducible fibre is the inverse image
  of the closure of `f x`.
* `AlgebraicGeometry.Scheme.Hom.finite_setOf_mem_and_apply_eq_and_isFiberGenericPoint`: a
  Noetherian open subset contains finitely many generic points of a given fibre.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_comp_iff_of_generalizingMap`: for `f`
  generalizing (for instance flat), `x` is a generic point of its fibre under `f ≫ g` exactly
  when `f x` is one under `g` and `x` is one under `f`.
-/

public section

open CategoryTheory Topology TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A point `x` of `X` is a generic point of its fibre under `f : X ⟶ Y` when it is the generic
point of an irreducible component of the fibre `f⁻¹(f x)`. -/
def IsFiberGenericPoint (f : X ⟶ Y) (x : X) : Prop :=
  (⟨x, rfl⟩ : f ⁻¹' {f x}) ∈ genericPoints (f ⁻¹' {f x})

/-- Unfolding `IsFiberGenericPoint`. -/
lemma isFiberGenericPoint_iff (f : X ⟶ Y) (x : X) :
    IsFiberGenericPoint f x ↔ (⟨x, rfl⟩ : f ⁻¹' {f x}) ∈ genericPoints (f ⁻¹' {f x}) :=
  Iff.rfl

/-- If `f` is injective on points, every point of `X` is a generic point of its fibre. -/
lemma isFiberGenericPoint_of_injective (f : X ⟶ Y) (hf : Function.Injective f) (x : X) :
    IsFiberGenericPoint f x := by
  have : Subsingleton (f ⁻¹' {f x}) :=
    ⟨fun a b ↦ Subtype.ext (hf (a.property.trans b.property.symm))⟩
  have : IrreducibleSpace (f ⁻¹' {f x}) :=
    { isPreirreducible_univ := Set.subsingleton_univ.isPreirreducible
      toNonempty := ⟨⟨x, rfl⟩⟩ }
  rw [isFiberGenericPoint_iff, genericPoints, Set.mem_ofPred_eq,
    irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
  exact Set.eq_univ_of_forall fun b ↦ Subsingleton.elim (⟨x, rfl⟩ : f ⁻¹' {f x}) b ▸
    subset_closure rfl

/-- `x` is a generic point of its fibre exactly when the corresponding point `f.asFiber x` of the
scheme-theoretic fibre `f.fiber (f x)` is the generic point of an irreducible component. -/
lemma isFiberGenericPoint_iff_asFiber_mem_genericPoints (f : X ⟶ Y) (x : X) :
    IsFiberGenericPoint f x ↔ f.asFiber x ∈ genericPoints (f.fiber (f x)) := by
  have h : f.fiberHomeo (f x) (f.asFiber x) = ⟨x, rfl⟩ := Subtype.ext (f.fiberι_asFiber x)
  rw [← (f.fiberHomeo (f x)).isOpenEmbedding.mem_genericPoints_iff, h]
  exact isFiberGenericPoint_iff f x

/-- `x` is a generic point of its fibre exactly when it has no proper generization in its
fibre. -/
lemma isFiberGenericPoint_iff_forall_specializes (f : X ⟶ Y) (x : X) :
    IsFiberGenericPoint f x ↔ ∀ z, f z = f x → z ⤳ x → z = x := by
  have : QuasiSober (f ⁻¹' {f x}) := (f.fiberHomeo (f x)).symm.isOpenEmbedding.quasiSober
  rw [isFiberGenericPoint_iff, TauCeti.mem_genericPoints_iff, Subtype.forall]
  refine forall_congr' fun z ↦ forall_congr' fun _ ↦ ?_
  rw [subtype_specializes_iff, Subtype.ext_iff]

/-- A point of a fibre is generic in the fibre over the residue field exactly when it is a generic
point of its fibre in the total space. -/
lemma isFiberGenericPoint_fiberToSpecResidueField_iff (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    (f.fiberToSpecResidueField y).IsFiberGenericPoint z ↔
      f.IsFiberGenericPoint (f.fiberι y z) := by
  simp only [isFiberGenericPoint_iff_forall_specializes]
  refine ⟨fun h w hw hwz ↦ ?_, fun h w _ hwz ↦ ?_⟩
  · obtain ⟨w, rfl⟩ : w ∈ Set.range (f.fiberι y) := by
      rw [f.range_fiberι]
      exact hw.trans (f.apply_fiberι y z)
    exact congrArg _ (h w (Subsingleton.elim _ _)
      ((f.fiberι y).isEmbedding.isInducing.specializes_iff.mp hwz))
  · exact (f.fiberι y).isEmbedding.injective
      (h _ ((f.apply_fiberι y w).trans (f.apply_fiberι y z).symm) (hwz.map (f.fiberι y).continuous))

/-- Under a preimmersion, every point is a generic point of its fibre. -/
@[simp]
lemma isFiberGenericPoint_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    IsFiberGenericPoint f x :=
  f.isFiberGenericPoint_of_injective f.isEmbedding.injective x

/-- A point which is generic in its fibre, for an irreducible fibre, is the image of the generic
point of the fibre. -/
lemma IsFiberGenericPoint.eq_fiberι_genericPoint {f : X ⟶ Y} {x : X} {y : Y} (hy : f x = y)
    [IrreducibleSpace (f.fiber y)] (hx : f.IsFiberGenericPoint x) :
    x = f.fiberι y (genericPoint (f.fiber y)) := by
  subst hy
  refine ((f.isFiberGenericPoint_iff_forall_specializes x).mp hx _ ?_ ?_).symm
  · have h : f.fiberι (f x) (genericPoint (f.fiber (f x))) ∈ f ⁻¹' {f x} :=
      f.range_fiberι (f x) ▸ Set.mem_range_self _
    exact h
  · simpa only [f.fiberι_asFiber] using
      (genericPoint_specializes (f.asFiber x)).map (f.fiberι (f x)).continuous

/-- Every point is a specialization of a generic point of its fibre. -/
lemma exists_isFiberGenericPoint_specializes (f : X ⟶ Y) (x : X) :
    ∃ z, f.IsFiberGenericPoint z ∧ z ⤳ x ∧ f z = f x := by
  obtain ⟨z, hz, hzx, -⟩ :=
    (f.fiberToSpecResidueField (f x)).continuous.exists_mem_genericPoints_specializes_apply_eq
      (x := f.asFiber x) (TauCeti.mem_genericPoints_iff.mpr fun _ _ ↦ Subsingleton.elim _ _)
  have h : f (f.fiberι (f x) z) = f x := f.apply_fiberι (f x) z
  refine ⟨f.fiberι (f x) z, (f.isFiberGenericPoint_fiberToSpecResidueField_iff _ z).mp ?_, ?_, h⟩
  · exact (isFiberGenericPoint_iff_forall_specializes _ _).mpr fun w _ hw ↦
      TauCeti.mem_genericPoints_iff.mp hz w hw
  · simpa only [f.fiberι_asFiber] using hzx.map (f.fiberι (f x)).continuous

/-- The image of the generic point of an irreducible fibre is a generic point of its fibre. -/
lemma isFiberGenericPoint_fiberι_genericPoint (f : X ⟶ Y) (y : Y) [IrreducibleSpace (f.fiber y)] :
    f.IsFiberGenericPoint (f.fiberι y (genericPoint (f.fiber y))) :=
  (f.isFiberGenericPoint_fiberToSpecResidueField_iff y _).mp <|
    (isFiberGenericPoint_iff_forall_specializes _ _).mpr fun z _ hz ↦
      (hz.antisymm (genericPoint_specializes z)).eq

/-- The generic point of an irreducible fibre specializes to every point of that fibre. -/
lemma IsFiberGenericPoint.specializes {f : X ⟶ Y} {x z : X} [IrreducibleSpace (f.fiber (f x))]
    (hx : f.IsFiberGenericPoint x) (hz : f z = f x) : x ⤳ z := by
  obtain ⟨w, rfl⟩ : z ∈ Set.range (f.fiberι (f x)) := f.range_fiberι (f x) ▸ hz
  have h := (genericPoint_specializes w).map (f.fiberι (f x)).continuous
  rwa [← hx.eq_fiberι_genericPoint rfl] at h

/-- For an open morphism with irreducible fibres, the map sending a point of the target to the
generic point of its fibre is continuous: the inverse image of an open subset is its image under
`f`. -/
lemma continuous_fiberι_genericPoint (f : X ⟶ Y) [∀ y, IrreducibleSpace (f.fiber y)]
    (hf : IsOpenMap f) : Continuous fun y ↦ f.fiberι y (genericPoint (f.fiber y)) := by
  refine continuous_def.mpr fun U hU ↦ ?_
  convert hf U hU using 1
  ext y
  refine ⟨fun hy ↦ ⟨_, hy, f.apply_fiberι _ _⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact ((f.isFiberGenericPoint_fiberι_genericPoint (f x)).specializes
    (by rw [f.apply_fiberι])).mem_open hU hx

/-- For `f` generalizing (for instance flat), the closure of the generic point `x` of an irreducible
fibre is the inverse image of the closure of `f x`. -/
lemma IsFiberGenericPoint.closure_singleton_eq_preimage {f : X ⟶ Y} (hf : GeneralizingMap f) {x : X}
    [IrreducibleSpace (f.fiber (f x))] (hx : f.IsFiberGenericPoint x) :
    closure {x} = f ⁻¹' closure {f x} := by
  ext z
  rw [Set.mem_preimage, ← specializes_iff_mem_closure, ← specializes_iff_mem_closure]
  refine ⟨fun h ↦ h.map f.continuous, fun h ↦ ?_⟩
  obtain ⟨w, hwz, hw⟩ := hf h
  exact (hx.specializes hw).trans hwz

/-- For an open immersion `j : U ⟶ X`, a point `u` is a generic point of its fibre under `j ≫ f`
exactly when `j u` is a generic point of its fibre under `f`: the generizations of `j u` lie in
the open image of `j`. -/
@[simp]
lemma isFiberGenericPoint_comp_iff_of_isOpenImmersion {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (f : X ⟶ Y) (u : U) :
    IsFiberGenericPoint (j ≫ f) u ↔ IsFiberGenericPoint f (j u) := by
  simp only [isFiberGenericPoint_iff_forall_specializes, Scheme.Hom.comp_apply]
  constructor
  · intro h w hw hwu
    obtain ⟨z, rfl⟩ := hwu.mem_open j.isOpenEmbedding.isOpen_range (Set.mem_range_self u)
    rw [h z hw (j.isOpenEmbedding.isInducing.specializes_iff.mp hwu)]
  · intro h z hz hzu
    exact j.isOpenEmbedding.injective (h (j z) hz (hzu.map j.continuous))

/-- In a cartesian square with `g` a preimmersion, `x'` is a generic point of its fibre under the
base change `f'` exactly when its image is a generic point of its fibre under `f`. -/
theorem isFiberGenericPoint_iff_of_isPullback {X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} [IsPreimmersion g] (H : IsPullback g' f' f g) (x' : X') :
    f'.IsFiberGenericPoint x' ↔ f.IsFiberGenericPoint (g' x') := by
  have : IsPreimmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  have hw (z : X') : f (g' z) = g (f' z) := by
    rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply]
  rw [isFiberGenericPoint_iff_forall_specializes, isFiberGenericPoint_iff_forall_specializes]
  refine ⟨fun h z hz hzx ↦ ?_, fun h z hz hzx ↦
    g'.isEmbedding.injective (h _ (by rw [hw, hw, hz]) (hzx.map g'.continuous))⟩
  obtain ⟨z', rfl, hz'⟩ := Scheme.exists_preimage_of_isPullback H z (f' x') (hz.trans (hw x'))
  rw [h z' hz' (g'.isEmbedding.isInducing.specializes_iff.mp hzx)]

/-- An open subset `U` of `X` that is a Noetherian space contains only finitely many generic
points of the fibre of `f` over a given point. -/
lemma finite_setOf_mem_and_apply_eq_and_isFiberGenericPoint (f : X ⟶ Y) {U : Set X} (hU : IsOpen U)
    [NoetherianSpace U] (y : Y) :
    {x | x ∈ U ∧ f x = y ∧ IsFiberGenericPoint f x}.Finite := by
  let V : Set (f ⁻¹' {y}) := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtypeVal
  -- `V` is the part of the fibre in `U`, a subspace of the Noetherian space `U`.
  have : NoetherianSpace V :=
    ((IsInducing.subtypeVal.comp IsInducing.subtypeVal).codRestrict
      (s := U) fun v ↦ v.property).noetherianSpace
  refine ((genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image
    fun v : V ↦ (v : f ⁻¹' {y}).val).subset ?_
  rintro x ⟨hxU, rfl, hx⟩
  exact ⟨⟨⟨x, rfl⟩, hxU⟩,
    (hV.isOpenEmbedding_subtypeVal.mem_genericPoints_iff (⟨⟨x, rfl⟩, hxU⟩ : V)).mp hx, rfl⟩

/-- If `x` is a generic point of its fibre under `f ≫ g`, it is one under `f`: a generization of
`x` in its `f`-fibre lies in its `(f ≫ g)`-fibre. -/
lemma IsFiberGenericPoint.of_comp {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}
    (hx : IsFiberGenericPoint (f ≫ g) x) : IsFiberGenericPoint f x := by
  rw [isFiberGenericPoint_iff_forall_specializes] at hx ⊢
  intro z hz hzx
  exact hx z (by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz]) hzx

/-- If `f x` is a generic point of its fibre under `g` and `x` one of its fibre under `f`, then
`x` is a generic point of its fibre under `f ≫ g`: a generization `z` of `x` with the same image
in `Z` has `f z` a generization of `f x` in its `g`-fibre, so `f z = f x`, and then `z = x`. -/
lemma IsFiberGenericPoint.comp {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}
    (hg : IsFiberGenericPoint g (f x)) (hf : IsFiberGenericPoint f x) :
    IsFiberGenericPoint (f ≫ g) x := by
  rw [isFiberGenericPoint_iff_forall_specializes] at hg hf ⊢
  intro z hz hzx
  simp only [Scheme.Hom.comp_apply] at hz
  exact hf z (hg (f z) hz (hzx.map f.continuous)) hzx

/-- For `f` generalizing (for instance flat, `AlgebraicGeometry.Flat.generalizingMap`), if `x` is
a generic point of its fibre under `f ≫ g`, then `f x` is a generic point of its fibre under `g`:
a generization of `f x` in its `g`-fibre lifts to a generization of `x`, which lies in the
`(f ≫ g)`-fibre of `x`. -/
lemma IsFiberGenericPoint.of_comp_of_generalizingMap {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : GeneralizingMap f) {x : X} (hx : IsFiberGenericPoint (f ≫ g) x) :
    IsFiberGenericPoint g (f x) := by
  rw [isFiberGenericPoint_iff_forall_specializes] at hx ⊢
  intro w hw hwx
  obtain ⟨z, hzx, rfl⟩ := hf hwx
  rw [hx z (by simpa only [Scheme.Hom.comp_apply] using hw) hzx]

/-- For `f` generalizing (for instance flat), `x` is a generic point of its fibre under `f ≫ g`
exactly when `f x` is a generic point of its fibre under `g` and `x` is one of its fibre under
`f`. -/
lemma isFiberGenericPoint_comp_iff_of_generalizingMap {Z : Scheme.{u}} {f : X ⟶ Y} (g : Y ⟶ Z)
    (hf : GeneralizingMap f) (x : X) :
    IsFiberGenericPoint (f ≫ g) x ↔ IsFiberGenericPoint g (f x) ∧ IsFiberGenericPoint f x :=
  ⟨fun hx ↦ ⟨hx.of_comp_of_generalizingMap hf, hx.of_comp⟩, fun h ↦ h.1.comp h.2⟩

/-- A generic point of an irreducible component of `X` is a generic point of its fibre. -/
lemma isFiberGenericPoint_of_mem_genericPoints (f : X ⟶ Y) {x : X} (hx : x ∈ genericPoints X) :
    f.IsFiberGenericPoint x :=
  (f.isFiberGenericPoint_iff_forall_specializes x).mpr fun z _ hz ↦
    TauCeti.mem_genericPoints_iff.mp hx z hz

/-- A generic point of a fibre over a generic point of an irreducible component of `Y` is a generic
point of an irreducible component of `X`. -/
lemma mem_genericPoints_of_isFiberGenericPoint (f : X ⟶ Y) {x : X} (hx : f.IsFiberGenericPoint x)
    (hfx : f x ∈ genericPoints Y) : x ∈ genericPoints X :=
  TauCeti.mem_genericPoints_iff.mpr fun z hz ↦ (f.isFiberGenericPoint_iff_forall_specializes x).mp
    hx z (TauCeti.mem_genericPoints_iff.mp hfx _ (hz.map f.continuous)) hz

end AlgebraicGeometry.Scheme.Hom
