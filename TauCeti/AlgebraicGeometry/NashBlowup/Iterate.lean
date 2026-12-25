/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.AlgebraicGeometry.NashBlowup.Setting
public import TauCeti.CategoryTheory.CopointedIterate
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic

/-!
# The Nash iteration

For a scheme `X` locally of finite type over a Noetherian ring `R` and a natural number `d`, the
**Nash iterates** of `X` are `X⁽⁰⁾ = X` and `X⁽ⁱ⁺¹⁾ = (X⁽ⁱ⁾)*`, the Nash blowup in dimension `d` of
`X⁽ⁱ⁾`. They map to `X` by the composites of the projections of the Nash blowups. The Nash iteration
**resolves** `X` if some iterate is smooth over `R`.

The main case is a reduced scheme `X`, separated and of finite type over a field `k`, pure of
dimension `d` and with dense smooth locus. Then every iterate has the same properties, and is a
modification of `X`. The geometric hypotheses enter through the density of the smooth locus of
dimension `d`, which for `X` over a field is equivalent to `X` being pure of dimension `d` with
dense smooth locus (`TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_iff`). In this form the
results hold over any Noetherian ring.

The iterates and the predicate carry meaning only for `d` the dimension of `X`. For `X` smooth of
relative dimension `e ≠ d` all iterates after `X` itself are empty.

## Main definitions

* `TauCeti.AlgebraicGeometry.nashBlowupOver d`: the Nash blowup as an operation on schemes locally
  of finite type over `Spec R`.
* `TauCeti.AlgebraicGeometry.nashIterate R X d i`: the `i`-th Nash iterate `X⁽ⁱ⁾`.
* `TauCeti.AlgebraicGeometry.nashIterateHom R X d i`: the map `X⁽ⁱ⁾ ⟶ X`.
* `TauCeti.AlgebraicGeometry.nashIterateAddIso R X d i j`: the `j`-th iterate of `X⁽ⁱ⁾` is `X⁽ⁱ⁺ʲ⁾`.
* `TauCeti.AlgebraicGeometry.NashIterationResolves R X d`: some iterate is smooth over `R`.

## Main results

* `TauCeti.AlgebraicGeometry.isPureDimensional_nashIterate` and
  `TauCeti.AlgebraicGeometry.dense_smoothLocus_nashIterate`: over a field, the iterates of a scheme
  pure of dimension `d` with dense smooth locus have the same properties.
* `TauCeti.AlgebraicGeometry.isModification_nashIterateHom`: the iterates are modifications of `X`
  when `X_sm^{(d)}` is dense.
* `TauCeti.AlgebraicGeometry.isIso_nashIterateHom`: if `X` is smooth of relative dimension `d`, its
  iterates are all isomorphic to `X`.
* `TauCeti.AlgebraicGeometry.isEmpty_nashIterate`: in any other dimension they are empty.
* `TauCeti.AlgebraicGeometry.isIso_nashIterateHom_nashIterate`: once an iterate is smooth, the
  iteration is stationary, when `X_sm^{(d)}` is dense.
* `TauCeti.AlgebraicGeometry.nashIterationResolves_nashIterate_iff`: the iteration resolves `X` if
  and only if it resolves any given iterate of `X`.

## Implementation notes

`X⁽ⁱ⁺¹⁾` is the Nash blowup of `X⁽ⁱ⁾` by definition (`nashIterate_succ` is `rfl`), and its structure
morphism to `Spec R` is by definition that of the Nash blowup. The structure morphism is an instance
depending on the scheme, so one cannot rewrite with `nashIterate_succ`. Instead the inductive steps
below apply a statement on `nashBlowup R (nashIterate R X d i) d` directly to
`nashIterate R X d (i + 1)`. Inductions on the maps to `X` rewrite with `nashIterateHom_zero` and
`nashIterateHom_succ`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305, proof of
  Theorem 2.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Category

variable (R : Type u) [CommRing R]

/-- The category of schemes locally of finite type over `Spec R`, on which the Nash blowup is
iterated. Its morphisms are all the morphisms over `Spec R`. -/
abbrev LocallyOfFiniteTypeOver : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Y : Over (Spec (.of R)) ↦ LocallyOfFiniteType Y.hom

/-- A scheme `X` locally of finite type over `Spec R`, as an object of the category of such
schemes. -/
abbrev LocallyOfFiniteTypeOver.of (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [h : LocallyOfFiniteType (X ↘ Spec (.of R))] : LocallyOfFiniteTypeOver R :=
  ⟨.mk (X ↘ Spec (.of R)), h⟩

end Category

section Noetherian

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

variable {R} in
/-- The Nash blowup in dimension `d` as an operation on schemes locally of finite type over
`Spec R`. The Nash iterates are the iterates of this operation. -/
@[expose]
def nashBlowupOver (d : ℕ) (Y : LocallyOfFiniteTypeOver R) : LocallyOfFiniteTypeOver R :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  ⟨.mk (nashBlowup R Y.obj.left d ↘ Spec (.of R)), locallyOfFiniteType_nashBlowup R Y.obj.left d⟩

variable {R} in
/-- The projection of the Nash blowup, as a morphism of schemes locally of finite type over
`Spec R`. -/
def nashBlowupOverHom (d : ℕ) (Y : LocallyOfFiniteTypeOver R) : nashBlowupOver d Y ⟶ Y :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  ObjectProperty.homMk (Over.homMk (nashBlowupHom R Y.obj.left d)
    (HomIsOver.comp_over (f := nashBlowupHom R Y.obj.left d) (S := Spec (.of R))))

variable (X : Scheme.{u}) [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] (d : ℕ)

/-- The `i`-th **Nash iterate** `X⁽ⁱ⁾` of `X` in dimension `d`: `X⁽⁰⁾ = X`, and `X⁽ⁱ⁺¹⁾` is the Nash
blowup of `X⁽ⁱ⁾` in dimension `d`. -/
@[expose]
def nashIterate (i : ℕ) : Scheme.{u} :=
  (iterateObj (nashBlowupOver d) (.of R X) i).obj.left

/-- The Nash iterates of a scheme over `Spec R` are schemes over `Spec R`. -/
instance overNashIterate (i : ℕ) : (nashIterate R X d i).Over (Spec (.of R)) :=
  ⟨(iterateObj (nashBlowupOver d) (.of R X) i).obj.hom⟩

/-- The Nash iterates are locally of finite type over the base. -/
instance locallyOfFiniteType_nashIterate (i : ℕ) :
    LocallyOfFiniteType (nashIterate R X d i ↘ Spec (.of R)) :=
  (iterateObj (nashBlowupOver d) (.of R X) i).property

/-- The composite map `X⁽ⁱ⁾ ⟶ X⁽ⁱ⁻¹⁾ ⟶ ⋯ ⟶ X` from the `i`-th Nash iterate to `X`. -/
def nashIterateHom (i : ℕ) : nashIterate R X d i ⟶ X :=
  (iterateHom (nashBlowupOverHom d) (.of R X) i).hom.left

/-- The map from a Nash iterate to `X` is a morphism over the base. -/
instance isOver_nashIterateHom (i : ℕ) : (nashIterateHom R X d i).IsOver (Spec (.of R)) :=
  ⟨Over.w (iterateHom (nashBlowupOverHom d) (.of R X) i).hom⟩

@[simp]
theorem nashIterate_zero : nashIterate R X d 0 = X :=
  rfl

/-- The `(i + 1)`-th Nash iterate is the Nash blowup of the `i`-th. -/
theorem nashIterate_succ (i : ℕ) :
    nashIterate R X d (i + 1) = nashBlowup R (nashIterate R X d i) d :=
  rfl

@[simp]
theorem nashIterateHom_zero : nashIterateHom R X d 0 = 𝟙 X :=
  congrArg (·.hom.left) (iterateHom_zero (nashBlowupOverHom d) (.of R X))

/-- The map from the `(i + 1)`-th Nash iterate to `X` is the projection of the Nash blowup of the
`i`-th iterate followed by the map from the `i`-th iterate. -/
@[simp]
theorem nashIterateHom_succ (i : ℕ) :
    nashIterateHom R X d (i + 1) =
      nashBlowupHom R (nashIterate R X d i) d ≫ nashIterateHom R X d i :=
  congrArg (·.hom.left) (iterateHom_succ (nashBlowupOverHom d) (.of R X) i)

/-- The `j`-th Nash iterate of the `i`-th Nash iterate of `X` is the `(i + j)`-th Nash iterate
of `X`. -/
def nashIterateAddIso (i j : ℕ) :
    nashIterate R (nashIterate R X d i) d j ≅ nashIterate R X d (i + j) :=
  (ObjectProperty.ι _ ⋙ Over.forget _).mapIso
    (iterateAddIso (nashBlowupOver d) (.of R X) i j)

/-- The identification of the `j`-th iterate of `X⁽ⁱ⁾` with `X⁽ⁱ⁺ʲ⁾` is compatible with the maps to
`X`. -/
@[reassoc (attr := simp)]
theorem nashIterateAddIso_hom_nashIterateHom (i j : ℕ) :
    (nashIterateAddIso R X d i j).hom ≫ nashIterateHom R X d (i + j) =
      nashIterateHom R (nashIterate R X d i) d j ≫ nashIterateHom R X d i :=
  congrArg (·.hom.left)
    (iterateAddIso_hom_iterateHom (nashBlowupOverHom d) (.of R X) i j)

/-- The identification of the `j`-th iterate of `X⁽ⁱ⁾` with `X⁽ⁱ⁺ʲ⁾` is a morphism over the base. -/
instance isOver_nashIterateAddIso_hom (i j : ℕ) :
    (nashIterateAddIso R X d i j).hom.IsOver (Spec (.of R)) :=
  ⟨Over.w (iterateAddIso (nashBlowupOver d) (.of R X) i j).hom.hom⟩

/-- The map from a Nash iterate to `X` is proper. -/
instance isProper_nashIterateHom (i : ℕ) : IsProper (nashIterateHom R X d i) := by
  induction i with
  | zero =>
    rw [nashIterateHom_zero]
    exact inferInstanceAs (IsProper (𝟙 X))
  | succ i ih =>
    rw [nashIterateHom_succ]
    exact inferInstanceAs
      (IsProper (nashBlowupHom R (nashIterate R X d i) d ≫ nashIterateHom R X d i))

/-- The Nash iterates of a scheme quasi-compact over the base are quasi-compact over the base. -/
instance quasiCompact_nashIterate [QuasiCompact (X ↘ Spec (.of R))] (i : ℕ) :
    QuasiCompact (nashIterate R X d i ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := nashIterateHom R X d i) (S := Spec (.of R))]
  infer_instance

/-- The Nash iterates of a scheme separated over the base are separated over the base. -/
instance isSeparated_nashIterate [IsSeparated (X ↘ Spec (.of R))] (i : ℕ) :
    IsSeparated (nashIterate R X d i ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := nashIterateHom R X d i) (S := Spec (.of R))]
  infer_instance

/-- **The Nash iteration of a smooth scheme.** If `X` is smooth of relative dimension `d`, every
Nash iterate of `X` in dimension `d` maps isomorphically to `X`. -/
instance isIso_nashIterateHom [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] (i : ℕ) :
    IsIso (nashIterateHom R X d i) := by
  induction i with
  | zero =>
    rw [nashIterateHom_zero]
    exact inferInstanceAs (IsIso (𝟙 X))
  | succ i ih =>
    have : SmoothOfRelativeDimension d (nashIterate R X d i ↘ Spec (.of R)) := by
      rwa [← HomIsOver.comp_over (f := nashIterateHom R X d i) (S := Spec (.of R)),
        MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]
    rw [nashIterateHom_succ]
    exact inferInstanceAs
      (IsIso (nashBlowupHom R (nashIterate R X d i) d ≫ nashIterateHom R X d i))

/-- If `X` is smooth of relative dimension `e ≠ d`, every Nash iterate of `X` in dimension `d` other
than `X` itself is empty. -/
theorem isEmpty_nashIterate {e : ℕ} [SmoothOfRelativeDimension e (X ↘ Spec (.of R))] (h : d ≠ e)
    {i : ℕ} (hi : i ≠ 0) : IsEmpty (nashIterate R X d i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  clear hi
  induction i with
  | zero => exact isEmpty_nashBlowup R X d h
  | succ i ih => exact Function.isEmpty (nashBlowupHom R (nashIterate R X d (i + 1)) d)

/-- The **Nash iteration resolves** `X` if some Nash iterate of `X` in dimension `d` is smooth over
the base. This is meant for `X` pure of dimension `d` over a field, with dense smooth locus. For
other `d` an iterate can be smooth because it is empty. -/
def NashIterationResolves : Prop :=
  ∃ i, Smooth (nashIterate R X d i ↘ Spec (.of R))

/-- The Nash iteration resolves `X` exactly when some Nash iterate is smooth over the base. -/
theorem nashIterationResolves_iff :
    NashIterationResolves R X d ↔ ∃ i, Smooth (nashIterate R X d i ↘ Spec (.of R)) :=
  Iff.rfl

/-- The Nash iteration resolves a smooth scheme, already at the start. -/
theorem nashIterationResolves_of_smooth [h : Smooth (X ↘ Spec (.of R))] :
    NashIterationResolves R X d :=
  ⟨0, h⟩

/-- The Nash iterates of a reduced scheme are reduced. -/
instance isReduced_nashIterate [IsReduced X] (i : ℕ) : IsReduced (nashIterate R X d i) := by
  induction i with
  | zero => exact ‹IsReduced X›
  | succ i ih => exact isReduced_nashBlowup R (nashIterate R X d i) d

/-- If the `i`-th Nash iterate is smooth, so is every later iterate. -/
theorem smooth_nashIterate_of_le {i j : ℕ} (hij : i ≤ j)
    [h : Smooth (nashIterate R X d i ↘ Spec (.of R))] :
    Smooth (nashIterate R X d j ↘ Spec (.of R)) := by
  induction hij with
  | refl => exact h
  | @step j _ _ =>
    have := smoothOfRelativeDimension_nashBlowup R (nashIterate R X d j) d
    exact SmoothOfRelativeDimension.smooth d (nashBlowup R (nashIterate R X d j) d ↘ Spec (.of R))

/-- The Nash iteration resolves `X` if and only if it resolves the `i`-th Nash iterate of `X`. -/
theorem nashIterationResolves_nashIterate_iff (i : ℕ) :
    NashIterationResolves R (nashIterate R X d i) d ↔ NashIterationResolves R X d := by
  have key (j : ℕ) : Smooth (nashIterate R (nashIterate R X d i) d j ↘ Spec (.of R)) ↔
      Smooth (nashIterate R X d (i + j) ↘ Spec (.of R)) := by
    rw [← HomIsOver.comp_over (f := (nashIterateAddIso R X d i j).hom) (S := Spec (.of R)),
      MorphismProperty.cancel_left_of_respectsIso @Smooth]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨i + j, (key j).mp hj⟩, fun ⟨j, _⟩ ↦ ⟨j, (key j).mpr ?_⟩⟩
  exact smooth_nashIterate_of_le R X d (Nat.le_add_left j i)

/-- The Nash iteration resolves `X` exactly when some iterate is smooth of relative dimension `d`:
if an iterate is smooth, the next one is smooth of relative dimension `d`. -/
theorem nashIterationResolves_iff_exists_smoothOfRelativeDimension :
    NashIterationResolves R X d ↔
      ∃ i, SmoothOfRelativeDimension d (nashIterate R X d i ↘ Spec (.of R)) :=
  ⟨fun ⟨i, _⟩ ↦ ⟨i + 1, smoothOfRelativeDimension_nashBlowup R (nashIterate R X d i) d⟩,
    fun ⟨i, _⟩ ↦ ⟨i, SmoothOfRelativeDimension.smooth d _⟩⟩

section Dense

variable {R X d} (h : Dense (smoothLocusOfDim R X d : Set X))

include h

/-- If the smooth locus of dimension `d` of `X` is dense, so is that of every Nash iterate. -/
theorem dense_smoothLocusOfDim_nashIterate (i : ℕ) :
    Dense (smoothLocusOfDim R (nashIterate R X d i) d : Set (nashIterate R X d i)) :=
  match i with
  | 0 => h
  | i + 1 => dense_smoothLocusOfDim_nashBlowup R (nashIterate R X d i) d

/-- **The Nash iterates are modifications of `X`** when the smooth locus of dimension `d` is
dense. -/
theorem isModification_nashIterateHom (i : ℕ) : IsModification (nashIterateHom R X d i) := by
  induction i with
  | zero =>
    rw [nashIterateHom_zero]
    exact inferInstanceAs (IsModification (𝟙 X))
  | succ i ih =>
    have := isModification_nashBlowupHom (dense_smoothLocusOfDim_nashIterate h i)
    rw [nashIterateHom_succ]
    exact inferInstanceAs
      (IsModification (nashBlowupHom R (nashIterate R X d i) d ≫ nashIterateHom R X d i))

/-- A smooth Nash iterate is smooth of relative dimension `d`, when the smooth locus of dimension
`d` of `X` is dense. -/
theorem smoothOfRelativeDimension_nashIterate (i : ℕ)
    [Smooth (nashIterate R X d i ↘ Spec (.of R))] :
    SmoothOfRelativeDimension d (nashIterate R X d i ↘ Spec (.of R)) :=
  smoothOfRelativeDimension_of_dense_smoothLocusOfDim (dense_smoothLocusOfDim_nashIterate h i)

/-- **The Nash iteration is stationary once it reaches a smooth scheme.** If the smooth
locus of dimension `d` of `X` is dense and the `i`-th iterate is smooth, the iterates of the `i`-th
iterate all map isomorphically to it. -/
theorem isIso_nashIterateHom_nashIterate (i : ℕ) [Smooth (nashIterate R X d i ↘ Spec (.of R))]
    (j : ℕ) : IsIso (nashIterateHom R (nashIterate R X d i) d j) :=
  have := smoothOfRelativeDimension_nashIterate h i
  inferInstance

/-- If the smooth locus of dimension `d` of `X` is dense and the `i`-th Nash iterate is smooth,
every later iterate is isomorphic to it over `X`. -/
theorem exists_iso_nashIterate_of_smooth {i j : ℕ} (hij : i ≤ j)
    [Smooth (nashIterate R X d i ↘ Spec (.of R))] :
    ∃ e : nashIterate R X d j ≅ nashIterate R X d i,
      e.hom ≫ nashIterateHom R X d i = nashIterateHom R X d j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hij
  have := isIso_nashIterateHom_nashIterate h i j
  refine ⟨(nashIterateAddIso R X d i j).symm ≪≫ asIso (nashIterateHom R _ d j), ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.inv_comp_eq,
    nashIterateAddIso_hom_nashIterateHom]

end Dense

end Noetherian

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ} (hd : IsPureDimensional d X)

include hd

/-- **The Nash iterates of a scheme pure of dimension `d` are pure of dimension `d`.** -/
theorem isPureDimensional_nashIterate (i : ℕ) : IsPureDimensional d (nashIterate k X d i) :=
  match i with
  | 0 => hd
  | i + 1 => isPureDimensional_nashBlowup k (nashIterate k X d i) d

omit hd in
/-- **The Nash iterates of a scheme with dense smooth locus have dense smooth locus.** -/
theorem dense_smoothLocus_nashIterate
    (hX : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X)) (i : ℕ) :
    Dense ((nashIterate k X d i ↘ Spec (.of k)).smoothLocus : Set (nashIterate k X d i)) :=
  match i with
  | 0 => hX
  | i + 1 => dense_smoothLocus_nashBlowup k (nashIterate k X d i) d

end Field

end

end TauCeti.AlgebraicGeometry
