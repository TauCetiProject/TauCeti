/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.AlgebraicGeometry.NashBlowup.Normalized
public import TauCeti.CategoryTheory.CopointedIterate
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic

/-!
# The normalized Nash iteration

For a scheme `X` locally of finite type over a Noetherian universally Japanese ring `R`, such as a
field, and a natural number `d`, the **normalized Nash iterates** of `X` are `Y₀ = X` and `Yᵢ₊₁`,
the normalized Nash blowup in dimension `d` of `Yᵢ`. They map to `X` by the composites of the maps
from the normalized Nash blowups. The normalized Nash iteration **resolves** `X` if some iterate is
smooth over `R`.

The main case is a reduced scheme `X`, separated and of finite type over a field `k`, pure of
dimension `d` and with dense smooth locus. Then every iterate has the same properties and is a
modification of `X`. As for the Nash iteration (`TauCeti.AlgebraicGeometry.nashIterate`), the
hypotheses on dimension and smooth locus enter through the density of the smooth locus of dimension
`d`, to which they are equivalent over a field
(`TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_iff`). In this form the results hold over any
normal Noetherian universally Japanese ring.

The iterates `Yᵢ` with `i ≠ 0` are normal. The iterate `Y₀` is `X` itself, normal or not, and not
its normalization.

The iterates and the predicate carry meaning only for `d` the dimension of `X`. For `X` smooth of
relative dimension `e ≠ d` all iterates after `X` itself are empty.

## Main definitions

* `TauCeti.AlgebraicGeometry.normalizedNashBlowupOver d`: the normalized Nash blowup as an operation
  on schemes locally of finite type over `Spec R`.
* `TauCeti.AlgebraicGeometry.normalizedNashIterate R X d i`: the `i`-th iterate `Yᵢ`.
* `TauCeti.AlgebraicGeometry.normalizedNashIterateHom R X d i`: the map `Yᵢ ⟶ X`.
* `TauCeti.AlgebraicGeometry.normalizedNashIterateAddIso R X d i j`: the `j`-th iterate of `Yᵢ` is
  `Yᵢ₊ⱼ`.
* `TauCeti.AlgebraicGeometry.NormalizedNashIterationResolves R X d`: some iterate is smooth over
  `R`.

## Main results

* `TauCeti.AlgebraicGeometry.isNormalScheme_normalizedNashIterate`: `Yᵢ` is normal for `i ≠ 0`.
* `TauCeti.AlgebraicGeometry.dense_smoothLocus_normalizedNashIterate`: the iterates of a scheme with
  dense smooth locus have dense smooth locus.
* `TauCeti.AlgebraicGeometry.isPureDimensional_normalizedNashIterate`: over a field, the iterates of
  a scheme pure of dimension `d` are pure of dimension `d`.
* `TauCeti.AlgebraicGeometry.isModification_normalizedNashIterateHom`: the iterates are
  modifications of `X` when `X_sm^{(d)}` is dense.
* `TauCeti.AlgebraicGeometry.isIso_normalizedNashIterateHom`: if `X` is smooth of relative dimension
  `d`, its iterates are all isomorphic to `X`.
* `TauCeti.AlgebraicGeometry.isEmpty_normalizedNashIterate`: in any other dimension they are empty.
* `TauCeti.AlgebraicGeometry.isIso_normalizedNashIterateHom_normalizedNashIterate`: once an iterate
  is smooth, the iteration is stationary, when `X_sm^{(d)}` is dense.
* `TauCeti.AlgebraicGeometry.normalizedNashIterationResolves_normalizedNashIterate_iff`: the
  iteration resolves `X` if and only if it resolves any given iterate of `X`.
* `TauCeti.AlgebraicGeometry.normalizedNashIterationResolves_one`: over a perfect field the
  iteration in dimension `1` resolves every `X`, at the first step.

## Implementation notes

`Yᵢ₊₁` is the normalized Nash blowup of `Yᵢ` by definition (`normalizedNashIterate_succ` is `rfl`),
and its structure morphism to `Spec R` is by definition that of the normalized Nash blowup. The
structure morphism is an instance depending on the scheme, so one cannot rewrite with
`normalizedNashIterate_succ`. Instead the inductive steps below apply a statement on
`normalizedNashBlowup R (normalizedNashIterate R X d i) d` directly to
`normalizedNashIterate R X d (i + 1)`.

## References

* F. Castillo, D. Duarte, M. Leyton-Álvarez and A. Liendo, *Nash blowup fails to resolve
  singularities in dimensions four and higher*, arXiv:2409.19767, Introduction.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Noetherian

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [Ring.IsUniversallyJapanese R]

variable {R} in
/-- The normalized Nash blowup in dimension `d` as an operation on schemes locally of finite type
over `Spec R`. The normalized Nash iterates are the iterates of this operation. -/
@[expose]
def normalizedNashBlowupOver (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory) :
    (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  ⟨.mk (normalizedNashBlowup R Y.obj.left d ↘ Spec (.of R)),
    locallyOfFiniteType_normalizedNashBlowup R Y.obj.left d⟩

variable {R} in
/-- The map from the normalized Nash blowup, as a morphism of schemes locally of finite type over
`Spec R`. -/
def normalizedNashBlowupOverHom (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory) :
    normalizedNashBlowupOver d Y ⟶ Y :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  ObjectProperty.homMk (Over.homMk (normalizedNashBlowupHom R Y.obj.left d)
    (HomIsOver.comp_over (f := normalizedNashBlowupHom R Y.obj.left d) (S := Spec (.of R))))

variable (X : Scheme.{u}) [X.Over (Spec (.of R))] [hft : LocallyOfFiniteType (X ↘ Spec (.of R))]
  (d : ℕ)

/-- The `i`-th **normalized Nash iterate** `Yᵢ` of `X` in dimension `d`: `Y₀ = X`, and `Yᵢ₊₁` is the
normalized Nash blowup of `Yᵢ` in dimension `d`. -/
@[expose]
def normalizedNashIterate (i : ℕ) : Scheme.{u} :=
  (iterateObj (normalizedNashBlowupOver d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i).obj.left

/-- The normalized Nash iterates of a scheme over `Spec R` are schemes over `Spec R`. -/
instance overNormalizedNashIterate (i : ℕ) : (normalizedNashIterate R X d i).Over (Spec (.of R)) :=
  ⟨(iterateObj (normalizedNashBlowupOver d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i).obj.hom⟩

/-- The normalized Nash iterates are locally of finite type over the base. -/
instance locallyOfFiniteType_normalizedNashIterate (i : ℕ) :
    LocallyOfFiniteType (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  (iterateObj (normalizedNashBlowupOver d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i).property

/-- The composite map `Yᵢ ⟶ Yᵢ₋₁ ⟶ ⋯ ⟶ X` from the `i`-th normalized Nash iterate to `X`. -/
def normalizedNashIterateHom (i : ℕ) : normalizedNashIterate R X d i ⟶ X :=
  (iterateHom (normalizedNashBlowupOverHom d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i).hom.left

/-- The map from a normalized Nash iterate to `X` is a morphism over the base. -/
instance isOver_normalizedNashIterateHom (i : ℕ) :
    (normalizedNashIterateHom R X d i).IsOver (Spec (.of R)) :=
  ⟨Over.w (iterateHom (normalizedNashBlowupOverHom d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i).hom⟩

@[simp]
theorem normalizedNashIterate_zero : normalizedNashIterate R X d 0 = X :=
  rfl

/-- The `(i + 1)`-th normalized Nash iterate is the normalized Nash blowup of the `i`-th. -/
theorem normalizedNashIterate_succ (i : ℕ) :
    normalizedNashIterate R X d (i + 1) =
      normalizedNashBlowup R (normalizedNashIterate R X d i) d :=
  rfl

@[simp]
theorem normalizedNashIterateHom_zero : normalizedNashIterateHom R X d 0 = 𝟙 X :=
  congrArg (·.hom.left)
    (iterateHom_zero (normalizedNashBlowupOverHom d) ⟨.mk (X ↘ Spec (.of R)), hft⟩)

/-- The map from the `(i + 1)`-th normalized Nash iterate to `X` is the map from the normalized Nash
blowup of the `i`-th iterate followed by the map from the `i`-th iterate. -/
@[simp]
theorem normalizedNashIterateHom_succ (i : ℕ) :
    normalizedNashIterateHom R X d (i + 1) =
      normalizedNashBlowupHom R (normalizedNashIterate R X d i) d ≫
        normalizedNashIterateHom R X d i :=
  congrArg (·.hom.left)
    (iterateHom_succ (normalizedNashBlowupOverHom d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i)

/-- The `j`-th normalized Nash iterate of the `i`-th normalized Nash iterate of `X` is the
`(i + j)`-th normalized Nash iterate of `X`. -/
def normalizedNashIterateAddIso (i j : ℕ) :
    normalizedNashIterate R (normalizedNashIterate R X d i) d j ≅
      normalizedNashIterate R X d (i + j) :=
  (ObjectProperty.ι _ ⋙ Over.forget _).mapIso
    (iterateAddIso (normalizedNashBlowupOver d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i j)

/-- The identification of the `j`-th iterate of `Yᵢ` with `Yᵢ₊ⱼ` is compatible with the maps to
`X`. -/
@[reassoc (attr := simp)]
theorem normalizedNashIterateAddIso_hom_normalizedNashIterateHom (i j : ℕ) :
    (normalizedNashIterateAddIso R X d i j).hom ≫ normalizedNashIterateHom R X d (i + j) =
      normalizedNashIterateHom R (normalizedNashIterate R X d i) d j ≫
        normalizedNashIterateHom R X d i :=
  congrArg (·.hom.left)
    (iterateAddIso_hom_iterateHom (normalizedNashBlowupOverHom d) ⟨.mk (X ↘ Spec (.of R)), hft⟩
      i j)

/-- The identification of the `j`-th iterate of `Yᵢ` with `Yᵢ₊ⱼ` is a morphism over the base. -/
instance isOver_normalizedNashIterateAddIso_hom (i j : ℕ) :
    (normalizedNashIterateAddIso R X d i j).hom.IsOver (Spec (.of R)) :=
  ⟨Over.w (iterateAddIso (normalizedNashBlowupOver d) ⟨.mk (X ↘ Spec (.of R)), hft⟩ i j).hom.hom⟩

/-- The map from a normalized Nash iterate to `X` is proper. -/
instance isProper_normalizedNashIterateHom (i : ℕ) :
    IsProper (normalizedNashIterateHom R X d i) := by
  induction i with
  | zero =>
    rw [normalizedNashIterateHom_zero]
    exact inferInstanceAs (IsProper (𝟙 X))
  | succ i ih =>
    rw [normalizedNashIterateHom_succ]
    exact inferInstanceAs (IsProper (normalizedNashBlowupHom R (normalizedNashIterate R X d i) d ≫
      normalizedNashIterateHom R X d i))

/-- The normalized Nash iterates of a scheme quasi-compact over the base are quasi-compact over the
base. -/
instance quasiCompact_normalizedNashIterate [QuasiCompact (X ↘ Spec (.of R))] (i : ℕ) :
    QuasiCompact (normalizedNashIterate R X d i ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := normalizedNashIterateHom R X d i) (S := Spec (.of R))]
  infer_instance

/-- The normalized Nash iterates of a scheme separated over the base are separated over the base. -/
instance isSeparated_normalizedNashIterate [IsSeparated (X ↘ Spec (.of R))] (i : ℕ) :
    IsSeparated (normalizedNashIterate R X d i ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := normalizedNashIterateHom R X d i) (S := Spec (.of R))]
  infer_instance

/-- **The normalized Nash iterates other than `X` itself are normal.** The iterate `Y₀ = X` is
normal only if `X` is. -/
theorem isNormalScheme_normalizedNashIterate {i : ℕ} (hi : i ≠ 0) :
    IsNormalScheme (normalizedNashIterate R X d i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact inferInstanceAs (IsNormalScheme (normalizedNashBlowup R (normalizedNashIterate R X d i) d))

/-- The normalized Nash iterates of a normal scheme are normal. -/
instance isNormalScheme_normalizedNashIterate_of_isNormalScheme [hX : IsNormalScheme X] (i : ℕ) :
    IsNormalScheme (normalizedNashIterate R X d i) := by
  cases i with
  | zero => exact hX
  | succ i => exact isNormalScheme_normalizedNashIterate R X d i.succ_ne_zero

/-- If `X` is smooth of relative dimension `e ≠ d`, every normalized Nash iterate of `X` in
dimension `d` other than `X` itself is empty. -/
theorem isEmpty_normalizedNashIterate {e : ℕ} [SmoothOfRelativeDimension e (X ↘ Spec (.of R))]
    (h : d ≠ e) {i : ℕ} (hi : i ≠ 0) : IsEmpty (normalizedNashIterate R X d i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  clear hi
  induction i with
  | zero => exact isEmpty_normalizedNashBlowup R X d h
  | succ i ih =>
    exact Function.isEmpty (normalizedNashBlowupHom R (normalizedNashIterate R X d (i + 1)) d)

/-- The **normalized Nash iteration resolves** `X` if some normalized Nash iterate of `X` in
dimension `d` is smooth over the base. This is meant for `X` pure of dimension `d` over a field,
with dense smooth locus. For other `d` an iterate can be smooth because it is empty. -/
def NormalizedNashIterationResolves : Prop :=
  ∃ i, Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))

/-- The normalized Nash iteration resolves `X` exactly when some normalized Nash iterate is smooth
over the base. -/
theorem normalizedNashIterationResolves_iff :
    NormalizedNashIterationResolves R X d ↔
      ∃ i, Smooth (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  Iff.rfl

/-- The normalized Nash iteration resolves a smooth scheme, already at the start. -/
theorem normalizedNashIterationResolves_of_smooth [h : Smooth (X ↘ Spec (.of R))] :
    NormalizedNashIterationResolves R X d :=
  ⟨0, h⟩

/-- The normalized Nash iterates of a reduced scheme are reduced. -/
instance isReduced_normalizedNashIterate [hX : IsReduced X] (i : ℕ) :
    IsReduced (normalizedNashIterate R X d i) := by
  cases i with
  | zero => exact hX
  | succ i =>
    have := isNormalScheme_normalizedNashIterate R X d i.succ_ne_zero
    infer_instance

section Normal

variable [IsNormalScheme (Spec (.of R))]

/-- **The normalized Nash iteration of a smooth scheme.** If `X` is smooth of relative dimension `d`
over a normal Noetherian universally Japanese ring, such as a field, every normalized Nash iterate
of `X` in dimension `d` maps isomorphically to `X`. -/
instance isIso_normalizedNashIterateHom [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] (i : ℕ) :
    IsIso (normalizedNashIterateHom R X d i) := by
  induction i with
  | zero =>
    rw [normalizedNashIterateHom_zero]
    exact inferInstanceAs (IsIso (𝟙 X))
  | succ i ih =>
    have : SmoothOfRelativeDimension d (normalizedNashIterate R X d i ↘ Spec (.of R)) := by
      rwa [← HomIsOver.comp_over (f := normalizedNashIterateHom R X d i) (S := Spec (.of R)),
        MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]
    rw [normalizedNashIterateHom_succ]
    exact inferInstanceAs (IsIso (normalizedNashBlowupHom R (normalizedNashIterate R X d i) d ≫
      normalizedNashIterateHom R X d i))

/-- If the `i`-th normalized Nash iterate is smooth, so is every later iterate. -/
theorem smooth_normalizedNashIterate_of_le {i j : ℕ} (hij : i ≤ j)
    [h : Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] :
    Smooth (normalizedNashIterate R X d j ↘ Spec (.of R)) := by
  induction hij with
  | refl => exact h
  | @step j _ _ =>
    have := smoothOfRelativeDimension_normalizedNashBlowup R (normalizedNashIterate R X d j) d
    exact SmoothOfRelativeDimension.smooth d
      (normalizedNashBlowup R (normalizedNashIterate R X d j) d ↘ Spec (.of R))

/-- The normalized Nash iteration resolves `X` if and only if it resolves the `i`-th normalized Nash
iterate of `X`. -/
theorem normalizedNashIterationResolves_normalizedNashIterate_iff (i : ℕ) :
    NormalizedNashIterationResolves R (normalizedNashIterate R X d i) d ↔
      NormalizedNashIterationResolves R X d := by
  have key (j : ℕ) :
      Smooth (normalizedNashIterate R (normalizedNashIterate R X d i) d j ↘ Spec (.of R)) ↔
        Smooth (normalizedNashIterate R X d (i + j) ↘ Spec (.of R)) := by
    rw [← HomIsOver.comp_over (f := (normalizedNashIterateAddIso R X d i j).hom)
      (S := Spec (.of R)), MorphismProperty.cancel_left_of_respectsIso @Smooth]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨i + j, (key j).mp hj⟩, fun ⟨j, _⟩ ↦ ⟨j, (key j).mpr ?_⟩⟩
  exact smooth_normalizedNashIterate_of_le R X d (Nat.le_add_left j i)

/-- The normalized Nash iteration resolves `X` exactly when some iterate is smooth of relative
dimension `d`: if an iterate is smooth, the next one is smooth of relative dimension `d`. -/
theorem normalizedNashIterationResolves_iff_exists_smoothOfRelativeDimension :
    NormalizedNashIterationResolves R X d ↔
      ∃ i, SmoothOfRelativeDimension d (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  ⟨fun ⟨i, _⟩ ↦
      ⟨i + 1, smoothOfRelativeDimension_normalizedNashBlowup R (normalizedNashIterate R X d i) d⟩,
    fun ⟨i, _⟩ ↦ ⟨i, SmoothOfRelativeDimension.smooth d _⟩⟩

variable {R X} in
/-- **The normalized Nash iterates of a scheme with dense smooth locus have dense smooth
locus.** -/
theorem dense_smoothLocus_normalizedNashIterate
    (hX : Dense ((X ↘ Spec (.of R)).smoothLocus : Set X)) (i : ℕ) :
    Dense ((normalizedNashIterate R X d i ↘ Spec (.of R)).smoothLocus :
      Set (normalizedNashIterate R X d i)) :=
  match i with
  | 0 => hX
  | i + 1 => dense_smoothLocus_normalizedNashBlowup R (normalizedNashIterate R X d i) d

section Dense

variable {R X d} (h : Dense (smoothLocusOfDim R X d : Set X))

include h

/-- If the smooth locus of dimension `d` of `X` is dense, so is that of every
normalized Nash iterate. -/
theorem dense_smoothLocusOfDim_normalizedNashIterate (i : ℕ) :
    Dense (smoothLocusOfDim R (normalizedNashIterate R X d i) d :
      Set (normalizedNashIterate R X d i)) :=
  match i with
  | 0 => h
  | i + 1 => dense_smoothLocusOfDim_normalizedNashBlowup R (normalizedNashIterate R X d i) d

/-- **The normalized Nash iterates are modifications of `X`** when the smooth locus of dimension `d`
is dense. -/
theorem isModification_normalizedNashIterateHom (i : ℕ) :
    IsModification (normalizedNashIterateHom R X d i) := by
  induction i with
  | zero =>
    rw [normalizedNashIterateHom_zero]
    exact inferInstanceAs (IsModification (𝟙 X))
  | succ i ih =>
    have : _root_.IsReduced R := (affine_isReduced_iff (.of R)).mp inferInstance
    have := isModification_normalizedNashBlowupHom
      (dense_smoothLocusOfDim_normalizedNashIterate h i)
    rw [normalizedNashIterateHom_succ]
    exact inferInstanceAs
      (IsModification (normalizedNashBlowupHom R (normalizedNashIterate R X d i) d ≫
        normalizedNashIterateHom R X d i))

/-- A smooth normalized Nash iterate is smooth of relative dimension `d`, when the smooth locus of
dimension `d` of `X` is dense. -/
theorem smoothOfRelativeDimension_normalizedNashIterate (i : ℕ)
    [Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] :
    SmoothOfRelativeDimension d (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  smoothOfRelativeDimension_of_dense_smoothLocusOfDim
    (dense_smoothLocusOfDim_normalizedNashIterate h i)

/-- **The normalized Nash iteration is stationary once it reaches a smooth scheme.** If the smooth
locus of dimension `d` of `X` is dense and the `i`-th iterate is smooth, the iterates of the `i`-th
iterate all map isomorphically to it. -/
theorem isIso_normalizedNashIterateHom_normalizedNashIterate (i : ℕ)
    [Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] (j : ℕ) :
    IsIso (normalizedNashIterateHom R (normalizedNashIterate R X d i) d j) :=
  have := smoothOfRelativeDimension_normalizedNashIterate h i
  inferInstance

/-- If the smooth locus of dimension `d` of `X` is dense and the `i`-th normalized Nash iterate is
smooth, every later iterate is isomorphic to it over `X`. -/
theorem exists_iso_normalizedNashIterate_of_smooth {i j : ℕ} (hij : i ≤ j)
    [Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] :
    ∃ e : normalizedNashIterate R X d j ≅ normalizedNashIterate R X d i,
      e.hom ≫ normalizedNashIterateHom R X d i = normalizedNashIterateHom R X d j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hij
  have := isIso_normalizedNashIterateHom_normalizedNashIterate h i j
  refine ⟨(normalizedNashIterateAddIso R X d i j).symm ≪≫
    asIso (normalizedNashIterateHom R _ d j), ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.inv_comp_eq,
    normalizedNashIterateAddIso_hom_normalizedNashIterateHom]

end Dense

end Normal

end Noetherian

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- **The normalized Nash iterates of a scheme pure of dimension `d` are pure of dimension
`d`.** -/
theorem isPureDimensional_normalizedNashIterate {d : ℕ} (hd : IsPureDimensional d X) (i : ℕ) :
    IsPureDimensional d (normalizedNashIterate k X d i) :=
  match i with
  | 0 => hd
  | i + 1 => isPureDimensional_normalizedNashBlowup k (normalizedNashIterate k X d i) d

variable (k X) in
/-- **The normalized Nash iteration in dimension `1` resolves every scheme** locally of finite type
over a perfect field, at the first step. -/
theorem normalizedNashIterationResolves_one [PerfectField k] :
    NormalizedNashIterationResolves k X 1 :=
  have := smoothOfRelativeDimension_one_normalizedNashBlowup k X
  ⟨1, SmoothOfRelativeDimension.smooth 1 (normalizedNashBlowup k X 1 ↘ Spec (.of k))⟩

end Field

end

end TauCeti.AlgebraicGeometry
