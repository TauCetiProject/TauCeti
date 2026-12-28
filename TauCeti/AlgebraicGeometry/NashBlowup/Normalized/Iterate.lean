/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Normalized
public import TauCeti.AlgebraicGeometry.Scheme.CopointedIterate
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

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
* `TauCeti.AlgebraicGeometry.NormalizedNashIterationResolves R X d`: some iterate is smooth over
  `R`.

The iterates are those of `TauCeti.AlgebraicGeometry.schemeIterate` for the operation
`normalizedNashBlowupOver d`, so the general results of
`TauCeti.AlgebraicGeometry.Scheme.CopointedIterate` apply to them. In particular the `j`-th iterate
of `Yᵢ` is `Yᵢ₊ⱼ`, by `TauCeti.AlgebraicGeometry.schemeIterateAddIso`.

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
* `TauCeti.AlgebraicGeometry.isEmpty_normalizedNashIterate`: in any other dimension the
  iterates after `X` itself are empty.
* `TauCeti.AlgebraicGeometry.isIso_normalizedNashIterateHom_normalizedNashIterate`: once an iterate
  after `X` itself is smooth, the iteration is stationary. If `X_sm^{(d)}` is dense, this also holds
  for `X` itself.
* `TauCeti.AlgebraicGeometry.normalizedNashIterationResolves_normalizedNashIterate_iff`: the
  iteration resolves `X` if and only if it resolves any given iterate of `X`.
* `TauCeti.AlgebraicGeometry.normalizedNashIterationResolves_one`: over a perfect field the
  iteration in dimension `1` resolves every `X` pure of dimension `1`, at the first step.

## Implementation notes

`Yᵢ₊₁` is the normalized Nash blowup of `Yᵢ` by definition (`normalizedNashIterate_succ` is `rfl`),
and its structure morphism to `Spec R` is by definition that of the normalized Nash blowup. The
structure morphism is an instance depending on the scheme, so one cannot rewrite with
`normalizedNashIterate_succ`. Instead the inductive steps below apply a statement on
`normalizedNashBlowup R (normalizedNashIterate R X d i) d` directly to
`normalizedNashIterate R X d (i + 1)`. For the maps to `X` this step is made once, in
`normalizedNashIterateHom_mem`.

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

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Ring.IsUniversallyJapanese R]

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

/-- The map from the normalized Nash blowup, as a morphism of schemes locally of finite type over
`Spec R`. -/
def normalizedNashBlowupOverHom (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory) :
    normalizedNashBlowupOver d Y ⟶ Y :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  ObjectProperty.homMk (Over.homMk (normalizedNashBlowupHom R Y.obj.left d)
    (HomIsOver.comp_over (f := normalizedNashBlowupHom R Y.obj.left d) (S := Spec (.of R))))

/-- The map from the normalized Nash blowup is proper. -/
instance isProper_normalizedNashBlowupOverHom_left (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory) :
    IsProper (normalizedNashBlowupOverHom d Y).hom.left :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  inferInstanceAs (IsProper (normalizedNashBlowupHom R Y.obj.left d))

/-- The normalized Nash blowup in dimension `d` of a smooth scheme is smooth of relative dimension
`d`. -/
theorem smoothOfRelativeDimension_normalizedNashBlowupOver [IsNormalScheme (Spec (.of R))] (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory)
    (h : Smooth Y.obj.hom) : SmoothOfRelativeDimension d (normalizedNashBlowupOver d Y).obj.hom :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  haveI : Smooth (Y.obj.left ↘ Spec (.of R)) := h
  smoothOfRelativeDimension_normalizedNashBlowup R Y.obj.left d

/-- The normalized Nash blowup of a smooth scheme is smooth. -/
theorem smooth_normalizedNashBlowupOver [IsNormalScheme (Spec (.of R))] (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory)
    (h : Smooth Y.obj.hom) : Smooth (normalizedNashBlowupOver d Y).obj.hom :=
  haveI := smoothOfRelativeDimension_normalizedNashBlowupOver d Y h
  SmoothOfRelativeDimension.smooth d _

/-- The map from the normalized Nash blowup in dimension `d` of a scheme smooth of relative
dimension `d` is an isomorphism. -/
theorem isIso_normalizedNashBlowupOverHom_left [IsNormalScheme (Spec (.of R))] (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory)
    (h : SmoothOfRelativeDimension d Y.obj.hom) :
    IsIso (normalizedNashBlowupOverHom d Y).hom.left :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  haveI : SmoothOfRelativeDimension d (Y.obj.left ↘ Spec (.of R)) := h
  inferInstanceAs (IsIso (normalizedNashBlowupHom R Y.obj.left d))

variable (R)

variable (X : Scheme.{u}) [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] (d : ℕ)

/-- The `i`-th **normalized Nash iterate** `Yᵢ` of `X` in dimension `d`: `Y₀ = X`, and `Yᵢ₊₁` is the
normalized Nash blowup of `Yᵢ` in dimension `d`. -/
abbrev normalizedNashIterate (i : ℕ) : Scheme.{u} :=
  schemeIterate (normalizedNashBlowupOver (R := R) d) X i

/-- The composite map `Yᵢ ⟶ Yᵢ₋₁ ⟶ ⋯ ⟶ X` from the `i`-th normalized Nash iterate to `X`. -/
abbrev normalizedNashIterateHom (i : ℕ) : normalizedNashIterate R X d i ⟶ X :=
  schemeIterateHom (normalizedNashBlowupOverHom (R := R) d) X i

/-- The `(i + 1)`-th normalized Nash iterate is the normalized Nash blowup of the `i`-th. -/
theorem normalizedNashIterate_succ (i : ℕ) :
    normalizedNashIterate R X d (i + 1) =
      normalizedNashBlowup R (normalizedNashIterate R X d i) d :=
  rfl

/-- The map from the `(i + 1)`-th normalized Nash iterate to `X` is the map from the normalized Nash
blowup of the `i`-th iterate followed by the map from the `i`-th iterate. -/
@[simp]
theorem normalizedNashIterateHom_succ (i : ℕ) :
    normalizedNashIterateHom R X d (i + 1) =
      normalizedNashBlowupHom R (normalizedNashIterate R X d i) d ≫
        normalizedNashIterateHom R X d i :=
  schemeIterateHom_succ (normalizedNashBlowupOverHom d) X i

variable {R X d} in
/-- A property of morphisms that contains the identities and is stable under composition holds for
the map from every normalized Nash iterate to `X` if it holds for the map from the normalized Nash
blowup of every iterate. For the `i`-th iterate one may assume that the property holds for its map
to `X`. -/
theorem normalizedNashIterateHom_mem (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    (h : ∀ i, P (normalizedNashIterateHom R X d i) →
      P (normalizedNashBlowupHom R (normalizedNashIterate R X d i) d)) (i : ℕ) :
    P (normalizedNashIterateHom R X d i) :=
  schemeIterateHom_mem (normalizedNashBlowupOverHom d) X P h i

/-- The normalized Nash iterates of a scheme quasi-compact over the base are quasi-compact over the
base. -/
instance quasiCompact_normalizedNashIterate [QuasiCompact (X ↘ Spec (.of R))] (i : ℕ) :
    QuasiCompact (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  quasiCompact_schemeIterate (normalizedNashBlowupOverHom d) X i

/-- The normalized Nash iterates of a scheme separated over the base are separated over the base. -/
instance isSeparated_normalizedNashIterate [IsSeparated (X ↘ Spec (.of R))] (i : ℕ) :
    IsSeparated (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  isSeparated_schemeIterate (normalizedNashBlowupOverHom d) X i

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
    (h : d ≠ e) {i : ℕ} (hi : i ≠ 0) : IsEmpty (normalizedNashIterate R X d i) :=
  have : IsEmpty (normalizedNashIterate R X d 1) := isEmpty_normalizedNashBlowup R X d h
  isEmpty_schemeIterate_of_le (normalizedNashBlowupOverHom d) X (Nat.one_le_iff_ne_zero.mpr hi)

/-- The **normalized Nash iteration resolves** `X` if some normalized Nash iterate of `X` in
dimension `d` is smooth over the base. This is meant for `X` pure of dimension `d` over a field,
with dense smooth locus. For other `d` an iterate can be smooth because it is empty. -/
abbrev NormalizedNashIterationResolves : Prop :=
  IterationResolves (normalizedNashBlowupOver (R := R) d) X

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
    IsIso (normalizedNashIterateHom R X d i) :=
  isIso_schemeIterateHom X (isIso_normalizedNashBlowupOverHom_left d) i

/-- If the `i`-th normalized Nash iterate is smooth, so is every later iterate. -/
theorem smooth_normalizedNashIterate_of_le {i j : ℕ} (hij : i ≤ j)
    [Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] :
    Smooth (normalizedNashIterate R X d j ↘ Spec (.of R)) :=
  smooth_schemeIterate_of_le _ X (smooth_normalizedNashBlowupOver d) hij

/-- The normalized Nash iteration resolves `X` if and only if it resolves the `i`-th normalized Nash
iterate of `X`. -/
theorem normalizedNashIterationResolves_normalizedNashIterate_iff (i : ℕ) :
    NormalizedNashIterationResolves R (normalizedNashIterate R X d i) d ↔
      NormalizedNashIterationResolves R X d :=
  iterationResolves_schemeIterate_iff _ X (smooth_normalizedNashBlowupOver d) i

/-- The normalized Nash iteration resolves `X` exactly when some iterate is smooth of relative
dimension `d`: if an iterate is smooth, the next one is smooth of relative dimension `d`. -/
theorem normalizedNashIterationResolves_iff_exists_smoothOfRelativeDimension :
    NormalizedNashIterationResolves R X d ↔
      ∃ i, SmoothOfRelativeDimension d (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  iterationResolves_iff_exists_smoothOfRelativeDimension _ X
    (smoothOfRelativeDimension_normalizedNashBlowupOver d)

variable {R X} in
/-- **The normalized Nash iterates of a scheme with dense smooth locus have dense smooth locus.**
The hypothesis on `X` is needed only for `Y₀ = X`: all other iterates have dense smooth locus for
every `X`. -/
theorem dense_smoothLocus_normalizedNashIterate {i : ℕ}
    (hX : i = 0 → Dense ((X ↘ Spec (.of R)).smoothLocus : Set X)) :
    Dense ((normalizedNashIterate R X d i ↘ Spec (.of R)).smoothLocus :
      Set (normalizedNashIterate R X d i)) :=
  match i with
  | 0 => hX rfl
  | i + 1 => dense_smoothLocus_normalizedNashBlowup R (normalizedNashIterate R X d i) d

variable {R X d} in
/-- If the smooth locus of dimension `d` of `X` is dense, so is that of every normalized Nash
iterate. The hypothesis on `X` is needed only for `Y₀ = X`. -/
theorem dense_smoothLocusOfDim_normalizedNashIterate {i : ℕ}
    (h : i = 0 → Dense (smoothLocusOfDim R X d : Set X)) :
    Dense (smoothLocusOfDim R (normalizedNashIterate R X d i) d :
      Set (normalizedNashIterate R X d i)) :=
  match i with
  | 0 => h rfl
  | i + 1 => dense_smoothLocusOfDim_normalizedNashBlowup R (normalizedNashIterate R X d i) d

variable {R X d} in
/-- **The normalized Nash iterates are modifications of `X`** when the smooth locus of dimension `d`
is dense. -/
theorem isModification_normalizedNashIterateHom (h : Dense (smoothLocusOfDim R X d : Set X))
    (i : ℕ) : IsModification (normalizedNashIterateHom R X d i) := by
  have : _root_.IsReduced R := (affine_isReduced_iff (.of R)).mp inferInstance
  refine normalizedNashIterateHom_mem @IsModification (fun i _ ↦ ?_) i
  exact isModification_normalizedNashBlowupHom
    (dense_smoothLocusOfDim_normalizedNashIterate fun _ ↦ h)

section Dense

variable {R X d} {i : ℕ} (h : i = 0 → Dense (smoothLocusOfDim R X d : Set X))

include h

/-- A smooth normalized Nash iterate `Yᵢ` is smooth of relative dimension `d`, if `i ≠ 0` or the
smooth locus of dimension `d` of `X` is dense. -/
theorem smoothOfRelativeDimension_normalizedNashIterate
    [Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] :
    SmoothOfRelativeDimension d (normalizedNashIterate R X d i ↘ Spec (.of R)) :=
  smoothOfRelativeDimension_of_dense_smoothLocusOfDim
    (dense_smoothLocusOfDim_normalizedNashIterate h)

/-- **The normalized Nash iteration is stationary once it reaches a smooth scheme.** If the `i`-th
iterate is smooth, the iterates of the `i`-th iterate all map isomorphically to it. For `i = 0` the
smooth locus of dimension `d` of `X` has to be dense. -/
theorem isIso_normalizedNashIterateHom_normalizedNashIterate
    [Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] (j : ℕ) :
    IsIso (normalizedNashIterateHom R (normalizedNashIterate R X d i) d j) :=
  have := smoothOfRelativeDimension_normalizedNashIterate h
  inferInstance

/-- If the `i`-th normalized Nash iterate is smooth, every later iterate is isomorphic to it over
`X`. For `i = 0` the smooth locus of dimension `d` of `X` has to be dense. -/
theorem exists_iso_normalizedNashIterate_of_smooth {j : ℕ} (hij : i ≤ j)
    [Smooth (normalizedNashIterate R X d i ↘ Spec (.of R))] :
    ∃ e : normalizedNashIterate R X d j ≅ normalizedNashIterate R X d i,
      e.hom ≫ normalizedNashIterateHom R X d i = normalizedNashIterateHom R X d j :=
  have := smoothOfRelativeDimension_normalizedNashIterate h
  exists_iso_schemeIterate X (isIso_normalizedNashBlowupOverHom_left d) hij

end Dense

end Normal

end Noetherian

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- **The normalized Nash iterates of a scheme pure of dimension `d` are pure of dimension
`d`.** The hypothesis on `X` is needed only for `Y₀ = X`: all other iterates are pure of dimension
`d` for every `X`. -/
theorem isPureDimensional_normalizedNashIterate {d i : ℕ} (hd : i = 0 → IsPureDimensional d X) :
    IsPureDimensional d (normalizedNashIterate k X d i) :=
  match i with
  | 0 => hd rfl
  | i + 1 => isPureDimensional_normalizedNashBlowup k (normalizedNashIterate k X d i) d

variable (k X) in
/-- **The normalized Nash iteration resolves every curve** over a perfect field, at the first step.
Here a curve is a scheme locally of finite type and pure of dimension `1`. The statement holds for
every `X` locally of finite type, but for other `X` the first iterate in dimension `1` retains only
the one-dimensional part of `X`. -/
theorem normalizedNashIterationResolves_one [PerfectField k] :
    NormalizedNashIterationResolves k X 1 :=
  have := smoothOfRelativeDimension_one_normalizedNashBlowup k X
  (iterationResolves_iff _ X).mpr
    ⟨1, SmoothOfRelativeDimension.smooth 1 (normalizedNashBlowup k X 1 ↘ Spec (.of k))⟩

end Field

end

end TauCeti.AlgebraicGeometry
