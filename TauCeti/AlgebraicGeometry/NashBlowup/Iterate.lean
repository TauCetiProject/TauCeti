/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Setting
public import TauCeti.AlgebraicGeometry.Scheme.CopointedIterate
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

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
* `TauCeti.AlgebraicGeometry.NashIterationResolves R X d`: some iterate is smooth over `R`.

The iterates are those of `TauCeti.AlgebraicGeometry.schemeIterate` for the operation
`nashBlowupOver d`, so the general results of `TauCeti.AlgebraicGeometry.Scheme.CopointedIterate`
apply to them. In particular the `j`-th iterate of `X⁽ⁱ⁾` is `X⁽ⁱ⁺ʲ⁾`, by
`TauCeti.AlgebraicGeometry.schemeIterateAddIso`.

## Main results

* `TauCeti.AlgebraicGeometry.dense_smoothLocus_nashIterate`: the iterates of a scheme with dense
  smooth locus have dense smooth locus.
* `TauCeti.AlgebraicGeometry.isPureDimensional_nashIterate`: over a field, the iterates of a scheme
  pure of dimension `d` are pure of dimension `d`.
* `TauCeti.AlgebraicGeometry.isModification_nashIterateHom`: the iterates are modifications of `X`
  when `X_sm^{(d)}` is dense.
* `TauCeti.AlgebraicGeometry.isIso_nashIterateHom`: if `X` is smooth of relative dimension `d`, its
  iterates are all isomorphic to `X`.
* `TauCeti.AlgebraicGeometry.isEmpty_nashIterate`: in any other dimension the iterates after `X`
  itself are empty.
* `TauCeti.AlgebraicGeometry.isIso_nashIterateHom_nashIterate`: once an iterate after `X`
  itself is smooth, the iteration is stationary. If `X_sm^{(d)}` is dense, this also holds for `X`
  itself.
* `TauCeti.AlgebraicGeometry.nashIterationResolves_nashIterate_iff`: the iteration resolves `X` if
  and only if it resolves any given iterate of `X`.

## Implementation notes

`X⁽ⁱ⁺¹⁾` is the Nash blowup of `X⁽ⁱ⁾` by definition (`nashIterate_succ` is `rfl`), and its structure
morphism to `Spec R` is by definition that of the Nash blowup. The structure morphism is an instance
depending on the scheme, so one cannot rewrite with `nashIterate_succ`. Instead the inductive steps
below apply a statement on `nashBlowup R (nashIterate R X d i) d` directly to
`nashIterate R X d (i + 1)`. For the maps to `X` this step is made once, in `nashIterateHom_mem`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305, proof of
  Theorem 2.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Noetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- The Nash blowup in dimension `d` as an operation on schemes locally of finite type over
`Spec R`. The Nash iterates are the iterates of this operation. -/
@[expose]
def nashBlowupOver (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory) :
    (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  ⟨.mk (nashBlowup R Y.obj.left d ↘ Spec (.of R)), locallyOfFiniteType_nashBlowup R Y.obj.left d⟩

/-- The projection of the Nash blowup, as a morphism of schemes locally of finite type over
`Spec R`. -/
def nashBlowupOverHom (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory) :
    nashBlowupOver d Y ⟶ Y :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  ObjectProperty.homMk (Over.homMk (nashBlowupHom R Y.obj.left d)
    (HomIsOver.comp_over (f := nashBlowupHom R Y.obj.left d) (S := Spec (.of R))))

/-- The projection of the Nash blowup is proper. -/
instance isProper_nashBlowupOverHom_left (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory) :
    IsProper (nashBlowupOverHom d Y).hom.left :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  inferInstanceAs (IsProper (nashBlowupHom R Y.obj.left d))

/-- The Nash blowup in dimension `d` of a smooth scheme is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_nashBlowupOver (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory)
    (h : Smooth Y.obj.hom) : SmoothOfRelativeDimension d (nashBlowupOver d Y).obj.hom :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  haveI : Smooth (Y.obj.left ↘ Spec (.of R)) := h
  smoothOfRelativeDimension_nashBlowup R Y.obj.left d

/-- The Nash blowup of a smooth scheme is smooth. -/
theorem smooth_nashBlowupOver (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory)
    (h : Smooth Y.obj.hom) : Smooth (nashBlowupOver d Y).obj.hom :=
  haveI := smoothOfRelativeDimension_nashBlowupOver d Y h
  SmoothOfRelativeDimension.smooth d _

/-- The projection of the Nash blowup in dimension `d` of a scheme smooth of relative
dimension `d` is an isomorphism. -/
theorem isIso_nashBlowupOverHom_left (d : ℕ)
    (Y : (MorphismProperty.overObj @LocallyOfFiniteType (X := Spec (.of R))).FullSubcategory)
    (h : SmoothOfRelativeDimension d Y.obj.hom) : IsIso (nashBlowupOverHom d Y).hom.left :=
  letI : Y.obj.left.Over (Spec (.of R)) := ⟨Y.obj.hom⟩
  haveI : LocallyOfFiniteType (Y.obj.left ↘ Spec (.of R)) := Y.property
  haveI : SmoothOfRelativeDimension d (Y.obj.left ↘ Spec (.of R)) := h
  inferInstanceAs (IsIso (nashBlowupHom R Y.obj.left d))

variable (R)

variable (X : Scheme.{u}) [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] (d : ℕ)

/-- The `i`-th **Nash iterate** `X⁽ⁱ⁾` of `X` in dimension `d`: `X⁽⁰⁾ = X`, and `X⁽ⁱ⁺¹⁾` is the
Nash blowup of `X⁽ⁱ⁾` in dimension `d`. -/
abbrev nashIterate (i : ℕ) : Scheme.{u} :=
  schemeIterate (nashBlowupOver (R := R) d) X i

/-- The composite map `X⁽ⁱ⁾ ⟶ X⁽ⁱ⁻¹⁾ ⟶ ⋯ ⟶ X` from the `i`-th Nash iterate to `X`. -/
abbrev nashIterateHom (i : ℕ) : nashIterate R X d i ⟶ X :=
  schemeIterateHom (nashBlowupOverHom (R := R) d) X i

/-- The `(i + 1)`-th Nash iterate is the Nash blowup of the `i`-th. -/
theorem nashIterate_succ (i : ℕ) :
    nashIterate R X d (i + 1) = nashBlowup R (nashIterate R X d i) d :=
  rfl

/-- The map from the `(i + 1)`-th Nash iterate to `X` is the projection of the Nash blowup of
the `i`-th iterate followed by the map from the `i`-th iterate. -/
@[simp]
theorem nashIterateHom_succ (i : ℕ) :
    nashIterateHom R X d (i + 1) =
      nashBlowupHom R (nashIterate R X d i) d ≫ nashIterateHom R X d i :=
  schemeIterateHom_succ (nashBlowupOverHom d) X i

variable {R X d} in
/-- A property of morphisms that contains the identities and is stable under composition holds for
the map from every Nash iterate to `X` if it holds for the projection of the Nash blowup
of every iterate. For the `i`-th iterate one may assume that the property holds for its map to
`X`. -/
theorem nashIterateHom_mem (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    (h : ∀ i, P (nashIterateHom R X d i) → P (nashBlowupHom R (nashIterate R X d i) d)) (i : ℕ) :
    P (nashIterateHom R X d i) :=
  schemeIterateHom_mem (nashBlowupOverHom d) X P h i

/-- The Nash iterates of a scheme quasi-compact over the base are quasi-compact over the base. -/
instance quasiCompact_nashIterate [QuasiCompact (X ↘ Spec (.of R))] (i : ℕ) :
    QuasiCompact (nashIterate R X d i ↘ Spec (.of R)) :=
  quasiCompact_schemeIterate (nashBlowupOverHom d) X i

/-- The Nash iterates of a scheme separated over the base are separated over the base. -/
instance isSeparated_nashIterate [IsSeparated (X ↘ Spec (.of R))] (i : ℕ) :
    IsSeparated (nashIterate R X d i ↘ Spec (.of R)) :=
  isSeparated_schemeIterate (nashBlowupOverHom d) X i

/-- **The Nash iteration of a smooth scheme.** If `X` is smooth of relative dimension `d`, every
Nash iterate of `X` in dimension `d` maps isomorphically to `X`. -/
instance isIso_nashIterateHom [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] (i : ℕ) :
    IsIso (nashIterateHom R X d i) :=
  isIso_schemeIterateHom X (isIso_nashBlowupOverHom_left d) i

/-- If `X` is smooth of relative dimension `e ≠ d`, every Nash iterate of `X` in dimension `d` other
than `X` itself is empty. -/
theorem isEmpty_nashIterate {e : ℕ} [SmoothOfRelativeDimension e (X ↘ Spec (.of R))] (h : d ≠ e)
    {i : ℕ} (hi : i ≠ 0) : IsEmpty (nashIterate R X d i) :=
  have : IsEmpty (nashIterate R X d 1) := isEmpty_nashBlowup R X d h
  isEmpty_schemeIterate_of_le (nashBlowupOverHom d) X (Nat.one_le_iff_ne_zero.mpr hi)

/-- The **Nash iteration resolves** `X` if some Nash iterate of `X` in dimension `d` is smooth over
the base. This is meant for `X` pure of dimension `d` over a field, with dense smooth locus. For
other `d` an iterate can be smooth because it is empty. -/
abbrev NashIterationResolves : Prop :=
  IterationResolves (nashBlowupOver (R := R) d) X

/-- The Nash iterates of a reduced scheme are reduced. -/
instance isReduced_nashIterate [IsReduced X] (i : ℕ) : IsReduced (nashIterate R X d i) := by
  induction i with
  | zero => exact ‹IsReduced X›
  | succ i ih => exact isReduced_nashBlowup R (nashIterate R X d i) d

/-- If the `i`-th Nash iterate is smooth, so is every later iterate. -/
theorem smooth_nashIterate_of_le {i j : ℕ} (hij : i ≤ j)
    [Smooth (nashIterate R X d i ↘ Spec (.of R))] :
    Smooth (nashIterate R X d j ↘ Spec (.of R)) :=
  smooth_schemeIterate_of_le _ X (smooth_nashBlowupOver d) hij

/-- The Nash iteration resolves `X` if and only if it resolves the `i`-th Nash iterate of `X`. -/
theorem nashIterationResolves_nashIterate_iff (i : ℕ) :
    NashIterationResolves R (nashIterate R X d i) d ↔ NashIterationResolves R X d :=
  iterationResolves_schemeIterate_iff _ X (smooth_nashBlowupOver d) i

/-- The Nash iteration resolves `X` exactly when some iterate is smooth of relative dimension `d`:
if an iterate is smooth, the next one is smooth of relative dimension `d`. -/
theorem nashIterationResolves_iff_exists_smoothOfRelativeDimension :
    NashIterationResolves R X d ↔
      ∃ i, SmoothOfRelativeDimension d (nashIterate R X d i ↘ Spec (.of R)) :=
  iterationResolves_iff_exists_smoothOfRelativeDimension _ X
    (smoothOfRelativeDimension_nashBlowupOver d)

variable {R X} in
/-- **The Nash iterates of a scheme with dense smooth locus have dense smooth locus.** The
hypothesis on `X` is needed only for `X⁽⁰⁾ = X`: all other iterates have dense smooth locus for
every `X`. -/
theorem dense_smoothLocus_nashIterate {i : ℕ}
    (hX : i = 0 → Dense ((X ↘ Spec (.of R)).smoothLocus : Set X)) :
    Dense ((nashIterate R X d i ↘ Spec (.of R)).smoothLocus : Set (nashIterate R X d i)) :=
  match i with
  | 0 => hX rfl
  | i + 1 => dense_smoothLocus_nashBlowup R (nashIterate R X d i) d

variable {R X d} in
/-- If the smooth locus of dimension `d` of `X` is dense, so is that of every Nash iterate. The
hypothesis on `X` is needed only for `X⁽⁰⁾ = X`. -/
theorem dense_smoothLocusOfDim_nashIterate {i : ℕ}
    (h : i = 0 → Dense (smoothLocusOfDim R X d : Set X)) :
    Dense (smoothLocusOfDim R (nashIterate R X d i) d : Set (nashIterate R X d i)) :=
  match i with
  | 0 => h rfl
  | i + 1 => dense_smoothLocusOfDim_nashBlowup R (nashIterate R X d i) d

variable {R X d} in
/-- **The Nash iterates are modifications of `X`** when the smooth locus of dimension `d` is
dense. -/
theorem isModification_nashIterateHom (h : Dense (smoothLocusOfDim R X d : Set X)) (i : ℕ) :
    IsModification (nashIterateHom R X d i) :=
  nashIterateHom_mem @IsModification
    (fun _ _ ↦ isModification_nashBlowupHom (dense_smoothLocusOfDim_nashIterate fun _ ↦ h)) i

section Dense

variable {R X d} {i : ℕ} (h : i = 0 → Dense (smoothLocusOfDim R X d : Set X))

include h

/-- A smooth Nash iterate `X⁽ⁱ⁾` is smooth of relative dimension `d`, if `i ≠ 0` or the smooth locus
of dimension `d` of `X` is dense. -/
theorem smoothOfRelativeDimension_nashIterate [Smooth (nashIterate R X d i ↘ Spec (.of R))] :
    SmoothOfRelativeDimension d (nashIterate R X d i ↘ Spec (.of R)) :=
  smoothOfRelativeDimension_of_dense_smoothLocusOfDim (dense_smoothLocusOfDim_nashIterate h)

/-- **The Nash iteration is stationary once it reaches a smooth scheme.** If the `i`-th iterate is
smooth, the iterates of the `i`-th iterate all map isomorphically to it. For `i = 0` the smooth
locus of dimension `d` of `X` has to be dense. -/
theorem isIso_nashIterateHom_nashIterate [Smooth (nashIterate R X d i ↘ Spec (.of R))] (j : ℕ) :
    IsIso (nashIterateHom R (nashIterate R X d i) d j) :=
  have := smoothOfRelativeDimension_nashIterate h
  inferInstance

/-- If the `i`-th Nash iterate is smooth, every later iterate is isomorphic to it over `X`. For
`i = 0` the smooth locus of dimension `d` of `X` has to be dense. -/
theorem exists_iso_nashIterate_of_smooth {j : ℕ} (hij : i ≤ j)
    [Smooth (nashIterate R X d i ↘ Spec (.of R))] :
    ∃ e : nashIterate R X d j ≅ nashIterate R X d i,
      e.hom ≫ nashIterateHom R X d i = nashIterateHom R X d j :=
  have := smoothOfRelativeDimension_nashIterate h
  exists_iso_schemeIterate X (isIso_nashBlowupOverHom_left d) hij

end Dense

end Noetherian

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- **The Nash iterates of a scheme pure of dimension `d` are pure of dimension `d`.** The
hypothesis on `X` is needed only for `X⁽⁰⁾ = X`: all other iterates are pure of dimension `d` for
every `X`. -/
theorem isPureDimensional_nashIterate {d i : ℕ} (hd : i = 0 → IsPureDimensional d X) :
    IsPureDimensional d (nashIterate k X d i) :=
  match i with
  | 0 => hd rfl
  | i + 1 => isPureDimensional_nashBlowup k (nashIterate k X d i) d

end Field

end

end TauCeti.AlgebraicGeometry
