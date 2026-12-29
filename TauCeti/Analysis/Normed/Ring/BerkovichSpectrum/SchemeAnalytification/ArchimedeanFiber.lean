/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ArchimedeanFiber
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SchemeAnalytification
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic

import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Topology.Maps.Strict.Basic
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.LocalAtTarget

/-!
# The archimedean fibre of the Berkovich analytification of a scheme over `ℤ`

Let `X` be a scheme over `Spec ℤ`. Its complex points are the morphisms `Spec ℂ → X`
(`TauCeti.SchemePointTopology.Points`), with the chart topology
`TauCeti.SchemePointTopology.topology`. A complex point `x` gives the point
`TauCeti.SchemeAnalytification.ofComplexPoint x` of the analytification `(X / ℤ)^an`: the image
`x(∗)` of the closed point of `Spec ℂ`, with the absolute value `a ↦ ‖x^♯ a‖` on the residue
field `κ(x(∗))`, where `x^♯ : κ(x(∗)) → ℂ` is the embedding induced by `x`. It lies over the usual
absolute value `|·|_∞` of `ℤ`. This file shows that the fibre of `(X / ℤ)^an → M(ℤ)` over `|·|_∞` is
`X(ℂ)` modulo complex conjugation, as a topological space, extending
`TauCeti.AffineAnalytification.archimedeanFiberHomeomorph` from affine schemes to all schemes:

* `TauCeti.SchemeAnalytification.ofComplexPoint_chartPoint`: on the complex points of an affine
  chart `Spec A → X`, the map is the affine map `TauCeti.AffineAnalytification.ofComplexPoint`
  followed by the chart `TauCeti.SchemeAnalytification.affineChart`. It is natural in `X`
  (`TauCeti.SchemeAnalytification.map_ofComplexPoint`).
* `TauCeti.SchemeAnalytification.exists_ofComplexPoint_eq`,
  `TauCeti.SchemeAnalytification.range_ofComplexPoint`: every point over `|·|_∞` comes from a
  complex point.
* `TauCeti.SchemeAnalytification.ofComplexPoint_eq_ofComplexPoint_iff`: two complex points give the
  same point exactly when they are equal or complex conjugate.
* `TauCeti.SchemeAnalytification.isProperMap_ofComplexPoint`: the map from complex points to the
  analytification is proper, with no finiteness or separation hypothesis on `X`.
* `TauCeti.SchemeAnalytification.archimedeanFiberHomeomorph`: the resulting homeomorphism from the
  quotient of `X(ℂ)` by complex conjugation (`TauCeti.SchemeAnalytification.conjSetoid`) onto the
  fibre of `TauCeti.SchemeAnalytification.toSpectrum` over `|·|_∞`.

## Implementation notes

Every statement is reduced to the affine case. A complex point `x` and its image both lie over an
affine open `W` of `X` containing `x(∗)`. The complex points of `W` form an open subspace of `X(ℂ)`
(`TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint`, which needs the open units of `ℂ`), the
points of `(W / ℤ)^an` form an open subspace of `(X / ℤ)^an`
(`TauCeti.SchemeAnalytification.isOpenEmbedding_affineChart`), and the first is exactly the
preimage of the second. Properness is local on the target (`Continuous.isProperMap_of_locally`),
and over such a chart it follows from the affine case
(`IsProperMap.restrictPreimage_range_of_isInducing`).

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.5 and §3.4.
* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.1.
-/

public section

open CategoryTheory AlgebraicGeometry Set Topology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti.SchemeAnalytification

open SchemePointTopology (Points chartPoint)

variable {X Y : Over (Spec (CommRingCat.of ℤ))}

/-- The point of the analytification `(X / ℤ)^an` given by a complex point `x : Spec ℂ → X`: the
image `x(∗)` of the closed point, with the absolute value `a ↦ ‖x^♯ a‖` on the residue field
`κ(x(∗))`, where `x^♯ : κ(x(∗)) → ℂ` is the embedding induced by `x`
(`TauCeti.SchemeAnalytification.ofComplexPoint_seminorm_apply`). It lies over the usual absolute
value of `ℤ` (`TauCeti.SchemeAnalytification.toSpectrum_ofComplexPoint`). -/
-- The body is exposed: the seminorm of `ofComplexPoint x` lives on the residue field at its point,
-- which consumers must identify definitionally with the residue field at `x(∗)`.
@[expose] noncomputable def ofComplexPoint (x : Points (R := ℂ) X.hom) :
    SchemeAnalytification X where
  point := x.val (IsLocalRing.closedPoint ℂ)
  seminorm := (Spectrum.normPoint : Spectrum ℂ).toMulRingSeminorm.comp
    (X.left.descResidueField (Scheme.stalkClosedPointTo x.val)).hom
  seminorm_algebraMap_le c := by simp [eq_intCast, Int.norm_eq_abs]

/-- The point of `X` under `TauCeti.SchemeAnalytification.ofComplexPoint x` is `x(∗)`. -/
@[simp]
theorem ofComplexPoint_point (x : Points (R := ℂ) X.hom) :
    (ofComplexPoint x).point = x.val (IsLocalRing.closedPoint ℂ) :=
  (rfl)

/-- The absolute value of `TauCeti.SchemeAnalytification.ofComplexPoint x` is `a ↦ ‖x^♯ a‖`, for the
embedding `x^♯ : κ(x(∗)) → ℂ` induced by `x`. -/
@[simp]
theorem ofComplexPoint_seminorm_apply (x : Points (R := ℂ) X.hom)
    (a : X.left.residueField (ofComplexPoint x).point) :
    (ofComplexPoint x).seminorm a =
      ‖X.left.descResidueField (Scheme.stalkClosedPointTo x.val) (a :
        X.left.residueField (x.val (IsLocalRing.closedPoint ℂ)))‖ :=
  (MulRingSeminorm.comp_apply _ _ _).trans (Spectrum.normPoint_apply _)

/-- The point `TauCeti.SchemeAnalytification.ofComplexPoint x` lies over the usual absolute value
`|·|_∞` of `ℤ`. -/
@[simp]
theorem toSpectrum_ofComplexPoint (x : Points (R := ℂ) X.hom) :
    toSpectrum (ofComplexPoint x) = Spectrum.normPoint :=
  Spectrum.eq_normPoint_iff.2 fun c ↦ by
    simp only [toSpectrum_apply, ofComplexPoint_seminorm_apply, eq_intCast]
    exact (congrArg norm (map_intCast
      (X.left.descResidueField (Scheme.stalkClosedPointTo x.val)).hom c)).trans
        (by simp [Int.norm_eq_abs])

/-- `TauCeti.SchemeAnalytification.ofComplexPoint` is natural: for a morphism `g : X ⟶ Y` over
`Spec ℤ`, `TauCeti.SchemeAnalytification.map g` corresponds to composing complex points with `g`. -/
@[simp]
theorem map_ofComplexPoint (g : X ⟶ Y) (x : Points (R := ℂ) X.hom) :
    map g (ofComplexPoint x) = ofComplexPoint (SchemePointTopology.map g.left (Over.w g) x) := by
  have h : SchemePointTopology.map g.left (Over.w g) x =
      ⟨x.val ≫ g.left, by rw [Category.assoc, Over.w g, x.property]⟩ :=
    Subtype.ext (SchemePointTopology.map_val _ _ x)
  rw [h]
  refine ext rfl fun a ↦ ?_
  have hc := Scheme.descResidueField_stalkClosedPointTo_comp g.left x.val
  simp only [ofComplexPoint_seminorm_apply, map_seminorm_apply]
  exact congrArg norm (ConcreteCategory.congr_hom hc a).symm

/-- At `TauCeti.SchemeAnalytification.ofComplexPoint x`, the absolute value `|f|` of a section `f`
over an open containing `x(∗)` is the norm of the complex number `f(x)`. Not a simp lemma: `simp`
unfolds the abbreviation `TauCeti.SchemeAnalytification.evalAt`. -/
theorem evalAt_ofComplexPoint (U : X.left.Opens) (f : Γ(X.left, U)) (x : Points (R := ℂ) X.hom)
    (h : (ofComplexPoint x).point ∈ U) :
    evalAt U f (ofComplexPoint x) h = ‖x.val.sectionValue f‖ := by
  rw [evalAt, ofComplexPoint_seminorm_apply,
    Scheme.Hom.sectionValue_of_apply_closedPoint_mem x.val h]
  exact congrArg norm (ConcreteCategory.congr_hom
    (Scheme.residue_descResidueField (Scheme.stalkClosedPointTo x.val))
    (X.left.presheaf.germ U _ h f))

/-! ### Reduction to affine charts -/

section Chart

variable {A : Type} [CommRing A]

/-- On the affine scheme `Spec A`, `TauCeti.SchemeAnalytification.ofComplexPoint` is the affine
map `TauCeti.AffineAnalytification.ofComplexPoint`, through
`TauCeti.SchemeAnalytification.specHomeomorph` and `Spec.homEquivAlgHom`. -/
theorem specHomeomorph_ofComplexPoint (φ : A →ₐ[ℤ] ℂ) :
    specHomeomorph A (ofComplexPoint (X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ A))))
      (Spec.homEquivAlgHom.symm φ)) = AffineAnalytification.ofComplexPoint φ :=
  AffineAnalytification.ext fun a ↦ by
    rw [specHomeomorph_apply, AffineAnalytification.ofComplexPoint_apply]
    refine (evalAt_ofComplexPoint ⊤ _ _ trivial).trans ?_
    rw [Scheme.Hom.sectionValue_homEquivAlgHom_symm, Iso.inv_hom_id_apply]

/-- **Affine charts.** On the complex points of an affine chart `ι : Spec A → X`,
`TauCeti.SchemeAnalytification.ofComplexPoint` is the affine map
`TauCeti.AffineAnalytification.ofComplexPoint` followed by the chart
`TauCeti.SchemeAnalytification.affineChart`. -/
theorem ofComplexPoint_chartPoint (ι : Spec (CommRingCat.of A) ⟶ X.left)
    (hι : ι ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) (φ : A →ₐ[ℤ] ℂ) :
    ofComplexPoint (chartPoint X.hom (CommAlgCat.of ℤ A) ι hι φ) =
      affineChart ι hι (AffineAnalytification.ofComplexPoint φ) := by
  rw [SchemePointTopology.chartPoint_eq_map_comp_homEquivAlgHom_symm, Function.comp_apply]
  -- `chartPoint` composes with `ι`; restate `ι` as the underlying morphism of `Over.homMk ι hι`
  -- (definitionally, `Over.homMk_left`) to apply the naturality `map_ofComplexPoint`.
  change ofComplexPoint (SchemePointTopology.map
    (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ A)))) ι hι).left
      (Over.w _) _) = _
  rw [← map_ofComplexPoint, affineChart_apply, ← specHomeomorph_ofComplexPoint,
    Homeomorph.symm_apply_apply]

end Chart

/-- A complex point `x` with `x(∗)` in an affine open `W` is a complex point of `W`. -/
private theorem exists_chartPoint_eq {W : X.left.Opens} (hW : IsAffineOpen W)
    (x : Points (R := ℂ) X.hom) (hx : x.val (IsLocalRing.closedPoint ℂ) ∈ W) :
    ∃ φ, chartPoint X.hom (CommAlgCat.of ℤ Γ(X.left, W)) hW.fromSpec
      (specZIsTerminal.hom_ext _ _) φ = x :=
  (SchemePointTopology.mem_range_chartPoint_iff_closedPoint X.hom
    (CommAlgCat.of ℤ Γ(X.left, W)) hW.fromSpec (specZIsTerminal.hom_ext _ _) x).2
      (by simpa only [hW.opensRange_fromSpec] using hx)

/-- The map from complex points to the analytification is continuous. -/
@[fun_prop, continuity]
theorem continuous_ofComplexPoint : Continuous (ofComplexPoint (X := X)) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := x.val (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨φ, rfl⟩ := exists_chartPoint_eq hW x hxW
  rw [← (SchemePointTopology.isOpenEmbedding_chartPoint X.hom (CommAlgCat.of ℤ Γ(X.left, W))
    hW.fromSpec (specZIsTerminal.hom_ext _ _)).continuousAt_iff]
  have h : ofComplexPoint ∘ chartPoint X.hom (CommAlgCat.of ℤ Γ(X.left, W)) hW.fromSpec
      (specZIsTerminal.hom_ext _ _) =
      affineChart hW.fromSpec (specZIsTerminal.hom_ext _ _) ∘
        AffineAnalytification.ofComplexPoint :=
    funext (ofComplexPoint_chartPoint _ _)
  rw [h]
  exact ((affineChart _ _).continuous.comp
    AffineAnalytification.continuous_ofComplexPoint).continuousAt

/-- Complex conjugation of a complex point does not change its image in the analytification. -/
@[simp]
theorem ofComplexPoint_conj (x : Points (R := ℂ) X.hom) :
    ofComplexPoint (SchemePointTopology.mapAlgHom (Complex.conjAe.toAlgHom.restrictScalars ℤ) x) =
      ofComplexPoint x := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := x.val (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨φ, rfl⟩ := exists_chartPoint_eq hW x hxW
  rw [SchemePointTopology.mapAlgHom_chartPoint, ofComplexPoint_chartPoint,
    ofComplexPoint_chartPoint, AffineAnalytification.ofComplexPoint_conj]

/-- Two complex points give the same point of the analytification exactly when they are equal or
complex conjugate. -/
theorem ofComplexPoint_eq_ofComplexPoint_iff {x x' : Points (R := ℂ) X.hom} :
    ofComplexPoint x = ofComplexPoint x' ↔ x' = x ∨
      x' = SchemePointTopology.mapAlgHom (Complex.conjAe.toAlgHom.restrictScalars ℤ) x := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hp : x'.val (IsLocalRing.closedPoint ℂ) = x.val (IsLocalRing.closedPoint ℂ) := by
    simpa using congrArg point h.symm
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := x.val (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨φ, rfl⟩ := exists_chartPoint_eq hW x hxW
  obtain ⟨φ', rfl⟩ := exists_chartPoint_eq hW x' (hp ▸ hxW)
  rw [ofComplexPoint_chartPoint, ofComplexPoint_chartPoint] at h
  rcases AffineAnalytification.ofComplexPoint_eq_ofComplexPoint_iff.1
    ((isOpenEmbedding_affineChart _ _).injective h) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (SchemePointTopology.mapAlgHom_chartPoint _ _ _ _ _ _).symm

/-- **Points over the archimedean point.** Every point of `(X / ℤ)^an` over the usual absolute value
of `ℤ` comes from a complex point of `X`. -/
theorem exists_ofComplexPoint_eq {y : SchemeAnalytification X}
    (hy : toSpectrum y = Spectrum.normPoint) :
    ∃ x : Points (R := ℂ) X.hom, ofComplexPoint x = y := by
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y.point) trivial
  obtain ⟨z, rfl⟩ : y ∈ range (affineChart hW.fromSpec (specZIsTerminal.hom_ext _ _)) := by
    rw [range_affineChart, mem_ofPred_eq, hW.range_fromSpec]
    exact hyW
  rw [toSpectrum_affineChart] at hy
  obtain ⟨φ, rfl⟩ := AffineAnalytification.exists_ofComplexPoint_eq hy
  exact ⟨_, ofComplexPoint_chartPoint _ _ φ⟩

/-- The image of the complex points in `(X / ℤ)^an` is the fibre of the structure map over the
usual absolute value of `ℤ`. -/
theorem range_ofComplexPoint :
    range (ofComplexPoint (X := X)) = toSpectrum ⁻¹' {Spectrum.normPoint} := by
  ext y
  exact ⟨by rintro ⟨x, rfl⟩; exact toSpectrum_ofComplexPoint x, exists_ofComplexPoint_eq⟩

/-- The map from complex points to `(X / ℤ)^an` is proper, so in particular closed. There is no
finiteness or separation hypothesis on `X`: properness is local on the target, and over the image
of an affine chart it is the affine statement
`TauCeti.AffineAnalytification.isProperMap_ofComplexPoint`. -/
theorem isProperMap_ofComplexPoint : IsProperMap (ofComplexPoint (X := X)) := by
  refine continuous_ofComplexPoint.isProperMap_of_locally fun y ↦ ?_
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y.point) trivial
  have ha := isOpenEmbedding_affineChart hW.fromSpec (specZIsTerminal.hom_ext _ _)
  have hrange :
      range (affineChart hW.fromSpec (specZIsTerminal.hom_ext _ _)) = {y | y.point ∈ W} := by
    rw [range_affineChart, hW.range_fromSpec]
    rfl
  refine ⟨⟨_, ha.isOpen_range⟩, by rw [TopologicalSpace.Opens.mem_mk, hrange]; exact hyW, ?_⟩
  refine AffineAnalytification.isProperMap_ofComplexPoint.restrictPreimage_range_of_isInducing
    (SchemePointTopology.isOpenEmbedding_chartPoint X.hom (CommAlgCat.of ℤ Γ(X.left, W))
      hW.fromSpec (specZIsTerminal.hom_ext _ _)).isInducing ha.isInducing
    (funext (ofComplexPoint_chartPoint _ _)) ?_
  ext x
  simp only [mem_preimage, hrange, mem_ofPred_eq, ofComplexPoint_point]
  exact ⟨fun hx ↦ by
    simpa only [hW.opensRange_fromSpec] using
      (SchemePointTopology.mem_range_chartPoint_iff_closedPoint X.hom
        (CommAlgCat.of ℤ Γ(X.left, W)) hW.fromSpec (specZIsTerminal.hom_ext _ _) x).1 hx,
    fun hx ↦ exists_chartPoint_eq hW x hx⟩

/-! ### The archimedean fibre -/

variable (X) in
/-- The equivalence relation on the complex points of `X` identifying a point `x` with its complex
conjugate (`TauCeti.SchemeAnalytification.conjSetoid_apply`). It is the kernel of
`TauCeti.SchemeAnalytification.ofComplexPoint`. -/
noncomputable def conjSetoid : Setoid (Points (R := ℂ) X.hom) :=
  Setoid.ker ofComplexPoint

/-- Two complex points are related by `TauCeti.SchemeAnalytification.conjSetoid` exactly when they
are equal or complex conjugate. -/
@[simp]
theorem conjSetoid_apply {x x' : Points (R := ℂ) X.hom} :
    conjSetoid X x x' ↔
      x' = x ∨ x' = SchemePointTopology.mapAlgHom (Complex.conjAe.toAlgHom.restrictScalars ℤ) x :=
  Setoid.ker_def.trans ofComplexPoint_eq_ofComplexPoint_iff

/-- **The archimedean fibre.** The fibre of the structure map `(X / ℤ)^an → M(ℤ)` over the usual
absolute value `|·|_∞` of `ℤ` is homeomorphic to the complex points of `X` modulo complex
conjugation, the class of `x` going to `TauCeti.SchemeAnalytification.ofComplexPoint x`. It is the
first isomorphism theorem `Homeomorph.quotientKerEquivRange` for the map
`TauCeti.SchemeAnalytification.ofComplexPoint`, which is strict because it is proper, hence
closed. -/
noncomputable def archimedeanFiberHomeomorph :
    Quotient (conjSetoid X) ≃ₜ
      {y : SchemeAnalytification X // toSpectrum y = Spectrum.normPoint} :=
  (Homeomorph.quotientKerEquivRange
    (isProperMap_ofComplexPoint.isClosedMap.isStrictMap continuous_ofComplexPoint)).trans
    ((Homeomorph.refl _).subtype fun y ↦ (Set.ext_iff.1 range_ofComplexPoint y).trans Iff.rfl)

/-- `TauCeti.SchemeAnalytification.archimedeanFiberHomeomorph` sends the class of a complex point
`x` to `TauCeti.SchemeAnalytification.ofComplexPoint x`. -/
@[simp]
theorem coe_archimedeanFiberHomeomorph_mk (x : Points (R := ℂ) X.hom) :
    (archimedeanFiberHomeomorph (Quotient.mk _ x) : SchemeAnalytification X) =
      ofComplexPoint x := by
  -- Both factors send `x` to `ofComplexPoint x` by construction. `rw` and `simp` cannot unfold
  -- the composite, which is typed by `Setoid.ker ofComplexPoint` rather than `conjSetoid X`.
  rfl

/-- The inverse of `TauCeti.SchemeAnalytification.archimedeanFiberHomeomorph` sends
`TauCeti.SchemeAnalytification.ofComplexPoint x` to the class of `x`. -/
@[simp]
theorem archimedeanFiberHomeomorph_symm_apply (x : Points (R := ℂ) X.hom) :
    archimedeanFiberHomeomorph.symm ⟨ofComplexPoint x, toSpectrum_ofComplexPoint x⟩ =
      Quotient.mk (conjSetoid X) x :=
  archimedeanFiberHomeomorph.symm_apply_eq.2 <|
    Subtype.ext (coe_archimedeanFiberHomeomorph_mk x).symm

end TauCeti.SchemeAnalytification
