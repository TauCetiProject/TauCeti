/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GlobalSections

/-!
# The zero morphism of projective Weierstrass models

Let `W₁` and `W₂` be Weierstrass curves over a commutative ring `R`. The **zero morphism**
`projModelZeroHom W₁ W₂ : projModel W₁ ⟶ projModel W₂` is the constant map to the zero section:
the structure morphism of `projModel W₁` followed by the zero section `O₂ = [0 : 1 : 0]` of
`projModel W₂`. For an elliptic curve `W₁ = W₂` it is multiplication by `0`.

Over a field, the isogenies `W₁ → W₂` are the dominant morphisms of projective models carrying
`O₁` to `O₂` (`TauCeti.Isogeny.equivProjModelHom`). The zero morphism also carries `O₁` to `O₂`,
but it lies outside this correspondence, as it induces no embedding of function fields. Its image
is the image of the zero section, which is closed and misses the chart `D₊(Z)`, so over a nonzero
ring it is not dominant. Nor is it finite: otherwise the structure morphism of `projModel W₁` would
be finite, hence affine, and so an isomorphism, the global functions of `projModel W₁` being the
constants (`WeierstrassCurve.isIso_appTop_projModelOver`); then the zero section of `projModel W₁`
would be an isomorphism too, but it misses `D₊(Z)`.

The zero morphism factors through `Spec R`, so it pulls every line bundle back to the trivial one
as soon as line bundles on `Spec R` are trivial, for instance over a local ring. It absorbs
composition: preceded by a morphism over `Spec R`, or followed by a morphism carrying `O₂` to the
zero section, such as the morphism of an isogeny on either side, it is again the zero morphism.

## Main definitions

* `WeierstrassCurve.projModelZeroHom`: the zero morphism `projModel W₁ ⟶ projModel W₂`.

## Main results

* `WeierstrassCurve.projModelZeroHom_apply` and `WeierstrassCurve.range_projModelZeroHom`: every
  point goes to the zero section, and the image is that of the zero section; over a field, every
  point goes to the origin (`WeierstrassCurve.projModelZeroHom_apply_eq_projModelZeroPoint`).
* `WeierstrassCurve.comp_projModelZeroHom` and `WeierstrassCurve.projModelZeroHom_comp`: the zero
  morphism absorbs composition on either side.
* `WeierstrassCurve.projModelMulBy_zero`: multiplication by `0` is the zero morphism.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_projModelZeroHom`: the zero morphism pulls
  every line bundle back to the trivial one.
* `WeierstrassCurve.not_isDominant_projModelZeroHom` and
  `WeierstrassCurve.not_isFinite_projModelZeroHom`: over a nonzero ring the zero morphism is
  neither dominant nor finite.
* `TauCeti.Isogeny.toProjModelHom_ne_projModelZeroHom`: the zero morphism is not the morphism of
  an isogeny.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

section CommRing

variable {R : Type u} [CommRing R] (W₁ W₂ : WeierstrassCurve R)

/-- **The zero morphism** `projModel W₁ ⟶ projModel W₂` of projective Weierstrass models: the
constant map to the zero section, the structure morphism of `projModel W₁` followed by the zero
section of `projModel W₂`. -/
noncomputable def projModelZeroHom : W₁.projModel ⟶ W₂.projModel :=
  W₁.projModelOver ≫ W₂.projModelZero

/-- The defining formula of `projModelZeroHom`. -/
theorem projModelZeroHom_def : projModelZeroHom W₁ W₂ = W₁.projModelOver ≫ W₂.projModelZero :=
  (rfl)

/-- The zero morphism lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem projModelZeroHom_projModelOver :
    projModelZeroHom W₁ W₂ ≫ W₂.projModelOver = W₁.projModelOver := by
  rw [projModelZeroHom_def, Category.assoc, projModelZero_projModelOver, Category.comp_id]

/-- The zero morphism is a morphism of schemes over `Spec R`. -/
instance isOver_projModelZeroHom : (projModelZeroHom W₁ W₂).IsOver (Spec (.of R)) :=
  ⟨by rw [over_projModel, over_projModel, projModelZeroHom_projModelOver]⟩

/-- The zero morphism carries the zero section to the zero section. -/
@[reassoc (attr := simp)]
theorem projModelZero_comp_projModelZeroHom :
    W₁.projModelZero ≫ projModelZeroHom W₁ W₂ = W₂.projModelZero := by
  rw [projModelZeroHom_def, projModelZero_projModelOver_assoc]

/-- **The zero morphism sends every point to the zero section**: a point `x` goes to the point of
the zero section over the image of `x` in `Spec R`. -/
@[simp]
theorem projModelZeroHom_apply (x : W₁.projModel) :
    projModelZeroHom W₁ W₂ x = W₂.projModelZero (W₁.projModelOver x) := by
  rw [projModelZeroHom_def, Scheme.Hom.comp_apply]

/-- The image of the zero morphism is the image of the zero section, the complement of the chart
`D₊(Z)` (`WeierstrassCurve.range_projModelZero`). -/
theorem range_projModelZeroHom :
    Set.range (projModelZeroHom W₁ W₂) = Set.range W₂.projModelZero := by
  -- the structure morphism is surjective, having the zero section as a section
  have h : Function.Surjective W₁.projModelOver := fun s ↦
    ⟨W₁.projModelZero s, by rw [← Scheme.Hom.comp_apply, projModelZero_projModelOver]; rfl⟩
  rw [← h.range_comp]
  exact congrArg Set.range (funext (projModelZeroHom_apply W₁ W₂))

variable {W₁ W₂} in
/-- **The zero morphism absorbs precomposition** with a morphism over `Spec R`, such as the
morphism of an isogeny. -/
@[reassoc (attr := simp)]
theorem comp_projModelZeroHom {W₀ : WeierstrassCurve R} (f : W₀.projModel ⟶ W₁.projModel)
    [f.IsOver (Spec (.of R))] : f ≫ projModelZeroHom W₁ W₂ = projModelZeroHom W₀ W₂ := by
  rw [projModelZeroHom_def, projModelZeroHom_def, ← Category.assoc, ← over_projModel W₁,
    comp_over, over_projModel]

variable {W₂} in
/-- **The zero morphism absorbs postcomposition** with a morphism carrying the zero section to the
zero section, such as the morphism of an isogeny
(`TauCeti.Isogeny.projModelZero_comp_toProjModelHom`). -/
@[reassoc (attr := simp)]
theorem projModelZeroHom_comp {W₃ : WeierstrassCurve R} {g : W₂.projModel ⟶ W₃.projModel}
    (hg : W₂.projModelZero ≫ g = W₃.projModelZero) :
    projModelZeroHom W₁ W₂ ≫ g = projModelZeroHom W₁ W₃ := by
  rw [projModelZeroHom_def, projModelZeroHom_def, Category.assoc, hg]

/-- **Multiplication by `0` is the zero morphism**, as on the elliptic curve `toEllipticCurveGeom W`
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_zero_left`). -/
@[simp]
theorem projModelMulBy_zero (W : WeierstrassCurve R) [W.IsElliptic] :
    W.projModelMulBy 0 = projModelZeroHom W W := by
  simpa [Hom.one_def, projModelZeroHom_def] using
    W.comp_projModelMulBy (𝟙 (Over.mk W.projModelOver)) 0

variable {W₂} in
/-- Over a nonzero ring the zero section of a projective Weierstrass model is not surjective: it
misses the chart `D₊(Z)`, which is nonempty, its ring of functions being the coordinate ring of
the affine equation. -/
private theorem exists_notMem_range_projModelZero [Nontrivial R] :
    ∃ x, x ∉ Set.range W₂.projModelZero := by
  have : Nontrivial (W₂.toProjective.ChartRing 2) :=
    W₂.toProjective.chartRingTwoEquivCoordinateRing.surjective.nontrivial
  obtain ⟨p⟩ : Nonempty (Spec (.of (W₂.toProjective.ChartRing 2))) := inferInstance
  refine ⟨W₂.chartι 2 p, fun h ↦ (W₂.mem_range_projModelZero_iff _).mp h ?_⟩
  rw [← opensRange_chartι]
  exact ⟨p, rfl⟩

/-- **Over a nonzero ring the zero morphism is not dominant**: its image is that of the zero
section, which is closed and misses the nonempty chart `D₊(Z)`. -/
theorem not_isDominant_projModelZeroHom [Nontrivial R] : ¬IsDominant (projModelZeroHom W₁ W₂) := by
  intro h
  obtain ⟨x, hx⟩ := exists_notMem_range_projModelZero (W₂ := W₂)
  have hle := closure_minimal (range_projModelZeroHom W₁ W₂).le
    W₂.projModelZero.isClosedEmbedding.isClosed_range
  rw [h.denseRange.closure_range] at hle
  exact hx (hle (Set.mem_univ x))

/-- **Over a nonzero ring the zero morphism is not finite.** If it were, then so would be the
structure morphism of `projModel W₁`, the zero section of `projModel W₂` being separated. The
projective model of `W₁` would then be affine with global functions `R`
(`WeierstrassCurve.isIso_appTop_projModelOver`), so its structure morphism would be an
isomorphism, and so would be its zero section, which however misses the nonempty chart `D₊(Z)`. -/
theorem not_isFinite_projModelZeroHom [Nontrivial R] : ¬IsFinite (projModelZeroHom W₁ W₂) := by
  intro h
  rw [projModelZeroHom_def] at h
  have : IsFinite W₁.projModelOver := IsFinite.of_comp _ W₂.projModelZero
  have : IsAffine W₁.projModel := isAffine_of_isAffineHom W₁.projModelOver
  have : IsIso W₁.projModelOver :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (arrowIsoSpecΓOfIsAffine W₁.projModelOver)).mpr
        (inferInstanceAs (IsIso (Spec.map W₁.projModelOver.appTop)))
  have : IsIso W₁.projModelZero := by
    rw [IsIso.eq_inv_of_inv_hom_id W₁.projModelZero_projModelOver]
    infer_instance
  obtain ⟨x, hx⟩ := exists_notMem_range_projModelZero (W₂ := W₁)
  exact hx (W₁.projModelZero.surjective x)

end CommRing

section Field

variable {K : Type u} [Field K] (W₁ W₂ : WeierstrassCurve K)

/-- Over a field, **the zero morphism is the constant map to the origin** `O`. -/
theorem projModelZeroHom_apply_eq_projModelZeroPoint [W₂.IsElliptic] (x : W₁.projModel) :
    projModelZeroHom W₁ W₂ x = W₂.projModelZeroPoint := by
  rw [projModelZeroHom_apply, coe_projModelZeroPoint,
    Subsingleton.elim (W₁.projModelOver x) (IsLocalRing.closedPoint K)]

end Field

end WeierstrassCurve

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open WeierstrassCurve

variable {R : Type u} [CommRing R] (W₁ W₂ : WeierstrassCurve R)

/-- **The zero morphism pulls every line bundle back to the trivial one**, provided line bundles
on `Spec R` are trivial, for instance over a local ring
(`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isLocalRing`): the zero morphism
factors through `Spec R`. -/
@[simp]
theorem pullback_projModelZeroHom [Subsingleton (LineBundleClass (Spec (.of R)))]
    (a : LineBundleClass W₂.projModel) : pullback (projModelZeroHom W₁ W₂) a = 1 := by
  rw [projModelZeroHom_def, ← pullback_comp, Subsingleton.elim (pullback W₂.projModelZero a) 1,
    pullback_one]

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.Isogeny

open WeierstrassCurve

variable {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The zero morphism is not the morphism of an isogeny**: the morphism of an isogeny is
dominant, and the zero morphism is not (`WeierstrassCurve.not_isDominant_projModelZeroHom`). -/
theorem toProjModelHom_ne_projModelZeroHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.toProjModelHom.hom ≠ projModelZeroHom W₁ W₂ := fun h ↦
  not_isDominant_projModelZeroHom W₁ W₂ (h ▸ inferInstance)

end TauCeti.Isogeny
