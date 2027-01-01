/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.JMap
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Nagata
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Normalization.Nagata
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# The compactified coarse moduli scheme of a moduli problem

Let `𝒫` be a moduli problem on elliptic curves over `R`-schemes with a coarse moduli scheme `M(𝒫)`
affine over `Spec R`. The `j`-invariant gives a morphism `M(𝒫) ⟶ 𝔸¹_j ⊆ ℙ¹_j`, and the
**compactified coarse moduli scheme** (`CoarseModuliData.compactification`) is the normalization of
`ℙ¹_j` in `M(𝒫)`, for Mathlib's relative normalization `Scheme.Hom.normalization`. This is the
construction of Katz and Mazur, 8.6: no generalized elliptic curves are used.

The affine line `𝔸¹_j` is the chart `projectiveLine.polynomialChartι R 0`, whose complement is the
image of `projectiveLine.infinitySection`. When `M(𝒫)` is integral over `𝔸¹_j`, for instance when
`𝒫` is finite over `Ell/R`, the part of the compactification over `𝔸¹_j` is `M(𝒫)`, so that `M(𝒫)`
is the open complement of the fibre over infinity. If moreover `R[X]` is a Nagata ring, `M(𝒫)` is of
finite type over the `j`-line and reduced, the compactification is finite over `ℙ¹_j`, and so it is
proper over `Spec R`.

The compactification is characterized by maps out of it
(`CoarseModuliData.existsUnique_toCompactification_comp_eq`): every factorization of
`M(𝒫) ⟶ ℙ¹_j` through a scheme integral over `ℙ¹_j` receives a unique morphism from it. A normal
scheme finite over `ℙ¹_j` through which `M(𝒫) ⟶ ℙ¹_j` factors need not be the compactification, as
it can have further connected components. No connectedness and no smoothness is asserted.

## Main definitions

* `TauCeti.AlgebraicGeometry.CoarseModuliData.toProjectiveJLine`: the morphism `M(𝒫) ⟶ ℙ¹_j`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.compactification`: the normalization of `ℙ¹_j` in
  `M(𝒫)`, with its morphisms `C.toCompactification` from `M(𝒫)` and
  `C.compactificationToProjectiveJLine` to `ℙ¹_j`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.compactificationMap`: the morphism of
  compactifications over `ℙ¹_j` induced by a morphism of moduli problems. It is a case of
  `TauCeti.AlgebraicGeometry.CoarseModuliData.compactificationMapOfHom`, for a morphism of coarse
  moduli schemes over the `j`-line.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_toCompactification`: the restriction
  of the compactification to `𝔸¹_j` is `M(𝒫)`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isOpenImmersion_toCompactification` and
  `TauCeti.AlgebraicGeometry.CoarseModuliData.compl_range_toCompactification`: `M(𝒫)` is the open
  complement of the fibre over infinity.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isFinite_compactificationToProjectiveJLine` and
  `TauCeti.AlgebraicGeometry.CoarseModuliData.isProper_compactificationToProjectiveJLine_over`:
  finiteness over `ℙ¹_j` and properness over `Spec R`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.2.2 and 8.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.CoarseModuliData

variable {R : Type u} [CommRing R] {P P' P'' : ModuliProblem (Spec (.of R))}
  (C : CoarseModuliData P) (C' : CoarseModuliData P') (C'' : CoarseModuliData P'')

/-! ### The morphism to the projective `j`-line -/

/-- The morphism `M(𝒫) ⟶ ℙ¹_j` given by the `j`-invariant: the `j`-map to the affine line followed
by the inclusion of the chart of `ℙ¹` whose complement is the infinity section. -/
noncomputable def toProjectiveJLine : C.M ⟶ projectiveLine R :=
  C.toJLine ≫ projectiveLine.polynomialChartι R 0

theorem toProjectiveJLine_def :
    C.toProjectiveJLine = C.toJLine ≫ projectiveLine.polynomialChartι R 0 :=
  (rfl)

/-- The morphism to the projective `j`-line is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem toProjectiveJLine_over :
    C.toProjectiveJLine ≫ (projectiveLine R ↘ Spec (.of R)) = C.structureMap := by
  rw [toProjectiveJLine_def, Category.assoc, projectiveLine.polynomialChartι_over, algebraMap_eq,
    toJLine_comp_SpecMap_C]

/-- The morphisms to the projective `j`-line are compatible with morphisms of moduli problems. -/
@[reassoc (attr := simp)]
theorem map_toProjectiveJLine (φ : P ⟶ P') :
    C.map C' φ ≫ C'.toProjectiveJLine = C.toProjectiveJLine := by
  rw [toProjectiveJLine_def, toProjectiveJLine_def, map_toJLine_assoc]

instance isAffineHom_toProjectiveJLine [IsAffineHom C.structureMap] :
    IsAffineHom C.toProjectiveJLine := by
  rw [toProjectiveJLine_def]
  infer_instance

instance locallyOfFiniteType_toProjectiveJLine [LocallyOfFiniteType C.toJLine] :
    LocallyOfFiniteType C.toProjectiveJLine := by
  rw [toProjectiveJLine_def]
  infer_instance

/-! ### The compactification -/

variable [IsAffineHom C.structureMap] [IsAffineHom C'.structureMap] [IsAffineHom C''.structureMap]

/-- The **compactified coarse moduli scheme** of a moduli problem over `R` (Katz–Mazur 8.6): the
normalization of the projective `j`-line in the coarse moduli scheme. -/
noncomputable abbrev compactification : Scheme.{u} := C.toProjectiveJLine.normalization

/-- The canonical morphism from the coarse moduli scheme to its compactification. -/
noncomputable abbrev toCompactification : C.M ⟶ C.compactification :=
  C.toProjectiveJLine.toNormalization

/-- The morphism from the compactification to the projective `j`-line. -/
noncomputable abbrev compactificationToProjectiveJLine : C.compactification ⟶ projectiveLine R :=
  C.toProjectiveJLine.fromNormalization

/-- The morphism from the compactification to the projective `j`-line extends the one from the
coarse moduli scheme. -/
theorem toCompactification_comp_compactificationToProjectiveJLine :
    C.toCompactification ≫ C.compactificationToProjectiveJLine = C.toProjectiveJLine :=
  Scheme.Hom.toNormalization_fromNormalization _

/-- **The universal property of the compactification.** Every factorization of `M(𝒫) ⟶ ℙ¹_j`
through a scheme `T` integral over `ℙ¹_j` receives a unique morphism from the compactification. -/
theorem existsUnique_toCompactification_comp_eq {T : Scheme.{u}} (t : T ⟶ projectiveLine R)
    [IsIntegralHom t] (τ : C.M ⟶ T) (hτ : τ ≫ t = C.toProjectiveJLine) :
    ∃! β : C.compactification ⟶ T, β ≫ t = C.compactificationToProjectiveJLine ∧
      C.toCompactification ≫ β = τ := by
  simpa only [Category.comp_id] using
    C.toProjectiveJLine.existsUnique_toNormalization_comp_eq t (𝟙 _) τ
      (by rw [hτ, Category.comp_id])

/-- The morphism of compactified coarse moduli schemes induced by a morphism `f : M(𝒫) ⟶ M(𝒫')` over
the projective `j`-line. -/
noncomputable def compactificationMapOfHom (f : C.M ⟶ C'.M)
    (hf : f ≫ C'.toProjectiveJLine = C.toProjectiveJLine) :
    C.compactification ⟶ C'.compactification :=
  C.toProjectiveJLine.normalizationMap C'.toProjectiveJLine f hf

section OfHom

variable (f : C.M ⟶ C'.M) (hf : f ≫ C'.toProjectiveJLine = C.toProjectiveJLine)

/-- The induced morphism of compactifications is integral. -/
instance isIntegralHom_compactificationMapOfHom :
    IsIntegralHom (C.compactificationMapOfHom C' f hf) :=
  inferInstanceAs (IsIntegralHom (Scheme.Hom.normalizationMap _ _ _ _))

/-- The induced morphism of compactifications is a morphism over the projective `j`-line. -/
@[reassoc (attr := simp)]
theorem compactificationMapOfHom_comp_compactificationToProjectiveJLine :
    C.compactificationMapOfHom C' f hf ≫ C'.compactificationToProjectiveJLine =
      C.compactificationToProjectiveJLine :=
  Scheme.Hom.normalizationMap_fromNormalization _ _ _ _

/-- The induced morphism of compactifications extends the morphism of coarse moduli schemes. -/
@[reassoc (attr := simp)]
theorem toCompactification_comp_compactificationMapOfHom :
    C.toCompactification ≫ C.compactificationMapOfHom C' f hf = f ≫ C'.toCompactification :=
  Scheme.Hom.toNormalization_normalizationMap _ _ _ _

/-- A morphism of compactifications over the projective `j`-line which extends the morphism `f` of
coarse moduli schemes is the one induced by `f`. -/
theorem eq_compactificationMapOfHom {β : C.compactification ⟶ C'.compactification}
    (h : β ≫ C'.compactificationToProjectiveJLine = C.compactificationToProjectiveJLine)
    (h' : C.toCompactification ≫ β = f ≫ C'.toCompactification) :
    β = C.compactificationMapOfHom C' f hf :=
  Scheme.Hom.normalization.hom_ext _ _ _ C'.compactificationToProjectiveJLine
    (by rw [h', toCompactification_comp_compactificationMapOfHom]) h (by simp)

/-- The identity of a coarse moduli scheme induces the identity of the compactification. -/
@[simp]
theorem compactificationMapOfHom_id :
    C.compactificationMapOfHom C (𝟙 _) (Category.id_comp _) = 𝟙 _ :=
  C.toProjectiveJLine.normalizationMap_id

/-- The induced morphisms of compactifications are compatible with composition. -/
@[reassoc (attr := simp)]
theorem compactificationMapOfHom_comp (g : C'.M ⟶ C''.M)
    (hg : g ≫ C''.toProjectiveJLine = C'.toProjectiveJLine) :
    C.compactificationMapOfHom C' f hf ≫ C'.compactificationMapOfHom C'' g hg =
      C.compactificationMapOfHom C'' (f ≫ g) (by rw [Category.assoc, hg, hf]) :=
  C.toProjectiveJLine.normalizationMap_comp _ _ _ _ _ _

/-- An isomorphism of coarse moduli schemes over the projective `j`-line induces an isomorphism of
compactifications. -/
instance isIso_compactificationMapOfHom [IsIso f] : IsIso (C.compactificationMapOfHom C' f hf) :=
  C.toProjectiveJLine.isIso_normalizationMap C'.toProjectiveJLine f hf

end OfHom

/-- The isomorphism of compactified coarse moduli schemes induced by an isomorphism
`e : M(𝒫) ≅ M(𝒫')` over the projective `j`-line. -/
noncomputable def compactificationIsoOfIso (e : C.M ≅ C'.M)
    (he : e.hom ≫ C'.toProjectiveJLine = C.toProjectiveJLine) :
    C.compactification ≅ C'.compactification :=
  asIso (C.compactificationMapOfHom C' e.hom he)

@[simp]
theorem compactificationIsoOfIso_hom (e : C.M ≅ C'.M)
    (he : e.hom ≫ C'.toProjectiveJLine = C.toProjectiveJLine) :
    (C.compactificationIsoOfIso C' e he).hom = C.compactificationMapOfHom C' e.hom he :=
  (rfl)

@[simp]
theorem compactificationIsoOfIso_inv (e : C.M ≅ C'.M)
    (he : e.hom ≫ C'.toProjectiveJLine = C.toProjectiveJLine) :
    (C.compactificationIsoOfIso C' e he).inv =
      C'.compactificationMapOfHom C e.inv (by rw [← he, Iso.inv_hom_id_assoc]) := by
  refine ((Iso.hom_comp_eq_id _).mp ?_).symm
  rw [compactificationIsoOfIso_hom, compactificationMapOfHom_comp]
  simp

/-- The morphism of compactified coarse moduli schemes induced by a morphism of moduli problems. -/
noncomputable def compactificationMap (φ : P ⟶ P') : C.compactification ⟶ C'.compactification :=
  C.compactificationMapOfHom C' (C.map C' φ) (C.map_toProjectiveJLine C' φ)

/-- The morphism of compactifications induced by a morphism of moduli problems is integral. -/
instance isIntegralHom_compactificationMap (φ : P ⟶ P') :
    IsIntegralHom (C.compactificationMap C' φ) :=
  C.isIntegralHom_compactificationMapOfHom C' _ _

/-- The induced morphism of compactifications is a morphism over the projective `j`-line. -/
@[reassoc (attr := simp)]
theorem compactificationMap_comp_compactificationToProjectiveJLine (φ : P ⟶ P') :
    C.compactificationMap C' φ ≫ C'.compactificationToProjectiveJLine =
      C.compactificationToProjectiveJLine :=
  C.compactificationMapOfHom_comp_compactificationToProjectiveJLine C' _ _

/-- The induced morphism of compactifications extends the morphism of coarse moduli schemes. -/
@[reassoc (attr := simp)]
theorem toCompactification_comp_compactificationMap (φ : P ⟶ P') :
    C.toCompactification ≫ C.compactificationMap C' φ = C.map C' φ ≫ C'.toCompactification :=
  C.toCompactification_comp_compactificationMapOfHom C' _ _

/-- A morphism of compactifications over the projective `j`-line which extends the morphism of
coarse moduli schemes induced by `φ` is the one induced by `φ`. -/
theorem eq_compactificationMap (φ : P ⟶ P') {β : C.compactification ⟶ C'.compactification}
    (h : β ≫ C'.compactificationToProjectiveJLine = C.compactificationToProjectiveJLine)
    (h' : C.toCompactification ≫ β = C.map C' φ ≫ C'.toCompactification) :
    β = C.compactificationMap C' φ :=
  C.eq_compactificationMapOfHom C' _ _ h h'

/-- The identity of a moduli problem induces the identity of the compactification. -/
@[simp]
theorem compactificationMap_id : C.compactificationMap C (𝟙 P) = 𝟙 _ :=
  (C.eq_compactificationMap C (𝟙 P) (by simp) (by simp)).symm

/-- The induced morphisms of compactifications are compatible with composition. -/
@[reassoc (attr := simp)]
theorem compactificationMap_comp (φ : P ⟶ P') (ψ : P' ⟶ P'') :
    C.compactificationMap C' φ ≫ C'.compactificationMap C'' ψ =
      C.compactificationMap C'' (φ ≫ ψ) :=
  C.eq_compactificationMap C'' (φ ≫ ψ) (by simp) (by simp)

/-- An isomorphism of moduli problems induces an isomorphism of compactifications. For the identity
this shows that the compactification does not depend on the choice of coarse moduli scheme. -/
instance isIso_compactificationMap (φ : P ⟶ P') [IsIso φ] : IsIso (C.compactificationMap C' φ) :=
  ⟨C'.compactificationMap C (inv φ), by simp, by simp⟩

/-! ### The open part over the affine `j`-line -/

section Integral

variable [IsIntegralHom C.toJLine]

/-- **The compactification restricts to the coarse moduli scheme over the affine `j`-line**: the
square formed by `M(𝒫)`, its compactification and the two `j`-lines is a pullback. -/
theorem isPullback_toCompactification :
    IsPullback C.toCompactification C.toJLine
      C.compactificationToProjectiveJLine (projectiveLine.polynomialChartι R 0) :=
  C.toProjectiveJLine.isPullback_toNormalization_of_comp_eq C.toJLine
    (projectiveLine.polynomialChartι R 0) C.toProjectiveJLine_def.symm

/-- The coarse moduli scheme is an open subscheme of its compactification. -/
instance isOpenImmersion_toCompactification :
    IsOpenImmersion C.toCompactification :=
  MorphismProperty.of_isPullback C.isPullback_toCompactification.flip
    (inferInstanceAs (IsOpenImmersion (projectiveLine.polynomialChartι R 0)))

/-- The coarse moduli scheme is the preimage of the affine `j`-line in the compactification. -/
theorem range_toCompactification :
    Set.range C.toCompactification =
      C.compactificationToProjectiveJLine ⁻¹'
        Set.range (projectiveLine.polynomialChartι R 0) :=
  Scheme.Pullback.range_fst_of_isPullback C.isPullback_toCompactification

/-- **The coarse moduli scheme is the complement of the fibre over infinity** in its
compactification. -/
theorem compl_range_toCompactification :
    (Set.range C.toCompactification)ᶜ =
      C.compactificationToProjectiveJLine ⁻¹' Set.range (projectiveLine.infinitySection R) := by
  rw [range_toCompactification, projectiveLine.range_infinitySection, Set.preimage_compl]

end Integral

/-! ### Finiteness and properness -/

section Finite

variable [LocallyOfFiniteType C.toJLine] [IsReduced C.M] [Ring.IsNagata R[X]]

/-- **The compactification is finite over the projective `j`-line** when the coarse moduli scheme is
reduced and of finite type over the affine `j`-line, and `R[X]` is a Nagata ring. -/
instance isFinite_compactificationToProjectiveJLine :
    IsFinite C.compactificationToProjectiveJLine :=
  C.toProjectiveJLine.isFinite_fromNormalization_of_isNagata_of_locallyOfFiniteType
    fun _ hU ↦ projectiveLine.isNagata_of_isAffineOpen hU

/-- **The compactified coarse moduli scheme is proper over `Spec R`**, being finite over the
projective line. -/
theorem isProper_compactificationToProjectiveJLine_over :
    IsProper (C.compactificationToProjectiveJLine ≫ (projectiveLine R ↘ Spec (.of R))) :=
  inferInstance

end Finite

end TauCeti.AlgebraicGeometry.CoarseModuliData
