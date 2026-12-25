/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.StructurePresheaf
public import TauCeti.RingTheory.GradedAlgebra.EigenspaceRing.Away

/-!
# The homogeneous section ring of the adic Fargues–Fontaine curve

Let `R` be a perfect ring of characteristic `p`, let `𝒴` be the open subset
`D(p) ∩ D([ϖ]) ⊆ Spa(𝕎 R, 𝕎 R)` and let `q : 𝒴 → 𝒳 = 𝒴 / φ^ℤ` be the projection to the Frobenius
orbit space. When `R` is the ring of integers of a perfectoid field of characteristic `p` and `ϖ` a
pseudouniformizer, `𝒳` is the adic Fargues–Fontaine curve. This file constructs the graded ring

`P = ⨁ₙ 𝒪_𝒴(𝒴)^{φ = pⁿ}`

and the scheme `Proj P`, the schematic form of `𝒳`, and maps the rings of its standard charts to
rings of sections of `𝒪_𝒳`. The degree-zero part of `P` is `𝒪_𝒳(𝒳)`. If `f ∈ 𝒪_𝒴(𝒴)^{φ = pᵈ}`
becomes invertible on `q⁻¹U`, for an open `U ⊆ 𝒳`, then a homogeneous fraction `b / fⁿ` of degree
zero is a Frobenius-invariant function on `q⁻¹U`, that is, a section of `𝒪_𝒳` over `U`. This
defines a ring homomorphism

`P_(f) → 𝒪_𝒳(U)`

compatible with restriction in `U` and with the overlap maps `P_(f) → P_(fg)`.

In the classical description of Fargues and Fontaine, `𝒪_𝒴(𝒴)^{φ = pⁿ}` is the space
`H⁰(𝒳, 𝒪(n))` of global sections of a line bundle `𝒪(n)` on `𝒳`, which is why `P` is called the
homogeneous section ring. The bundles `𝒪(n)` are constructed in
`TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Twist`, under the hypothesis that `𝒪_𝒴` is a
sheaf. The identification of their global sections with the graded pieces of `P` is not formalized
here: the pieces are defined as the eigenspaces.

The eigenvalue `p` is a uniformizer of `ℚ_p`, so this is the curve for the local field `ℚ_p`. No
structure of `ℚ_p`-algebra on `𝒪_𝒴(𝒴)` is used: the rings are considered over `ℤ`.

## Main definitions

* `TauCeti.FarguesFontaine.sectionRing P hI`, with the grading
  `TauCeti.FarguesFontaine.sectionRingGrade P hI`: the graded ring `⨁ₙ 𝒪_𝒴(𝒴)^{φ = pⁿ}`.
* `TauCeti.FarguesFontaine.sectionRingGradeZeroEquiv P hI`: its degree-zero part is `𝒪_𝒳(𝒳)`.
* `TauCeti.FarguesFontaine.schematicCurve P hI`: the scheme `Proj` of the section ring.
* `TauCeti.FarguesFontaine.sectionRingAwayToSections`: the homomorphism `P_(f) → 𝒪_𝒳(U)`.

## Main results

* `TauCeti.FarguesFontaine.sectionRingAwayToSections_mk_eq_iff` and
  `TauCeti.FarguesFontaine.spaXPresheafι_sectionRingAwayToSections_mk_mul_pow`: the image of
  `b / fⁿ` is the function `b / fⁿ` on `q⁻¹U`.
* `TauCeti.FarguesFontaine.sectionRingAwayToSections_algebraMap_sectionRingGradeZeroEquiv`: on the
  degree-zero part `𝒪_𝒳(𝒳)` it is restriction of sections.
* `TauCeti.FarguesFontaine.spaXPresheaf_map_sectionRingAwayToSections`: compatibility with
  restriction in `U`.
* `TauCeti.FarguesFontaine.sectionRingAwayToSections_awayMap`: compatibility with overlaps.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section II.2.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Section 8.7.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open CategoryTheory Opposite _root_.TopologicalSpace Polynomial HomogeneousLocalization
open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]
  [IsTopologicalRing (WittVector p R)] [CharP R p] [PerfectRing R p] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-! ### The section ring -/

/-- **The homogeneous section ring of the Fargues–Fontaine curve**: the graded ring
`⨁ₙ 𝒪_𝒴(𝒴)^{φ = pⁿ}`, realized as the polynomials `∑ bₙ Xⁿ` with `φ bₙ = pⁿ bₙ`. -/
abbrev sectionRing : Subalgebra ℤ (PreimageSections P hI (op ⊤))[X] :=
  (frobeniusSections P hI (op ⊤)).eigenspaceRing (p : ℤ)

/-- The grading of the section ring: the degree `n` piece is `𝒪_𝒴(𝒴)^{φ = pⁿ} Xⁿ`. -/
abbrev sectionRingGrade (n : ℕ) : Submodule ℤ (sectionRing P hI) :=
  (frobeniusSections P hI (op ⊤)).eigenspaceRingGrade (p : ℤ) n

/-- The degree-zero part of the section ring is the ring `𝒪_𝒳(𝒳)` of global sections. -/
def sectionRingGradeZeroEquiv :
    (spaXPresheaf P hI).obj (op ⊤) ≃+* sectionRingGrade P hI 0 :=
  (fixedSectionsEquiv P hI (op ⊤)).trans
    ((frobeniusSections P hI (op ⊤)).eigenspaceRingGradeZeroEquiv (p : ℤ)).toRingEquiv

-- in this lemma and the next, `dsimp%` puts the ring `𝒪_𝒴(q⁻¹𝒳)` in simp-normal form, so that
-- `simp` can apply them
@[simp]
theorem coe_sectionRingGradeZeroEquiv_apply (s : (spaXPresheaf P hI).obj (op ⊤)) :
    dsimp% ((sectionRingGradeZeroEquiv P hI s : sectionRing P hI) :
        (PreimageSections P hI (op ⊤))[X]) =
      C (((spaXPresheafι P hI).app (op ⊤)).hom.val s) := by
  simp [sectionRingGradeZeroEquiv]

/-- The section of `𝒪_𝒳` corresponding to a degree-zero element of the section ring is, as a
function on `𝒴`, its constant coefficient. -/
@[simp]
theorem spaXPresheafι_sectionRingGradeZeroEquiv_symm_apply (s : sectionRingGrade P hI 0) :
    dsimp% ((spaXPresheafι P hI).app (op ⊤)).hom.val ((sectionRingGradeZeroEquiv P hI).symm s) =
      ((s : sectionRing P hI) : (PreimageSections P hI (op ⊤))[X]).coeff 0 := by
  obtain ⟨t, rfl⟩ := (sectionRingGradeZeroEquiv P hI).surjective s
  rw [RingEquiv.symm_apply_apply, coe_sectionRingGradeZeroEquiv_apply, coeff_C_zero]

/-- **The schematic Fargues–Fontaine curve**: `Proj` of the homogeneous section ring. It is the
curve attached to a perfectoid field of characteristic `p` when `R` is its ring of integers and `ϖ`
a pseudouniformizer. -/
abbrev schematicCurve : AlgebraicGeometry.Scheme.{v} :=
  AlgebraicGeometry.Proj (sectionRingGrade P hI)

/-! ### Comparison of the charts with the adic curve -/

section Chart

variable {P hI} {d : ℕ} {f : sectionRing P hI} (hf : f ∈ sectionRingGrade P hI d)
  {U V : Opens (spaX hI)}

/-- Let `f ∈ 𝒪_𝒴(𝒴)^{φ = pᵈ}` be invertible on `q⁻¹U`, for an open `U ⊆ 𝒳`. This is the
homomorphism `P_(f) → 𝒪_𝒳(U)` that sends the homogeneous fraction `b / fⁿ`, with
`b ∈ 𝒪_𝒴(𝒴)^{φ = pⁿᵈ}`, to the Frobenius-invariant function `b / fⁿ` on `q⁻¹U`. -/
def sectionRingAwayToSections
    (hu : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d))) :
    Away (sectionRingGrade P hI) f →+* (spaXPresheaf P hI).obj (op U) :=
  -- `𝒪_𝒴(q⁻¹U)` is an algebra over `𝒪_𝒴(𝒴)` by restriction; `RingHom.algebraMap_toAlgebra` rewrites
  -- its `algebraMap` to `restrictSections`
  letI := (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op).toAlgebra
  ((fixedSectionsEquiv P hI (op U)).symm : _ →+* _).comp
    (eigenspaceRingAwayLift (φ' := frobeniusSections P hI (op U))
      (by simpa only [RingHom.algebraMap_toAlgebra] using frobeniusSections_restrictSections P hI _)
      hf (by rwa [RingHom.algebraMap_toAlgebra])).toRingHom

/-- The value of `TauCeti.FarguesFontaine.sectionRingAwayToSections` at `b / fⁿ` is the only
section `t` of `𝒪_𝒳` over `U` with `t fⁿ = b` on `q⁻¹U`. -/
theorem sectionRingAwayToSections_mk_eq_iff
    (hu : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d))) {n : ℕ} {x : sectionRing P hI}
    (hx : x ∈ sectionRingGrade P hI (n • d)) {t : (spaXPresheaf P hI).obj (op U)} :
    sectionRingAwayToSections hf hu (Away.mk _ hf n x hx) = t ↔
      ((spaXPresheafι P hI).app (op U)).hom.val t *
          restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
            ((f : (PreimageSections P hI (op ⊤))[X]).coeff d) ^ n =
        restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
          ((x : (PreimageSections P hI (op ⊤))[X]).coeff (n • d)) := by
  let := (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op).toAlgebra
  simp only [sectionRingAwayToSections, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe, RingEquiv.symm_apply_eq, eigenspaceRingAwayLift_mk_eq_iff,
    coe_fixedSectionsEquiv_apply, RingHom.algebraMap_toAlgebra]

/-- The image of the fraction `b / fⁿ` in `𝒪_𝒳(U)` is the function `b / fⁿ` on `q⁻¹U`: multiplied
by `fⁿ` it is `b`. -/
-- `dsimp%` puts the ring `𝒪_𝒴(q⁻¹U)` in simp-normal form, so that `simp` can apply the lemma
@[simp]
theorem spaXPresheafι_sectionRingAwayToSections_mk_mul_pow
    (hu : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d))) {n : ℕ} {x : sectionRing P hI}
    (hx : x ∈ sectionRingGrade P hI (n • d)) :
    dsimp% ((spaXPresheafι P hI).app (op U)).hom.val
          (sectionRingAwayToSections hf hu (Away.mk _ hf n x hx)) *
        restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
          ((f : (PreimageSections P hI (op ⊤))[X]).coeff d) ^ n =
      restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
        ((x : (PreimageSections P hI (op ⊤))[X]).coeff (n • d)) :=
  (sectionRingAwayToSections_mk_eq_iff hf hu hx).mp rfl

/-- On the degree-zero part `𝒪_𝒳(𝒳)` of the section ring, the homomorphism `P_(f) → 𝒪_𝒳(U)` is
restriction of sections. -/
theorem sectionRingAwayToSections_algebraMap_sectionRingGradeZeroEquiv
    (hu : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d))) (s : (spaXPresheaf P hI).obj (op ⊤)) :
    sectionRingAwayToSections hf hu
        ((algebraMap (sectionRingGrade P hI 0) (Away (sectionRingGrade P hI) f) : _ →+* _)
          (sectionRingGradeZeroEquiv P hI s)) =
      ((spaXPresheaf P hI).map (homOfLE le_top : U ⟶ ⊤).op).hom.val s := by
  let := (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op).toAlgebra
  rw [sectionRingAwayToSections, RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_eigenspaceRingAwayLift_algebraMap,
    coe_fixedSectionsEquiv_apply, spaXPresheafι_map, RingHom.algebraMap_toAlgebra]
  exact congrArg _ (by rw [← spaXPresheafι_sectionRingGradeZeroEquiv_symm_apply,
    RingEquiv.symm_apply_apply])

/-- The homomorphisms `P_(f) → 𝒪_𝒳(U)` are compatible with restriction in `U`. -/
theorem spaXPresheaf_map_sectionRingAwayToSections (h : V ≤ U)
    (hu : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d)))
    (hv : IsUnit (restrictSections P hI (homOfLE le_top : V ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d)))
    (z : Away (sectionRingGrade P hI) f) :
    ((spaXPresheaf P hI).map (homOfLE h).op).hom.val (sectionRingAwayToSections hf hu z) =
      sectionRingAwayToSections hf hv z := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ hf z
  refine ((sectionRingAwayToSections_mk_eq_iff hf hv hx).mpr ?_).symm
  simpa only [map_mul, map_pow, restrictSections_restrictSections, ← spaXPresheafι_map, ← op_comp,
    homOfLE_comp] using congrArg (restrictSections P hI (homOfLE h).op)
      ((sectionRingAwayToSections_mk_eq_iff hf hu hx).mp rfl)

/-- The homomorphisms `P_(f) → 𝒪_𝒳(U)` are compatible with the overlap maps `P_(f) → P_(x)`, for
a product `x = f * g`. -/
theorem sectionRingAwayToSections_awayMap {e m : ℕ} {g x : sectionRing P hI}
    (hg : g ∈ sectionRingGrade P hI e) (hxm : x ∈ sectionRingGrade P hI m) (hx : x = f * g)
    (hu : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d)))
    (hux : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((x : (PreimageSections P hI (op ⊤))[X]).coeff m)))
    (z : Away (sectionRingGrade P hI) f) :
    sectionRingAwayToSections hxm hux (awayMap (sectionRingGrade P hI) hg hx z) =
      sectionRingAwayToSections hf hu z := by
  let := (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op).toAlgebra
  rw [sectionRingAwayToSections, sectionRingAwayToSections, RingHom.comp_apply, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact congrArg _ (Subtype.ext ((eigenspaceRingAwayLift_awayMap _ _ (AlgHom.id _ _)
    hf hg hxm hx _ _ z).trans (AlgHom.id_apply _)))

end Chart

end TauCeti.FarguesFontaine
