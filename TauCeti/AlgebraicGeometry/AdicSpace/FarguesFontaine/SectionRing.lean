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
pseudouniformizer, `𝒳` is the adic Fargues–Fontaine curve. The global sections of the line bundle
`𝒪(n)` on `𝒳` are the functions `b ∈ 𝒪_𝒴(𝒴)` with `φ b = pⁿ b`. This file constructs the graded
ring

`P = ⨁ₙ 𝒪_𝒴(𝒴)^{φ = pⁿ} = ⨁ₙ H⁰(𝒳, 𝒪(n))`

and the scheme `Proj P`, the schematic form of `𝒳`, and maps the rings of its standard charts to
rings of sections of `𝒪_𝒳`. The degree-zero part of `P` is `𝒪_𝒳(𝒳)`. If `f ∈ 𝒪_𝒴(𝒴)^{φ = pᵈ}`
becomes invertible on `q⁻¹U`, for an open `U ⊆ 𝒳`, then a homogeneous fraction `b / fⁿ` of degree
zero is a Frobenius-invariant function on `q⁻¹U`, that is, a section of `𝒪_𝒳` over `U`. This
defines a ring homomorphism

`P_(f) → 𝒪_𝒳(U)`

compatible with restriction in `U` and with the overlap maps `P_(f) → P_(fg)`.

The eigenvalue `p` is a uniformizer of `ℚ_p`, so this is the curve for the local field `ℚ_p`. No
structure of `ℚ_p`-algebra on `𝒪_𝒴(𝒴)` is used: the rings are considered over `ℤ`.

## Main definitions

* `TauCeti.FarguesFontaine.frobeniusSections P hI U`: Frobenius acting on `𝒪_𝒴(q⁻¹U)`.
* `TauCeti.FarguesFontaine.fixedSectionsEquiv P hI U`: `𝒪_𝒳(U)` is the subring of `𝒪_𝒴(q⁻¹U)`
  fixed by Frobenius.
* `TauCeti.FarguesFontaine.sectionRing P hI`, with the grading
  `TauCeti.FarguesFontaine.sectionRingGrade P hI`: the graded ring `⨁ₙ 𝒪_𝒴(𝒴)^{φ = pⁿ}`.
* `TauCeti.FarguesFontaine.sectionRingGradeZeroEquiv P hI`: its degree-zero part is `𝒪_𝒳(𝒳)`.
* `TauCeti.FarguesFontaine.schematicCurve P hI`: the scheme `Proj` of the section ring.
* `TauCeti.FarguesFontaine.sectionRingAwayToSections`: the homomorphism `P_(f) → 𝒪_𝒳(U)`.

## Main results

* `TauCeti.FarguesFontaine.spaXPresheafι_sectionRingAwayToSections_mk`: the image of
  `b / fⁿ` is the function `b / fⁿ` on `q⁻¹U`.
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

/-! ### Frobenius on sections -/

/-- The ring `𝒪_𝒴(q⁻¹U)` of analytic functions on the preimage of an open `U ⊆ 𝒳`. -/
abbrev PreimageSections (U : (Opens (spaX hI))ᵒᵖ) : Type v :=
  ((TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ)).obj U

/-- Frobenius acting on the ring `𝒪_𝒴(q⁻¹U)`, for an open `U ⊆ 𝒳`. -/
abbrev frobeniusSections (U : (Opens (spaX hI))ᵒᵖ) :
    PreimageSections P hI U →ₐ[ℤ] PreimageSections P hI U :=
  ((pushforwardSpaYPresheafFrobenius P hI).app U).hom.val.toIntAlgHom

/-- The restriction map `𝒪_𝒴(q⁻¹U) → 𝒪_𝒴(q⁻¹V)`, for opens `V ⊆ U` of `𝒳`. -/
abbrev restrictSections {U V : (Opens (spaX hI))ᵒᵖ} (i : U ⟶ V) :
    PreimageSections P hI U →+* PreimageSections P hI V :=
  (((TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ)).map i).hom.val

/-- Restriction of functions commutes with Frobenius. -/
theorem frobeniusSections_restrictSections {U V : (Opens (spaX hI))ᵒᵖ} (i : U ⟶ V)
    (s : PreimageSections P hI U) :
    frobeniusSections P hI V (restrictSections P hI i s) =
      restrictSections P hI i (frobeniusSections P hI U s) :=
  ConcreteCategory.congr_hom ((pushforwardSpaYPresheafFrobenius P hI).naturality i) s

/-- **Sections of `𝒪_𝒳` are Frobenius-invariant functions**: the ring `𝒪_𝒳(U)` is the subring of
`𝒪_𝒴(q⁻¹U)` fixed by Frobenius. -/
def fixedSectionsEquiv (U : (Opens (spaX hI))ᵒᵖ) :
    (spaXPresheaf P hI).obj U ≃+*
      AlgHom.equalizer (frobeniusSections P hI U) (AlgHom.id ℤ _) :=
  RingEquiv.ofBijective
    ((((spaXPresheafι P hI).app U).hom.val : _ →+* PreimageSections P hI U).codRestrict
      (AlgHom.equalizer (frobeniusSections P hI U) (AlgHom.id ℤ _))
      fun s ↦ (range_spaXPresheafι_app P hI U).subset ⟨s, rfl⟩)
    ⟨fun _ _ h ↦ (isClosedEmbedding_spaXPresheafι_app P hI U).injective (congrArg Subtype.val h),
      fun s ↦ by
        obtain ⟨t, ht⟩ := (range_spaXPresheafι_app P hI U).superset s.property
        exact ⟨t, Subtype.ext ht⟩⟩

@[simp]
theorem coe_fixedSectionsEquiv_apply (U : (Opens (spaX hI))ᵒᵖ) (s : (spaXPresheaf P hI).obj U) :
    (fixedSectionsEquiv P hI U s : PreimageSections P hI U) =
      ((spaXPresheafι P hI).app U).hom.val s :=
  (rfl)

/-- The inclusion `𝒪_𝒳(U) → 𝒪_𝒴(q⁻¹U)` recovers a fixed function from the section it defines. -/
theorem spaXPresheafι_fixedSectionsEquiv_symm (U : (Opens (spaX hI))ᵒᵖ)
    (s : AlgHom.equalizer (frobeniusSections P hI U) (AlgHom.id ℤ _)) :
    ((spaXPresheafι P hI).app U).hom.val ((fixedSectionsEquiv P hI U).symm s) = s := by
  rw [← coe_fixedSectionsEquiv_apply, RingEquiv.apply_symm_apply]

/-! ### The section ring -/

/-- **The homogeneous section ring of the Fargues–Fontaine curve**: the graded ring
`⨁ₙ 𝒪_𝒴(𝒴)^{φ = pⁿ}`, realized as the polynomials `∑ bₙ Xⁿ` with `φ bₙ = pⁿ bₙ`. -/
abbrev sectionRing : Subalgebra ℤ (PreimageSections P hI (op ⊤))[X] :=
  (frobeniusSections P hI (op ⊤)).eigenspaceRing (p : ℤ)

/-- The grading of the section ring: the degree `n` piece is `𝒪_𝒴(𝒴)^{φ = pⁿ} Xⁿ`. -/
abbrev sectionRingGrade (n : ℕ) : Submodule ℤ (sectionRing P hI) :=
  (frobeniusSections P hI (op ⊤)).eigenspaceRingGrade (p : ℤ) n

/-- Membership in the section ring: the `n`-th coefficient satisfies `φ b = pⁿ b`. -/
theorem mem_sectionRing_iff {f : (PreimageSections P hI (op ⊤))[X]} :
    f ∈ sectionRing P hI ↔
      ∀ n, frobeniusSections P hI (op ⊤) (f.coeff n) = (p : PreimageSections P hI (op ⊤)) ^ n *
        f.coeff n := by
  simp

/-- The degree-zero part of the section ring is the ring `𝒪_𝒳(𝒳)` of global sections. -/
def sectionRingGradeZeroEquiv :
    (spaXPresheaf P hI).obj (op ⊤) ≃+* sectionRingGrade P hI 0 :=
  (fixedSectionsEquiv P hI (op ⊤)).trans
    ((frobeniusSections P hI (op ⊤)).eigenspaceRingGradeZeroEquiv (p : ℤ)).toRingEquiv

@[simp]
theorem coe_sectionRingGradeZeroEquiv_apply (s : (spaXPresheaf P hI).obj (op ⊤)) :
    ((sectionRingGradeZeroEquiv P hI s : sectionRing P hI) : (PreimageSections P hI (op ⊤))[X]) =
      C (((spaXPresheafι P hI).app (op ⊤)).hom.val s) := by
  simp [sectionRingGradeZeroEquiv]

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
  letI := (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op).toAlgebra
  ((fixedSectionsEquiv P hI (op U)).symm : _ →+* _).comp
    (AlgHom.eigenspaceRingAwayLift (φ' := frobeniusSections P hI (op U))
      (frobeniusSections_restrictSections P hI _) hf hu).toRingHom

/-- The image of the fraction `b / fⁿ` in `𝒪_𝒳(U)` is the function `b / fⁿ` on `q⁻¹U`: multiplied
by `fⁿ` it is `b`. -/
theorem spaXPresheafι_sectionRingAwayToSections_mk
    (hu : IsUnit (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
      ((f : (PreimageSections P hI (op ⊤))[X]).coeff d))) {n : ℕ} {x : sectionRing P hI}
    (hx : x ∈ sectionRingGrade P hI (n • d)) :
    ((spaXPresheafι P hI).app (op U)).hom.val
          (sectionRingAwayToSections hf hu (Away.mk _ hf n x hx)) *
        restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
          ((f : (PreimageSections P hI (op ⊤))[X]).coeff d) ^ n =
      restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op
        ((x : (PreimageSections P hI (op ⊤))[X]).coeff (n • d)) := by
  let := (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op).toAlgebra
  rw [sectionRingAwayToSections, RingHom.comp_apply]
  refine (congrArg (· * _) (spaXPresheafι_fixedSectionsEquiv_symm P hI (op U) _)).trans ?_
  exact AlgHom.eigenspaceRingAwayLift_mk_mul_pow _ hf hu hx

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
  rw [← spaXPresheafι_sectionRingAwayToSections_mk hf hu hx, (hu.pow n).mul_left_inj, eq_comm]
  exact (isClosedEmbedding_spaXPresheafι_app P hI (op U)).injective.eq_iff.symm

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
  have hres (s : PreimageSections P hI (op ⊤)) :
      restrictSections P hI (homOfLE h).op
          (restrictSections P hI (homOfLE le_top : U ⟶ ⊤).op s) =
        restrictSections P hI (homOfLE le_top : V ⟶ ⊤).op s :=
    (ConcreteCategory.congr_hom (((TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj
      (spaYPresheaf P ϖ)).map_comp (homOfLE le_top : U ⟶ ⊤).op (homOfLE h).op) s).symm
  have hnat (t : (spaXPresheaf P hI).obj (op U)) :
      ((spaXPresheafι P hI).app (op V)).hom.val
          (((spaXPresheaf P hI).map (homOfLE h).op).hom.val t) =
        restrictSections P hI (homOfLE h).op (((spaXPresheafι P hI).app (op U)).hom.val t) :=
    ConcreteCategory.congr_hom ((spaXPresheafι P hI).naturality (homOfLE h).op) t
  refine ((sectionRingAwayToSections_mk_eq_iff hf hv hx).mpr ?_).symm
  rw [hnat, ← hres, ← hres, ← map_pow, ← map_mul, spaXPresheafι_sectionRingAwayToSections_mk]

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
  refine congrArg (fixedSectionsEquiv P hI (op U)).symm (Subtype.ext ?_)
  exact AlgHom.eigenspaceRingAwayLift_awayMap
    (frobeniusSections_restrictSections P hI _) (frobeniusSections_restrictSections P hI _)
    (AlgHom.id _ _) hf hg hxm hx hu hux z

end Chart

end TauCeti.FarguesFontaine
