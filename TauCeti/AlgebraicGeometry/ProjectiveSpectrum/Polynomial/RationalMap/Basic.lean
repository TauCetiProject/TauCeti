/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Evaluation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.Topology.Sets.OpenCover

/-!
# Rational maps of projective space given by forms

Let `R` be a commutative ring and let `F = (F_i)_{i ∈ I}` be homogeneous polynomials of a common
degree `a` in the variables `(x_j)_{j ∈ J}`. On the open complement `D₊(F) = ⋃ᵢ D₊(Fᵢ)` of their
common zero locus, the sections `Fᵢ` of `𝒪(a)` generate, so they define a morphism
`D₊(F) ⟶ ℙ^I_R` to polynomial projective space; on `D₊(Fᵢ)` it pulls the coordinate ratio
`Xⱼ / Xᵢ` back to `Fⱼ / Fᵢ`. When `D₊(F)` is dense, for instance when `R` is a domain and some
`Fᵢ` is nonzero, this morphism is a rational map `[F] : ℙ^J_R ⤏ ℙ^I_R` over `R`.

Two families `F` and `G` with `Fᵢ Gⱼ = Fⱼ Gᵢ` for all `i, j` define the same rational map. In
particular a common factor can be cancelled, `[h F] = [F]`, and the coordinates define the
identity, `[x_0 : ⋯ : x_d] = id`. These are the rational self-maps `[F_0 : ⋯ : F_d]` of `ℙ^d`
whose degrees and dynamical degrees are computed from their forms.

## Main definitions

* `AlgebraicGeometry.Proj.formsDomain F`: the open `D₊(F) = ⋃ᵢ D₊(Fᵢ)`, the complement of the
  common zero locus of the forms.
* `AlgebraicGeometry.Proj.homOfForms F`: the morphism `D₊(F) ⟶ ℙ^I_R` given by the sections
  `Fᵢ` of `𝒪(a)`.
* `AlgebraicGeometry.Proj.rationalMapOfForms F`: the rational map `[F] : ℙ^J_R ⤏ ℙ^I_R`.

## Main results

* `AlgebraicGeometry.Proj.exists_X_pow_mem_span_of_formsDomain_eq_top`: forms without a common zero
  generate an ideal containing a power of each variable.
* `AlgebraicGeometry.Proj.homOfForms_appLE_awayXRatio`: `homOfForms F` pulls `Xⱼ / Xᵢ` back to
  `Fⱼ / Fᵢ` on `D₊(Fᵢ)`.
* `AlgebraicGeometry.Proj.homOfForms_appLE_awayToSection_mk` and
  `AlgebraicGeometry.Proj.homOfForms_preimage_basicOpen_aeval`: for forms of positive degree,
  `homOfForms F` pulls `P / Xᵢⁿ` back to `P(F) / Fᵢⁿ` and `D₊(P)` back to `D₊(P(F))`.
* `AlgebraicGeometry.Proj.homOfLE_homOfForms_eq_of_appLE_awayXRatio`: conversely, a morphism from
  an open of `D₊(Fᵢ)` to the chart `D₊(Xᵢ)` with this pullback is a restriction of `homOfForms F`.
* `AlgebraicGeometry.Proj.homOfForms_eq_ι_comp`: if `[F]` is the rational map of a morphism `φ`,
  then `homOfForms F` is the restriction of `φ` to `D₊(F)`.
* `AlgebraicGeometry.Proj.rationalMapOfForms_toPartialMap_restrict_hom`: on a reduced `ℙ^J_R`,
  `[F]` restricted to `D₊(F)` is `homOfForms F`.
* `AlgebraicGeometry.Proj.rationalMapOfForms_eq_of_mul_eq_mul`: proportional families of forms
  define the same rational map.
* `AlgebraicGeometry.Proj.rationalMapOfForms_mul` and `AlgebraicGeometry.Proj.rationalMapOfForms_X`:
  `[h F] = [F]` and `[x_0 : ⋯ : x_d] = id`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.1 and Example 7.1.1.
* [Stacks, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1, for
  rational self-maps of projective space given by forms of one degree.
-/

public section

open CategoryTheory HomogeneousLocalization
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

noncomputable section

namespace AlgebraicGeometry.Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R I J : Type u} [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule J R
local notation "ℬ" => MvPolynomial.homogeneousSubmodule I R

section Forms

variable {a : ℕ} (F : I → MvPolynomial.homogeneousSubmodule J R a)

/-- The open `D₊(F) = ⋃ᵢ D₊(Fᵢ)` of polynomial projective space on which a family of forms does
not vanish simultaneously. -/
def formsDomain (F : I → MvPolynomial.homogeneousSubmodule J R a) : (Proj 𝒜).Opens :=
  ⨆ i, basicOpen 𝒜 (F i : MvPolynomial J R)

theorem formsDomain_def : formsDomain F = ⨆ i, basicOpen 𝒜 (F i : MvPolynomial J R) := (rfl)

/-- `D₊(F)` is the complement of the common zero locus of the forms: a point lies in it exactly
when some `Fᵢ` is not in its homogeneous prime. -/
@[simp]
theorem mem_formsDomain_iff (x : Proj 𝒜) :
    x ∈ formsDomain F ↔ ∃ i, (F i : MvPolynomial J R) ∉ x.asHomogeneousIdeal := by
  simp only [formsDomain, TopologicalSpace.Opens.mem_iSup, mem_basicOpen]

theorem basicOpen_le_formsDomain (i : I) : basicOpen 𝒜 (F i : MvPolynomial J R) ≤ formsDomain F :=
  le_iSup (fun i ↦ basicOpen 𝒜 (F i : MvPolynomial J R)) i

/-- If some form `Fᵢ` over a domain is nonzero, `D₊(F)` is dense. -/
theorem dense_formsDomain [IsDomain R] (hF : F ≠ 0) : Dense (formsDomain F : Set (Proj 𝒜)) := by
  obtain ⟨i, hi⟩ : ∃ i, F i ≠ 0 := Function.ne_iff.mp hF
  exact (dense_basicOpen_of_isDomain 𝒜 fun h ↦ hi (Subtype.ext h)).mono
    (basicOpen_le_formsDomain F i)

variable {F} in
/-- If the forms `F` have no common zero, the ideal they generate contains a power of each
variable. -/
theorem exists_X_pow_mem_span_of_formsDomain_eq_top (hF : formsDomain F = ⊤) (j : J) :
    ∃ N, (MvPolynomial.X j : MvPolynomial J R) ^ N ∈
      Ideal.span (Set.range fun i ↦ (F i : MvPolynomial J R)) := by
  refine ProjectiveSpectrum.mem_radical_of_zeroLocus_subset
    (Ideal.homogeneous_span 𝒜 _ ?_) (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos
      (MvPolynomial.X_mem_homogeneousSubmodule j)) fun x hx ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨a, (F i).property⟩
  · obtain ⟨i, hi⟩ := (mem_formsDomain_iff _ x).mp (hF.ge (Set.mem_univ x))
    exact absurd (hx (Ideal.subset_span ⟨i, rfl⟩)) hi

/-- Multiplying the forms by a common form `h` cuts `D₊(F)` down to `D₊(h) ∩ D₊(F)`. -/
theorem formsDomain_mul {b : ℕ} (h : MvPolynomial.homogeneousSubmodule J R b) :
    formsDomain (fun i ↦ (⟨h * F i, SetLike.mul_mem_graded h.property (F i).property⟩ :
      MvPolynomial.homogeneousSubmodule J R (b + a))) =
      basicOpen 𝒜 (h : MvPolynomial J R) ⊓ formsDomain F := by
  simp only [formsDomain_def, basicOpen_mul, inf_iSup_eq]

/-- The coordinates `Xᵢ` do not vanish simultaneously: their domain is all of `ℙ^I_R`. -/
@[simp]
theorem formsDomain_X :
    formsDomain (fun i : I ↦ (⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ :
      MvPolynomial.homogeneousSubmodule I R 1)) = ⊤ :=
  iSup_basicOpen_X_eq_top R I

/-- The domain of the coordinates `Xᵢ` is dense. -/
theorem dense_formsDomain_X :
    Dense (formsDomain (fun i : I ↦ (⟨MvPolynomial.X i,
      MvPolynomial.X_mem_homogeneousSubmodule i⟩ : MvPolynomial.homogeneousSubmodule I R 1)) :
        Set (Proj ℬ)) := by
  simp only [formsDomain_X, TopologicalSpace.Opens.coe_top, dense_univ]

/-- The opens `D₊(Fᵢ)` cover `D₊(F)`. -/
theorem iSup_formsDomain_ι_preimage_basicOpen_eq_top :
    ⨆ i, (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, ← formsDomain_def, Scheme.Opens.ι_preimage_self]

/-- The sections `Fᵢ` of `𝒪(a)` generate the pullback of `𝒪(a)` to `D₊(F)`. -/
theorem iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top :
    ⨆ i, ((Scheme.Modules.pullback (formsDomain F).ι).obj
        (twistingSheaf 𝒜 a)).nonvanishingLocus
      ((formsDomain F).ι.pullbackSectionsLE (twistingSheaf 𝒜 a) ⊤ ⊤
        (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F i))) = ⊤ := by
  simp only [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top,
    twistingSheaf.nonvanishingLocus_toTwistingSheaf MvPolynomial.X
      MvPolynomial.X_mem_homogeneousSubmodule (iSup_basicOpen_X_eq_top R J)]
  exact iSup_formsDomain_ι_preimage_basicOpen_eq_top F

/-- The morphism `D₊(F) ⟶ ℙ^I_R` defined by forms `Fᵢ` of a common degree `a`: the projective
map of the sections `Fᵢ` of `𝒪(a)`, which generate it on `D₊(F)`. -/
def homOfForms (F : I → MvPolynomial.homogeneousSubmodule J R a) :
    (formsDomain F).toScheme ⟶ Proj ℬ :=
  InvertibleSheaf.projectiveMap
    ((InvertibleSheaf.pullback (formsDomain F).ι).obj
      ⟨twistingSheaf 𝒜 a, inferInstance⟩)
    (fun i ↦ (formsDomain F).ι.pullbackSectionsLE (twistingSheaf 𝒜 a) ⊤ ⊤
      (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F i)))
    ((Scheme.ΓSpecIso (.of R)).inv ≫ ((formsDomain F).ι ≫ toSpecCoeff 𝒜).appTop).hom
    (iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top F)

theorem homOfForms_def :
    homOfForms F = InvertibleSheaf.projectiveMap
      ((InvertibleSheaf.pullback (formsDomain F).ι).obj
      ⟨twistingSheaf 𝒜 a, inferInstance⟩)
      (fun i ↦ (formsDomain F).ι.pullbackSectionsLE (twistingSheaf 𝒜 a) ⊤ ⊤
        (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F i)))
      ((Scheme.ΓSpecIso (.of R)).inv ≫ ((formsDomain F).ι ≫ toSpecCoeff 𝒜).appTop).hom
      (iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top F) := (rfl)

/-- The morphism defined by forms lies over the coefficient ring. -/
@[reassoc (attr := simp)]
theorem homOfForms_toSpecCoeff :
    homOfForms F ≫ toSpecCoeff ℬ = (formsDomain F).ι ≫ toSpecCoeff 𝒜 :=
  InvertibleSheaf.projectiveMap_appTop_toSpecCoeff _ _ _ _

/-- The morphism defined by forms pulls the coordinate open `D₊(Xⱼ)` back to `D₊(Fⱼ)`. -/
@[simp]
theorem homOfForms_preimage_basicOpen (j : I) :
    homOfForms F ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X j) =
      (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F j : MvPolynomial J R) := by
  refine (InvertibleSheaf.projectiveMap_preimage_basicOpen
    _ _ _ _ j).trans ?_
  exact (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top (M := twistingSheaf 𝒜 a) _ _).trans
    (congrArg _ (twistingSheaf.nonvanishingLocus_toTwistingSheaf MvPolynomial.X
      MvPolynomial.X_mem_homogeneousSubmodule (iSup_basicOpen_X_eq_top R J) a (F j)))

/-- **The morphism defined by forms in a chart**: on (an open of) `D₊(Fᵢ)`, `homOfForms F` pulls
the coordinate ratio `Xⱼ / Xᵢ` back to `Fⱼ / Fᵢ`. -/
theorem homOfForms_appLE_awayXRatio (i j : I) {V : (formsDomain F).toScheme.Opens}
    (hV : V ≤ (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R)) :
    (homOfForms F).appLE (basicOpen ℬ (MvPolynomial.X i)) V
        (hV.trans (homOfForms_preimage_basicOpen F i).ge)
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      (formsDomain F).ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV
        (awayToSection 𝒜 (F i : MvPolynomial J R)
          (Away.mk 𝒜 (F i).property 1 (F j) (by simp))) := by
  let M : (Proj 𝒜).Modules := twistingSheaf 𝒜 a
  let L : InvertibleSheaf (formsDomain F).toScheme :=
    (InvertibleSheaf.pullback (formsDomain F).ι).obj ⟨M, inferInstance⟩
  let s : I → Γ(L.obj, ⊤) := fun k ↦ (formsDomain F).ι.pullbackSectionsLE M ⊤ ⊤
    (formsDomain F).ι.preimage_top.ge (toTwistingSheaf 𝒜 rfl ⊤ (F k))
  have hN : V ≤ L.obj.nonvanishingLocus (s i) :=
    hV.trans (homOfForms_preimage_basicOpen F i).ge |>.trans
      (InvertibleSheaf.projectiveMap_preimage_basicOpen _ _ _ _ i).le
  -- Restricting the sections `Fₖ` to `V` is pulling back their restrictions to `D₊(Fᵢ)`.
  have hres (k : I) : L.obj.presheaf.map V.leTop.op (s k) =
      (formsDomain F).ι.pullbackSectionsLE M (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV
        (toTwistingSheaf 𝒜 rfl (basicOpen 𝒜 (F i : MvPolynomial J R)) (F k)) := by
    rw [← res_toTwistingSheaf rfl (basicOpen 𝒜 (F i : MvPolynomial J R)).leTop,
      Scheme.Hom.pullbackSectionsLE_map]
    exact Scheme.Hom.presheaf_map_pullbackSectionsLE _ _ _ _ _ _ _
  have he : L.obj.nonvanishingLocus (s i) ≤ homOfForms F ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i) :=
    (InvertibleSheaf.projectiveMap_preimage_basicOpen _ _ _ _ i).ge
  rw [← Scheme.Hom.appLE_map _ he (homOfLE hN).op, CommRingCat.comp_apply]
  refine (congrArg ((formsDomain F).toScheme.presheaf.map (homOfLE hN).op)
    (L.projectiveMap_appLE_awayXRatio s
      ((Scheme.ΓSpecIso (.of R)).inv ≫ ((formsDomain F).ι ≫ toSpecCoeff 𝒜).appTop).hom
      (iSup_nonvanishingLocus_pullbackSectionsLE_toTwistingSheaf_eq_top F) i j)).trans
    ((L.eq_map_sectionRatio_iff s i j hN _).mpr ?_).symm
  rw [hres, hres, ← awayToSection_mk_smul_toTwistingSheaf rfl (F i) (F j), map_smulₛₗ]
  -- `map_smulₛₗ` writes the scalar with `CommRingCat.Hom.hom` rather than `ConcreteCategory.hom`.
  rfl

/-- **The morphism defined by forms in a chart, on any fraction**: on (an open of) `D₊(Fᵢ)`, for
forms of positive degree, `homOfForms F` pulls the function `P / Xᵢⁿ`, for a form `P` of degree
`n`, back to `P(F) / Fᵢⁿ`. -/
theorem homOfForms_appLE_awayToSection_mk (ha : 0 < a) (i : I) {n : ℕ}
    {P : MvPolynomial I R} (hP : P.IsHomogeneous n) {V : (formsDomain F).toScheme.Opens}
    (hV : V ≤ (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R)) :
    (homOfForms F).appLE (basicOpen ℬ (MvPolynomial.X i)) V
        (hV.trans (homOfForms_preimage_basicOpen F i).ge)
        (awayToSection ℬ (MvPolynomial.X i)
          (Away.mk ℬ (MvPolynomial.X_mem_homogeneousSubmodule i) n P (by simpa using hP))) =
      (formsDomain F).ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV
        (awayToSection 𝒜 (F i : MvPolynomial J R)
          (Away.mk 𝒜 (F i).property n (MvPolynomial.aeval (fun j ↦ (F j : MvPolynomial J R)) P)
            ((hP.isWeightedHomogeneous_const a).aeval_mem fun j ↦ (F j).property))) := by
  let ψ := (awayToSection ℬ (MvPolynomial.X i) ≫ (homOfForms F).appLE _ V
    (hV.trans (homOfForms_preimage_basicOpen F i).ge)).hom
  let χ := (awayToSection 𝒜 (F i : MvPolynomial J R) ≫
    (formsDomain F).ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV).hom
  -- Both sides are ring homomorphisms evaluated at `P`; compare them on constants and variables.
  have key : ψ.comp (MvPolynomial.aeval (R := R) (TauCeti.MvPolynomial.awayXRatio i)).toRingHom =
      χ.comp (MvPolynomial.aeval (R := R) fun j ↦ Away.mk 𝒜 (F i).property 1 (F j)
        (by simp)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · -- Constants are pulled back from `Spec R`, over which `homOfForms F` lies.
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, ψ, χ, CommRingCat.hom_comp, RingHom.comp_apply]
      rw [← toSpecCoeff_appLE_basicOpen ℬ (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos,
        ← toSpecCoeff_appLE_basicOpen 𝒜 (F i).property ha]
      simp only [← CommRingCat.comp_apply]
      exact congr($(Scheme.Hom.appLE_comp_appLE _ _ _ _ _ le_top _) _).trans
        (congr($(Scheme.Hom.congr_appLE _ (homOfForms_toSpecCoeff F) _ _ _ _) _).trans
          congr($(Scheme.Hom.appLE_comp_appLE _ _ _ _ _ le_top hV) _).symm)
    · simp [ψ, χ, homOfForms_appLE_awayXRatio F i j hV]
  have h := DFunLike.congr_fun key P
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [hP.aeval_awayXRatio i, hP.aeval_awayMk (F i).property fun j ↦ (F j).property] at h
  exact h

/-- For forms of positive degree, the morphism defined by forms pulls the standard open `D₊(P)` of a
form `P` back to `D₊(P(F))`: a point maps to where `P` does not vanish exactly when `P(F)` does
not vanish there. -/
theorem homOfForms_preimage_basicOpen_aeval (ha : 0 < a) {n : ℕ} {P : MvPolynomial I R}
    (hP : P.IsHomogeneous n) :
    homOfForms F ⁻¹ᵁ basicOpen ℬ P = (formsDomain F).ι ⁻¹ᵁ
      basicOpen 𝒜 (MvPolynomial.aeval (fun j ↦ (F j : MvPolynomial J R)) P) := by
  refine TopologicalSpace.IsOpenCover.eq_of_forall_inf_eq
    (.mk (iSup_formsDomain_ι_preimage_basicOpen_eq_top F)) fun i ↦ ?_
  -- On `D₊(Fᵢ)`, `P / Xᵢⁿ` pulls back to `P(F) / Fᵢⁿ`: compare where they are invertible.
  have h := congrArg (formsDomain F).toScheme.basicOpen
    (homOfForms_appLE_awayToSection_mk F ha i hP le_rfl)
  rw [Scheme.basicOpen_appLE, Scheme.basicOpen_appLE, basicOpen_awayToSection_mk,
    basicOpen_awayToSection_mk] at h
  simpa only [basicOpen_mul, Scheme.Hom.preimage_inf, homOfForms_preimage_basicOpen, ← inf_assoc,
    inf_idem] using h

/-- Two morphisms to `ℙ^I_R` agree if they agree over the coefficient ring and on every
coordinate ratio on a cover by opens mapping into the corresponding standard charts. -/
private theorem ext_of_appLE_awayXRatio {Z : Scheme.{u}} (f g : Z ⟶ Proj ℬ)
    (hbase : f ≫ toSpecCoeff ℬ = g ≫ toSpecCoeff ℬ)
    (V : I → Z.Opens) (hV : ⨆ i, V i = ⊤)
    (hf : ∀ i, V i ≤ f ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i))
    (hg : ∀ i, V i ≤ g ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i))
    (h : ∀ i j, f.appLE _ (V i) (hf i)
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      g.appLE _ (V i) (hg i)
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j))) :
    f = g :=
  Scheme.Hom.ext_of_appLE_away_generators f g hbase (fun i ↦ MvPolynomial.X i) (fun _ ↦ 1)
    (fun i ↦ MvPolynomial.X_mem_homogeneousSubmodule i) (fun _ ↦ one_pos) V hV hf hg
    (fun i ↦ Set.range (TauCeti.MvPolynomial.awayXRatio i))
    (fun i ↦ TauCeti.MvPolynomial.adjoin_range_awayXRatio i)
    (fun i ↦ Set.eqOn_range.mpr (funext (h i)))

/-- The coordinates `Xᵢ` define the inclusion of `D₊(X) = ℙ^I_R` into `ℙ^I_R`. -/
@[simp]
theorem homOfForms_X :
    homOfForms (fun i : I ↦ (⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ :
      MvPolynomial.homogeneousSubmodule I R 1)) = (formsDomain _).ι := by
  refine ext_of_appLE_awayXRatio _ _ (by simp) _ ?_
    (fun i ↦ (homOfForms_preimage_basicOpen _ i).ge) (fun i ↦ le_rfl) fun i j ↦ ?_
  · exact iSup_formsDomain_ι_preimage_basicOpen_eq_top _
  · rw [homOfForms_appLE_awayXRatio _ i j le_rfl, TauCeti.MvPolynomial.awayXRatio_def]

section Comparison

variable {b : ℕ} (G : I → MvPolynomial.homogeneousSubmodule J R b)

/-- If `Fᵢ Gⱼ = Fⱼ Gᵢ` for all `i, j`, every point of `D₊(F) ∩ D₊(G)` lies in some
`D₊(Fₖ) ∩ D₊(Gₖ)`. -/
private theorem exists_mem_basicOpen_inf_basicOpen
    (hFG : ∀ i j, (F i : MvPolynomial J R) * G j = F j * G i) {x : Proj 𝒜}
    (hx : x ∈ formsDomain F ⊓ formsDomain G) :
    ∃ k, x ∈ basicOpen 𝒜 (F k : MvPolynomial J R) ⊓ basicOpen 𝒜 (G k : MvPolynomial J R) := by
  obtain ⟨i, hi⟩ := (mem_formsDomain_iff F x).mp hx.1
  obtain ⟨k, hk⟩ := (mem_formsDomain_iff G x).mp hx.2
  have hik : (F i : MvPolynomial J R) * G k ∉ x.asHomogeneousIdeal :=
    fun h ↦ (x.isPrime.mem_or_mem h).elim hi hk
  rw [hFG] at hik
  exact ⟨k, fun h ↦ hik (Ideal.mul_mem_right _ _ h), hk⟩

/-- On an open `W ⊆ D₊(F)`, the restriction of `homOfForms F` pulls the coordinate open `D₊(Xᵢ)`
back to `D₊(Fᵢ)`. -/
theorem homOfLE_homOfForms_preimage_basicOpen {W : (Proj 𝒜).Opens} (hW : W ≤ formsDomain F)
    (i : I) : ((Proj 𝒜).homOfLE hW ≫ homOfForms F) ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i) =
      W.ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R) := by
  rw [Scheme.Hom.comp_preimage, homOfForms_preimage_basicOpen, ← Scheme.Hom.comp_preimage,
    Scheme.homOfLE_ι]

/-- On an open `W ⊆ D₊(F)`, the restriction of `homOfForms F` pulls `Xⱼ / Xᵢ` back to
`Fⱼ / Fᵢ` on (an open of) `D₊(Fᵢ)`. -/
theorem homOfLE_homOfForms_appLE_awayXRatio {W : (Proj 𝒜).Opens}
    (hW : W ≤ formsDomain F) (i j : I) {V : W.toScheme.Opens}
    (hV : V ≤ W.ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R))
    (hV' : V ≤ ((Proj 𝒜).homOfLE hW ≫ homOfForms F) ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i)) :
    ((Proj 𝒜).homOfLE hW ≫ homOfForms F).appLE (basicOpen ℬ (MvPolynomial.X i)) V hV'
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      W.ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) V hV
        (awayToSection 𝒜 (F i : MvPolynomial J R)
          (Away.mk 𝒜 (F i).property 1 (F j) (by simp))) := by
  have hle : V ≤ (Proj 𝒜).homOfLE hW ⁻¹ᵁ
      ((formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R)) := by
    rwa [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (homOfForms_preimage_basicOpen F i).ge hle,
    CommRingCat.comp_apply, homOfForms_appLE_awayXRatio F i j le_rfl, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE]
  simp only [Scheme.homOfLE_ι]

/-- **Recognizing the morphism given by forms in a chart.** Let `W ⊆ D₊(Fᵢ)` be open. A morphism
`k : W ⟶ ℙ^I_R` over `R` with values in the chart `D₊(Xᵢ)` which pulls `Xⱼ / Xᵢ` back to `Fⱼ / Fᵢ`
for all `j` is the restriction of `homOfForms F`. -/
theorem homOfLE_homOfForms_eq_of_appLE_awayXRatio {W : (Proj 𝒜).Opens} (i : I)
    (hW : W ≤ basicOpen 𝒜 (F i : MvPolynomial J R)) (k : W.toScheme ⟶ Proj ℬ)
    (hk : k ≫ toSpecCoeff ℬ = W.ι ≫ toSpecCoeff 𝒜)
    (hki : ⊤ ≤ k ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i))
    (h : ∀ j, k.appLE (basicOpen ℬ (MvPolynomial.X i)) ⊤ hki
        (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      W.ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) ⊤ (W.ι_preimage_self.ge.trans
          (W.ι.preimage_mono hW))
        (awayToSection 𝒜 (F i : MvPolynomial J R) (Away.mk 𝒜 (F i).property 1 (F j) (by simp)))) :
    (Proj 𝒜).homOfLE (hW.trans (basicOpen_le_formsDomain F i)) ≫ homOfForms F = k := by
  have hW' : ⊤ ≤ W.ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R) :=
    W.ι_preimage_self.ge.trans (W.ι.preimage_mono hW)
  have hF := hW'.trans (homOfLE_homOfForms_preimage_basicOpen F
    (hW.trans (basicOpen_le_formsDomain F i)) i).ge
  refine Scheme.Hom.ext_of_appLE_away_generators (I := Unit) _ k (by simp [hk])
    (fun _ ↦ MvPolynomial.X i) (fun _ ↦ 1) (fun _ ↦ MvPolynomial.X_mem_homogeneousSubmodule i)
    (fun _ ↦ one_pos) (fun _ ↦ ⊤) iSup_const (fun _ ↦ hF) (fun _ ↦ hki)
    (fun _ ↦ Set.range (TauCeti.MvPolynomial.awayXRatio i))
    (fun _ ↦ TauCeti.MvPolynomial.adjoin_range_awayXRatio i)
    (fun _ ↦ Set.eqOn_range.mpr (funext fun j ↦ ?_))
  exact (homOfLE_homOfForms_appLE_awayXRatio F _ i j hW' hF).trans (h j).symm

/-- **Proportional forms define the same morphism**: if `Fᵢ Gⱼ = Fⱼ Gᵢ` for all `i, j`, the
morphisms defined by `F` and by `G` agree on `D₊(F) ∩ D₊(G)`. -/
theorem homOfLE_homOfForms_eq_homOfLE_homOfForms
    (hFG : ∀ i j, (F i : MvPolynomial J R) * G j = F j * G i) :
    (Proj 𝒜).homOfLE (inf_le_left : formsDomain F ⊓ formsDomain G ≤ _) ≫ homOfForms F =
      (Proj 𝒜).homOfLE (inf_le_right : formsDomain F ⊓ formsDomain G ≤ _) ≫ homOfForms G := by
  let W := formsDomain F ⊓ formsDomain G
  let V (i : I) : W.toScheme.Opens :=
    W.ι ⁻¹ᵁ (basicOpen 𝒜 (F i : MvPolynomial J R) ⊓ basicOpen 𝒜 (G i : MvPolynomial J R))
  refine ext_of_appLE_awayXRatio _ _ (by simp) V ?_
    (fun i ↦ (W.ι.preimage_mono inf_le_left).trans
      (homOfLE_homOfForms_preimage_basicOpen F inf_le_left i).ge)
    (fun i ↦ (W.ι.preimage_mono inf_le_right).trans
      (homOfLE_homOfForms_preimage_basicOpen G inf_le_right i).ge)
    fun i j ↦ ?_
  · refine eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
    exact exists_mem_basicOpen_inf_basicOpen F G hFG x.property
  rw [homOfLE_homOfForms_appLE_awayXRatio F inf_le_left i j (W.ι.preimage_mono inf_le_left),
    homOfLE_homOfForms_appLE_awayXRatio G inf_le_right i j (W.ι.preimage_mono inf_le_right),
    ← Scheme.Hom.map_appLE W.ι le_rfl (homOfLE inf_le_left).op,
    ← Scheme.Hom.map_appLE W.ι le_rfl (homOfLE inf_le_right).op, CommRingCat.comp_apply,
    CommRingCat.comp_apply, map_awayToSection_mk_eq_map_awayToSection_mk _ _ 1 1 _ _ _ _
      (by rw [pow_one, pow_one, hFG, mul_comm])]

end Comparison

end Forms

section RationalMap

variable {a : ℕ} (F : I → MvPolynomial.homogeneousSubmodule J R a)

/-- If `D₊(F)` is dense, the morphism `D₊(F) ⟶ ℙ^I_R` defined by the forms `F` is the rational
map `[F] : ℙ^J_R ⤏ ℙ^I_R`. -/
def rationalMapOfForms (F : I → MvPolynomial.homogeneousSubmodule J R a)
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) : Proj 𝒜 ⤏ Proj ℬ :=
  Scheme.PartialMap.toRationalMap ⟨formsDomain F, hF, homOfForms F⟩

theorem rationalMapOfForms_def (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    rationalMapOfForms F hF =
      Scheme.PartialMap.toRationalMap ⟨formsDomain F, hF, homOfForms F⟩ := (rfl)

/-- The rational map `[F]` is defined on `D₊(F)`. -/
theorem formsDomain_le_domain_rationalMapOfForms (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    formsDomain F ≤ (rationalMapOfForms F hF).domain :=
  Scheme.PartialMap.le_domain_toRationalMap
    (⟨formsDomain F, hF, homOfForms F⟩ : Scheme.PartialMap _ _)

/-- **`[F]` is `homOfForms F` on `D₊(F)`**: when `ℙ^J_R` is reduced, the canonical
representative of `[F]` on its domain of definition, restricted to `D₊(F)`, is `homOfForms F`. -/
theorem rationalMapOfForms_toPartialMap_restrict_hom [IsReduced (Proj 𝒜)]
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    ((rationalMapOfForms F hF).toPartialMap.restrict (formsDomain F) hF
      (formsDomain_le_domain_rationalMapOfForms F hF)).hom = homOfForms F :=
  Scheme.PartialMap.toPartialMap_toRationalMap_restrict
    (⟨formsDomain F, hF, homOfForms F⟩ : Scheme.PartialMap _ _)

/-- The rational map `[F]` lies over the coefficient ring. -/
instance isOver_rationalMapOfForms (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R)) :=
  have : Scheme.PartialMap.IsOver ⟨formsDomain F, hF, homOfForms F⟩
      (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R)) :=
    ⟨by simp only [over_polynomial, homOfForms_toSpecCoeff]⟩
  Scheme.RationalMap.isOver_toRationalMap _ _ _

/-- If the rational map `[F]` is the rational map of a morphism `φ` over a reduced `ℙ^J_R`, the
morphism defined by the forms `F` is the restriction of `φ` to `D₊(F)`. -/
theorem homOfForms_eq_ι_comp [IsReduced (Proj 𝒜)] {hF : Dense (formsDomain F : Set (Proj 𝒜))}
    {φ : Proj 𝒜 ⟶ Proj ℬ} [φ.IsOver (Spec (.of R))]
    (h : rationalMapOfForms F hF = φ.toRationalMap) :
    homOfForms F = (formsDomain F).ι ≫ φ := by
  have : Scheme.PartialMap.IsOver ⟨formsDomain F, hF, homOfForms F⟩
      (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R)) :=
    ⟨by simp only [over_polynomial, homOfForms_toSpecCoeff]⟩
  rw [rationalMapOfForms_def, Scheme.Hom.toRationalMap] at h
  exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (Proj 𝒜 ↘ Spec (.of R))
    (Proj ℬ ↘ Spec (.of R)) (comp_over φ _)).mp (Scheme.PartialMap.toRationalMap_eq_iff.mp h)

section Comparison

variable {b : ℕ} (G : I → MvPolynomial.homogeneousSubmodule J R b)

/-- **Proportional forms define the same rational map**: if `Fᵢ Gⱼ = Fⱼ Gᵢ` for all `i, j`, then
`[F] = [G]`. -/
theorem rationalMapOfForms_eq_of_mul_eq_mul (hF : Dense (formsDomain F : Set (Proj 𝒜)))
    (hG : Dense (formsDomain G : Set (Proj 𝒜)))
    (hFG : ∀ i j, (F i : MvPolynomial J R) * G j = F j * G i) :
    rationalMapOfForms F hF = rationalMapOfForms G hG :=
  Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨_, hF.inter_of_isOpen_left hG (formsDomain F).isOpen,
    inf_le_left, inf_le_right, homOfLE_homOfForms_eq_homOfLE_homOfForms F G hFG⟩

/-- **A common factor cancels**: `[h F] = [F]` for a form `h`. -/
theorem rationalMapOfForms_mul (h : MvPolynomial.homogeneousSubmodule J R b)
    (hhF : Dense (formsDomain (fun i ↦
      (⟨h * F i, SetLike.mul_mem_graded h.property (F i).property⟩ :
        MvPolynomial.homogeneousSubmodule J R (b + a))) : Set (Proj 𝒜)))
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    rationalMapOfForms _ hhF = rationalMapOfForms F hF :=
  rationalMapOfForms_eq_of_mul_eq_mul _ _ hhF hF fun i j ↦ by ring

end Comparison

/-- **The coordinates define the identity**: `[x_0 : ⋯ : x_d] = id`. -/
@[simp]
theorem rationalMapOfForms_X
    (h : Dense (formsDomain (fun i : I ↦ (⟨MvPolynomial.X i,
      MvPolynomial.X_mem_homogeneousSubmodule i⟩ : MvPolynomial.homogeneousSubmodule I R 1)) :
        Set (Proj ℬ))) :
    rationalMapOfForms _ h = Scheme.RationalMap.id (Proj ℬ) := by
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr
    ((Scheme.PartialMap.equiv_id_iff _).mpr ⟨_, h, le_rfl, ?_⟩)
  exact (Scheme.PartialMap.restrict_id_hom _).trans (homOfForms_X (R := R) (I := I))

end RationalMap

end AlgebraicGeometry.Proj
