/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Basic
public import TauCeti.RingTheory.UniqueFactorizationDomain.JointlyRelPrime
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.KrullDimension
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.JointlyRelPrime

/-!
# Reduced forms and the degree of a rational map of projective spaces

Let `R` be a unique factorization domain, for instance a field, and let `I` and `J` be the index
sets of the coordinates of two projective spaces, with `I` finite and `J` nonempty. This file shows
that every rational map `f : ℙ^J_R ⤏ ℙ^I_R` over `R` is given by forms: `f = [F]` for a family
`F = (Fᵢ)` of homogeneous polynomials of a common degree without a common factor. These *reduced
forms* are unique up to a common unit of `R`, and any other forms defining `f` are a multiple of
them. Their degree is the *degree* `AlgebraicGeometry.Scheme.RationalMap.formsDegree f` of `f`, and
`f` is defined exactly where they do not all vanish. Their common zero locus has codimension at
least two.

The forms are found locally. Near a point `x` of its domain, `f` maps a standard open `D₊(h)` to a
coordinate chart `D₊(Xᵢ)`, and the pullbacks of the ratios `Xⱼ / Xᵢ` are fractions `cⱼ / hᴺ` with a
common denominator; so `f = [c]`, with `x` in `D₊(c)`. Since the forms `c` are a multiple of the
reduced ones, the reduced forms do not all vanish at `x` either, whence the statement on the domain.

The degree is defined as the least degree of a family of forms defining `f`. Forms with a common
factor of positive degree have a larger degree: `(x₀², x₀x₁, x₀x₂)` have the common factor `x₀` and
define the identity of `ℙ²`, of degree `1`. The identity of `ℙ⁰` has the reduced form `(1)`, of
degree `0`.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.formsDegree f`: the degree of a rational map
  `f : ℙ^J_R ⤏ ℙ^I_R`.

## Main results

* `AlgebraicGeometry.Proj.rationalMapOfForms_eq_iff`: over a domain, `[F] = [G]` if and only if
  `Fᵢ Gⱼ = Fⱼ Gᵢ` for all `i` and `j`.
* `AlgebraicGeometry.Scheme.RationalMap.exists_rationalMapOfForms_eq_of_mem_domain`: over a domain,
  a rational map is given near each point of its domain by forms which do not all vanish there.
* `AlgebraicGeometry.Scheme.RationalMap.exists_isJointlyRelPrime_rationalMapOfForms_eq`: every
  rational map over `R` is given by reduced forms.
* `AlgebraicGeometry.Proj.rationalMapOfForms_eq_iff_exists_mul` and
  `AlgebraicGeometry.Proj.rationalMapOfForms_eq_iff_exists_units`: the forms defining `[F]`, for `F`
  reduced, are the multiples of `F`, and the reduced ones are the multiples by units of `R`.
* `AlgebraicGeometry.Proj.domain_rationalMapOfForms`: the domain of `[F]`, for `F` reduced, is the
  complement of the common zero locus of `F`.
* `AlgebraicGeometry.Proj.two_le_coheight_of_notMem_formsDomain`: that locus has codimension at
  least two.
* `AlgebraicGeometry.Scheme.RationalMap.formsDegree_rationalMapOfForms`: the degree of `[F]`, for
  `F` reduced, is the degree of the forms.

## References

* [Stacks, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1.
-/

public section

open CategoryTheory HomogeneousLocalization
open TauCeti (IsJointlyRelPrime)

noncomputable section

namespace AlgebraicGeometry

open Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R I J : Type u} [CommRing R] [IsDomain R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule J R
local notation "ℬ" => MvPolynomial.homogeneousSubmodule I R

variable {a b : ℕ} {F : I → MvPolynomial.homogeneousSubmodule J R a}
  {G : I → MvPolynomial.homogeneousSubmodule J R b}

section Equality

variable [Nonempty J]

/-- **Two families of forms over a domain define the same rational map if and only if they are
proportional**: `[F] = [G]` if and only if `Fᵢ Gⱼ = Fⱼ Gᵢ` for all `i` and `j`. -/
theorem Proj.rationalMapOfForms_eq_iff (hF : Dense (formsDomain F : Set (Proj 𝒜)))
    (hG : Dense (formsDomain G : Set (Proj 𝒜))) :
    rationalMapOfForms F hF = rationalMapOfForms G hG ↔
      ∀ i j, (F i : MvPolynomial J R) * G j = F j * G i := by
  refine ⟨fun h i j ↦ ?_, rationalMapOfForms_eq_of_mul_eq_mul F G hF hG⟩
  rw [rationalMapOfForms_def, rationalMapOfForms_def] at h
  obtain ⟨W, hW, hWF, hWG, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp h
  replace e : (Proj 𝒜).homOfLE hWF ≫ homOfForms F = (Proj 𝒜).homOfLE hWG ≫ homOfForms G := by
    simpa only [Scheme.PartialMap.restrict_hom] using e
  -- On `W` the forms `F i` and `G i` have the same nonvanishing locus.
  have hFG (i : I) : W.ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R) =
      W.ι ⁻¹ᵁ basicOpen 𝒜 (G i : MvPolynomial J R) := by
    rw [← homOfLE_homOfForms_preimage_basicOpen F hWF, e, homOfLE_homOfForms_preimage_basicOpen]
  have hne {c : MvPolynomial J R} (hc : c ≠ 0) : ∃ x : W, x.val ∈ basicOpen 𝒜 c := by
    obtain ⟨x, hx, hxW⟩ := (dense_basicOpen_of_isDomain 𝒜 hc).inter_open_nonempty W W.isOpen
      hW.nonempty
    exact ⟨⟨x, hx⟩, hxW⟩
  by_cases hFi : (F i : MvPolynomial J R) = 0
  · have hGi : (G i : MvPolynomial J R) = 0 := by
      by_contra hGi
      obtain ⟨x, hx⟩ := hne hGi
      have : x ∈ W.ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R) := (hFG i).ge hx
      rw [hFi, basicOpen_zero] at this
      exact this
    rw [hFi, hGi, zero_mul, mul_zero]
  -- On `W ⊓ D₊(F i)` the ratios `F j / F i` and `G j / G i` agree, as pullbacks of `X j / X i`.
  let V : W.toScheme.Opens := W.ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R)
  obtain ⟨x, hx⟩ := hne hFi
  have : Nonempty (W.ι ''ᵁ V) := ⟨⟨x.val, x, hx, rfl⟩⟩
  have key : W.ι.appLE (basicOpen 𝒜 (F i : MvPolynomial J R)) V le_rfl
        (awayToSection 𝒜 (F i : MvPolynomial J R)
          (Away.mk 𝒜 (F i).property 1 (F j) (by simp))) =
      W.ι.appLE (basicOpen 𝒜 (G i : MvPolynomial J R)) V (hFG i).le
        (awayToSection 𝒜 (G i : MvPolynomial J R)
          (Away.mk 𝒜 (G i).property 1 (G j) (by simp))) := by
    rw [← homOfLE_homOfForms_appLE_awayXRatio F hWF i j le_rfl
        (homOfLE_homOfForms_preimage_basicOpen F hWF i).ge,
      ← homOfLE_homOfForms_appLE_awayXRatio G hWG i j (hFG i).le
        ((hFG i).trans (homOfLE_homOfForms_preimage_basicOpen G hWG i).symm).le]
    simp only [e]
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.ι_appLE] at key
  have := (map_awayToSection_mk_eq_iff _ _ _ _ _ _ _ _ _ _).mp key
  rwa [pow_one, pow_one, mul_comm (G i : MvPolynomial J R)] at this

end Equality

section LocalForms

variable [Finite I]

/-- A partial map over `R` which maps the standard open `D₊(h)` into the chart `D₊(Xᵢ)` is given by
forms on `D₊(h)`. -/
private theorem Proj.exists_rationalMapOfForms_eq_of_basicOpen_le (g : (Proj 𝒜).PartialMap (Proj ℬ))
    [g.IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] {d : ℕ} {h : MvPolynomial J R}
    (hh : h ∈ 𝒜 d) (hd : 0 < d) (hhg : basicOpen 𝒜 h ≤ g.domain) {x : Proj 𝒜}
    (hxh : x ∈ basicOpen 𝒜 h) (i : I)
    (hi : ⊤ ≤ ((Proj 𝒜).homOfLE hhg ≫ g.hom) ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i)) :
    ∃ (a : ℕ) (F : I → 𝒜 a) (hF : Dense (formsDomain F : Set (Proj 𝒜))),
      basicOpen 𝒜 h ≤ formsDomain F ∧ rationalMapOfForms F hF = g.toRationalMap := by
  have h0 : h ≠ 0 := by
    rintro rfl
    rw [basicOpen_zero] at hxh
    exact hxh
  let W : (Proj 𝒜).Opens := basicOpen 𝒜 h
  let k : W.toScheme ⟶ Proj ℬ := (Proj 𝒜).homOfLE hhg ≫ g.hom
  have hW : Dense (W : Set (Proj 𝒜)) := dense_basicOpen_of_isDomain 𝒜 h0
  -- On `D₊(h)` the pullbacks of the coordinate ratios `Xⱼ / Xᵢ` are `cⱼ / hᴺ`.
  let s (j : I) : Γ(Proj 𝒜, W) := W.topIso.hom (k.appLE (basicOpen ℬ (MvPolynomial.X i)) ⊤ hi
    (awayToSection ℬ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)))
  obtain ⟨N, hN, c, hs⟩ := exists_awayToSection_mk_eq hh hd s
  have : Nonempty W := ⟨⟨x, hxh⟩⟩
  have hci : (c i : MvPolynomial J R) = h ^ N := by
    have hN1 : Away.mk 𝒜 hh N (h ^ N) (SetLike.pow_mem_graded N hh) = 1 :=
      val_injective _ (by
        rw [Away.val_mk, val_one]
        exact Localization.mk_self (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
    have h1 : awayToSection 𝒜 h (Away.mk 𝒜 hh N (c i) (c i).property) = 1 := by
      rw [← hs i]
      simp only [s, TauCeti.MvPolynomial.awayXRatio_self, map_one]
    rw [← map_one (awayToSection 𝒜 h).hom, ← hN1] at h1
    exact mul_left_cancel₀ (pow_ne_zero N h0)
      ((map_awayToSection_mk_eq_iff hh hh N N _ _ _ _ le_rfl le_rfl).mp (congrArg _ h1)).symm
  have hWc : W = basicOpen 𝒜 (c i : MvPolynomial J R) := by
    rw [hci, basicOpen_pow 𝒜 h N (Nat.pos_of_ne_zero hN)]
  have hcW : W ≤ formsDomain c := hWc.le.trans (basicOpen_le_formsDomain c i)
  refine ⟨N • d, c, hW.mono hcW, hcW, ?_⟩
  rw [rationalMapOfForms_def]
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨W, hW, hcW, hhg, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom]
  -- Both morphisms map `D₊(h)` to the chart `D₊(Xᵢ)` and pull `Xⱼ / Xᵢ` back to `cⱼ / hᴺ`.
  refine homOfLE_homOfForms_eq_of_appLE_awayXRatio c i hWc.le k ?_ hi fun j ↦ ?_
  · have := g.over (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))
    simp only [over_polynomial] at this
    rw [Category.assoc, this, Scheme.homOfLE_ι_assoc]
  refine (ConcreteCategory.bijective_of_isIso W.topIso.hom).1 ((hs j).trans ?_)
  -- Restricting a section along `W.ι` and identifying `Γ(W, ⊤)` with `Γ(Proj, W)` is restriction.
  have hres : W.ι.appLE (basicOpen 𝒜 (c i : MvPolynomial J R)) ⊤ (W.ι_preimage_self.ge.trans
      (W.ι.preimage_mono hWc.le)) ≫ W.topIso.hom = (Proj 𝒜).presheaf.map (homOfLE hWc.le).op := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
    exact ((Proj 𝒜).presheaf.map_comp _ _).symm
  refine (Eq.trans ?_ ((map_awayToSection_mk_eq_iff hh (c i).property N 1 (c j) (c j)
    (c j).property (by simp) le_rfl hWc.le).mpr (by rw [pow_one, hci]))).trans
    (ConcreteCategory.congr_hom hres _).symm
  exact (ConcreteCategory.congr_hom ((Proj 𝒜).presheaf.map_id (.op W)) _).symm

/-- **Forms for a rational map near a point of its domain.** If a rational map `f : ℙ^J_R ⤏ ℙ^I_R`
over a domain `R` is defined at `x`, then `f = [F]` for forms `F` which do not all vanish at `x`. -/
theorem Scheme.RationalMap.exists_rationalMapOfForms_eq_of_mem_domain (f : Proj 𝒜 ⤏ Proj ℬ)
    [f.IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] {x : Proj 𝒜} (hx : x ∈ f.domain) :
    ∃ (a : ℕ) (F : I → 𝒜 a) (hF : Dense (formsDomain F : Set (Proj 𝒜))),
      x ∈ formsDomain F ∧ rationalMapOfForms F hF = f := by
  obtain ⟨g, hxg, rfl⟩ := Scheme.RationalMap.mem_domain.mp hx
  have hg : g.IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R)) :=
    Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp ‹_›
  -- `g` maps a standard open `D₊(h)` around `x` into a coordinate chart `D₊(Xᵢ)`.
  obtain ⟨i, hi⟩ : ∃ i, g.hom ⟨x, hxg⟩ ∈ Proj.basicOpen ℬ (MvPolynomial.X i) := by
    rw [← TopologicalSpace.Opens.mem_iSup, iSup_basicOpen_X_eq_top]
    trivial
  obtain ⟨d, hd, h, hh, hxh, hhV⟩ : ∃ d > 0, ∃ h ∈ 𝒜 d, x ∈ Proj.basicOpen 𝒜 h ∧
      Proj.basicOpen 𝒜 h ≤ g.domain.ι ''ᵁ g.hom ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X i) := by
    obtain ⟨_, ⟨⟨⟨d, hd⟩, h⟩, rfl⟩, hxh, hhV⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen_pos 𝒜)
        (show x ∈ g.domain.ι ''ᵁ g.hom ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X i) from
          ⟨⟨x, hxg⟩, hi, rfl⟩)
    exact ⟨d, hd, h, h.property, hxh, hhV⟩
  have hhg : Proj.basicOpen 𝒜 h ≤ g.domain := hhV.trans (g.domain.ι_image_le _)
  obtain ⟨a, F, hF, hhF, hFg⟩ := exists_rationalMapOfForms_eq_of_basicOpen_le g hh hd hhg hxh i
    fun y _ ↦ by
      obtain ⟨z, hz, hzy⟩ := hhV y.property
      have : (Proj 𝒜).homOfLE hhg y = z :=
        Subtype.ext (((Proj 𝒜).homOfLE_apply hhg y).trans hzy.symm)
      rw [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply, this]
      exact hz
  exact ⟨a, F, hF, hhF hxh, hFg⟩

end LocalForms

section Reduced

/-- Forms over a domain without a common factor are not all zero, so they have dense domain. -/
theorem Proj.dense_formsDomain_of_isJointlyRelPrime
    (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R)) :
    Dense (formsDomain F : Set (Proj 𝒜)) := by
  obtain ⟨i, hi⟩ := hF.exists_ne_zero
  exact dense_formsDomain F fun h ↦ hi (by rw [h]; rfl)

variable [UniqueFactorizationMonoid R]

variable [Nonempty J]

/-- **Every rational map of projective spaces is given by reduced forms**: over a unique
factorization domain `R`, a rational map `ℙ^J_R ⤏ ℙ^I_R` over `R` is `[F]` for forms `F` without a
common factor. -/
theorem Scheme.RationalMap.exists_isJointlyRelPrime_rationalMapOfForms_eq [Finite I]
    (f : Proj 𝒜 ⤏ Proj ℬ)
    [f.IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] :
    ∃ (a : ℕ) (F : I → 𝒜 a) (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R)),
      rationalMapOfForms F (dense_formsDomain_of_isJointlyRelPrime hF) = f := by
  obtain ⟨x, hx⟩ := f.dense_domain.nonempty
  obtain ⟨a, F, hF, hxF, rfl⟩ := exists_rationalMapOfForms_eq_of_mem_domain f hx
  have : Nonempty I := ((mem_formsDomain_iff _ x).mp hxF).nonempty
  obtain ⟨b, c, h, G, hG, -, hFG⟩ :=
    TauCeti.MvPolynomial.exists_isJointlyRelPrime_forms_eq_mul F
  refine ⟨c, G, hG, rationalMapOfForms_eq_of_mul_eq_mul _ _ _ _ fun i j ↦ ?_⟩
  rw [hFG, hFG]
  ring

/-- Let `F` be forms without a common factor. Forms `G` define the rational map `[F]` if and only if
they are the multiples of `F` by one form. -/
theorem Proj.rationalMapOfForms_eq_iff_exists_mul
    (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R))
    (hG : Dense (formsDomain G : Set (Proj 𝒜))) :
    rationalMapOfForms F (dense_formsDomain_of_isJointlyRelPrime hF) = rationalMapOfForms G hG ↔
      ∃ (c : ℕ) (h : 𝒜 c), c + a = b ∧ ∀ i, (G i : MvPolynomial J R) = h * F i := by
  rw [rationalMapOfForms_eq_iff]
  refine ⟨fun hFG ↦ ?_, fun ⟨c, h, _, hG⟩ i j ↦ by rw [hG, hG]; ring⟩
  obtain ⟨h, hh⟩ := hF.exists_eq_mul_of_mul_eq_mul hFG
  obtain ⟨x, hx⟩ := hG.nonempty
  obtain ⟨i, hi⟩ := (mem_formsDomain_iff _ x).mp hx
  have hi' : (G i : MvPolynomial J R) ≠ 0 := fun h0 ↦ hi (h0 ▸ zero_mem _)
  have hhom : (h * F i : MvPolynomial J R).IsHomogeneous b := hh i ▸ (G i).property
  obtain ⟨c, a', hc, ha', hca⟩ := hhom.exists_add_eq_of_mul (hh i ▸ hi')
  obtain rfl : a' = a := ha'.inj_right (F i).property (right_ne_zero_of_mul (hh i ▸ hi'))
  exact ⟨c, ⟨h, hc⟩, hca, hh⟩

/-- **Reduced forms are unique up to a unit**: two families of forms, each without a common factor,
define the same rational map if and only if they differ by a unit of `R`. -/
theorem Proj.rationalMapOfForms_eq_iff_exists_units
    (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R))
    (hG : IsJointlyRelPrime fun i ↦ (G i : MvPolynomial J R)) :
    rationalMapOfForms F (dense_formsDomain_of_isJointlyRelPrime hF) =
        rationalMapOfForms G (dense_formsDomain_of_isJointlyRelPrime hG) ↔
      ∃ u : Rˣ, ∀ i, (G i : MvPolynomial J R) =
        (MvPolynomial.C (u : R) : MvPolynomial J R) * F i := by
  rw [rationalMapOfForms_eq_iff]
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ i j ↦ by rw [hu, hu]; ring⟩
  obtain ⟨u, hu⟩ := hF.exists_units_eq_mul_of_mul_eq_mul hG h
  obtain ⟨r, hr, hur⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨hr.unit, fun i ↦ by rw [hu, hur, IsUnit.unit_spec]⟩

/-- **The domain of a rational map given by reduced forms** is the complement `D₊(F)` of their
common zero locus. -/
theorem Proj.domain_rationalMapOfForms [Finite I]
    (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R)) :
    (rationalMapOfForms F (dense_formsDomain_of_isJointlyRelPrime hF)).domain = formsDomain F := by
  refine le_antisymm (fun x hx ↦ ?_) (formsDomain_le_domain_rationalMapOfForms F _)
  obtain ⟨b, G, hG, hxG, h⟩ := Scheme.RationalMap.exists_rationalMapOfForms_eq_of_mem_domain _ hx
  obtain ⟨c, h, -, hGF⟩ := (rationalMapOfForms_eq_iff_exists_mul hF hG).mp h.symm
  obtain ⟨i, hi⟩ := (mem_formsDomain_iff _ x).mp hxG
  refine (mem_formsDomain_iff _ x).mpr ⟨i, fun h' ↦ hi ?_⟩
  rw [hGF i, ← HomogeneousIdeal.mem_iff]
  exact Ideal.mul_mem_left _ _ (HomogeneousIdeal.mem_iff.mpr h')

omit [Nonempty J] in
/-- **The common zero locus of forms without a common factor has codimension at least two.** -/
theorem Proj.two_le_coheight_of_notMem_formsDomain
    (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R)) {x : Proj 𝒜}
    (hx : x ∉ formsDomain F) : 2 ≤ Order.coheight x := by
  have hxF (i : I) : (F i : MvPolynomial J R) ∈ x.asHomogeneousIdeal.toIdeal := by
    by_contra h
    exact hx ((mem_formsDomain_iff _ x).mpr ⟨i, mt HomogeneousIdeal.mem_iff.mpr h⟩)
  -- A prime factor `q` of a nonzero form `F i` lies in the prime ideal of `x`.
  obtain ⟨i, hi⟩ := hF.exists_ne_zero
  obtain ⟨q, hq, hqi, hqx⟩ : ∃ q, Prime q ∧ q ∣ (F i : MvPolynomial J R) ∧
      q ∈ x.asHomogeneousIdeal.toIdeal := by
    obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors _ hi
    have hsx : s.prod ∈ x.asHomogeneousIdeal.toIdeal :=
      (x.isPrime.mem_or_mem (hu ▸ hxF i)).resolve_right
        fun h ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)
    obtain ⟨q, hqs, hqx⟩ := (x.isPrime.multiset_prod_mem_iff_exists_mem s).mp hsx
    exact ⟨q, hs q hqs, (Multiset.dvd_prod hqs).trans (hu ▸ dvd_mul_right _ _), hqx⟩
  have hqhom : (Ideal.span {q}).IsHomogeneous 𝒜 := by
    refine Ideal.homogeneous_span 𝒜 _ fun p hp ↦ ?_
    rw [Set.mem_singleton_iff.mp hp]
    obtain ⟨r, hr⟩ := hqi
    have hqr : (q * r).IsHomogeneous a := hr ▸ (F i).property
    obtain ⟨c, -, hc, -⟩ := hqr.exists_add_eq_of_mul (hr ▸ hi)
    exact ⟨c, hc⟩
  have hle : Ideal.span {q} ≤ x.asHomogeneousIdeal.toIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr hqx
  -- So `x` lies strictly below the point `y` of `(q)`, which lies strictly below the generic point.
  let y : Proj 𝒜 := ⟨⟨Ideal.span {q}, hqhom⟩, (Ideal.span_singleton_prime hq.ne_zero).mpr hq,
    fun h ↦ x.not_irrelevant_le (h.trans hle)⟩
  let z : Proj 𝒜 := ⟨⊥, Ideal.isPrime_bot, fun h ↦ x.not_irrelevant_le (h.trans bot_le)⟩
  have hxy : x < y := by
    refine lt_iff_asHomogeneousIdeal_gt.mpr (lt_of_le_of_ne hle fun h ↦ hq.not_isUnit
      (hF.isUnit_of_forall_dvd fun j ↦ ?_))
    rw [← Ideal.mem_span_singleton, show Ideal.span {q} = x.asHomogeneousIdeal.toIdeal from
      congrArg HomogeneousIdeal.toIdeal h]
    exact hxF j
  have hyz : y < z := by
    refine lt_iff_asHomogeneousIdeal_gt.mpr (bot_lt_iff_ne_bot.mpr fun h ↦ hq.ne_zero ?_)
    exact Ideal.span_singleton_eq_bot.mp
      ((congrArg HomogeneousIdeal.toIdeal h).trans HomogeneousIdeal.toIdeal_bot)
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ Order.coheight z + 1 + 1 := by gcongr; exact zero_le
    _ ≤ Order.coheight y + 1 := by gcongr; exact Order.coheight_add_one_le hyz
    _ ≤ Order.coheight x := Order.coheight_add_one_le hxy

end Reduced

namespace Scheme.RationalMap

section Degree

omit [IsDomain R] in
/-- The degree of a rational map `f : ℙ^J_R ⤏ ℙ^I_R`: the least degree of a family of forms defining
it. Over a unique factorization domain, and with `J` nonempty and `I` finite, this is the degree of
the forms without a common factor defining `f` (`formsDegree_rationalMapOfForms`). If `f` is
not given by forms, for instance not a rational map over `R`, it is the junk value `0`. -/
def formsDegree (f : Proj 𝒜 ⤏ Proj ℬ) : ℕ :=
  sInf {a | ∃ (F : I → 𝒜 a) (hF : Dense (formsDomain F : Set (Proj 𝒜))),
    rationalMapOfForms F hF = f}

omit [IsDomain R] in
/-- The degree of the rational map given by forms is at most their degree. -/
theorem formsDegree_rationalMapOfForms_le (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).formsDegree ≤ a :=
  Nat.sInf_le ⟨F, hF, rfl⟩

variable [UniqueFactorizationMonoid R] [Nonempty J]

/-- **The degree of a rational map given by reduced forms is their degree.** -/
@[simp]
theorem formsDegree_rationalMapOfForms
    (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R)) :
    (rationalMapOfForms F (dense_formsDomain_of_isJointlyRelPrime hF)).formsDegree = a := by
  refine le_antisymm (formsDegree_rationalMapOfForms_le _)
    (le_csInf ⟨a, F, _, rfl⟩ fun b ⟨G, hG, h⟩ ↦ ?_)
  obtain ⟨c, -, hc, -⟩ := (rationalMapOfForms_eq_iff_exists_mul hF hG).mp h.symm
  omega

/-- Every rational map of projective spaces over `R` is given by forms of its degree without a
common factor. -/
theorem exists_isJointlyRelPrime_rationalMapOfForms_formsDegree_eq [Finite I]
    (f : Proj 𝒜 ⤏ Proj ℬ)
    [f.IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] :
    ∃ (F : I → 𝒜 f.formsDegree) (hF : IsJointlyRelPrime fun i ↦ (F i : MvPolynomial J R)),
      rationalMapOfForms F (dense_formsDomain_of_isJointlyRelPrime hF) = f := by
  obtain ⟨a, F, hF, rfl⟩ := exists_isJointlyRelPrime_rationalMapOfForms_eq f
  rw [formsDegree_rationalMapOfForms hF]
  exact ⟨F, hF, rfl⟩

end Degree

section Examples

omit [IsDomain R] in
/-- Every rational map to `ℙ⁰` over `R` is given by the constant form `1`, so it has degree
zero. -/
theorem formsDegree_of_unique [Unique I] (f : Proj 𝒜 ⤏ Proj ℬ)
    [f.IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] : f.formsDegree = 0 := by
  have h1 : Dense (formsDomain (fun _ : I ↦ (1 : 𝒜 0)) : Set (Proj 𝒜)) := by
    simp [formsDomain_def, SetLike.GradeZero.coe_one]
  obtain ⟨g, hg, rfl⟩ :=
    f.exists_partialMap_over (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))
  -- `ℙ⁰` is `Spec R`, so two rational maps to it over `R` agree.
  have h : rationalMapOfForms (fun _ : I ↦ (1 : 𝒜 0)) h1 = g.toRationalMap := by
    rw [rationalMapOfForms_def]
    refine Scheme.PartialMap.toRationalMap_eq_iff.mpr
      ⟨_, h1.inter_of_isOpen_left g.dense_domain (formsDomain _).isOpen, inf_le_left,
        inf_le_right, (cancel_mono (toSpecCoeff ℬ)).mp ?_⟩
    have := g.over (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))
    simp only [over_polynomial] at this
    simp [this]
  exact Nat.le_zero.mp (h ▸ formsDegree_rationalMapOfForms_le h1)

/-- The identity of a projective space with at least two coordinates has degree one. -/
@[simp]
theorem formsDegree_id [Nontrivial I] [UniqueFactorizationMonoid R] :
    (Scheme.RationalMap.id (Proj ℬ)).formsDegree = 1 := by
  rw [← rationalMapOfForms_X dense_formsDomain_X]
  exact formsDegree_rationalMapOfForms
    (F := fun i ↦ ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩)
    (TauCeti.MvPolynomial.isJointlyRelPrime_X R I)

end Examples

end Scheme.RationalMap

end AlgebraicGeometry
