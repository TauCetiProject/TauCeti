/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.ReducedForms
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Composition of rational maps of projective spaces given by forms

Let `F = (Fᵢ)` be forms of degree `a` in the variables `(x_j)_{j ∈ J}` and `G = (G_k)` forms of
degree `b` in the variables `(x_i)_{i ∈ I}`. Substituting `F` into `G` gives the forms
`G(F) = (G_k(F))` of degree `a b`. If the rational map `[F] : ℙ^J ⤏ ℙ^I` is dominant, so that it
can be composed with `[G] : ℙ^I ⤏ ℙ^K`, then `G(F)` is not identically zero and
`[G] ∘ [F] = [G(F)]`. Consequently the degree of a composite is at most the product of the
degrees: dividing `G(F)` by the greatest common divisor of its entries can only lower the degree.

The substituted forms may have a common factor even when `F` and `G` have none. For the standard
Cremona involution `σ = [x₁x₂ : x₀x₂ : x₀x₁]` of `ℙ²`, substituting `σ` into itself gives
`x₀x₁x₂ · (x₀, x₁, x₂)`, so `σ ∘ σ` has degree `1 < 2 · 2`.

The proof computes in charts: on `D₊(Fᵢ)`, the morphism defined by `F` pulls the function
`P / Xᵢⁿ` back to `P(F) / Fᵢⁿ`, and hence a quotient `P / Q` of forms of a common degree back to
`P(F) / Q(F)` wherever `Q(F)` does not vanish.

## Main definitions

* `AlgebraicGeometry.Proj.compForms F G`: the substituted forms `G(F)`.

## Main results

* `AlgebraicGeometry.Proj.homOfForms_preimage_formsDomain`: the morphism defined by `F` maps a
  point of `D₊(F)` into `D₊(G)` exactly when the point lies in `D₊(G(F))`.
* `AlgebraicGeometry.Proj.dense_formsDomain_compForms`: if `[F]` is dominant, the forms `G(F)`
  are not all zero.
* `AlgebraicGeometry.Proj.rationalMapOfForms_comp`: `[G] ∘ [F] = [G(F)]`.
* `AlgebraicGeometry.Proj.isDominant_rationalMapOfForms_iff_aeval_ne_zero`: over a domain, `[F]` is
  dominant if and only if no nonzero form `P` satisfies `P(F) = 0`.
* `AlgebraicGeometry.Proj.isDominant_rationalMapOfForms_of_aeval_eq_mul_X`: over a domain, `[F]`
  is dominant if `Fᵢ(G) = h xᵢ` for polynomials `G` and a nonzero `h`.
* `AlgebraicGeometry.Proj.rationalMapOfForms_comp_eq_id_of_compForms_eq_mul_X`: if `[F]` is
  dominant and `Gⱼ(F) = h xⱼ`, then `[G] ∘ [F] = id`.
* `AlgebraicGeometry.Proj.isDominant_rationalMapOfForms_iff_algebraicIndependent`: for forms of
  positive degree over a domain, `[F]` is dominant if and only if the forms are algebraically
  independent.
* `AlgebraicGeometry.Proj.rationalMapOfForms_compHom`: if `G` defines a morphism `ψ` and the forms
  `G(F)` are not all zero, then `ψ ∘ [F] = [G(F)]`. The condition holds if `[F]` is dominant, but
  `[F]` need not be dominant.
* `AlgebraicGeometry.Scheme.RationalMap.formsDegree_comp_le`: `deg (g ∘ f) ≤ deg f · deg g`.

## References

* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1.
* A. Russakovskii and B. Shiffman, *Value distribution for sequences of rational mappings and
  complex dynamics*, Indiana Univ. Math. J. 46 (1997), §4.
-/

public section

open CategoryTheory HomogeneousLocalization

noncomputable section

namespace AlgebraicGeometry.Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R I J K : Type u} [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule J R
local notation "ℬ" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒞" => MvPolynomial.homogeneousSubmodule K R

variable {a b : ℕ} (F : I → MvPolynomial.homogeneousSubmodule J R a)
  (G : K → MvPolynomial.homogeneousSubmodule I R b)

/-- The forms `G(F) = (G_k(F))` of degree `a b`, obtained by substituting forms `F` of degree `a`
for the variables of forms `G` of degree `b`. They define the composite `[G] ∘ [F]`
(`AlgebraicGeometry.Proj.rationalMapOfForms_comp`). -/
def compForms (F : I → 𝒜 a) (G : K → ℬ b) : K → 𝒜 (a * b) := fun k ↦
  ⟨MvPolynomial.aeval (fun i ↦ (F i : MvPolynomial J R)) (G k : MvPolynomial I R),
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (((MvPolynomial.mem_homogeneousSubmodule b _).mp (G k).property).aeval _
        fun i ↦ (MvPolynomial.mem_homogeneousSubmodule a _).mp (F i).property)⟩

@[simp]
theorem coe_compForms (k : K) :
    (compForms F G k : MvPolynomial J R) =
      MvPolynomial.aeval (fun i ↦ (F i : MvPolynomial J R)) (G k : MvPolynomial I R) := (rfl)

/-- **Domain of a composite of morphisms given by forms**: for forms `F` of positive degree, the
morphism defined by `F` maps a point of `D₊(F)` into `D₊(G)` exactly when the point lies in
`D₊(G(F))`. -/
theorem homOfForms_preimage_formsDomain (ha : 0 < a) :
    homOfForms F ⁻¹ᵁ formsDomain G = (formsDomain F).ι ⁻¹ᵁ formsDomain (compForms F G) := by
  simp only [formsDomain_def, Scheme.Hom.preimage_iSup, coe_compForms]
  exact iSup_congr fun k ↦ homOfForms_preimage_basicOpen_aeval F ha
    ((MvPolynomial.mem_homogeneousSubmodule b _).mp (G k).property)

/-- On an open of `D₊(Fᵢ)` where `G_k(F)` does not vanish, the morphism defined by forms `F` of
positive degree pulls the function `G_l / G_k` back to `G_l(F) / G_k(F)`. -/
private theorem homOfForms_appLE_awayToSection_mk_compForms (ha : 0 < a) (i : I) (k l : K)
    {V : (formsDomain F).toScheme.Opens}
    (hVi : V ≤ (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R))
    (hVk : V ≤ (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (compForms F G k : MvPolynomial J R)) :
    (homOfForms F).appLE (basicOpen ℬ (G k : MvPolynomial I R)) V
        (hVk.trans (homOfForms_preimage_basicOpen_aeval F ha
          ((MvPolynomial.mem_homogeneousSubmodule b _).mp (G k).property)).ge)
        (awayToSection ℬ (G k : MvPolynomial I R)
          (Away.mk ℬ (G k).property 1 (G l) (by rw [one_smul]; exact (G l).property))) =
      (formsDomain F).ι.appLE _ V hVk
        (awayToSection 𝒜 (compForms F G k : MvPolynomial J R)
          (Away.mk 𝒜 (compForms F G k).property 1 (compForms F G l)
            (by rw [one_smul]; exact (compForms F G l).property))) := by
  have hG (m : K) := (MvPolynomial.mem_homogeneousSubmodule b _).mp (G m).property
  have hX := MvPolynomial.X_mem_homogeneousSubmodule (R := R) i
  have hVX : V ≤ homOfForms F ⁻¹ᵁ basicOpen ℬ (MvPolynomial.X i) :=
    hVi.trans (homOfForms_preimage_basicOpen F i).ge
  -- `G_l / G_k · G_k / Xᵢᵇ = G_l / Xᵢᵇ` on `ℙ^I`, and `H_l / H_k · H_k / Fᵢᵇ = H_l / Fᵢᵇ` on `ℙ^J`.
  have hs := appLE_awayToSection_mk_mul_appLE_awayToSection_mk (homOfForms F) hX (G k).property
    (by rw [smul_eq_mul, mul_one]; exact (G k).property) (by rw [one_smul]; exact (G l).property)
    (by rw [smul_eq_mul, mul_one]; exact (G l).property) hVX
    (hVk.trans (homOfForms_preimage_basicOpen_aeval F ha (hG k)).ge)
  have ht := appLE_awayToSection_mk_mul_appLE_awayToSection_mk (formsDomain F).ι (F i).property
    (compForms F G k).property (by rw [smul_eq_mul, mul_comm]; exact (compForms F G k).property)
    (by rw [one_smul]; exact (compForms F G l).property)
    (by rw [smul_eq_mul, mul_comm]; exact (compForms F G l).property) hVi hVk
  -- By the chart computation, `G_m / Xᵢᵇ` pulls back to `H_m / Fᵢᵇ`.
  have e (m : K) : (homOfForms F).appLE _ V hVX (awayToSection ℬ (MvPolynomial.X i)
      (Away.mk ℬ hX b (G m) (by rw [smul_eq_mul, mul_one]; exact (G m).property))) =
      (formsDomain F).ι.appLE _ V hVi (awayToSection 𝒜 (F i : MvPolynomial J R)
        (Away.mk 𝒜 (F i).property b (compForms F G m)
          (by rw [smul_eq_mul, mul_comm]; exact (compForms F G m).property))) :=
    homOfForms_appLE_awayToSection_mk F ha i (hG m) hVi
  rw [e k, e l, ← ht] at hs
  -- The common factor `G_k(F) / Fᵢᵇ` is a unit on `V`.
  refine (IsUnit.mul_left_inj ?_).mp hs
  refine (formsDomain F).ι.isUnit_appLE_of_le_preimage_basicOpen _ hVi ?_
  rw [basicOpen_awayToSection_mk, basicOpen_mul, Scheme.Hom.preimage_inf]
  exact le_inf hVi hVk

/-- On `W ∩ D₊(Fᵢ) ∩ D₊(G_k(F))`, a factorization `m : W ⟶ D₊(G)` of the morphism defined by forms
`F` of positive degree, followed by the morphism defined by `G`, pulls `X_l / X_k` back to
`G_l(F) / G_k(F)`. -/
private theorem appLE_awayXRatio_comp_homOfForms (ha : 0 < a) {W : (Proj 𝒜).Opens}
    (hWF : W ≤ formsDomain F) (m : W.toScheme ⟶ (formsDomain G).toScheme)
    (hm : m ≫ (formsDomain G).ι = (Proj 𝒜).homOfLE hWF ≫ homOfForms F) (i : I) (k l : K)
    (hV : W.ι ⁻¹ᵁ (basicOpen 𝒜 (F i : MvPolynomial J R) ⊓
      basicOpen 𝒜 (compForms F G k : MvPolynomial J R)) ≤
        (m ≫ homOfForms G) ⁻¹ᵁ basicOpen 𝒞 (MvPolynomial.X k)) :
    (m ≫ homOfForms G).appLE _ _ hV
        (awayToSection 𝒞 (MvPolynomial.X k) (TauCeti.MvPolynomial.awayXRatio k l)) =
      W.ι.appLE (basicOpen 𝒜 (compForms F G k : MvPolynomial J R)) _
        (W.ι.preimage_mono inf_le_right)
        (awayToSection 𝒜 (compForms F G k : MvPolynomial J R)
          (Away.mk 𝒜 (compForms F G k).property 1 (compForms F G l)
            (by rw [one_smul]; exact (compForms F G l).property))) := by
  have hGk := (MvPolynomial.mem_homogeneousSubmodule b _).mp (G k).property
  let V' : (formsDomain F).toScheme.Opens := (formsDomain F).ι ⁻¹ᵁ
    (basicOpen 𝒜 (F i : MvPolynomial J R) ⊓ basicOpen 𝒜 (compForms F G k : MvPolynomial J R))
  have hVi' : V' ≤ (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (F i : MvPolynomial J R) :=
    Scheme.Hom.preimage_mono _ inf_le_left
  have hVk' : V' ≤ (formsDomain F).ι ⁻¹ᵁ basicOpen 𝒜 (compForms F G k : MvPolynomial J R) :=
    Scheme.Hom.preimage_mono _ inf_le_right
  let U : W.toScheme.Opens := W.ι ⁻¹ᵁ
    (basicOpen 𝒜 (F i : MvPolynomial J R) ⊓ basicOpen 𝒜 (compForms F G k : MvPolynomial J R))
  have hVV' : U ≤ (Proj 𝒜).homOfLE hWF ⁻¹ᵁ V' := by
    rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  have hVF : U ≤ (Proj 𝒜).homOfLE hWF ⁻¹ᵁ homOfForms F ⁻¹ᵁ basicOpen ℬ (G k : MvPolynomial I R) :=
    hVV'.trans (Scheme.Hom.preimage_mono _ (hVk'.trans
      (homOfForms_preimage_basicOpen_aeval F ha hGk).ge))
  have hVG : U ≤ m ⁻¹ᵁ (formsDomain G).ι ⁻¹ᵁ basicOpen ℬ (G k : MvPolynomial I R) := by
    rw [← Scheme.Hom.comp_preimage, hm, Scheme.Hom.comp_preimage]
    exact hVF
  have hVF' :
      U ≤ ((Proj 𝒜).homOfLE hWF ≫ homOfForms F) ⁻¹ᵁ basicOpen ℬ (G k : MvPolynomial I R) := by
    rw [Scheme.Hom.comp_preimage]
    exact hVF
  let s := awayToSection ℬ (G k : MvPolynomial I R)
    (Away.mk ℬ (G k).property 1 (G l) (by rw [one_smul]; exact (G l).property))
  calc (m ≫ homOfForms G).appLE _ _ hV
        (awayToSection 𝒞 (MvPolynomial.X k) (TauCeti.MvPolynomial.awayXRatio k l))
    _ = (m ≫ (formsDomain G).ι).appLE (basicOpen ℬ (G k : MvPolynomial I R)) U
        (by rw [Scheme.Hom.comp_preimage]; exact hVG) s := by
        -- Pull back along `homOfForms G`, which takes `X_l / X_k` to `G_l / G_k`.
        rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (homOfForms_preimage_basicOpen G k).ge hVG,
          CommRingCat.comp_apply, homOfForms_appLE_awayXRatio G k l le_rfl,
          ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    _ = ((Proj 𝒜).homOfLE hWF ≫ homOfForms F).appLE _ U hVF' s :=
        -- On `W`, the factorization `m` followed by `D₊(G) ⊆ ℙ^I` is `homOfForms F`.
        congr($(Scheme.Hom.congr_appLE _ hm _ _ _ hVF') s)
    _ = _ := by
        -- Pull back along `homOfForms F`, which takes `G_l / G_k` to `G_l(F) / G_k(F)`.
        rw [← Scheme.Hom.appLE_comp_appLE _ _ _ V' _ (hVk'.trans
            (homOfForms_preimage_basicOpen_aeval F ha hGk).ge) hVV', CommRingCat.comp_apply,
          homOfForms_appLE_awayToSection_mk_compForms F G ha i k l hVi' hVk',
          ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
          Scheme.Hom.congr_appLE _ (Scheme.homOfLE_ι _ hWF)]

/-- **The composite of morphisms given by forms**: for forms `F` of positive degree, on an open
`W ⊆ D₊(F) ∩ D₊(G(F))`, any factorization `m : W ⟶ D₊(G)` of the morphism defined by `F` composes
with the morphism defined by `G` to the morphism defined by `G(F)`. -/
theorem comp_homOfForms_eq_homOfLE_homOfForms_compForms (ha : 0 < a) {W : (Proj 𝒜).Opens}
    (hWF : W ≤ formsDomain F) (hWH : W ≤ formsDomain (compForms F G))
    (m : W.toScheme ⟶ (formsDomain G).toScheme)
    (hm : m ≫ (formsDomain G).ι = (Proj 𝒜).homOfLE hWF ≫ homOfForms F) :
    m ≫ homOfForms G = (Proj 𝒜).homOfLE hWH ≫ homOfForms (compForms F G) := by
  -- Cover `W` by the opens `D₊(Fᵢ) ∩ D₊(G_k(F))`, mapped into the chart `D₊(X_k)` of `ℙ^K`.
  let V (p : I × K) : W.toScheme.Opens := W.ι ⁻¹ᵁ
    (basicOpen 𝒜 (F p.1 : MvPolynomial J R) ⊓ basicOpen 𝒜 (compForms F G p.2 : MvPolynomial J R))
  have hVH (p : I × K) : V p ≤ W.ι ⁻¹ᵁ basicOpen 𝒜 (compForms F G p.2 : MvPolynomial J R) :=
    W.ι.preimage_mono inf_le_right
  have hf (p : I × K) : V p ≤ (m ≫ homOfForms G) ⁻¹ᵁ basicOpen 𝒞 (MvPolynomial.X p.2) := by
    rw [Scheme.Hom.comp_preimage, homOfForms_preimage_basicOpen, ← Scheme.Hom.comp_preimage, hm,
      Scheme.Hom.comp_preimage, homOfForms_preimage_basicOpen_aeval F ha
        ((MvPolynomial.mem_homogeneousSubmodule b _).mp (G p.2).property),
      ← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    exact W.ι.preimage_mono inf_le_right
  have hg (p : I × K) : V p ≤ ((Proj 𝒜).homOfLE hWH ≫ homOfForms (compForms F G)) ⁻¹ᵁ
      basicOpen 𝒞 (MvPolynomial.X p.2) :=
    (hVH p).trans (homOfLE_homOfForms_preimage_basicOpen _ hWH p.2).ge
  refine Scheme.Hom.ext_of_appLE_away_generators (m ≫ homOfForms G)
    ((Proj 𝒜).homOfLE hWH ≫ homOfForms (compForms F G)) ?_ (fun p : I × K ↦ MvPolynomial.X p.2)
    (fun _ ↦ 1) (fun p ↦ MvPolynomial.X_mem_homogeneousSubmodule p.2) (fun _ ↦ one_pos) V ?_ hf hg
    (fun p ↦ Set.range (TauCeti.MvPolynomial.awayXRatio p.2))
    (fun p ↦ TauCeti.MvPolynomial.adjoin_range_awayXRatio p.2) fun p ↦ ?_
  · simp only [Category.assoc, homOfForms_toSpecCoeff, reassoc_of% hm, Scheme.homOfLE_ι_assoc]
  · rw [← W.ι.preimage_iSup, ← iSup_inf_iSup (f := fun i ↦ basicOpen 𝒜 (F i : MvPolynomial J R))
      (g := fun k ↦ basicOpen 𝒜 (compForms F G k : MvPolynomial J R)), ← formsDomain_def,
      ← formsDomain_def]
    exact eq_top_iff.mpr (W.ι_preimage_self.ge.trans (W.ι.preimage_mono (le_inf hWF hWH)))
  rintro _ ⟨l, rfl⟩
  exact (appLE_awayXRatio_comp_homOfForms F G ha hWF m hm p.1 p.2 l (hf p)).trans
    (homOfLE_homOfForms_appLE_awayXRatio _ hWH p.2 l (hVH p) (hg p)).symm

section RationalMap

variable [IsDomain R] [Nonempty J] [Nonempty I]

/-- For forms `F` of positive degree, the composite of the partial maps defined by `F` and by `G`
is defined on `D₊(F) ∩ D₊(G(F))`. -/
private theorem domain_comp (ha : 0 < a) (hF : Dense (formsDomain F : Set (Proj 𝒜)))
    (hG : Dense (formsDomain G : Set (Proj ℬ)))
    [IsDominant (⟨formsDomain F, hF, homOfForms F⟩ : (Proj 𝒜).PartialMap (Proj ℬ)).hom] :
    ((⟨formsDomain F, hF, homOfForms F⟩ : (Proj 𝒜).PartialMap (Proj ℬ)).comp
      ⟨formsDomain G, hG, homOfForms G⟩).domain = formsDomain F ⊓ formsDomain (compForms F G) := by
  simp only [Scheme.PartialMap.comp_domain, homOfForms_preimage_formsDomain F G ha,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

/-- The positive-degree case of `AlgebraicGeometry.Proj.rationalMapOfForms_comp`. -/
private theorem dense_formsDomain_compForms_and_rationalMapOfForms_comp (ha : 0 < a)
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) [(rationalMapOfForms F hF).IsDominant]
    (hG : Dense (formsDomain G : Set (Proj ℬ))) :
    ∃ hH : Dense (formsDomain (compForms F G) : Set (Proj 𝒜)),
      (rationalMapOfForms F hF).comp (rationalMapOfForms G hG) =
        rationalMapOfForms (compForms F G) hH := by
  let P : (Proj 𝒜).PartialMap (Proj ℬ) := ⟨formsDomain F, hF, homOfForms F⟩
  let Q : (Proj ℬ).PartialMap (Proj 𝒞) := ⟨formsDomain G, hG, homOfForms G⟩
  have : IsDominant P.hom :=
    (P.isDominant_toRationalMap_iff).mp (rationalMapOfForms_def F hF ▸ ‹_›)
  have hD := domain_comp F G ha hF hG
  have hWF : (P.comp Q).domain ≤ formsDomain F := hD.le.trans inf_le_left
  have hWH : (P.comp Q).domain ≤ formsDomain (compForms F G) := hD.le.trans inf_le_right
  have hH := (P.comp Q).dense_domain.mono hWH
  refine ⟨hH, ?_⟩
  -- Replace `[F]` by its defining partial map, carrying the dominance instance along.
  rw [rationalMapOfForms_def G hG]
  refine (Scheme.RationalMap.comp_congr_left (rationalMapOfForms_def F hF) _).trans ?_
  refine (Scheme.RationalMap.toRationalMap_comp P Q).trans
    ((Scheme.PartialMap.toRationalMap_eq_iff.mpr
      ⟨_, (P.comp Q).dense_domain, le_rfl, hWH, ?_⟩).trans
      (rationalMapOfForms_def _ hH).symm)
  -- The composite is `m ≫ homOfForms G` for a factorization `m` of `homOfForms F` through `D₊(G)`.
  have hι : ((formsDomain F).ι.isoImage (homOfForms F ⁻¹ᵁ formsDomain G)).inv ≫
      (homOfForms F ⁻¹ᵁ formsDomain G).ι = (Proj 𝒜).homOfLE hWF := by
    rw [← cancel_mono (formsDomain F).ι, Category.assoc, Scheme.Hom.isoImage_inv_ι,
      Scheme.homOfLE_ι]
    -- `(P.comp Q).domain` is by definition this image (`Scheme.PartialMap.comp_domain` is proved
    -- by `rfl`). The two inclusions have syntactically different sources, so `rw` cannot use it.
    rfl
  refine .trans ?_ (comp_homOfForms_eq_homOfLE_homOfForms_compForms F G ha hWF hWH
    (((formsDomain F).ι.isoImage _).inv ≫ homOfForms F ∣_ formsDomain G) ?_)
  · simp only [Scheme.PartialMap.restrict_hom, Scheme.homOfLE_rfl, Category.id_comp,
      Scheme.PartialMap.comp_hom, Category.assoc, P, Q]
  · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
    exact congrArg (· ≫ homOfForms F) hι

omit [Nonempty I] in
/-- Forms `F' = Xⱼ F` of positive degree defining the same rational map as `F`: substituting them
reduces the general case to forms of positive degree. -/
private theorem exists_rationalMapOfForms_X_mul (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    ∃ (j : J) (F' : I → 𝒜 (1 + a)) (hF' : Dense (formsDomain F' : Set (Proj 𝒜))),
      rationalMapOfForms F' hF' = rationalMapOfForms F hF ∧
        ∀ (n : ℕ) (P : MvPolynomial I R), P.IsHomogeneous n →
          MvPolynomial.aeval (fun i ↦ (F' i : MvPolynomial J R)) P =
            MvPolynomial.X j ^ n * MvPolynomial.aeval (fun i ↦ (F i : MvPolynomial J R)) P := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hX := MvPolynomial.X_mem_homogeneousSubmodule (R := R) j
  have hF' : Dense (formsDomain (fun i ↦ (⟨MvPolynomial.X j * (F i : MvPolynomial J R),
      SetLike.mul_mem_graded hX (F i).property⟩ : 𝒜 (1 + a))) : Set (Proj 𝒜)) := by
    rw [formsDomain_mul F ⟨_, hX⟩]
    exact (dense_basicOpen_of_isDomain 𝒜 (MvPolynomial.X_ne_zero j)).inter_of_isOpen_left hF
      (basicOpen 𝒜 _).isOpen
  refine ⟨j, _, hF', rationalMapOfForms_mul F ⟨_, hX⟩ hF' hF, fun n P hP ↦ ?_⟩
  simp only [MvPolynomial.aeval_def]
  exact MvPolynomial.IsHomogeneous.eval₂_const_mul hP _ _ _

/-- **The substituted forms of a dominant map do not all vanish**: if `[F]` is dominant, then
`D₊(G(F))` is dense whenever `D₊(G)` is. -/
theorem dense_formsDomain_compForms (hF : Dense (formsDomain F : Set (Proj 𝒜)))
    [(rationalMapOfForms F hF).IsDominant] (hG : Dense (formsDomain G : Set (Proj ℬ))) :
    Dense (formsDomain (compForms F G) : Set (Proj 𝒜)) := by
  obtain ⟨j, F', hF', e, hh⟩ := exists_rationalMapOfForms_X_mul F hF
  have : (rationalMapOfForms F' hF').IsDominant := e ▸ ‹_›
  obtain ⟨hH', -⟩ := dense_formsDomain_compForms_and_rationalMapOfForms_comp F' G
    (Nat.add_pos_left one_pos a) hF' hG
  refine hH'.mono (SetLike.coe_subset_coe.mpr ?_)
  rw [formsDomain_def, formsDomain_def]
  refine iSup_mono fun k ↦ ?_
  rw [coe_compForms, coe_compForms, hh b _ (G k).property, basicOpen_mul]
  exact inf_le_right

/-- **Composite of rational maps given by forms**: if `[F]` is dominant, then
`[G] ∘ [F] = [G(F)]`, where `G(F)` substitutes the forms `F` into the forms `G`. -/
theorem rationalMapOfForms_comp (hF : Dense (formsDomain F : Set (Proj 𝒜)))
    [(rationalMapOfForms F hF).IsDominant] (hG : Dense (formsDomain G : Set (Proj ℬ)))
    (hH : Dense (formsDomain (compForms F G) : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).comp (rationalMapOfForms G hG) =
      rationalMapOfForms (compForms F G) hH := by
  obtain ⟨j, F', hF', e, hh⟩ := exists_rationalMapOfForms_X_mul F hF
  have : (rationalMapOfForms F' hF').IsDominant := e ▸ ‹_›
  obtain ⟨hH', h'⟩ := dense_formsDomain_compForms_and_rationalMapOfForms_comp F' G
    (Nat.add_pos_left one_pos a) hF' hG
  refine (Scheme.RationalMap.comp_congr_left e.symm _).trans
    (h'.trans (rationalMapOfForms_eq_of_mul_eq_mul _ _ hH' hH fun k l ↦ ?_))
  simp only [coe_compForms, hh b _ (G _).property]
  ring

omit [IsDomain R] [Nonempty J] [Nonempty I] in
/-- The positive-degree case of `AlgebraicGeometry.Proj.rationalMapOfForms_compHom`. -/
private theorem rationalMapOfForms_compHom_of_pos (ha : 0 < a)
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) {ψ : Proj ℬ ⟶ Proj 𝒞} [IsReduced (Proj ℬ)]
    [ψ.IsOver (Spec (.of R))] {hG : Dense (formsDomain G : Set (Proj ℬ))}
    (hψ : rationalMapOfForms G hG = ψ.toRationalMap)
    (hH : Dense (formsDomain (compForms F G) : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).compHom ψ = rationalMapOfForms (compForms F G) hH := by
  let W := formsDomain F ⊓ formsDomain (compForms F G)
  have hWF : W ≤ formsDomain F := inf_le_left
  have hWH : W ≤ formsDomain (compForms F G) := inf_le_right
  -- On `W` the morphism defined by `F` takes values in `D₊(G)`.
  have hW : ((Proj 𝒜).homOfLE hWF ≫ homOfForms F) ⁻¹ᵁ formsDomain G = ⊤ := by
    rw [Scheme.Hom.comp_preimage, homOfForms_preimage_formsDomain F G ha,
      ← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    exact eq_top_iff.mpr (W.ι_preimage_self.ge.trans (W.ι.preimage_mono hWH))
  have hr : Set.range ((Proj 𝒜).homOfLE hWF ≫ homOfForms F) ⊆ Set.range (formsDomain G).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hW.ge (Set.mem_univ x)
  have hm := IsOpenImmersion.lift_fac (formsDomain G).ι _ hr
  rw [rationalMapOfForms_def, rationalMapOfForms_def, ← Scheme.RationalMap.compHom_toRationalMap]
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr
    ⟨W, hF.inter_of_isOpen_left hH (formsDomain F).isOpen, hWF, hWH, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom]
  rw [← comp_homOfForms_eq_homOfLE_homOfForms_compForms F G ha hWF hWH _ hm,
    homOfForms_eq_ι_comp G hψ, reassoc_of% hm]

omit [Nonempty I] in
/-- **A rational map given by forms, followed by a morphism**: if the forms `G` define the rational
map of a morphism `ψ`, then `ψ ∘ [F] = [G(F)]`, provided the forms `G(F)` are not all zero. This
condition holds automatically if `[F]` is dominant (`dense_formsDomain_compForms`), but `[F]` need
not be dominant, so in particular this describes composites of arbitrary morphisms of projective
spaces. -/
theorem rationalMapOfForms_compHom (hF : Dense (formsDomain F : Set (Proj 𝒜)))
    {ψ : Proj ℬ ⟶ Proj 𝒞} [ψ.IsOver (Spec (.of R))]
    {hG : Dense (formsDomain G : Set (Proj ℬ))}
    (hψ : rationalMapOfForms G hG = ψ.toRationalMap)
    (hH : Dense (formsDomain (compForms F G) : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).compHom ψ = rationalMapOfForms (compForms F G) hH := by
  obtain ⟨x, hx⟩ := hF.nonempty
  have : Nonempty I := ((mem_formsDomain_iff F x).mp hx).nonempty
  obtain ⟨j, F', hF', e, hh⟩ := exists_rationalMapOfForms_X_mul F hF
  have hH' : Dense (formsDomain (compForms F' G) : Set (Proj 𝒜)) := by
    refine ((dense_basicOpen_of_isDomain 𝒜
      (pow_ne_zero b (MvPolynomial.X_ne_zero (R := R) j))).inter_of_isOpen_left hH
      (basicOpen 𝒜 _).isOpen).mono (SetLike.coe_subset_coe.mpr (?_ : basicOpen 𝒜 _ ⊓ _ ≤ _))
    simp only [formsDomain_def, coe_compForms, hh b _ (G _).property, basicOpen_mul, inf_iSup_eq,
      le_refl]
  rw [← e, rationalMapOfForms_compHom_of_pos F' G (Nat.add_pos_left one_pos a) hF' hψ hH']
  refine rationalMapOfForms_eq_of_mul_eq_mul _ _ hH' hH fun k l ↦ ?_
  simp only [coe_compForms, hh b _ (G _).property]
  ring

omit [Nonempty I] in
/-- **Dominance in terms of forms**: over a domain, the rational map `[F]` is dominant if and only
if no nonzero form vanishes identically at `F`. -/
theorem isDominant_rationalMapOfForms_iff_aeval_ne_zero
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).IsDominant ↔ ∀ (n : ℕ) (P : MvPolynomial I R), P.IsHomogeneous n →
      P ≠ 0 → MvPolynomial.aeval (fun i ↦ (F i : MvPolynomial J R)) P ≠ 0 := by
  obtain ⟨x, hx⟩ := hF.nonempty
  have : Nonempty I := ((mem_formsDomain_iff F x).mp hx).nonempty
  refine ⟨fun h n P hP hP0 h0 ↦ ?_, fun h ↦ ?_⟩
  · let G : PUnit.{u + 1} → ℬ n := fun _ ↦ ⟨P, hP⟩
    obtain ⟨y, hy⟩ := (dense_formsDomain_compForms F G hF
      (dense_formsDomain G fun h ↦ hP0 (congrArg Subtype.val (congrFun h ⟨⟩)))).nonempty
    obtain ⟨_, hy'⟩ := (mem_formsDomain_iff _ y).mp hy
    rw [coe_compForms, h0] at hy'
    exact hy' (zero_mem _)
  -- Pass to forms `F'` of positive degree. A nonempty open contains a nonempty `D₊(P)`, and
  -- `D₊(P(F'))` meets the dense open `D₊(F')`.
  obtain ⟨j, F', hF', e, hh⟩ := exists_rationalMapOfForms_X_mul F hF
  have h' (n : ℕ) (P : MvPolynomial I R) (hP : P.IsHomogeneous n) (hP0 : P ≠ 0) :
      MvPolynomial.aeval (fun i ↦ (F' i : MvPolynomial J R)) P ≠ 0 := by
    rw [hh n P hP]
    exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero j)) (h n P hP hP0)
  rw [← e, rationalMapOfForms_def, Scheme.PartialMap.isDominant_toRationalMap_iff]
  refine ⟨dense_iff_inter_open.mpr fun U hU ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨_, ⟨⟨⟨d, hd⟩, q⟩, rfl⟩, hyq, hqU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen_pos ℬ)
      (TopologicalSpace.Opens.mem_mk.mpr hy : y ∈ (⟨U, hU⟩ : (Proj ℬ).Opens))
  have hq : (q : MvPolynomial I R) ≠ 0 := fun h0 ↦ hyq (h0 ▸ zero_mem _)
  obtain ⟨z, hzq, hzF⟩ := hF'.inter_open_nonempty _ (basicOpen 𝒜 _).isOpen
    (dense_basicOpen_of_isDomain 𝒜 (h' d q q.property hq)).nonempty
  refine ⟨_, hqU (?_ : (⟨z, hzF⟩ : formsDomain F') ∈ homOfForms F' ⁻¹ᵁ basicOpen ℬ _), ⟨_, rfl⟩⟩
  rw [homOfForms_preimage_basicOpen_aeval F' (Nat.add_pos_left one_pos a) q.property]
  exact hzq

omit [Nonempty I] in
/-- **A rational map with a polynomial right inverse is dominant.** Over a domain, if substituting
polynomials `G` into the forms `F` gives the coordinates times a common nonzero polynomial `h`, that
is `Fᵢ(G) = h xᵢ` for all `i`, then `[F]` is dominant. This applies when `[F]` has an inverse given
by forms `G`, such as the standard Cremona map, which is its own inverse. -/
theorem isDominant_rationalMapOfForms_of_aeval_eq_mul_X
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) (G : J → MvPolynomial I R)
    {h : MvPolynomial I R} (hh : h ≠ 0)
    (hGF : ∀ i, MvPolynomial.aeval G (F i : MvPolynomial J R) = h * MvPolynomial.X i) :
    (rationalMapOfForms F hF).IsDominant := by
  refine (isDominant_rationalMapOfForms_iff_aeval_ne_zero F hF).mpr fun n P hP hP0 h0 ↦ hP0 ?_
  -- A form `P` of degree `n` with `P(F) = 0` has `hⁿ P = P(F)(G) = 0`.
  have h1 := congrArg (MvPolynomial.aeval G) h0
  rw [map_zero, MvPolynomial.comp_aeval_apply] at h1
  simp only [hGF] at h1
  rw [MvPolynomial.aeval_def, MvPolynomial.IsHomogeneous.eval₂_const_mul hP,
    ← MvPolynomial.aeval_def, MvPolynomial.aeval_X_left_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hh)

/-- **A composite of rational maps given by forms is the identity** if substituting the forms `F`
into the forms `G` gives the coordinates times a common polynomial `h`, that is `Gⱼ(F) = h xⱼ` for
all `j`: then `[G] ∘ [F] = id`, provided `[F]` is dominant. -/
theorem rationalMapOfForms_comp_eq_id_of_compForms_eq_mul_X
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) [(rationalMapOfForms F hF).IsDominant]
    {G : J → ℬ b} (hG : Dense (formsDomain G : Set (Proj ℬ))) {h : MvPolynomial J R}
    (hFG : ∀ j, (compForms F G j : MvPolynomial J R) = h * MvPolynomial.X j) :
    (rationalMapOfForms F hF).comp (rationalMapOfForms G hG) = Scheme.RationalMap.id _ := by
  rw [rationalMapOfForms_comp F G hF hG (dense_formsDomain_compForms F G hF hG),
    ← rationalMapOfForms_X dense_formsDomain_X]
  refine rationalMapOfForms_eq_of_mul_eq_mul _ _ _ _ fun i j ↦ ?_
  rw [hFG, hFG]
  ring

omit [Nonempty I] in
/-- The rational map `[F]` given by forms of positive degree over a domain is dominant if and only
if the forms are algebraically independent. -/
theorem isDominant_rationalMapOfForms_iff_algebraicIndependent (ha : 0 < a)
    (hF : Dense (formsDomain F : Set (Proj 𝒜))) :
    (rationalMapOfForms F hF).IsDominant ↔
      AlgebraicIndependent R fun i ↦ (F i : MvPolynomial J R) := by
  rw [isDominant_rationalMapOfForms_iff_aeval_ne_zero]
  refine ⟨fun h ↦ algebraicIndependent_iff.mpr fun p hp ↦ ?_, fun h n p _ hp h0 ↦
    hp (algebraicIndependent_iff.mp h p h0)⟩
  -- The component of degree `a * n` of `p(F)` is `p_n(F)`, for the component `p_n` of degree `n`.
  rw [← MvPolynomial.sum_homogeneousComponent p]
  refine Finset.sum_eq_zero fun n _ ↦ by_contra fun hn ↦
    h n _ (MvPolynomial.homogeneousComponent_isHomogeneous n p) hn ?_
  rw [← MvPolynomial.homogeneousComponent_mul_aeval (fun i ↦ (F i).property) ha, hp, map_zero]

/-- **The degree of a composite is at most the product of the degrees**: for a dominant rational
map `f : ℙ^J_R ⤏ ℙ^I_R` and a rational map `g : ℙ^I_R ⤏ ℙ^K_R` over a unique factorization
domain `R`, `deg (g ∘ f) ≤ deg f · deg g`. -/
theorem _root_.AlgebraicGeometry.Scheme.RationalMap.formsDegree_comp_le
    [UniqueFactorizationMonoid R] [Finite I] [Finite K] (f : Proj 𝒜 ⤏ Proj ℬ) [f.IsDominant]
    [f.IsOver (Proj 𝒜 ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] (g : Proj ℬ ⤏ Proj 𝒞)
    [g.IsOver (Proj ℬ ↘ Spec (.of R)) (Proj 𝒞 ↘ Spec (.of R))] :
    (f.comp g).formsDegree ≤ f.formsDegree * g.formsDegree := by
  obtain ⟨F, hF, hf⟩ := f.exists_isJointlyRelPrime_rationalMapOfForms_formsDegree_eq
  obtain ⟨G, hG, hg⟩ := g.exists_isJointlyRelPrime_rationalMapOfForms_formsDegree_eq
  have : (rationalMapOfForms F (dense_formsDomain_of_isJointlyRelPrime hF)).IsDominant := by
    rw [hf]
    infer_instance
  have hH := dense_formsDomain_compForms F G (dense_formsDomain_of_isJointlyRelPrime hF)
    (dense_formsDomain_of_isJointlyRelPrime hG)
  calc (f.comp g).formsDegree
      = ((rationalMapOfForms F _).comp (rationalMapOfForms G _)).formsDegree := by
        rw [Scheme.RationalMap.comp_congr_left hf, hg]
    _ = (rationalMapOfForms (compForms F G) hH).formsDegree := by
        rw [rationalMapOfForms_comp F G _ _ hH]
    _ ≤ f.formsDegree * g.formsDegree := Scheme.RationalMap.formsDegree_rationalMapOfForms_le hH

end RationalMap

end AlgebraicGeometry.Proj
