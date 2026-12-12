/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Stalk

import TauCeti.RingTheory.RingHom.Surjective

/-!
# Locally closed and open immersions of affinoid spaces

A morphism `Sp B → Sp A` of affinoid spaces is given by a `K`-algebra map `φ : A → B`, and at a
classical point `y` of `Sp B` over `x` it induces the local stalk map
`AlgHom.stalkMap : 𝒪_{Sp A,x} → 𝒪_{Sp B,y}`. Following [Bosch, §4.2, Definition 1], `φ` is

* a *locally closed immersion* (`AlgHom.IsAffinoidLocallyClosedImmersion`) if `Sp B → Sp A` is
  injective and every stalk map is surjective;
* an *open immersion* (`AlgHom.IsAffinoidOpenImmersion`) if `Sp B → Sp A` is injective and every
  stalk map is bijective.

Both conditions are needed. The cusp normalisation `K⟨X, Y⟩ ⧸ (Y² - X³) → K⟨t⟩`, `X ↦ t²`,
`Y ↦ t³`, is injective on classical points but its stalk map at the origin misses `t`, so it is
not a locally closed immersion; the diagonal `K → K × K` has bijective stalk maps at both points of
`Sp (K × K)` but is not injective on points.

The main result is that the inclusion of an affinoid subdomain is an open immersion
(`TauCeti.IsAffinoidSubdomainMap.isAffinoidOpenImmersion`). If `φ : A → B` represents `U ⊆ Sp A`,
then the affinoid subdomains of `Sp B` are the affinoid subdomains of `Sp A` contained in `U`, by
transitivity of subdomains: an affinoid subdomain `V` of `Sp B` and its image `W` in `Sp A` have
the same coordinate algebra, by pullback along `φ`. The affinoid neighbourhoods of `y` in `Sp B`
and of `x` in `Sp A` inside `U` therefore have the same sections, and the two stalks are the same
colimit. Open immersions are locally closed immersions, and both classes are closed under
composition.

A *closed immersion* is a morphism whose algebra map `φ` is surjective. A finite locally closed
immersion is a closed immersion
(`AlgHom.IsAffinoidLocallyClosedImmersion.surjective_of_finite`, [Bosch, §4.2, Proposition 3]).
A surjective stalk map at `y` makes `A → B ⧸ 𝔪_yⁿ` surjective for every `n`, through the
isomorphisms `A ⧸ 𝔪ₓⁿ ≃ 𝒪_{Sp A,x} ⧸ 𝔪ⁿ` and `B ⧸ 𝔪_yⁿ ≃ 𝒪_{Sp B,y} ⧸ 𝔪ⁿ`
(`AlgHom.exists_sub_mem_pow_of_surjective_stalkMap`). For finite `φ` this, with injectivity on
classical points, gives surjectivity by Nakayama's lemma
(`RingHom.Finite.surjective_of_forall_exists_sub_mem_pow`). Finiteness cannot be dropped: the
inclusion of an affinoid subdomain is a locally closed immersion that is in general not surjective.

Immersions of each type restrict over affinoid subdomains: for an affinoid subdomain `U` of
`Sp A`, the restriction `U.comap φ → U`, given by pullback of functions
`TauCeti.AffinoidSubdomain.comapSections`, is a closed immersion (a surjection), a locally
closed immersion or an open immersion when `φ` is ([Bosch, §4.2, Remark 2]). Points of
`U.comap φ` are points of `Sp B` over `U`, and the inclusions of `U` and of `U.comap φ` have
bijective stalk maps, so the stalk maps of the restriction are those of `φ`. Conversely, both
locally closed and open immersions are local on the target: if the restrictions over a covering
of `Sp A` by affinoid subdomains are immersions of the type, so is `φ`. The closed-immersion case
and the comparison of points, which use no stalks, are
`TauCeti.AffinoidSubdomain.comapSections_surjective` and
`AlgHom.maximalSpectrumComap_injective_of_forall_comapSections` in the file on inverse images.

These are the immersions of the Gerritzen–Grauert theorem, which says that a locally closed
immersion is, locally on the target for a finite rational covering, a Runge immersion
(`TauCeti.IsRungeImmersion`).

## Main definitions

* `AlgHom.IsAffinoidLocallyClosedImmersion φ`: `Sp B → Sp A` is a locally closed immersion.
* `AlgHom.IsAffinoidOpenImmersion φ`: `Sp B → Sp A` is an open immersion.

## Main results

* `TauCeti.IsAffinoidSubdomainMap.stalkMap_bijective`: the stalk maps of a map representing an
  affinoid subdomain are bijective.
* `TauCeti.IsAffinoidSubdomainMap.isAffinoidOpenImmersion`: inclusions of affinoid subdomains are
  open immersions.
* `AlgHom.IsAffinoidOpenImmersion.isAffinoidLocallyClosedImmersion`: open immersions are locally
  closed immersions.
* `AlgHom.IsAffinoidLocallyClosedImmersion.comp`, `AlgHom.IsAffinoidOpenImmersion.comp`: both
  classes are closed under composition.
* `AlgHom.exists_sub_mem_pow_of_surjective_stalkMap`: a surjective stalk map at `y` makes
  `A → B ⧸ 𝔪_yⁿ` surjective for every `n`.
* `AlgHom.IsAffinoidLocallyClosedImmersion.surjective_of_finite`: a finite locally closed
  immersion is a closed immersion.
* `AlgHom.IsAffinoidLocallyClosedImmersion.comapSections`,
  `AlgHom.IsAffinoidOpenImmersion.comapSections`: locally closed and open immersions restrict over
  affinoid subdomains.
* `AlgHom.isAffinoidLocallyClosedImmersion_iff_forall_comapSections`,
  `AlgHom.isAffinoidOpenImmersion_iff_forall_comapSections`: both classes are local on the target.

## References

* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105,
  Springer, 2014, §4.1 and §4.2, Definition 1, the remarks following it, including Remark 2,
  and Proposition 3.
-/

public section

namespace AlgHom

open TauCeti TauCeti.AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C]
  [hA : Fact (IsAffinoidAlgebra K A)] [hB : Fact (IsAffinoidAlgebra K B)]
  [hC : Fact (IsAffinoidAlgebra K C)]

/-- **Locally closed immersions of affinoid spaces.** The morphism `Sp B → Sp A` given by
`φ : A → B` is a locally closed immersion if it is injective on classical points and every stalk
map `𝒪_{Sp A,x} → 𝒪_{Sp B,y}` is surjective. -/
structure IsAffinoidLocallyClosedImmersion (φ : A →ₐ[K] B) : Prop where
  /-- The map `Sp B → Sp A` of classical points is injective. -/
  maximalSpectrumComap_injective : Function.Injective (hB.out.maximalSpectrumComap φ)
  /-- Every stalk map is surjective. -/
  stalkMap_surjective {x : MaximalSpectrum A} {y : MaximalSpectrum B}
    (h : hB.out.maximalSpectrumComap φ y = x) : Function.Surjective (φ.stalkMap h)

/-- **Open immersions of affinoid spaces.** The morphism `Sp B → Sp A` given by `φ : A → B` is an
open immersion if it is injective on classical points and every stalk map
`𝒪_{Sp A,x} → 𝒪_{Sp B,y}` is bijective. -/
structure IsAffinoidOpenImmersion (φ : A →ₐ[K] B) : Prop where
  /-- The map `Sp B → Sp A` of classical points is injective. -/
  maximalSpectrumComap_injective : Function.Injective (hB.out.maximalSpectrumComap φ)
  /-- Every stalk map is bijective. -/
  stalkMap_bijective {x : MaximalSpectrum A} {y : MaximalSpectrum B}
    (h : hB.out.maximalSpectrumComap φ y = x) : Function.Bijective (φ.stalkMap h)

/-- Open immersions are locally closed immersions. -/
theorem IsAffinoidOpenImmersion.isAffinoidLocallyClosedImmersion {φ : A →ₐ[K] B}
    (hφ : φ.IsAffinoidOpenImmersion) : φ.IsAffinoidLocallyClosedImmersion :=
  ⟨hφ.maximalSpectrumComap_injective, fun h ↦ (hφ.stalkMap_bijective h).2⟩

/-- The stalk map of `ψ ∘ φ` at `z` is the composite of the stalk maps of `ψ` at `z` and of `φ` at
the image of `z` in `Sp B`, the step shared by the two composition results below. -/
private theorem stalkMap_comp_of_eq (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) {x : MaximalSpectrum A}
    {z : MaximalSpectrum C} (h : hC.out.maximalSpectrumComap (ψ.comp φ) z = x) :
    (ψ.comp φ).stalkMap h = (ψ.stalkMap rfl).comp (φ.stalkMap
      ((congrFun (IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out φ ψ) z).symm.trans
        h)) :=
  stalkMap_comp φ ψ _ rfl h

/-- Locally closed immersions compose. -/
theorem IsAffinoidLocallyClosedImmersion.comp {φ : A →ₐ[K] B} {ψ : B →ₐ[K] C}
    (hφ : φ.IsAffinoidLocallyClosedImmersion) (hψ : ψ.IsAffinoidLocallyClosedImmersion) :
    (ψ.comp φ).IsAffinoidLocallyClosedImmersion :=
  ⟨IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out φ ψ ▸
      hφ.maximalSpectrumComap_injective.comp hψ.maximalSpectrumComap_injective,
    fun h ↦ stalkMap_comp_of_eq φ ψ h ▸
      (hψ.stalkMap_surjective rfl).comp (hφ.stalkMap_surjective _)⟩

/-- Open immersions compose. -/
theorem IsAffinoidOpenImmersion.comp {φ : A →ₐ[K] B} {ψ : B →ₐ[K] C}
    (hφ : φ.IsAffinoidOpenImmersion) (hψ : ψ.IsAffinoidOpenImmersion) :
    (ψ.comp φ).IsAffinoidOpenImmersion :=
  ⟨IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out φ ψ ▸
      hφ.maximalSpectrumComap_injective.comp hψ.maximalSpectrumComap_injective,
    fun h ↦ stalkMap_comp_of_eq φ ψ h ▸
      (hψ.stalkMap_bijective rfl).comp (hφ.stalkMap_bijective _)⟩

variable {x : MaximalSpectrum A} {y : MaximalSpectrum B}

/-- **Surjective stalk maps are surjective on infinitesimal neighbourhoods.** If the stalk map
`𝒪_{Sp A,x} → 𝒪_{Sp B,y}` of `φ` is surjective, then every element of `B` agrees with the image of
an element of `A` modulo `𝔪_yⁿ`, for every `n`. -/
theorem exists_sub_mem_pow_of_surjective_stalkMap (φ : A →ₐ[K] B)
    (h : hB.out.maximalSpectrumComap φ y = x) (hφ : Function.Surjective (φ.stalkMap h)) (n : ℕ)
    (b : B) : ∃ a : A, b - φ a ∈ y.asIdeal ^ n := by
  -- Lift the germ of `b` to `𝒪_{Sp A,x}`, and approximate the lift by `a ∈ A` modulo `𝔪ₓⁿ`.
  obtain ⟨s, hs⟩ := hφ (toStalk K y b)
  obtain ⟨a, ha⟩ := (quotientPowEquiv K x n).surjective (Ideal.Quotient.mk _ s)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientPowEquiv_mk, Ideal.Quotient.eq] at ha
  refine ⟨a, ?_⟩
  -- The germ of `φ a - b` is the image of `a - s` under the local stalk map, so it lies in `𝔪ⁿ`.
  rw [← neg_mem_iff, neg_sub, ← comap_maximalIdeal_stalk_pow (K := K), Ideal.mem_comap, map_sub,
    ← stalkMap_toStalk φ h, ← hs, ← map_sub]
  refine Ideal.le_comap_pow _ n ?_
  rwa [IsLocalRing.maximalIdeal_comap]

/-- **Finite locally closed immersions are closed immersions.** If `Sp B → Sp A` is a locally
closed immersion and `φ : A → B` is finite, then `φ` is surjective. -/
theorem IsAffinoidLocallyClosedImmersion.surjective_of_finite {φ : A →ₐ[K] B}
    (hφ : φ.IsAffinoidLocallyClosedImmersion) (hfin : φ.Finite) : Function.Surjective φ := by
  -- Maximal ideals of `B` over the same maximal ideal of `A` are equal, and `φ` is surjective
  -- modulo every power of every maximal ideal of `B`, by surjectivity of the stalk maps.
  refine RingHom.Finite.surjective_of_forall_exists_sub_mem_pow (f := φ.toRingHom) hfin
    (fun 𝔫 𝔫' h𝔫 h𝔫' he ↦ ?_) fun 𝔫 h𝔫 k b ↦ ?_
  · exact congrArg MaximalSpectrum.asIdeal (hφ.maximalSpectrumComap_injective (a₁ := ⟨𝔫, h𝔫⟩)
      (a₂ := ⟨𝔫', h𝔫'⟩) (MaximalSpectrum.ext (by simpa [Ideal.comap_coe] using he)))
  · exact exists_sub_mem_pow_of_surjective_stalkMap (y := ⟨𝔫, h𝔫⟩) φ rfl
      (hφ.stalkMap_surjective rfl) k b

end AlgHom

namespace TauCeti.IsAffinoidSubdomainMap

open AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [hA : Fact (IsAffinoidAlgebra K A)] [hB : Fact (IsAffinoidAlgebra K B)]
  {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}

/-- The image `W` in `Sp A` of an affinoid subdomain `V` of `Sp B`, for `φ` representing an
affinoid subdomain, is an affinoid subdomain of `Sp A`, and pullback along `φ` followed by
restriction to `V` identifies the coordinate algebras of `W` and `V`. -/
private theorem exists_bijective_restrict_comp_comapSections (h : IsAffinoidSubdomainMap φ U)
    (V : AffinoidSubdomain K B) :
    ∃ (W : AffinoidSubdomain K A) (hVW : V ≤ W.comap φ),
      (W : Set (MaximalSpectrum A)) = hB.out.maximalSpectrumComap φ '' V ∧
        Function.Bijective ((restrict hVW).comp (W.comapSections φ)) := by
  have hrep := h.comp hA.out V.isAffinoidSubdomainMap
  have hW : (ofMap hrep : Set (MaximalSpectrum A)) = hB.out.maximalSpectrumComap φ '' V :=
    coe_ofMap hrep
  have hVW : V ≤ (ofMap hrep).comap φ := fun y hy ↦ by
    rw [mem_comap, ← SetLike.mem_coe, hW]
    exact ⟨y, hy, rfl⟩
  refine ⟨ofMap hrep, hVW, hW, ?_⟩
  -- Both `𝒪(W)` and `𝒪(V)` represent `W`, so the map between them is the comparison isomorphism.
  have hrep' : IsAffinoidSubdomainMap (V.toSections.comp φ) (ofMap hrep : Set _) := by
    rw [coe_ofMap]
    exact hrep
  have : (restrict hVW).comp ((ofMap hrep).comapSections φ) =
      ((ofMap hrep).sectionsAlgEquiv hrep').toAlgHom := by
    apply (ofMap hrep).isAffinoidSubdomainMap.algHom_ext V.isAffinoidAlgebra
    ext a
    simp
  rw [this]
  exact ((ofMap hrep).sectionsAlgEquiv hrep').bijective

/-- **Stalks of an affinoid subdomain.** If `φ : A → B` represents an affinoid subdomain of
`Sp A`, then its stalk maps `𝒪_{Sp A,x} → 𝒪_{Sp B,y}` are bijective. -/
theorem stalkMap_bijective (h : IsAffinoidSubdomainMap φ U) {x : MaximalSpectrum A}
    {y : MaximalSpectrum B} (hxy : hB.out.maximalSpectrumComap φ y = x) :
    Function.Bijective (φ.stalkMap hxy) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_, fun s ↦ ?_⟩
  · -- A germ whose pullback vanishes on an affinoid neighbourhood `V` of `y` vanishes on the
    -- image `W` of `V`, whose coordinate algebra is that of `V`.
    obtain ⟨U', hx, f, rfl⟩ := exists_germ_eq s
    rw [AlgHom.stalkMap_germ, ← map_zero (germ (U'.comap φ) (by rwa [mem_comap, hxy])),
      germ_eq_germ_iff] at hs
    obtain ⟨V, hV, _, hyV, hf⟩ := hs
    obtain ⟨W, hVW, hW, hbij⟩ := exists_bijective_restrict_comp_comapSections h V
    have hWU' : W ≤ U' := by
      rintro _ hw
      rw [← SetLike.mem_coe, hW] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact (mem_comap _ _ _).mp (hV hv)
    have hf' : (restrict hVW).comp (W.comapSections φ) (restrict hWU' f) =
        (restrict hVW).comp (W.comapSections φ) 0 := by
      simpa using hf
    rw [← germ_restrict hWU' (hxy ▸ (mem_comap _ _ _).mp (hVW hyV)), hbij.1 hf',
      map_zero]
  · -- A section over an affinoid neighbourhood `V` of `y` is the pullback of a section over the
    -- image `W` of `V`.
    obtain ⟨V, hy, g, rfl⟩ := exists_germ_eq s
    obtain ⟨W, hVW, -, hbij⟩ := exists_bijective_restrict_comp_comapSections h V
    obtain ⟨f, rfl⟩ := hbij.2 g
    exact ⟨germ W (hxy ▸ (mem_comap _ _ _).mp (hVW hy)) f,
      by rw [AlgHom.stalkMap_germ, AlgHom.comp_apply, germ_restrict]⟩

/-- **Inclusions of affinoid subdomains are open immersions.** -/
theorem isAffinoidOpenImmersion (h : IsAffinoidSubdomainMap φ U) : φ.IsAffinoidOpenImmersion :=
  ⟨h.maximalSpectrumComap_injective hA.out, h.stalkMap_bijective⟩

end TauCeti.IsAffinoidSubdomainMap

namespace TauCeti.AffinoidSubdomain

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]

/-- The inclusion `U → Sp A` of an affinoid subdomain, given by `A → 𝒪(U)`, is an open
immersion. -/
theorem isAffinoidOpenImmersion_toSections (U : AffinoidSubdomain K A) :
    U.toSections.IsAffinoidOpenImmersion :=
  U.isAffinoidSubdomainMap.isAffinoidOpenImmersion

end TauCeti.AffinoidSubdomain

/-! ### Restriction over an affinoid subdomain of the target -/

namespace TauCeti.AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [hA : Fact (IsAffinoidAlgebra K A)] [hB : Fact (IsAffinoidAlgebra K B)]
  (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B)
  {x : MaximalSpectrum U.sections} {y : MaximalSpectrum (U.comap φ).sections}
  {x' : MaximalSpectrum A} {y' : MaximalSpectrum B}

/-- **Stalk maps of a restriction.** For `y` in `U.comap φ` over `x` in `U`, with images `y'` in
`Sp B` and `x'` in `Sp A`, the stalk map of the restriction `U.comap φ → U` at `y` and the stalk
map of `φ` at `y'` agree up to the identifications of stalks along the inclusions of `U` and of
`U.comap φ`. -/
theorem stalkMap_comapSections_comp_stalkMap_toSections
    (h : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comapSections φ) y = x)
    (hx : U.isAffinoidAlgebra.maximalSpectrumComap U.toSections x = x')
    (hy : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comap φ).toSections y = y')
    (h' : hB.out.maximalSpectrumComap φ y' = x') :
    ((U.comapSections φ).stalkMap h).comp (U.toSections.stalkMap hx) =
      ((U.comap φ).toSections.stalkMap hy).comp (φ.stalkMap h') := by
  rw [← AlgHom.stalkMap_comp _ _ hx h (by rw [IsAffinoidAlgebra.maximalSpectrumComap_comp
      U.isAffinoidAlgebra, Function.comp_apply, h, hx]),
    ← AlgHom.stalkMap_comp _ _ h' hy (by rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out,
      Function.comp_apply, hy, h'])]
  congr 1
  exact comapSections_comp_toSections U φ

/-- The stalk map of the restriction `U.comap φ → U` at `y` is surjective if and only if the
stalk map of `φ` at the image of `y` in `Sp B` is. -/
theorem stalkMap_comapSections_surjective_iff
    (h : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comapSections φ) y = x)
    (hx : U.isAffinoidAlgebra.maximalSpectrumComap U.toSections x = x')
    (hy : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comap φ).toSections y = y')
    (h' : hB.out.maximalSpectrumComap φ y' = x') :
    Function.Surjective ((U.comapSections φ).stalkMap h) ↔
      Function.Surjective (φ.stalkMap h') := by
  have hsq := congrArg DFunLike.coe (stalkMap_comapSections_comp_stalkMap_toSections U φ h hx hy h')
  rw [RingHom.coe_comp, RingHom.coe_comp] at hsq
  rw [← Function.Surjective.of_comp_iff _ (U.isAffinoidSubdomainMap.stalkMap_bijective hx).2, hsq,
    Function.Surjective.of_comp_iff' ((U.comap φ).isAffinoidSubdomainMap.stalkMap_bijective hy)]

/-- The stalk map of the restriction `U.comap φ → U` at `y` is bijective if and only if the
stalk map of `φ` at the image of `y` in `Sp B` is. -/
theorem stalkMap_comapSections_bijective_iff
    (h : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comapSections φ) y = x)
    (hx : U.isAffinoidAlgebra.maximalSpectrumComap U.toSections x = x')
    (hy : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comap φ).toSections y = y')
    (h' : hB.out.maximalSpectrumComap φ y' = x') :
    Function.Bijective ((U.comapSections φ).stalkMap h) ↔
      Function.Bijective (φ.stalkMap h') := by
  have hsq := congrArg DFunLike.coe (stalkMap_comapSections_comp_stalkMap_toSections U φ h hx hy h')
  rw [RingHom.coe_comp, RingHom.coe_comp] at hsq
  rw [← Function.Bijective.of_comp_iff _ (U.isAffinoidSubdomainMap.stalkMap_bijective hx), hsq,
    Function.Bijective.of_comp_iff' ((U.comap φ).isAffinoidSubdomainMap.stalkMap_bijective hy)]

end TauCeti.AffinoidSubdomain

namespace AlgHom

open TauCeti TauCeti.AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [hA : Fact (IsAffinoidAlgebra K A)] [hB : Fact (IsAffinoidAlgebra K B)] {φ : A →ₐ[K] B}

/-- **Locally closed immersions restrict over affinoid subdomains.** If `Sp B → Sp A` is a locally
closed immersion, then so is its restriction `U.comap φ → U` over every affinoid subdomain `U`. -/
theorem IsAffinoidLocallyClosedImmersion.comapSections (hφ : φ.IsAffinoidLocallyClosedImmersion)
    (U : AffinoidSubdomain K A) : (U.comapSections φ).IsAffinoidLocallyClosedImmersion :=
  ⟨U.maximalSpectrumComap_comapSections_injective φ hφ.maximalSpectrumComap_injective,
    fun {_ y} h ↦ (U.stalkMap_comapSections_surjective_iff φ h rfl rfl
      ((U.maximalSpectrumComap_toSections_comapSections φ y).symm.trans (by rw [h]))).mpr
        (hφ.stalkMap_surjective _)⟩

/-- **Open immersions restrict over affinoid subdomains.** If `Sp B → Sp A` is an open immersion,
then so is its restriction `U.comap φ → U` over every affinoid subdomain `U`. -/
theorem IsAffinoidOpenImmersion.comapSections (hφ : φ.IsAffinoidOpenImmersion)
    (U : AffinoidSubdomain K A) : (U.comapSections φ).IsAffinoidOpenImmersion :=
  ⟨U.maximalSpectrumComap_comapSections_injective φ hφ.maximalSpectrumComap_injective,
    fun {_ y} h ↦ (U.stalkMap_comapSections_bijective_iff φ h rfl rfl
      ((U.maximalSpectrumComap_toSections_comapSections φ y).symm.trans (by rw [h]))).mpr
        (hφ.stalkMap_bijective _)⟩

/-- **Being a locally closed immersion is local on the target.** For affinoid subdomains `Uᵢ`
covering `Sp A`, `Sp B → Sp A` is a locally closed immersion if and only if each of its
restrictions `Uᵢ.comap φ → Uᵢ` is. -/
theorem isAffinoidLocallyClosedImmersion_iff_forall_comapSections {ι : Type*}
    {U : ι → AffinoidSubdomain K A} (hU : ∀ x, ∃ i, x ∈ U i) :
    φ.IsAffinoidLocallyClosedImmersion ↔
      ∀ i, ((U i).comapSections φ).IsAffinoidLocallyClosedImmersion := by
  refine ⟨fun hφ i ↦ hφ.comapSections (U i), fun h ↦
    ⟨φ.maximalSpectrumComap_injective_of_forall_comapSections hU
      fun i ↦ (h i).maximalSpectrumComap_injective, fun {x b} hb ↦ ?_⟩⟩
  obtain ⟨i, hi⟩ := hU x
  -- `b` lies in `(U i).comap φ`, so it is the image of a classical point `y` of its sections.
  obtain ⟨y, rfl⟩ := (U i).exists_maximalSpectrumComap_toSections_eq φ (hb ▸ hi)
  exact ((U i).stalkMap_comapSections_surjective_iff φ rfl
    (((U i).maximalSpectrumComap_toSections_comapSections φ y).trans hb) rfl hb).mp
      ((h i).stalkMap_surjective rfl)

/-- **Being an open immersion is local on the target.** For affinoid subdomains `Uᵢ` covering
`Sp A`, `Sp B → Sp A` is an open immersion if and only if each of its restrictions
`Uᵢ.comap φ → Uᵢ` is. -/
theorem isAffinoidOpenImmersion_iff_forall_comapSections {ι : Type*}
    {U : ι → AffinoidSubdomain K A} (hU : ∀ x, ∃ i, x ∈ U i) :
    φ.IsAffinoidOpenImmersion ↔ ∀ i, ((U i).comapSections φ).IsAffinoidOpenImmersion := by
  refine ⟨fun hφ i ↦ hφ.comapSections (U i), fun h ↦
    ⟨φ.maximalSpectrumComap_injective_of_forall_comapSections hU
      fun i ↦ (h i).maximalSpectrumComap_injective, fun {x b} hb ↦ ?_⟩⟩
  obtain ⟨i, hi⟩ := hU x
  -- `b` lies in `(U i).comap φ`, so it is the image of a classical point `y` of its sections.
  obtain ⟨y, rfl⟩ := (U i).exists_maximalSpectrumComap_toSections_eq φ (hb ▸ hi)
  exact ((U i).stalkMap_comapSections_bijective_iff φ rfl
    (((U i).maximalSpectrumComap_toSections_comapSections φ y).trans hb) rfl hb).mp
      ((h i).stalkMap_bijective rfl)

end AlgHom
