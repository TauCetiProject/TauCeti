/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Stalk

/-!
# Locally closed and open immersions of affinoid spaces

A morphism `Sp B → Sp A` of affinoid spaces is given by a `K`-algebra map `φ : A → B`, and at a
classical point `y` of `Sp B` over `x` it induces the local stalk map
`AlgHom.stalkMap : 𝒪_{Sp A,x} → 𝒪_{Sp B,y}`. Following [Bosch, §4.2, Definition 1], `φ` is

* a *locally closed immersion* (`AlgHom.IsLocallyClosedImmersion`) if `Sp B → Sp A` is injective
  and every stalk map is surjective;
* an *open immersion* (`AlgHom.IsOpenImmersion`) if `Sp B → Sp A` is injective and every stalk map
  is bijective.

Both conditions are needed. The cusp normalisation `K⟨X, Y⟩ ⧸ (Y² - X³) → K⟨t⟩`, `X ↦ t²`,
`Y ↦ t³`, is injective on classical points but its stalk map at the origin misses `t`, so it is
not a locally closed immersion; the diagonal `K → K × K` has bijective stalk maps at both points of
`Sp (K × K)` but is not injective on points.

The main result is that the inclusion of an affinoid subdomain is an open immersion
(`TauCeti.IsAffinoidSubdomainMap.isOpenImmersion`). If `φ : A → B` represents `U ⊆ Sp A`, then the
affinoid subdomains of `Sp B` are the affinoid subdomains of `Sp A` contained in `U`, by
transitivity of subdomains: an affinoid subdomain `V` of `Sp B` and its image `W` in `Sp A` have
the same coordinate algebra, by pullback along `φ`. The affinoid neighbourhoods of `y` in `Sp B`
and of `x` in `Sp A` inside `U` therefore have the same sections, and the two stalks are the same
colimit. Open immersions are locally closed immersions, and both classes are closed under
composition.

These are the immersions of the Gerritzen–Grauert theorem, which says that a locally closed
immersion is, locally on the target for a finite rational covering, a Runge immersion
(`TauCeti.IsRungeImmersion`).

## Main definitions

* `AlgHom.IsLocallyClosedImmersion φ`: `Sp B → Sp A` is a locally closed immersion.
* `AlgHom.IsOpenImmersion φ`: `Sp B → Sp A` is an open immersion.

## Main results

* `TauCeti.IsAffinoidSubdomainMap.bijective_stalkMap`: the stalk maps of a map representing an
  affinoid subdomain are bijective.
* `TauCeti.IsAffinoidSubdomainMap.isOpenImmersion`: inclusions of affinoid subdomains are open
  immersions.
* `AlgHom.IsOpenImmersion.isLocallyClosedImmersion`: open immersions are locally closed
  immersions.
* `AlgHom.IsLocallyClosedImmersion.comp`, `AlgHom.IsOpenImmersion.comp`: both classes are closed
  under composition.

## References

* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105,
  Springer, 2014, §4.1 and §4.2, Definition 1 and the remarks following it.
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
structure IsLocallyClosedImmersion (φ : A →ₐ[K] B) : Prop where
  /-- The map `Sp B → Sp A` of classical points is injective. -/
  injective_maximalSpectrumComap : Function.Injective (hB.out.maximalSpectrumComap φ)
  /-- Every stalk map is surjective. -/
  surjective_stalkMap {x : MaximalSpectrum A} {y : MaximalSpectrum B}
    (h : hB.out.maximalSpectrumComap φ y = x) : Function.Surjective (φ.stalkMap h)

/-- **Open immersions of affinoid spaces.** The morphism `Sp B → Sp A` given by `φ : A → B` is an
open immersion if it is injective on classical points and every stalk map
`𝒪_{Sp A,x} → 𝒪_{Sp B,y}` is bijective. -/
structure IsOpenImmersion (φ : A →ₐ[K] B) : Prop where
  /-- The map `Sp B → Sp A` of classical points is injective. -/
  injective_maximalSpectrumComap : Function.Injective (hB.out.maximalSpectrumComap φ)
  /-- Every stalk map is bijective. -/
  bijective_stalkMap {x : MaximalSpectrum A} {y : MaximalSpectrum B}
    (h : hB.out.maximalSpectrumComap φ y = x) : Function.Bijective (φ.stalkMap h)

/-- Open immersions are locally closed immersions. -/
theorem IsOpenImmersion.isLocallyClosedImmersion {φ : A →ₐ[K] B} (hφ : φ.IsOpenImmersion) :
    φ.IsLocallyClosedImmersion :=
  ⟨hφ.injective_maximalSpectrumComap, fun h ↦ (hφ.bijective_stalkMap h).2⟩

/-- Locally closed immersions compose. -/
theorem IsLocallyClosedImmersion.comp {φ : A →ₐ[K] B} {ψ : B →ₐ[K] C}
    (hφ : φ.IsLocallyClosedImmersion) (hψ : ψ.IsLocallyClosedImmersion) :
    (ψ.comp φ).IsLocallyClosedImmersion := by
  refine ⟨?_, fun {x z} h ↦ ?_⟩
  · rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]
    exact hφ.injective_maximalSpectrumComap.comp hψ.injective_maximalSpectrumComap
  · have hy : hB.out.maximalSpectrumComap φ (hC.out.maximalSpectrumComap ψ z) = x := by
      rw [← h, IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out, Function.comp_apply]
    rw [stalkMap_comp φ ψ hy rfl h]
    exact (hψ.surjective_stalkMap rfl).comp (hφ.surjective_stalkMap _)

/-- Open immersions compose. -/
theorem IsOpenImmersion.comp {φ : A →ₐ[K] B} {ψ : B →ₐ[K] C} (hφ : φ.IsOpenImmersion)
    (hψ : ψ.IsOpenImmersion) : (ψ.comp φ).IsOpenImmersion := by
  refine ⟨?_, fun {x z} h ↦ ?_⟩
  · rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]
    exact hφ.injective_maximalSpectrumComap.comp hψ.injective_maximalSpectrumComap
  · have hy : hB.out.maximalSpectrumComap φ (hC.out.maximalSpectrumComap ψ z) = x := by
      rw [← h, IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out, Function.comp_apply]
    rw [stalkMap_comp φ ψ hy rfl h]
    exact (hψ.bijective_stalkMap rfl).comp (hφ.bijective_stalkMap _)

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
theorem bijective_stalkMap (h : IsAffinoidSubdomainMap φ U) {x : MaximalSpectrum A}
    {y : MaximalSpectrum B} (hxy : hB.out.maximalSpectrumComap φ y = x) :
    Function.Bijective (φ.stalkMap hxy) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_, fun s ↦ ?_⟩
  · -- A germ whose pullback vanishes on an affinoid neighbourhood `V` of `y` vanishes on the
    -- image `W` of `V`, whose coordinate algebra is that of `V`.
    obtain ⟨U', hx, f, rfl⟩ := exists_germ_eq s
    rw [AlgHom.stalkMap_germ, ← map_zero (germ (U'.comap φ) (by rwa [mem_comap, hxy])),
      germ_eq_germ_iff] at hs
    obtain ⟨V, hV, _, hyV, hf⟩ := hs
    rw [map_zero] at hf
    obtain ⟨W, hVW, hW, hbij⟩ := exists_bijective_restrict_comp_comapSections h V
    have hWU' : W ≤ U' := by
      rintro _ hw
      rw [← SetLike.mem_coe, hW] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact (mem_comap _ _ _).mp (hV hv)
    have hxW : x ∈ W := by
      rw [← SetLike.mem_coe, hW, ← hxy]
      exact ⟨y, hyV, rfl⟩
    have hf' : (restrict hVW).comp (W.comapSections φ) (restrict hWU' f) =
        (restrict hVW).comp (W.comapSections φ) 0 := by
      rw [map_zero, AlgHom.comp_apply, ← AlgHom.comp_apply (W.comapSections φ),
        comapSections_restrict, AlgHom.comp_apply, ← AlgHom.comp_apply (restrict hVW),
        restrict_comp, hf]
    rw [← germ_restrict hWU' hxW, hbij.1 hf', map_zero]
  · -- A section over an affinoid neighbourhood `V` of `y` is the pullback of a section over the
    -- image `W` of `V`.
    obtain ⟨V, hy, g, rfl⟩ := exists_germ_eq s
    obtain ⟨W, hVW, hW, hbij⟩ := exists_bijective_restrict_comp_comapSections h V
    have hxW : x ∈ W := by
      rw [← SetLike.mem_coe, hW, ← hxy]
      exact ⟨y, hy, rfl⟩
    obtain ⟨f, rfl⟩ := hbij.2 g
    exact ⟨germ W hxW f, by rw [AlgHom.stalkMap_germ, AlgHom.comp_apply, germ_restrict]⟩

/-- **Inclusions of affinoid subdomains are open immersions.** -/
theorem isOpenImmersion (h : IsAffinoidSubdomainMap φ U) : φ.IsOpenImmersion :=
  ⟨h.maximalSpectrumComap_injective hA.out, h.bijective_stalkMap⟩

end TauCeti.IsAffinoidSubdomainMap

namespace TauCeti.AffinoidSubdomain

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]

/-- The inclusion `U → Sp A` of an affinoid subdomain, given by `A → 𝒪(U)`, is an open
immersion. -/
theorem isOpenImmersion_toSections (U : AffinoidSubdomain K A) : U.toSections.IsOpenImmersion :=
  U.isAffinoidSubdomainMap.isOpenImmersion

end TauCeti.AffinoidSubdomain
