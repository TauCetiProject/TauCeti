/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.Topology.GTopology.ContinuousMap

/-!
# Morphisms of classical affinoid sites

An algebra homomorphism `φ : A →ₐ[K] B` induces a continuous map from the weak affinoid
G-site of `Sp B` to that of `Sp A`. Inverse images are the actual inverse images of classical
points, and preserve finite affinoid covers. The universal property of subdomains supplies
pullback of functions, natural under restriction and compatible with identities and composition.
The restriction compatibility is the naturality square for the coordinate presheaves.

Classical points of `U.comap φ` are the classical points of `Sp B` over `U`, and the restriction
`U.comap φ → U`, given by `TauCeti.AffinoidSubdomain.comapSections`, is compatible with the
inclusions. Hence the restriction is injective on classical points when `Sp B → Sp A` is, and
conversely injectivity on classical points is local on the target
(`AlgHom.maximalSpectrumComap_injective_of_forall_comapSections`). If `φ` is finite, the
coordinate algebra of `U.comap φ` is the algebraic base change `𝒪(U) ⊗[A] B`
(`TauCeti.AffinoidSubdomain.isAffinoidSubdomainMap_inr_comap`), and pullback of functions is
`f ↦ f ⊗ 1` (`TauCeti.AffinoidSubdomain.comapSections_eq_inl`, the pushout case of the
comparison `TauCeti.AffinoidSubdomain.sectionsAlgEquiv_comp_comapSections` with any representing
algebra). Hence if `φ` is finite, then so is pullback of functions
(`TauCeti.AffinoidSubdomain.comapSections_finite`), and if `φ` is surjective, then so is pullback
of functions (`TauCeti.AffinoidSubdomain.comapSections_surjective`): closed immersions restrict
over affinoid subdomains ([Bosch, §4.2, Remark 2]).

Only algebraic affinoidness is assumed: no norms on `A` or `B` are selected. The coordinate
algebras retain nilpotents. This constructs morphisms of sites and their coordinate presheaves,
not a sheaf condition or a local-ringed-space structure.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §§7.2.2 and 9.1.4.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105,
  Springer, 2014, §4.2, Remark 2.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AffinoidSubdomain

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C]
  [hA : Fact (IsAffinoidAlgebra K A)] [hB : Fact (IsAffinoidAlgebra K B)]
  [hC : Fact (IsAffinoidAlgebra K C)]

/-- The inverse image of an affinoid subdomain under the classical point map of an algebra
homomorphism. Its representing algebra exists by affinoid base change. -/
noncomputable def comap (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) : AffinoidSubdomain K B :=
  ⟨hB.out.maximalSpectrumComap φ ⁻¹' (U : Set (MaximalSpectrum A)), by
    obtain ⟨D, _, _, θ, hθ⟩ := U.isAffinoidSubdomainMap.exists_preimage hA.out hB.out φ
    exact ⟨CommAlgCat.of K D, θ, hθ⟩⟩

@[simp]
theorem coe_comap (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) :
    (U.comap φ : Set (MaximalSpectrum B)) =
      hB.out.maximalSpectrumComap φ ⁻¹' (U : Set (MaximalSpectrum A)) := (rfl)

@[simp]
theorem mem_comap (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) (x : MaximalSpectrum B) :
    x ∈ U.comap φ ↔ hB.out.maximalSpectrumComap φ x ∈ U := Iff.rfl

/-- Inverse image preserves inclusions of affinoid subdomains. -/
theorem comap_mono {U V : AffinoidSubdomain K A} (h : U ≤ V) (φ : A →ₐ[K] B) :
    U.comap φ ≤ V.comap φ := Set.preimage_mono h

@[simp]
theorem comap_id (U : AffinoidSubdomain K A) : U.comap (AlgHom.id K A) = U := by
  ext x
  simp

/-- Inverse image of subdomains is contravariantly functorial in the algebra. -/
@[simp]
theorem comap_comp (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    U.comap (ψ.comp φ) = (U.comap φ).comap ψ := by
  ext x
  simp [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]

@[simp]
theorem comap_top {φ : A →ₐ[K] B} : (⊤ : AffinoidSubdomain K A).comap φ = ⊤ := by
  apply SetLike.coe_injective
  simp

@[simp]
theorem comap_bot {φ : A →ₐ[K] B} : (⊥ : AffinoidSubdomain K A).comap φ = ⊥ := by
  apply SetLike.coe_injective
  simp

@[simp]
theorem comap_inf (U V : AffinoidSubdomain K A) (φ : A →ₐ[K] B) :
    (U ⊓ V).comap φ = U.comap φ ⊓ V.comap φ := by
  ext x
  simp

/-- Inverse image preserves weak admissible covers, including covers with only a finite
subcover and the empty cover of the empty subdomain. -/
theorem covers_comap {U : AffinoidSubdomain K A} {S : Set (AffinoidSubdomain K A)}
    (h : weakGTopology.Covers U S) (φ : A →ₐ[K] B) :
    weakGTopology.Covers (U.comap φ) ((fun V ↦ V.comap φ) '' S) := by
  rw [weakGTopology_covers_iff] at h ⊢
  obtain ⟨hSU, R, hRS, hfin, hR⟩ := h
  refine ⟨?_, (fun V ↦ V.comap φ) '' R, Set.image_mono hRS, hfin.image _, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact comap_mono (hSU V hV) φ
  · simpa only [Set.image_image, coe_comap, Set.sUnion_image, Set.biUnion_image,
      Set.preimage_iUnion] using congrArg (hB.out.maximalSpectrumComap φ ⁻¹' ·) hR

/-- The classical point map of the composite of the structure map on a pulled-back subdomain
with the original algebra map has image in the original subdomain. -/
private theorem range_comap_toSections_comp (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) :
    Set.range ((U.comap φ).isAffinoidAlgebra.maximalSpectrumComap
      ((U.comap φ).toSections.comp φ)) ⊆ (U : Set (MaximalSpectrum A)) := by
  rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out (U.comap φ).isAffinoidAlgebra,
    Set.range_comp, Set.image_subset_iff]
  exact (U.comap φ).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset

/-- Pullback of functions to the inverse-image affinoid subdomain. -/
noncomputable def comapSections (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) :
    U.sections →ₐ[K] (U.comap φ).sections :=
  U.isAffinoidSubdomainMap.lift (U.comap φ).isAffinoidAlgebra
    ((U.comap φ).toSections.comp φ) (range_comap_toSections_comp U φ)

@[simp]
theorem comapSections_toSections (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) (a : A) :
    U.comapSections φ (U.toSections a) = (U.comap φ).toSections (φ a) :=
  U.isAffinoidSubdomainMap.lift_apply _ _ _ a

/-- Pullback of functions extends `φ` along the structure maps of `U` and of `U.comap φ`. -/
theorem comapSections_comp_toSections (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) :
    (U.comapSections φ).comp U.toSections = (U.comap φ).toSections.comp φ :=
  AlgHom.ext (comapSections_toSections U φ)

/-- A classical point of `U.comap φ` has the same image in `Sp A` through `U` as through `Sp B`:
the restriction `U.comap φ → U` of `Sp B → Sp A` is compatible with the inclusions. -/
theorem maximalSpectrumComap_toSections_comapSections (U : AffinoidSubdomain K A)
    (φ : A →ₐ[K] B) (y : MaximalSpectrum (U.comap φ).sections) :
    U.isAffinoidAlgebra.maximalSpectrumComap U.toSections
        ((U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comapSections φ) y) =
      hB.out.maximalSpectrumComap φ
        ((U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comap φ).toSections y) := by
  have := congrFun (IsAffinoidAlgebra.maximalSpectrumComap_comp U.isAffinoidAlgebra
    (U.comap φ).isAffinoidAlgebra U.toSections (U.comapSections φ)) y
  rw [comapSections_comp_toSections, IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out] at this
  exact this.symm

/-- If a classical point `y` of `U.comap φ` maps to `x` in `U`, with images `y'` in `Sp B` and
`x'` in `Sp A`, then `φ` maps `y'` to `x'`. -/
theorem maximalSpectrumComap_eq_of_comapSections (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B)
    {x : MaximalSpectrum U.sections} {y : MaximalSpectrum (U.comap φ).sections}
    {x' : MaximalSpectrum A} {y' : MaximalSpectrum B}
    (h : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comapSections φ) y = x)
    (hx : U.isAffinoidAlgebra.maximalSpectrumComap U.toSections x = x')
    (hy : (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comap φ).toSections y = y') :
    hB.out.maximalSpectrumComap φ y' = x' := by
  rw [← hy, ← maximalSpectrumComap_toSections_comapSections, h, hx]

/-- A classical point of `Sp B` over `U` comes from a classical point of `U.comap φ`. -/
theorem exists_maximalSpectrumComap_toSections_eq (U : AffinoidSubdomain K A)
    (φ : A →ₐ[K] B) {b : MaximalSpectrum B} (hb : hB.out.maximalSpectrumComap φ b ∈ U) :
    ∃ y, (U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comap φ).toSections y = b := by
  rw [← Set.mem_range, ((U.comap φ).isAffinoidSubdomainMap.range_maximalSpectrumComap hB.out)]
  exact (mem_comap _ _ _).mpr hb

/-- If `Sp B → Sp A` is injective, then so is its restriction `U.comap φ → U`. -/
theorem maximalSpectrumComap_comapSections_injective (U : AffinoidSubdomain K A)
    (φ : A →ₐ[K] B) (hφ : Function.Injective (hB.out.maximalSpectrumComap φ)) :
    Function.Injective
      ((U.comap φ).isAffinoidAlgebra.maximalSpectrumComap (U.comapSections φ)) := fun y₁ y₂ hy ↦
  (U.comap φ).isAffinoidSubdomainMap.maximalSpectrumComap_injective hB.out <| hφ <| by
    rw [← maximalSpectrumComap_toSections_comapSections,
      ← maximalSpectrumComap_toSections_comapSections, hy]

/-- Along a finite map `φ : A → B`, the inverse image `U.comap φ` is represented by the second
map `B → 𝒪(U) ⊗[A] B` to the algebraic pushout, with no completion
(`TauCeti.IsAffinoidSubdomainMap.preimage_inr_of_finite`). -/
theorem isAffinoidSubdomainMap_inr_comap (U : AffinoidSubdomain K A) {φ : A →ₐ[K] B}
    (hφ : φ.Finite) :
    IsAffinoidSubdomainMap (AlgHom.Pushout.inr U.toSections φ)
      (U.comap φ : Set (MaximalSpectrum B)) := by
  rw [coe_comap]
  exact U.isAffinoidSubdomainMap.preimage_inr_of_finite hB.out hφ

/-- Pullback of functions is compatible with any representation of `U.comap φ`: if `θ : B → D`
represents `U.comap φ` and `χ : 𝒪(U) → D` satisfies `χ ∘ (A → 𝒪(U)) = θ ∘ φ`, then under the
resulting identification of `𝒪(U.comap φ)` with `D`, pullback of functions is `χ`. -/
theorem sectionsAlgEquiv_comp_comapSections (U : AffinoidSubdomain K A) {φ : A →ₐ[K] B}
    {D : Type u} [CommRing D] [Algebra K D] {θ : B →ₐ[K] D}
    (h : IsAffinoidSubdomainMap θ (U.comap φ : Set (MaximalSpectrum B)))
    (χ : U.sections →ₐ[K] D) (hχ : χ.comp U.toSections = θ.comp φ) :
    ((U.comap φ).sectionsAlgEquiv h).toAlgHom.comp (U.comapSections φ) = χ :=
  -- Both sides extend `θ ∘ φ` along the structure map of `U`.
  U.isAffinoidSubdomainMap.algHom_ext h.isAffinoidAlgebra <| AlgHom.ext fun a ↦ by
    simpa using (AlgHom.congr_fun hχ a).symm

/-- If the second map `B → 𝒪(U) ⊗[A] B` to the algebraic pushout represents `U.comap φ`, then
pullback of functions is the first map `𝒪(U) → 𝒪(U) ⊗[A] B`, `f ↦ f ⊗ 1`, under the resulting
identification of `𝒪(U.comap φ)` with `𝒪(U) ⊗[A] B`. This is
`TauCeti.AffinoidSubdomain.sectionsAlgEquiv_comp_comapSections` for the pushout square. -/
theorem comapSections_eq_inl (U : AffinoidSubdomain K A) {φ : A →ₐ[K] B}
    (h : IsAffinoidSubdomainMap (AlgHom.Pushout.inr U.toSections φ)
      (U.comap φ : Set (MaximalSpectrum B))) :
    U.comapSections φ =
      ((U.comap φ).sectionsAlgEquiv h).symm.toAlgHom.comp (AlgHom.Pushout.inl U.toSections φ) := by
  rw [← U.sectionsAlgEquiv_comp_comapSections h _ (AlgHom.Pushout.inl_comp U.toSections φ)]
  ext
  simp

/-- **Closed immersions restrict over affinoid subdomains.** If `φ : A → B` is surjective, then
so is pullback of functions `𝒪(U) → 𝒪(U.comap φ)` ([Bosch, §4.2, Remark 2]). -/
theorem comapSections_surjective (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B)
    (hφ : Function.Surjective φ) :
    Function.Surjective (U.comapSections φ) := by
  have h := U.isAffinoidSubdomainMap_inr_comap (AlgHom.Finite.of_surjective φ hφ)
  rw [U.comapSections_eq_inl h]
  exact ((U.comap φ).sectionsAlgEquiv h).symm.surjective.comp (AlgHom.Pushout.inl_surjective hφ)

/-- **Finite morphisms restrict over affinoid subdomains.** If `φ : A → B` is finite, then so is
pullback of functions `𝒪(U) → 𝒪(U.comap φ)`. Indeed `𝒪(U.comap φ)` is the algebraic base change
`𝒪(U) ⊗[A] B` (`TauCeti.AffinoidSubdomain.isAffinoidSubdomainMap_inr_comap`), and pullback of
functions is `f ↦ f ⊗ 1` (`TauCeti.AffinoidSubdomain.comapSections_eq_inl`). -/
theorem comapSections_finite (U : AffinoidSubdomain K A) {φ : A →ₐ[K] B} (hφ : φ.Finite) :
    (U.comapSections φ).Finite := by
  have h := U.isAffinoidSubdomainMap_inr_comap hφ
  let e := (U.comap φ).sectionsAlgEquiv h
  rw [U.comapSections_eq_inl h]
  exact (AlgHom.Finite.of_surjective e.symm.toAlgHom e.symm.surjective).comp
    (AlgHom.Pushout.finite_inl hφ)

/-- Pullback of functions commutes with restriction to a smaller subdomain. -/
theorem comapSections_restrict {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (φ : A →ₐ[K] B) :
    (U.comapSections φ).comp (restrict h) =
      (restrict (comap_mono h φ)).comp (V.comapSections φ) := by
  apply V.isAffinoidSubdomainMap.algHom_ext (U.comap φ).isAffinoidAlgebra
  ext a
  simp

/-- Pullback of functions commutes with restriction to a smaller subdomain, element-wise. -/
@[simp]
theorem comapSections_restrict_apply {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (φ : A →ₐ[K] B) (f : V.sections) :
    U.comapSections φ (restrict h f) = restrict (comap_mono h φ) (V.comapSections φ f) :=
  DFunLike.congr_fun (comapSections_restrict h φ) f

/-- Pullback along the identity is the identity, after the canonical identification of its
inverse-image subdomain. -/
@[simp]
theorem restrict_comapSections_id (U : AffinoidSubdomain K A) :
    (restrict (le_of_eq U.comap_id.symm)).comp (U.comapSections (AlgHom.id K A)) =
      AlgHom.id K U.sections := by
  apply U.isAffinoidSubdomainMap.algHom_ext U.isAffinoidAlgebra
  ext a
  simp

/-- Pullback along the identity is the identity, element-wise. -/
@[simp]
theorem restrict_comapSections_id_apply (U : AffinoidSubdomain K A) (f : U.sections) :
    restrict (le_of_eq U.comap_id.symm) (U.comapSections (AlgHom.id K A) f) = f :=
  DFunLike.congr_fun (restrict_comapSections_id U) f

/-- Pullback of functions respects composition, with the canonical identification between
successive inverse images and the inverse image under the composite. -/
theorem comapSections_comp (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (restrict (le_of_eq (U.comap_comp φ ψ).symm)).comp (U.comapSections (ψ.comp φ)) =
      ((U.comap φ).comapSections ψ).comp (U.comapSections φ) := by
  apply U.isAffinoidSubdomainMap.algHom_ext ((U.comap φ).comap ψ).isAffinoidAlgebra
  ext a
  simp

/-- Pullback of functions respects composition, element-wise. -/
theorem comapSections_comp_apply (U : AffinoidSubdomain K A) (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C)
    (f : U.sections) :
    restrict (le_of_eq (U.comap_comp φ ψ).symm) (U.comapSections (ψ.comp φ) f) =
      (U.comap φ).comapSections ψ (U.comapSections φ f) :=
  DFunLike.congr_fun (comapSections_comp U φ ψ) f

end TauCeti.AffinoidSubdomain

namespace AlgHom

open TauCeti

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C]
  [hA : Fact (IsAffinoidAlgebra K A)] [hB : Fact (IsAffinoidAlgebra K B)]
  [hC : Fact (IsAffinoidAlgebra K C)]

/-- **Injectivity on classical points is local on the target.** If the restrictions of
`Sp B → Sp A` over affinoid subdomains `Uᵢ` covering `Sp A` are injective, then so is
`Sp B → Sp A`. -/
theorem maximalSpectrumComap_injective_of_forall_comapSections (φ : A →ₐ[K] B) {ι : Type*}
    {U : ι → AffinoidSubdomain K A} (hU : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ i, Function.Injective
      (((U i).comap φ).isAffinoidAlgebra.maximalSpectrumComap ((U i).comapSections φ))) :
    Function.Injective (hB.out.maximalSpectrumComap φ) := by
  intro b₁ b₂ hb
  obtain ⟨i, hi⟩ := hU (hB.out.maximalSpectrumComap φ b₁)
  -- Both points lie in `(U i).comap φ`, so they come from classical points of its sections.
  obtain ⟨y₁, rfl⟩ := (U i).exists_maximalSpectrumComap_toSections_eq φ hi
  obtain ⟨y₂, rfl⟩ := (U i).exists_maximalSpectrumComap_toSections_eq φ (hb ▸ hi)
  have hy : y₁ = y₂ := h i <|
    (U i).isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out <| by
      rw [AffinoidSubdomain.maximalSpectrumComap_toSections_comapSections,
        AffinoidSubdomain.maximalSpectrumComap_toSections_comapSections, hb]
  rw [hy]

/-- An affinoid algebra homomorphism induces a continuous map of weak classical affinoid sites.
Its inverse-image functor therefore induces the native direct image on sheaves. -/
noncomputable def weakAffinoidMap (φ : A →ₐ[K] B) :
    (AffinoidSubdomain.weakGTopology (K := K) (A := B)).ContinuousMap
      (AffinoidSubdomain.weakGTopology (K := K) (A := A)) where
  toFun := hB.out.maximalSpectrumComap φ
  comap U := U.comap φ
  coe_comap' U := by simp
  covers_comap h := AffinoidSubdomain.covers_comap h φ

@[simp]
theorem weakAffinoidMap_apply (φ : A →ₐ[K] B) (x : MaximalSpectrum B) :
    φ.weakAffinoidMap x = hB.out.maximalSpectrumComap φ x := (rfl)

@[simp]
theorem weakAffinoidMap_comap (φ : A →ₐ[K] B) (U : AffinoidSubdomain K A) :
    φ.weakAffinoidMap.comap U = U.comap φ := (rfl)

@[simp]
theorem weakAffinoidMap_id : (AlgHom.id K A).weakAffinoidMap =
    GTopology.ContinuousMap.id (AffinoidSubdomain.weakGTopology (K := K) (A := A)) := by
  ext x
  simp

/-- The induced weak-site maps compose in the opposite order to the algebra maps. -/
@[simp]
theorem weakAffinoidMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (ψ.comp φ).weakAffinoidMap = φ.weakAffinoidMap.comp ψ.weakAffinoidMap := by
  ext x
  simp [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]

end AlgHom
