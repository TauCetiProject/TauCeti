/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.AlgClosed

/-!
# Isogeny criteria over a field

In equal dimensions, the scheme-theoretic kernel tests for an isogeny. If the source dimension
is at least the intermediate dimension, a composite of homomorphisms is an isogeny exactly when
both factors are. These criteria apply over any field.

Over an algebraically closed field, a homomorphism is finite as soon as it kills only finitely many
rational points (`TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_toSchemeHom_of_finite_ker`).

## References

* J. S. Milne, *Abelian Varieties*, §8, Proposition 8.1.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- A homomorphism of abelian varieties is an isogeny exactly when the dimensions agree and
its scheme-theoretic kernel is finite over the base field. -/
theorem isIsogeny_iff_dim_eq_and_isFinite_kernel (f : A ⟶ B) :
    IsIsogeny f ↔ A.dim = B.dim ∧ IsFinite (kernel f.hom.hom).X.hom := by
  have hproper := isProper_toSchemeHom f
  rw [toSchemeHom_eq_hom_hom_hom_hom_left] at hproper
  have hfin := Grp.isFinite_iff_isFinite_kernel f.hom.hom
  rw [← toSchemeHom_eq_hom_hom_hom_hom_left] at hfin
  exact ⟨fun hf ↦ ⟨hf.dim_eq, hfin.mp hf.isFinite⟩, fun ⟨hdim, hk⟩ ↦
    have := hfin.mpr hk
    isIsogeny_of_isFinite f hdim.ge⟩

/-- Over an algebraically closed field, a homomorphism of abelian varieties whose kernel has
finitely many rational points is finite. -/
theorem isFinite_toSchemeHom_of_finite_ker [IsAlgClosed K] (f : A ⟶ B)
    (h : Finite (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker) :
    IsFinite (Hom.toSchemeHom f) := by
  have hproper := isProper_toSchemeHom f
  rw [toSchemeHom_eq_hom_hom_hom_hom_left] at hproper ⊢
  simp only [toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom] at h
  refine (Grp.isFinite_iff_isFinite_kernel f.hom.hom).mpr ?_
  have : IsProper (kernel f.hom.hom).X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left f.hom.hom) hproper
  -- `Over.mk X.hom` is `X` by eta; `isFinite_of_finite_points` needs the instance for `Over.mk`.
  have : Finite (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (kernel f.hom.hom).X.hom) :=
    (GroupScheme.kernelPointsMulEquiv f.hom.hom _).toEquiv.finite_iff.mpr h
  exact Scheme.Hom.isFinite_of_finite_points _

/-- If the source dimension is at least the intermediate dimension, a composite is an isogeny
exactly when both factors are isogenies. -/
theorem isIsogeny_comp_iff (f : A ⟶ B) (g : B ⟶ C) (hdim : B.dim ≤ A.dim) :
    IsIsogeny (f ≫ g) ↔ IsIsogeny f ∧ IsIsogeny g := by
  refine ⟨fun hfg ↦ ?_, fun ⟨hf, hg⟩ ↦ hf.comp hg⟩
  have := isProper_toSchemeHom g
  have hcomp := hfg.isFinite
  rw [Hom.toSchemeHom_comp] at hcomp
  have : IsFinite (Hom.toSchemeHom f) := IsFinite.of_comp _ (Hom.toSchemeHom g)
  have hf := isIsogeny_of_isFinite f hdim
  have := hf.surjective
  -- Each fibre of `g` is the image under the surjection `f` of a finite fibre of `f ≫ g`.
  have : LocallyQuasiFinite (Hom.toSchemeHom g) := .of_finite_preimage_singleton _ fun z ↦ by
    rw [← Set.image_preimage_eq (Hom.toSchemeHom g ⁻¹' {z}) (Hom.toSchemeHom f).surjective]
    exact ((Hom.toSchemeHom f ≫ Hom.toSchemeHom g).finite_preimage_singleton z).image _
  have : IsFinite (Hom.toSchemeHom g) := IsFinite.of_isProper_of_locallyQuasiFinite _
  have hsurj := hfg.surjective
  rw [Hom.toSchemeHom_comp] at hsurj
  exact ⟨hf, (isIsogeny_iff g).mpr ⟨inferInstance, Surjective.of_comp (Hom.toSchemeHom f) _⟩⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
