/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Étale coordinates on smooth morphisms

A morphism `f : X ⟶ S` that is smooth of relative dimension `n` is, locally on `X`, étale over
the affine space `𝔸(Fin n; S)`: every point of `X` has an affine open neighbourhood `V` with an
étale morphism `V ⟶ 𝔸(Fin n; S)` over `S`. Without a fixed relative dimension, a smooth morphism is
étale over some affine space `𝔸(Fin n; S)` near each point, with `n` depending on the point.

This reduces local questions about smooth morphisms to affine space, for instance the computation
of the rank of the relative Frobenius of a smooth morphism.

## Main declarations

* `AlgebraicGeometry.SmoothOfRelativeDimension.exists_etale_affineSpace`: étale coordinates
  for a morphism smooth of relative dimension `n`.
* `AlgebraicGeometry.Smooth.exists_etale_affineSpace`: étale coordinates for a smooth morphism.
* `AlgebraicGeometry.SmoothOfRelativeDimension.exists_isOpenImmersion_etale_aeval`: over an affine
  base `Spec R`, étale coordinates as elements `x₁, …, x_d` of an affine open `Spec A`, with `A`
  étale over `R[X₁, …, X_d]` through them.

## References

* The Stacks Project, [Tag 054L](https://stacks.math.columbia.edu/tag/054L).
* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean` (declaration
  `New.Variety.exists_etale_coordinates_of_smooth`, the source of
  `AlgebraicGeometry.SmoothOfRelativeDimension.exists_isOpenImmersion_etale_aeval`); Apache 2.0,
  Copyright 2026 Anthropic, PBC.

The ring-theoretic input is Mathlib's
`RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial`: a standard smooth ring
map of relative dimension `n` factors through an étale map out of the polynomial ring in `n`
variables.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A chart of `f` on which the ring map factors étale through a polynomial ring gives étale
coordinates on the chart. -/
private theorem exists_etale_affineSpace_of_appLE {f} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) {σ : Type u}
    (φ : MvPolynomial σ Γ(S, U) →+* Γ(X, V)) (hφC : φ.comp MvPolynomial.C = (f.appLE U V e).hom)
    (hφ : φ.Etale) :
    ∃ g : V.toScheme ⟶ 𝔸(σ; S), Etale g ∧ g ≫ 𝔸(σ; S) ↘ S = V.ι ≫ f := by
  refine ⟨hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ (AffineSpace.SpecIso _ _).inv ≫
    AffineSpace.map σ hU.fromSpec, ?_, ?_⟩
  · have : Etale (AffineSpace.map σ hU.fromSpec) :=
      MorphismProperty.of_isPullback (AffineSpace.isPullback_map hU.fromSpec).flip inferInstance
    have : Etale (Spec.map (CommRingCat.ofHom φ)) := by
      rwa [HasRingHomProperty.Spec_iff (P := @Etale)]
    infer_instance
  · simp only [Category.assoc, AffineSpace.map_over, AffineSpace.SpecIso_inv_over_assoc,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hφC, CommRingCat.ofHom_hom,
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, IsAffineOpen.isoSpec_hom_fromSpec_assoc]

/-- A chart of `f` on which the ring map factors étale through a polynomial ring in `n` variables
gives étale coordinates on the chart, valued in `𝔸(ULift (Fin n); S)` as for
`AffineSpace.smoothOfRelativeDimension_fin`. -/
private theorem exists_etale_affineSpace_ulift_of_appLE {f} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) {n : ℕ}
    (φ : MvPolynomial (Fin n) Γ(S, U) →+* Γ(X, V))
    (hφC : φ.comp MvPolynomial.C = (f.appLE U V e).hom) (hφ : φ.Etale) :
    ∃ g : V.toScheme ⟶ 𝔸(ULift.{u} (Fin n); S), Etale g ∧
      g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = V.ι ≫ f := by
  let r := (MvPolynomial.renameEquiv Γ(S, U) (Equiv.ulift (α := Fin n))).toRingEquiv
  refine exists_etale_affineSpace_of_appLE hU hV e (φ.comp r.toRingHom) ?_
    (RingHom.Etale.respectsIso.2 φ r hφ)
  rw [← hφC]
  ext a
  simp [r]

/-- **Étale coordinates.** If `f : X ⟶ S` is smooth of relative dimension `n`, then every point
of `X` has an affine open neighbourhood `V` with an étale morphism `V ⟶ 𝔸(Fin n; S)` over `S`
(the variables are indexed by `ULift (Fin n)`, as in `AffineSpace.smoothOfRelativeDimension_fin`).
-/
theorem SmoothOfRelativeDimension.exists_etale_affineSpace (n : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ g : V.toScheme ⟶ 𝔸(ULift.{u} (Fin n); S), Etale g ∧
      g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = V.ι ≫ f := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  obtain ⟨φ, hφC, hφ⟩ := hf.exists_etale_mvPolynomial
  exact ⟨V, hV, hx, exists_etale_affineSpace_ulift_of_appLE hU hV e φ hφC hφ⟩

/-- **Étale coordinates.** If `f : X ⟶ S` is smooth, then every point of `X` has an affine open
neighbourhood `V` with an étale morphism `V ⟶ 𝔸(Fin n; S)` over `S`, for some `n` (the variables
are indexed by `ULift (Fin n)`, as in `AffineSpace.smoothOfRelativeDimension_fin`). -/
theorem Smooth.exists_etale_affineSpace [Smooth f] (x : X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ n : ℕ,
      ∃ g : V.toScheme ⟶ 𝔸(ULift.{u} (Fin n); S), Etale g ∧
        g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = V.ι ≫ f := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := (Smooth.iff_forall_exists_isStandardSmooth f).mp ‹_› x
  obtain ⟨n, φ, hφC, hφ⟩ := hf.exists_etale_mvPolynomial
  exact ⟨V, hV, hx, n, exists_etale_affineSpace_ulift_of_appLE hU hV e φ hφC hφ⟩

/-- **Étale coordinates on a smooth scheme.** If `f : Y ⟶ Spec R` is smooth of relative dimension
`d`, every point `y` of `Y` lies in the image of an open immersion `j : Spec A ⟶ Y` over `Spec R`,
for an `R`-algebra `A` with elements `x₁, …, x_d` making `A` étale over `R[X₁, …, X_d]`. -/
theorem SmoothOfRelativeDimension.exists_isOpenImmersion_etale_aeval {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) (d : ℕ) [SmoothOfRelativeDimension d f]
    (y : Y) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (j : Spec (CommRingCat.of A) ⟶ Y)
      (_ : IsOpenImmersion j) (x : Fin d → A), y ∈ j.opensRange ∧
        j ≫ f = Spec.algebraMap R A ∧ (MvPolynomial.aeval (R := R) x).toRingHom.Etale := by
  -- Affine opens `y ∈ V` and `U ⊆ Spec R` with `Γ(U) → Γ(V)` standard smooth.
  obtain ⟨U, hU, V, hV, hy, hVU, h_smooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) y
  -- `U` is `Spec` of a ring étale over `R`, so `Γ(V)` is standard smooth over `R`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of R ⟶ Γ(Spec (CommRingCat.of R), U),
      Spec.map ρ = hU.fromSpec := Spec.map_surjective _
  have hρ_etale : Etale (Spec.map ρ) := by rw [hρ]; infer_instance
  have hσ_smooth : ((ρ ≫ f.appLE U V hVU).hom).IsStandardSmoothOfRelativeDimension d := by
    simpa using h_smooth.comp
      (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.1
        (HasRingHomProperty.Spec_iff.1 hρ_etale))
  obtain ⟨g, hg, hg_etale⟩ := hσ_smooth.exists_etale_mvPolynomial
  let := (ρ ≫ f.appLE U V hVU).hom.toAlgebra
  -- The coordinates are the images of the variables under `g`, which is `aeval` of them.
  have hag : (MvPolynomial.aeval (R := R) fun i ↦ g (MvPolynomial.X i)).toRingHom = g :=
    MvPolynomial.ringHom_ext
      (fun r ↦ (MvPolynomial.aeval_C _ r).trans (RingHom.congr_fun hg r).symm)
      fun i ↦ MvPolynomial.aeval_X _ i
  refine ⟨Γ(Y, V), inferInstance, inferInstance, hV.fromSpec, inferInstance,
    fun i ↦ g (MvPolynomial.X i), by rwa [hV.opensRange_fromSpec], ?_, hag.symm ▸ hg_etale⟩
  rw [← hU.SpecMap_appLE_fromSpec f hV hVU, ← hρ, ← Spec.map_comp, Spec.algebraMap,
    RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]

end AlgebraicGeometry
