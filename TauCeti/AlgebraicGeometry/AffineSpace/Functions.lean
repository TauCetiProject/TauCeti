/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Functions on affine space

The ring of functions on the affine space `𝔸(σ; Spec R)` is the polynomial ring `R[X_i : i ∈ σ]`
(`AlgebraicGeometry.AffineSpace.functionsEquiv`). Hence it is factorial if `R` is, and its units are
the constant functions with unit value if `R` is reduced
(`AlgebraicGeometry.AffineSpace.isUnit_appTop_iff`). An affine space over a normal scheme is normal
(`AlgebraicGeometry.AffineSpace.isNormalScheme`).

## References

* [Stacks Project, Lemma 10.37.8](https://stacks.math.columbia.edu/tag/030A)
-/

public section

noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.AffineSpace

universe u

section Spec

variable (σ R : Type u) [CommRing R]

/-- The ring of functions on the affine space over `Spec R` is the ring of polynomials over `R`. The
variables correspond to the coordinates, and the constants to the functions pulled back from
`Spec R`. -/
def functionsEquiv : MvPolynomial σ R ≃+* Γ(𝔸(σ; Spec (.of R)), ⊤) :=
  haveI : IsIso (SpecIso σ (.of R)).hom.appTop :=
    inferInstanceAs (IsIso ((SpecIso σ (.of R)).hom.app ⊤))
  ((Scheme.ΓSpecIso (.of (MvPolynomial σ R))).symm ≪≫
    asIso (SpecIso σ (.of R)).hom.appTop).commRingCatIsoToRingEquiv

variable {σ R}

/-- The polynomial functions on affine space are the evaluations at the coordinates. -/
lemma functionsEquiv_apply (p : MvPolynomial σ R) : functionsEquiv σ R p =
    MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of R)).inv ≫
      (𝔸(σ; Spec (.of R)) ↘ Spec (.of R)).appTop).hom (coord (Spec (.of R))) p := by
  have h : (Scheme.ΓSpecIso (.of (MvPolynomial σ R))).inv ≫ (SpecIso σ (.of R)).hom.appTop =
      CommRingCat.ofHom (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of R)).inv ≫
        (𝔸(σ; Spec (.of R)) ↘ Spec (.of R)).appTop).hom (coord (Spec (.of R)))) := by
    rw [SpecIso_hom_appTop, Iso.inv_hom_id_assoc]
  have h' : (functionsEquiv σ R : MvPolynomial σ R →+* Γ(𝔸(σ; Spec (.of R)), ⊤)) =
      MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of R)).inv ≫
        (𝔸(σ; Spec (.of R)) ↘ Spec (.of R)).appTop).hom (coord (Spec (.of R))) := by
    rw [functionsEquiv, Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.trans_hom, Iso.symm_hom,
      asIso_hom, h, CommRingCat.hom_ofHom]
  rw [← h', RingHom.coe_coe]

/-- The variables correspond to the coordinates. -/
@[simp]
lemma functionsEquiv_X (i : σ) : functionsEquiv σ R (.X i) = coord (Spec (.of R)) i := by
  rw [functionsEquiv_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

/-- The constants correspond to the functions pulled back from the base. -/
@[simp]
lemma functionsEquiv_C (c : R) : functionsEquiv σ R (.C c) =
    (𝔸(σ; Spec (.of R)) ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c) := by
  rw [functionsEquiv_apply, MvPolynomial.eval₂Hom_C, CommRingCat.hom_comp, RingHom.comp_apply]

/-- The ring of functions on an affine space over a factorial ring is factorial. -/
instance uniqueFactorizationMonoid [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid Γ(𝔸(σ; Spec (.of R)), ⊤) :=
  (functionsEquiv σ R).toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- Over a reduced ring, the units among the functions on affine space are the constant functions
with unit value. -/
theorem isUnit_appTop_iff [_root_.IsReduced R] {f : Γ(𝔸(σ; Spec (.of R)), ⊤)} :
    IsUnit f ↔ ∃ c : R, IsUnit c ∧
      (𝔸(σ; Spec (.of R)) ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c) = f := by
  obtain ⟨p, rfl⟩ := (functionsEquiv σ R).surjective f
  rw [MulEquiv.isUnit_map, MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← functionsEquiv_C, (functionsEquiv σ R).injective.eq_iff, eq_comm]

end Spec

/-- An affine space over the spectrum of a normal ring is normal. -/
private lemma isNormalScheme_spec (σ : Type u) (R : CommRingCat.{u}) [IsNormalScheme (Spec R)] :
    IsNormalScheme 𝔸(σ; Spec R) := by
  have : IsNormalScheme (Spec (.of (MvPolynomial σ R))) :=
    (isNormalScheme_Spec_iff_forall_localization _).mpr fun P _ ↦
      TauCeti.MvPolynomial.forall_isDomain_and_isIntegrallyClosed
        ((isNormalScheme_Spec_iff_forall_localization R).mp ‹_›) P
  exact .of_isOpenImmersion (SpecIso σ R).hom

/-- An affine space over a normal scheme is normal, in any number of variables. -/
instance isNormalScheme (σ : Type u) (S : Scheme.{u}) [IsNormalScheme S] :
    IsNormalScheme 𝔸(σ; S) := by
  -- Cover `𝔸(σ; S)` by the affine spaces over an affine open cover of `S`.
  refine .of_forall_exists_isOpenImmersion fun x ↦ ?_
  obtain ⟨y, hy⟩ := S.affineCover.covers ((𝔸(σ; S) ↘ S) x)
  have h := isPullback_map (n := σ) (S.affineCover.f (S.affineCover.idx ((𝔸(σ; S) ↘ S) x)))
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback h x y hy.symm
  have : IsNormalScheme (S.affineCover.X (S.affineCover.idx ((𝔸(σ; S) ↘ S) x))) := inferInstance
  exact ⟨_, map σ (S.affineCover.f _), MorphismProperty.of_isPullback h.flip inferInstance,
    @isNormalScheme_spec σ _ this, z, hz⟩

end AlgebraicGeometry.AffineSpace
