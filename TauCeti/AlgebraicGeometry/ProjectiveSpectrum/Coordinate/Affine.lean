/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.RingTheory.GradedAlgebra.Homogenization

/-!
# Global projective coordinates on affine schemes

Let `A` be an `ℕ`-graded ring. A ring homomorphism `f : A → B` that sends the irrelevant ideal to
the unit ideal gives global projective coordinates on `Spec B`, that is, a morphism
`Spec B ⟶ Proj A`. A homogeneous element `s`, of any degree, vanishes at the image of a point `x`
exactly when `f s` vanishes at `x` (`AlgebraicGeometry.Proj.mem_fromOfGlobalSections_apply_iff`).

Suppose that `f` is surjective and `f t = 1` for a homogeneous element `t` of degree one, as for the
restriction of polynomial functions from `M × k` to the affine hyperplane `M × {1}`. Then each
element of `B` is the image of a homogeneous element, so `Spec B` is a closed subscheme of the
standard affine chart `D₊(t)`. Hence the morphism is an immersion
(`AlgebraicGeometry.Proj.isImmersion_fromOfGlobalSections`), in particular a topological embedding,
and dimensions of subsets of `Spec B` can be compared with dimensions in `Proj A`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Proj

variable {A B : Type u} {σ : Type*} [CommRing A] [CommRing B] [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- For global coordinates on `Spec B` given by a ring homomorphism `f : A →+* B`, a homogeneous
element `s` vanishes at the image of `x` exactly when `f s` vanishes at `x`. -/
theorem mem_fromOfGlobalSections_apply_iff (f : A →+* B)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
      ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f) = ⊤)
    {n : ℕ} {s : A} (hs : s ∈ 𝒜 n) (x : Spec (.of B)) :
    s ∈ (fromOfGlobalSections 𝒜 ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f) hf
      x).asHomogeneousIdeal ↔ f s ∈ x.asIdeal := by
  have h := congrArg (fun U : (Spec (.of B)).Opens ↦ x ∈ U)
    (fromOfGlobalSections_preimage_basicOpen_of_mem 𝒜 _ hf hs)
  rw [RingHom.comp_apply, basicOpen_eq_of_affine] at h
  -- Membership in either basic open set is, by definition, nonmembership in the prime ideal.
  exact not_iff_not.mp (Iff.of_eq h)

/-- **Surjective global coordinates with a linear coordinate equal to `1` immerse `Spec B` in
`Proj A`.** If `f : A →+* B` is surjective and sends some homogeneous element `t` of degree one to
`1`, then the morphism `Spec B ⟶ Proj A` with global coordinates `f` is an immersion: it is a closed
immersion into the standard affine chart `D₊(t)`. -/
theorem isImmersion_fromOfGlobalSections {f : A →+* B} (hsurj : Function.Surjective f) {t : A}
    (ht : t ∈ 𝒜 1) (hft : f t = 1)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
      ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f) = ⊤) :
    IsImmersion (fromOfGlobalSections 𝒜 ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f) hf) := by
  have hu : IsUnit (f t) := hft ▸ isUnit_one
  have hlift : Function.Surjective (HomogeneousLocalization.Away.lift 𝒜 f hu) := by
    intro b
    obtain ⟨a, rfl⟩ := hsurj b
    -- Homogenize `a` without changing its image in `B`.
    obtain ⟨n, s, hs, hsa⟩ :=
      TauCeti.GradedAlgebra.exists_mem_grade_and_forall_map_eq_of_mem_one 𝒜 ht a
    refine ⟨.mk 𝒜 ht n s (by simpa using hs), ?_⟩
    rw [HomogeneousLocalization.Away.lift_mk, hsa f hft, Units.mul_inv_eq_iff_eq_mul,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec, hft, one_pow, mul_one]
  rw [fromOfGlobalSections_Spec_eq_awayLift f
    (HomogeneousIdeal.map_irrelevant_eq_top_of_isUnit 𝒜 one_pos ht hu) one_pos ht hu]
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 f hu)) hlift
  infer_instance

end AlgebraicGeometry.Proj
