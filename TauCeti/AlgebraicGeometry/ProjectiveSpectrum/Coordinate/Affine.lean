/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogenization

/-!
# Global projective coordinates on affine schemes

Let `A` be an `ℕ`-graded ring. A ring homomorphism `f : A → B` that sends the irrelevant ideal to
the unit ideal gives global projective coordinates on `Spec B`, that is, a morphism
`Spec B ⟶ Proj A`. A homogeneous element `s` vanishes at the image of a point `x` exactly when `f s`
vanishes at `x` (`AlgebraicGeometry.Proj.mem_fromOfGlobalSections_apply_iff`).

Suppose that `f` is surjective and `f t = 1` for a homogeneous element `t` of degree one, as for the
restriction of polynomial functions from `M × k` to the affine hyperplane `M × {1}`. Then each
element of `B` is the image of a homogeneous element, so each principal open
subset of `Spec B` is the preimage of a standard open subset of `Proj A`. Hence the morphism is a
topological embedding (`AlgebraicGeometry.Proj.isEmbedding_fromOfGlobalSections`), and dimensions of
subsets of `Spec B` can be compared with dimensions in `Proj A`.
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
  set y := fromOfGlobalSections 𝒜 ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f) hf x
  -- In positive degree this is the description of the preimages of the basic open sets.
  have hpos {m : ℕ} (hm : 0 < m) {a : A} (ha : a ∈ 𝒜 m) :
      a ∈ y.asHomogeneousIdeal ↔ f a ∈ x.asIdeal := by
    have h := congrArg (fun U : (Spec (.of B)).Opens ↦ x ∈ U)
      (fromOfGlobalSections_preimage_basicOpen 𝒜 _ hf hm ha)
    rw [RingHom.comp_apply, basicOpen_eq_of_affine] at h
    -- The scheme carriers use their own membership instances. Identify these with the
    -- spectrum ideals; the open lemmas cannot rewrite through those instances directly.
    change (a ∉ y.asHomogeneousIdeal) = (f a ∉ x.asIdeal) at h
    exact not_iff_not.mp (Iff.of_eq h)
  -- In general, multiply by a homogeneous `t` of positive degree that does not vanish at `y`.
  obtain ⟨d, hd, t, ht, hty⟩ := ProjectiveSpectrum.exists_le_mem_notMem y 1
  have h := hpos (by omega : 0 < d + n) (SetLike.mul_mem_graded ht hs)
  rw [map_mul] at h
  exact (y.isPrime.mul_mem_left_iff hty).symm.trans
    (h.trans (x.isPrime.mul_mem_left_iff ((hpos hd ht).not.mp hty)))

/-- **Surjective global coordinates with a linear coordinate equal to `1` embed `Spec B` in
`Proj A`.** If `f : A →+* B` is surjective and sends some homogeneous element of degree one to `1`,
then the morphism `Spec B ⟶ Proj A` with global coordinates `f` is a topological embedding. -/
theorem isEmbedding_fromOfGlobalSections {f : A →+* B} (hsurj : Function.Surjective f) {t : A}
    (ht : t ∈ 𝒜 1) (hft : f t = 1)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
      ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f) = ⊤) :
    Topology.IsEmbedding
      (fromOfGlobalSections 𝒜 ((Scheme.ΓSpecIso (.of B)).inv.hom.comp f) hf) := by
  refine Topology.IsInducing.isEmbedding ⟨le_antisymm (Scheme.Hom.continuous _).le_induced <|
    (le_generateFrom ?_).trans
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := B)).eq_generateFrom.ge⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := hsurj b
  -- Homogenize `a` without changing its image in `B`.
  obtain ⟨n, s, hs, hsa⟩ :=
    TauCeti.GradedAlgebra.exists_mem_grade_and_forall_map_eq_of_mem_one 𝒜 ht a
  refine ⟨basicOpen 𝒜 s, (basicOpen 𝒜 _).isOpen, Set.ext fun x ↦ ?_⟩
  have h := mem_fromOfGlobalSections_apply_iff 𝒜 f hf hs x
  rw [hsa f hft] at h
  -- Membership in either basic open set is, by definition, nonmembership in the prime ideal.
  exact not_congr h

end AlgebraicGeometry.Proj
