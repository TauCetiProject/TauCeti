/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Homology
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative

/-!
# Cross products on skeletal pairs

For flat coefficients on the base, the relative cross product identifies the homology of
consecutive skeleta tensored with the homology of the fibre with the relative homology of
their products with that fibre.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex MonoidalCategory
  CartesianMonoidalCategory AlgebraicTopology

open TauCeti TauCeti.TopCat

namespace TopCat

variable {B : _root_.TopCat.{u}} [T2Space B] (F : _root_.TopCat.{u})
  {C D : Set B} [RelCWComplex C D]

/-- A point of `B × F` lies over the `b`-skeleton exactly when its first coordinate does. -/
lemma mem_preimageSkeleton_fst_iff (b : ℤ) (x : ↑(B ⊗ F)) :
    x ∈ preimageSkeleton C (fst B F) b ↔ fst B F x ∈ preimageSkeleton C (𝟙 B) b :=
  (mem_preimageSkeleton_iff _ _ _).trans (mem_preimageSkeleton_iff (C := C) (𝟙 B) b _).symm

section CommRing

variable {k : Type u} [CommRing k] (S : ModuleCat.{u} k)

variable (C) in
/-- The cross product of a consecutive skeletal pair with a space is an isomorphism in
total degree `m + q` for flat coefficients on the base. -/
theorem isIso_singularHomologyCrossRelOfInclusion_skeletonPair
    (M : ModuleCat.{u} k) [Module.Flat k M] (m q n : ℕ) (hn : m + q = n) :
    IsIso (singularHomologyCrossRelOfInclusion M S
      (preimage_mono (f := 𝟙 B) (skeletonLT_subset_skeletonLT_succ C m))
      (preimage_mono (f := fst B F) (skeletonLT_subset_skeletonLT_succ C m))
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) m q n hn) := by
  classical
  have hf : Module.Flat k (cellularChainGroup C M m : ModuleCat.{u} k) :=
    Module.Flat.of_linearEquiv (cellularChainGroupIso C M m ≪≫
      ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  exact isIso_singularHomologyCrossRelOfInclusion_of_isZero F M S _ _ _ _ m q n hn
    (ha := hf) fun p hp ↦ isZero_singularHomology_skeletonPair_of_ne C M hp

/-- For a flat base coefficient module `M`, the cross product is an isomorphism for
consecutive integer stages ending at `m ≥ 0`. -/
theorem isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton
    (M : ModuleCat.{u} k) [Module.Flat k M] (a b : ℤ) (hb : b = a + 1)
    (m q n : ℕ) (hm : b = m) (hn : m + q = n) :
    IsIso (singularHomologyCrossRelOfInclusion M S
      (monotone_preimageSkeleton (C := C) (𝟙 B) (by lia : a ≤ b))
      (monotone_preimageSkeleton (C := C) (fst B F) (by lia : a ≤ b))
      (mem_preimageSkeleton_fst_iff F a) (mem_preimageSkeleton_fst_iff F b) m q n hn) := by
  subst hb
  have ha : a = m - 1 := by lia
  have transport {s t : Set B} {s' t' : Set ↑(B ⊗ F)}
      (es : s = (𝟙 B) ⁻¹' (skeletonLT C m : Set B))
      (et : t = (𝟙 B) ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B))
      (es' : s' = fst B F ⁻¹' (skeletonLT C m : Set B))
      (et' : t' = fst B F ⁻¹' (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set B))
      (h : s ⊆ t) (h' : s' ⊆ t') (hs : ∀ x, x ∈ s' ↔ fst B F x ∈ s)
      (ht : ∀ x, x ∈ t' ↔ fst B F x ∈ t) :
      IsIso (singularHomologyCrossRelOfInclusion M S h h' hs ht m q n hn) := by
    subst s t s' t'
    exact isIso_singularHomologyCrossRelOfInclusion_skeletonPair F C S M m q n hn
  exact transport (preimageSkeleton_eq_preimage_skeletonLT (𝟙 B) m a ha)
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (𝟙 B) m a ha)
    (preimageSkeleton_eq_preimage_skeletonLT (fst B F) m a ha)
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (fst B F) m a ha) _ _ _ _

end CommRing

end TopCat
