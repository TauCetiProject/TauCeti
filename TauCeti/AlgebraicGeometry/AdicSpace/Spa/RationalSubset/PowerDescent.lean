/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Perturbation
import TauCeti.RingTheory.RingHom.Power

/-!
# Rational descent along maps with dense power roots

For a dense function into a Huber ring, `exists_subset_rationalSubset_image_eq_of_denseRange`
gives rational presentations containing a member of a family of finite sets whose images
can be made arbitrarily small.

Let `f : A →+* B` be a continuous homomorphism of Huber rings preserving the plus rings.
Suppose the elements of `B` with some positive power in the range of `f` are dense.

* `exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots` gives each rational
  subset upstairs as the preimage of a rational subset downstairs.
* `isInducing_spaComap_of_dense_powerRoots` shows that pullback on adic spectra is inducing.

## References

* P. Scholze, *Perfectoid Spaces*, Proposition 6.11(i), for rational descent along the map
  from an affinoid algebra to its completed perfection.
* The approximation argument is adapted from the original dense-image proof in
  `TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange`.
* `TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis` for the inducing criterion.
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

open scoped Classical in
/-- Suppose a function into a Huber ring has dense range and some member of a family of finite
sets maps into each neighbourhood of zero. Every rational presentation with open numerator ideal
has an equivalent presentation in the range whose numerators include the image of such a set. -/
theorem exists_subset_rationalSubset_image_eq_of_denseRange [IsHuberRing A] {R ι : Type*}
    {φ : R → A} (hφ : DenseRange φ) (S : ι → Finset R)
    (hS : ∀ V ∈ 𝓝 (0 : A), ∃ i, ∀ x ∈ S i, φ x ∈ V) (Aplus : Subring A)
    (T : Finset A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    ∃ (i : ι) (G : Finset R) (p : R), S i ⊆ G ∧
      rationalSubset Aplus (G.image φ) (φ p) = rationalSubset Aplus T s := by
  classical
  obtain ⟨V, hV, hpert⟩ :=
    exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem Aplus (insert 0 T)
      (by simpa using hT) s
  obtain ⟨i, hi⟩ := hS V hV
  obtain ⟨G, p, hG, hTG, hGT, hs⟩ :=
    hφ.exists_finset_superset_forall_sub_mem hV (Finset.mem_insert_self 0 T) (S i) hi s
  refine ⟨i, G, p, hG, ?_⟩
  rw [hpert (G.image φ) (φ p) (by simpa using hTG) (by simpa using hGT) hs,
    rationalSubset_insert_of_forall_vle Aplus T s 0 fun v _ ↦ v.toValuativeRel.zero_vle s]

variable [IsHuberRing A] {B : Type*} [CommRing B] [TopologicalSpace B]

open scoped Classical in
/-- Lift a presentation whose entries have positive powers in the range. If the numerators
include the image of a set spanning an open ideal, the lifted numerators can span an open ideal
even when the map has a kernel. -/
private theorem exists_power_presentation (f : A →+* B) (G : Finset B) (s : B)
    (hG : ∀ x ∈ G, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Set.range f)
    (hs : ∃ n : ℕ, 0 < n ∧ s ^ n ∈ Set.range f)
    (P : Finset A) (hP : IsOpen (Ideal.span (P : Set A) : Set A)) (hPG : P.image f ⊆ G)
    (Bplus : Subring B) :
    ∃ (H : Finset A) (b : A), IsOpen (Ideal.span (H : Set A) : Set A) ∧
      rationalSubset Bplus (H.image f) (f b) = rationalSubset Bplus G s := by
  classical
  obtain ⟨m, lift, hm, hl⟩ := RingHom.exists_common_power_lift f (insert s G)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨hs, hG⟩)
  -- Include the actual powers of P, since arbitrary lifts can differ by kernel elements.
  refine ⟨P.image (· ^ m) ∪ G.image lift, lift s, ?_, ?_⟩
  · rw [isOpen_iff_span_setOf_isTopologicallyNilpotent_le_radical] at hP ⊢
    refine hP.trans (Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr ?_))
    exact fun x hx ↦ ⟨m, Ideal.subset_span
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))⟩
  have h₁ : (P.image (· ^ m)).image f = (P.image f).image (· ^ m) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ map_pow f x m
  have h₂ : (G.image lift).image f = G.image (· ^ m) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx ↦ hl x (Finset.mem_insert_of_mem hx)
  rw [Finset.image_union, h₁, h₂, Finset.union_eq_right.mpr (Finset.image_subset_image hPG),
    hl s (Finset.mem_insert_self _ _)]
  exact rationalSubset_image_pow Bplus G s hm.ne'

variable [IsTopologicalRing B] [IsHuberRing B] {f : A →+* B} (hf : Continuous f)
  (hd : Dense {x : B | ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Set.range f})
  (Aplus : Subring A) (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, f a ∈ Bplus)

include hd in
/-- For a continuous map of Huber rings preserving the plus rings, if elements with some
positive power in the range are dense, every rational subset upstairs descends. -/
theorem exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots
    {U : Set (spa Bplus)} (hU : U ∈ spaRationalFamily Bplus) :
    ∃ W ∈ spaRationalFamily Aplus, spaComap f hf Aplus Bplus hplus ⁻¹' W = U := by
  classical
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  let D := {x : B | ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Set.range f}
  let g : A → D := fun x ↦ ⟨f x, 1, Nat.one_pos, x, (pow_one _).symm⟩
  let S := fun P : {P : Finset A // IsOpen (Ideal.span (P : Set A) : Set A)} ↦ P.val.image g
  have hS (V : Set B) (hV : V ∈ 𝓝 0) : ∃ i, ∀ x ∈ S i, x.val ∈ V := by
    obtain ⟨P, hPV, hP⟩ := exists_finset_subset_isOpen_span (V := f ⁻¹' V)
      (hf.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    exact ⟨⟨P, hP⟩, Finset.forall_mem_image.mpr fun _ hx ↦ hPV hx⟩
  obtain ⟨P, G, t, hPG, heq⟩ := exists_subset_rationalSubset_image_eq_of_denseRange
    hd.denseRange_subtypeVal S hS Bplus T hT s
  have hsub : P.val.image f ⊆ G.image Subtype.val := by
    rw [Finset.image_subset_iff]
    exact fun x hx ↦ Finset.mem_image_of_mem Subtype.val (hPG (Finset.mem_image_of_mem g hx))
  obtain ⟨H, b, hH, hpow⟩ := exists_power_presentation f (G.image Subtype.val) t.val
    (Finset.forall_mem_image.mpr fun x _ ↦ x.property) t.property P.val P.property hsub Bplus
  refine ⟨_, mem_spaRationalFamily_iff.mpr ⟨H, b, hH, rfl⟩, ?_⟩
  rw [spaComap_preimage_rationalSubset, hpow, heq]

include hd in
/-- A continuous map of Huber rings preserving the plus rings induces an inducing map of adic
spectra if the elements with some positive power in the range are dense. -/
theorem isInducing_spaComap_of_dense_powerRoots :
    IsInducing (spaComap f hf Aplus Bplus hplus) :=
  isInducing_spaComap_of_rational_preimage hf Aplus Bplus hplus fun _ hU ↦
    exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots hf hd Aplus Bplus
      hplus hU

end TauCeti.ValuationSpectrum

end
