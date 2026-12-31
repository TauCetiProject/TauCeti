/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Perturbation
import TauCeti.Algebra.Group.Hom.Powers

/-!
# Rational descent along maps with dense power roots

Let `f : A →+* B` be a continuous ring map preserving the plus rings, with `B` a Huber ring.
Suppose the elements of `B` with some positive power in the range of `f` are dense.

* `exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots` gives each rational
  subset upstairs as the preimage of a rational subset downstairs when `A` is a Huber ring.
* `isInducing_spaComap_of_dense_powerRoots` shows that pullback on adic spectra is inducing
  for any topology on `A`. An open set downstairs suffices in this case.

The approximation step is `exists_subset_rationalSubset_image_eq_of_denseRange` in
`Perturbation`. The dense-image case in `DenseRange` takes exponent one. See the Provenance
section of `DenseRange` for the correspondence with AINTLIB.

## References

* P. Scholze, *Perfectoid Spaces*, Proposition 6.11(i), for rational descent along the map
  from an affinoid algebra to its completed perfection.
* `TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis` for the inducing criterion.
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {f : A →+* B} (hf : Continuous f)
  (hd : Dense {x : B | ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Set.range f})
  (Aplus : Subring A) (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, f a ∈ Bplus)

include hd in
/-- Lift a rational presentation while retaining powers of a finite set with small image.
The radical inclusion records the effect of this extra set on the numerator ideal. -/
private theorem exists_power_presentation {ι : Type*} (S : ι → Finset A)
    (hS : ∀ V ∈ 𝓝 (0 : B), ∃ i, ∀ x ∈ S i, f x ∈ V)
    {U : Set (spa Bplus)} (hU : U ∈ spaRationalFamily Bplus) :
    ∃ (i : ι) (H : Finset A) (b : A),
      Ideal.span (S i : Set A) ≤ (Ideal.span (H : Set A)).radical ∧
      spaComap f hf Aplus Bplus hplus ⁻¹' (Subtype.val ⁻¹' rationalSubset Aplus H b) = U := by
  classical
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  let D := {x : B | ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Set.range f}
  let g : A → D := fun x ↦ ⟨f x, 1, Nat.one_pos, x, (pow_one _).symm⟩
  obtain ⟨i, F, t, hi, heq⟩ := exists_subset_rationalSubset_image_eq_of_denseRange
    hd.denseRange_subtypeVal (fun i ↦ (S i).image g) (by
      intro V hV
      obtain ⟨i, hi⟩ := hS V hV
      exact ⟨i, Finset.forall_mem_image.mpr fun _ hx ↦ hi _ hx⟩) Bplus T hT s
  let G := F.image Subtype.val
  have hG : ∀ x ∈ G, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Set.range f :=
    Finset.forall_mem_image.mpr fun (x : D) _ ↦ x.property
  have hsub : (S i).image f ⊆ G := by
    rw [Finset.image_subset_iff]
    exact fun x hx ↦ Finset.mem_image_of_mem Subtype.val (hi (Finset.mem_image_of_mem g hx))
  obtain ⟨m, lift, hm, hl⟩ := MonoidHom.exists_common_power_lift f (insert t.val G)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨t.property, hG⟩)
  -- Include the actual powers of the padding, since arbitrary lifts can differ by kernel elements.
  refine ⟨i, (S i).image (· ^ m) ∪ G.image lift, lift t.val, Ideal.span_le.mpr ?_, ?_⟩
  · exact fun x hx ↦ ⟨m, Ideal.subset_span
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))⟩
  have h₁ : ((S i).image (· ^ m)).image f = ((S i).image f).image (· ^ m) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ map_pow f x m
  have h₂ : (G.image lift).image f = G.image (· ^ m) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx ↦ hl x (Finset.mem_insert_of_mem hx)
  rw [spaComap_preimage_rationalSubset, Finset.image_union, h₁, h₂,
    Finset.union_eq_right.mpr (Finset.image_subset_image hsub),
    hl t.val (Finset.mem_insert_self _ _), rationalSubset_image_pow Bplus G t.val hm.ne']
  simp only [G, heq]

include hd in
/-- For a continuous map of Huber rings preserving the plus rings, if elements with some
positive power in the range are dense, every rational subset upstairs descends. -/
theorem exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots
    [IsTopologicalRing A] [IsHuberRing A] {U : Set (spa Bplus)} (hU : U ∈ spaRationalFamily Bplus) :
    ∃ W ∈ spaRationalFamily Aplus, spaComap f hf Aplus Bplus hplus ⁻¹' W = U := by
  let S := fun P : {P : Finset A // IsOpen (Ideal.span (P : Set A) : Set A)} ↦ P.val
  obtain ⟨P, H, b, hle, heq⟩ := exists_power_presentation hf hd Aplus Bplus hplus S (by
    intro V hV
    obtain ⟨P, hPV, hP⟩ := exists_finset_subset_isOpen_span (V := f ⁻¹' V)
      (hf.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    exact ⟨⟨P, hP⟩, fun _ hx ↦ hPV hx⟩) hU
  refine ⟨_, mem_spaRationalFamily_iff.mpr ⟨H, b, ?_, rfl⟩, heq⟩
  have hP := P.property
  rw [isOpen_iff_span_setOf_isTopologicallyNilpotent_le_radical] at hP ⊢
  exact hP.trans (Ideal.radical_le_radical_iff.mpr hle)

include hd in
/-- For a continuous ring map preserving the plus rings with Huber target, pullback on adic
spectra is inducing if elements with some positive power in the range are dense.
The source ring can have any topology. -/
theorem isInducing_spaComap_of_dense_powerRoots :
    IsInducing (spaComap f hf Aplus Bplus hplus) :=
  isInducing_spaComap_of_rational_preimage hf Aplus Bplus hplus fun _ hU ↦ by
    obtain ⟨_, H, b, -, heq⟩ := exists_power_presentation hf hd Aplus Bplus hplus
      (fun _ : Unit ↦ ∅) (fun _ _ ↦ ⟨(), by simp⟩) hU
    exact ⟨_, isOpen_val_preimage_rationalSubset Aplus H b, heq⟩

end TauCeti.ValuationSpectrum

end
