/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Perturbation
import TauCeti.Topology.Algebra.Group.DenseRange

/-!
# Rational descent along maps with dense power roots

For a continuous map of Tate rings preserving the plus rings, suppose that a unit maps
to a topologically nilpotent element and that elements with some `p ^ n`-th power in
the image are dense, with `p > 0`. We approximate a rational presentation by such
elements, including a small power of the unit among the numerators. A common exponent
preserves the valuation comparisons and the denominator condition.

## Main results

* `rationalSubset_image_pow` preserves a rational subset under a common positive power.
* `exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots` descends rational
  subsets.
* `isInducing_spaComap_of_dense_powerRoots` and `injective_spaComap_of_dense_powerRoots`
  give the corresponding topological conclusions.

This is the rational descent step of the PerfectoidSpaces roadmap, P2.8(iv).
The approximation follows the argument in `Spa.RationalSubset.DenseRange`.
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A finite family of elements with powers in the image admits lifts at one common exponent. -/
private theorem exists_common_power_lift (f : A →+* B) (p : ℕ) (D : Finset B)
    (hD : ∀ x ∈ D, ∃ n : ℕ, x ^ (p ^ n) ∈ Set.range f) :
    ∃ (N : ℕ) (lift : B → A), ∀ x ∈ D, f (lift x) = x ^ (p ^ N) := by
  classical
  have hex (x : B) : ∃ n : ℕ, x ∈ D → x ^ (p ^ n) ∈ Set.range f := by
    by_cases hx : x ∈ D
    · obtain ⟨n, hn⟩ := hD x hx
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose n hn using hex
  obtain ⟨N, hN⟩ := (D.image n).bddAbove
  have hlift (x : B) : ∃ a : A, x ∈ D → f a = x ^ (p ^ N) := by
    by_cases hx : x ∈ D
    · obtain ⟨a, ha⟩ := hn x hx
      have hle : n x ≤ N := hN (Finset.mem_image_of_mem n hx)
      refine ⟨a ^ (p ^ (N - n x)), fun _ ↦ ?_⟩
      rw [map_pow, ha, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose lift hl using hlift
  exact ⟨N, lift, hl⟩

variable [TopologicalSpace B]

open scoped Classical in
/-- Raising all entries of a rational presentation to the same positive power preserves it. -/
theorem rationalSubset_image_pow (Bplus : Subring B) (G : Finset B) (s : B)
    {m : ℕ} (hm : m ≠ 0) :
    rationalSubset Bplus (G.image (· ^ m)) (s ^ m) = rationalSubset Bplus G s := by
  classical
  ext v
  rw [mem_rationalSubset_iff, mem_rationalSubset_iff, vle_pow_zero_iff v s hm]
  refine and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  have cmp (x : B) : v.toValuativeRel.vle (x ^ m) (s ^ m) ↔ v.toValuativeRel.vle x s := by
    rw [← valuation_le_iff, ← valuation_le_iff, map_pow, map_pow]
    exact pow_le_pow_iff_left₀ zero_le zero_le hm
  constructor
  · exact fun h x hx ↦ (cmp x).mp (h _ (Finset.mem_image_of_mem _ hx))
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (cmp x).mpr (h x hx)

open scoped Classical in
/-- Lift the powered presentation with a specified unit among the numerators. -/
private theorem exists_power_presentation (f : A →+* B) {p : ℕ} (hp : 0 < p)
    (G : Finset B) (s : B) (hG : ∀ x ∈ G, ∃ n : ℕ, x ^ (p ^ n) ∈ Set.range f)
    (hs : ∃ n : ℕ, s ^ (p ^ n) ∈ Set.range f)
    {a : A} (ha : IsUnit a) (haG : f a ∈ G) (Bplus : Subring B) :
    ∃ (H : Finset A) (b : A), Ideal.span (H : Set A) = ⊤ ∧
      rationalSubset Bplus (H.image f) (f b) = rationalSubset Bplus G s := by
  classical
  obtain ⟨N, lift, hl⟩ := exists_common_power_lift f p (insert s G) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hs
    · exact hG x hx)
  let m := p ^ N
  let H := insert (a ^ m) (G.image lift)
  refine ⟨H, lift s, ?_, ?_⟩
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_insert_self _ _)) (ha.pow m)
  have himage : H.image f = G.image (· ^ m) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [map_pow]
        exact Finset.mem_image_of_mem _ haG
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [hl x (Finset.mem_insert_of_mem hx)]
        exact Finset.mem_image_of_mem _ hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨lift x, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem lift hx), hl x (Finset.mem_insert_of_mem hx)⟩
  rw [himage, hl s (Finset.mem_insert_self _ _)]
  exact rationalSubset_image_pow Bplus G s (pow_ne_zero N hp.ne')

variable [TopologicalSpace A] [IsTopologicalRing A] [IsTopologicalRing B]
  [IsTateRing A] [IsTateRing B]
  {f : A →+* B} (hf : Continuous f)
  {p : ℕ} (hp : 0 < p) (hd : Dense {x : B | ∃ n : ℕ, x ^ (p ^ n) ∈ Set.range f})
  {u : A} (hu : IsUnit u) (hn : IsTopologicallyNilpotent (f u))
  (Aplus : Subring A) (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, f a ∈ Bplus)

include hp hd hu hn in
/-- Each rational subset upstairs has a rational presentation downstairs under pullback. -/
theorem exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots
    {U : Set (spa Bplus)} (hU : U ∈ spaRationalFamily Bplus) :
    ∃ W ∈ spaRationalFamily Aplus, spaComap f hf Aplus Bplus hplus ⁻¹' W = U := by
  classical
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  obtain ⟨V, hV, hpert⟩ := exists_mem_nhds_forall_rationalSubset_eq_of_sub_mem Bplus
    (insert 0 T) (by simpa using hT) s
  obtain ⟨k, hk⟩ := hn.exists_pow_mem_of_mem_nhds hV
  let D := {x : B | ∃ n : ℕ, x ^ (p ^ n) ∈ Set.range f}
  let a : D := ⟨f (u ^ k), 0, u ^ k, by rw [pow_zero, pow_one]⟩
  have ha : a.val ∈ V := by simpa [a] using hk
  have hDense : DenseRange (Subtype.val : D → B) := hd.denseRange_subtypeVal
  obtain ⟨G, t, hG, hTG, hGT, ht⟩ := hDense.exists_finset_superset_forall_sub_mem
    hV (Finset.mem_insert_self 0 T) {a} (by simpa using ha) s
  have hroot (x : B) (hx : x ∈ G.image Subtype.val) :
      ∃ n : ℕ, x ^ (p ^ n) ∈ Set.range f := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  obtain ⟨H, b, hH, heq⟩ := exists_power_presentation f hp (G.image Subtype.val) t.val
    hroot t.property (hu.pow k) (Finset.mem_image_of_mem _ (hG (Finset.mem_singleton_self a))) Bplus
  refine ⟨_, mem_spaRationalFamily_iff.mpr ⟨H, b, (IsTateRing.isOpen_iff_eq_top _).mpr hH, rfl⟩, ?_⟩
  rw [spaComap_preimage_rationalSubset, heq, hpert _ _ (by simpa using hTG)
    (by simpa using hGT) ht, rationalSubset_insert_of_forall_vle Bplus T s 0
    fun v _ ↦ v.toValuativeRel.zero_vle s]

include hp hd hu hn in
/-- Rational descent makes the map of adic spectra inducing. -/
theorem isInducing_spaComap_of_dense_powerRoots :
    IsInducing (spaComap f hf Aplus Bplus hplus) := by
  refine ⟨le_antisymm (continuous_spaComap f hf Aplus Bplus hplus).le_induced ?_⟩
  rw [(isTopologicalBasis_spaRationalFamily Bplus).eq_generateFrom]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨W, hW, rfl⟩ :=
    exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots
      hf hp hd hu hn Aplus Bplus hplus hU
  exact isOpen_induced ((isTopologicalBasis_spaRationalFamily Aplus).isOpen hW)

include hp hd hu hn in
/-- The inducing map is injective since the source spectrum is T0. -/
theorem injective_spaComap_of_dense_powerRoots :
    Function.Injective (spaComap f hf Aplus Bplus hplus) :=
  (isInducing_spaComap_of_dense_powerRoots hf hp hd hu hn Aplus Bplus hplus).isEmbedding.injective

end TauCeti.ValuationSpectrum

end
