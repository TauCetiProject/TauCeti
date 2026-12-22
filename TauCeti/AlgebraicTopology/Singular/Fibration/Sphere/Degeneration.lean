/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.PermanentCycle

/-!
# Degeneration of the Serre spectral sequence over a sphere

Let `p : E ⟶ Sⁿ` be a map, and `F = p⁻¹(x₀)` its fibre over the pole. The Serre spectral sequence of
`p` over the CW structure of `Sⁿ` with one `0`-cell and one `n`-cell has the two columns `0` and
`n`, so its only differentials that can be nonzero are the transgressions
`dⁿ : Eⁿ_{n,q} ⟶ Eⁿ_{0,q+n-1}` (in the classical homological indexing). If the inclusion of `F` in
`E` is injective on homology, these vanish too, and the spectral sequence degenerates at the first
page (`TauCeti.TopCat.sphereSerreSpectralSequence_degeneratesAt_of_mono`), for coefficients in any
ring: the column `n` is `H_{q+n}(E, F)`, and all its classes come from `H_{q+n}(E)`. The vanishing
holds degree by degree: injectivity on `H_{q+n-1}` alone makes the transgression out of
`Eⁿ_{n,q}` vanish (`TauCeti.TopCat.sphereSerreSpectralSequence_page_d_eq_zero_of_mono`).

For the Hopf fibration `S³ ⟶ S²` the inclusion of the fibre `S¹` is zero on `H₁`, and the
transgression `d² : E²_{2,0} ⟶ E²_{0,1}` is an isomorphism
(`TauCeti.TopCat.isIso_hopfSerreSpectralSequence_page_three_d`).

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

open CategoryTheory Limits Set Metric

universe u

namespace TauCeti.TopCat

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1) {E : _root_.TopCat.{u}}
  (p : E ⟶ _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1)) (R : Type u) [Ring R]

/-- The inclusion in `E` of every stage of the filtration of `E` by the preimages of the skeleta of
`Sⁿ` is injective on `Hₘ` when the inclusion of the fibre over the pole is: each stage is empty,
that fibre, or `E`. -/
private lemma mono_singularHomologyFunctor_map_preimageSkeleton_sphere (m : ℕ)
    (hmono : Mono (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
      (ModuleCat.of R R)).map (p.fiberι (spherePolePoint h)))) (q : ℤ) :
    letI := sphereRelCWComplex h
    Mono (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
      (ModuleCat.of R R)).map (_root_.TopCat.ofHom (ContinuousMap.subtypeVal
        (preimageSkeleton (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p q)))) := by
  let _ := sphereRelCWComplex h
  let X := preimageSkeleton (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p q
  let i : _root_.TopCat.of X ⟶ E := _root_.TopCat.ofHom (ContinuousMap.subtypeVal _)
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)
  rcases lt_or_ge q 0 with hq | hq
  · have : IsEmpty X := isEmpty_coe_sort.2 (preimageSkeleton_sphereRelCWComplex_of_neg h p hq)
    exact (isZero_singularHomology_of_isEmpty (ModuleCat.of R R) (_root_.TopCat.of X) m).mono _
  rcases lt_or_ge q n with hqn | hqn
  · let e : _root_.TopCat.of X ≅ p.fiber (spherePolePoint h) := _root_.TopCat.isoOfHomeo
      (Homeomorph.setCongr (preimageSkeleton_sphereRelCWComplex_of_lt h p hq hqn))
    have hfac : i = e.hom ≫ p.fiberι (spherePolePoint h) := by
      ext x
      exact (p.fiberι_apply _ (e.hom x)).symm
    have : Mono (H.map (p.fiberι (spherePolePoint h))) := hmono
    have : Mono (H.map i) := by
      rw [hfac, H.map_comp]
      infer_instance
    exact this
  · let e : _root_.TopCat.of X ≅ E := _root_.TopCat.isoOfHomeo ((Homeomorph.setCongr
      (preimageSkeleton_sphereRelCWComplex_of_le h p hqn)).trans (Homeomorph.Set.univ E))
    -- The homeomorphism `e` of the full subspace with `E` is the inclusion, by definition.
    have hfac : i = e.hom := rfl
    have : Mono (H.map i) := by
      rw [hfac]
      infer_instance
    exact this

/-- **A differential over a sphere vanishes when the fibre injects in homology one degree below.**
Let `p` be a map to `Sⁿ` such that the inclusion of the fibre over the pole in the total space is
injective on homology in degree `m - 1` (nothing is asked for `m = 0`). Then on every page of the
Serre spectral sequence of `p`, the differential out of every position of total degree `m`, that is
`(a, q)` with `a + q = -m`, vanishes, for coefficients in any ring. The case of interest is that of
the transgression, which leaves the column `n`, that is `q = n - 1`. -/
theorem sphereSerreSpectralSequence_page_d_eq_zero_of_mono (r : ℤ) (hr : 2 ≤ r) (a q : ℤ) (m : ℕ)
    (hm : a + q = -m)
    (hmono : ∀ k : ℕ, k + 1 = m →
      Mono (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).map (p.fiberι (spherePolePoint h)))) :
    ((sphereSerreSpectralSequence h p R).page r).d (a, q) (a + r, q - r + 1) = 0 := by
  let _ := sphereRelCWComplex h
  refine filteredSpaceSpectralSequence_page_d_eq_zero_of_mono (ModuleCat.of R R)
    (monotone_preimageSkeleton (C := univ) p) r hr a q m hm fun k hk ↦ ?_
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)
  let P := TopPair.ofInclusion (monotone_preimageSkeleton (C := univ) p
    (Int.le_add_one le_rfl : q ≤ q + 1))
  let i : P.fst ⟶ E := _root_.TopCat.ofHom (ContinuousMap.subtypeVal _)
  -- The inclusion of the stage `q` in the stage `q + 1`, then in `E`, is its inclusion in `E`, by
  -- definition.
  have hfac : P.map ≫ i = _root_.TopCat.ofHom (ContinuousMap.subtypeVal _) := rfl
  have : Mono (H.map P.map ≫ H.map i) := by
    rw [← H.map_comp, hfac]
    exact mono_singularHomologyFunctor_map_preimageSkeleton_sphere h p R k (hmono k hk) q
  rw [← singularHomologyFunctor_obj_map]
  exact mono_of_mono (H.map P.map) (H.map i)

/-- **Degeneration over a sphere when the fibre injects in homology.** Let `p` be a map to `Sⁿ` such
that the inclusion of the fibre over the pole in the total space is injective on homology in every
degree. Then the Serre spectral sequence of `p` degenerates at the first page (numbered `2`), for
coefficients in any ring. -/
theorem sphereSerreSpectralSequence_degeneratesAt_of_mono
    (hmono : ∀ m : ℕ, Mono (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj
      (ModuleCat.of R R)).map (p.fiberι (spherePolePoint h)))) :
    (sphereSerreSpectralSequence h p R).DegeneratesAt 2 := by
  let _ := sphereRelCWComplex h
  let S := sphereSerreSpectralSequence h p R
  refine (S.degeneratesAt_iff 2).2 fun r hr pq pq' ↦ ?_
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  swap
  · exact HomologicalComplex.shape _ _ _ hrel
  obtain ⟨a, q⟩ := pq
  obtain rfl : pq' = (a + r, q - r + 1) := by
    rw [← hrel]
    exact Prod.ext rfl (by simp only [Prod.snd_add]; lia)
  -- The source vanishes when `a + q > 0`, that is in negative homological degree.
  rcases lt_or_ge 0 (a + q) with hpos | hle
  · exact S.page_d_eq_zero_of_le le_rfl (Or.inl
      (isZero_filteredSpaceSpectralSequence_page_two_X _
        (monotone_preimageSkeleton (C := univ) p) (a, q) hpos)) r hr
  obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hle
  exact sphereSerreSpectralSequence_page_d_eq_zero_of_mono h p R r hr a q m hm fun k _ ↦ hmono k

end TauCeti.TopCat
