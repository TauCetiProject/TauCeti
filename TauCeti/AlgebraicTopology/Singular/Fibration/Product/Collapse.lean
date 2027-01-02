/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Skeleton
import TauCeti.AlgebraicTopology.Cellular.Projective
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.ModuleCoefficients
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.PermanentCycle
import TauCeti.RingTheory.PrincipalIdealDomain.Basic

/-!
# The Serre spectral sequence of a product collapses

Let `B` and `F` be topological spaces, `C ⊆ B` a relative CW complex with skeleta `Xᵏ`, and `R` a
ring. The Serre spectral sequence of the first projection `p : B × F ⟶ B`
(`CartesianMonoidalCategory.fst B F`) with coefficients in `R` degenerates at the second page
(`TopCat.serreSpectralSequence_fst_degeneratesAt`). Nothing is assumed about the homology of
`F`: it need not be flat over `R`, so the classical relative second page `H_k(C,D; H_q(F; R))` need
not be a tensor product. This relative formula is background for the degeneration theorem.

* **The cross product.** Let `k` be a commutative ring and `S` a `k`-module. The homology
  `H_*(Xᵐ, Xᵐ⁻¹; k)` is free and concentrated in degree `m`, so by the relative Künneth theorem the
  relative cross product `H_m(Xᵐ, Xᵐ⁻¹; k) ⊗ H_q(F; S) ⟶ H_{m+q}(p⁻¹(Xᵐ), p⁻¹(Xᵐ⁻¹); k ⊗ S)` is an
  isomorphism
  (`TopCat.isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton`).
* **The collapse over a principal ideal domain.** The inclusion of cellular cycles into
  chains splits over a PID, hence remains injective after tensoring with the fibre homology.
  Cancelling this inclusion in the factorization of the connecting map gives the vanishing
  needed to lift classes and annihilate the higher differentials.
* **An arbitrary ring.** Over a general ring `R` the cellular cycles need not be a summand. But the
  last step only asks for the image of a map on homology with coefficients in `R` to be contained in
  that of another one, and this does not depend on the ring of scalars: relative homology commutes
  with restriction of scalars along `ℤ →+* R`
  (`CategoryTheory.Functor.relativeHomologyFunctorObjCompIso`). So the case
  `k = ℤ`, with `S` the abelian group `R`, suffices.

For an absolute CW complex over a commutative ring with flat fibre homology in degree `q`,
`TauCeti.AlgebraicTopology.Singular.Fibration.Product` computes the second page by tensoring with
that homology group. The spectral
sequences are indexed as in `TauCeti.filteredSpaceSpectralSequence`: the second page is the page
numbered `3`, and the classical position `(k, q)` is `(a, b) = (1 - q - 2k, k - 1)`.

## Main results

* `TopCat.serreSpectralSequence_fst_page_d_eq_zero`,
  `TopCat.serreSpectralSequence_fst_degeneratesAt`: the Serre spectral sequence of a
  product collapses from the second page on.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.1 (the homology spectral sequence, and the product of a CW complex with a
  space).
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

section CommRing

variable {k : Type u} [CommRing k] (S : ModuleCat.{u} k)

/-- The connecting map of a skeletal triple of the product is the connecting map of the
base tensored with fibre homology, transported through the cross products. Only the upper
pair needs to consist of consecutive stages. -/
lemma singularHomologyδ_preimageSkeleton_fst (a q : ℤ) (h : a ≤ q) (m b : ℕ) (hq : q = m) :
    (TopTriple.ofInclusions
      (monotone_preimageSkeleton (C := C) (fst B F) h)
      (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k ⊗ S) (m + b + 1) (m + b) =
    (@asIso _ _ _ _ _ (isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (C := C) F S
      (ModuleCat.of k k) q (q + 1) rfl (m + 1) b (m + b + 1) (by lia) (by lia))).inv ≫
    ((TopTriple.ofInclusions
      (monotone_preimageSkeleton (C := C) (𝟙 B) h)
      (monotone_preimageSkeleton (C := C) (𝟙 B) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k) (m + 1) m ▷ ((singularHomologyFunctor _ b).obj S).obj F) ≫
    singularHomologyCrossRelOfInclusion (ModuleCat.of k k) S
      (monotone_preimageSkeleton (C := C) (𝟙 B) h)
      (monotone_preimageSkeleton (C := C) (fst B F) h)
      (mem_preimageSkeleton_iff_mem_preimageSkeleton_id (fst B F) a)
      (mem_preimageSkeleton_iff_mem_preimageSkeleton_id (fst B F) q) m b (m + b) rfl := by
  refine (Iso.eq_inv_comp _).2 ?_
  exact (whiskerRight_singularHomologyδ_comp_singularHomologyCrossRelOfInclusion
    (ModuleCat.of k k) S _ _ _ _
    (mem_preimageSkeleton_iff_mem_preimageSkeleton_id (fst B F) a)
    (mem_preimageSkeleton_iff_mem_preimageSkeleton_id (fst B F) q)
    (mem_preimageSkeleton_iff_mem_preimageSkeleton_id (fst B F) (q + 1)) m b (m + b) rfl).symm

/-- With consecutive stages on both sides, the inverse cross products intertwine the
skeletal connecting maps. -/
lemma singularHomologyδ_preimageSkeleton_fst_comp_inv (q : ℤ) (m b : ℕ) (hq : q = m) :
    (TopTriple.ofInclusions
      (monotone_preimageSkeleton (C := C) (fst B F) (show q - 1 ≤ q by lia))
      (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k ⊗ S) (m + b + 1) (m + b) ≫
    (@asIso _ _ _ _ _ (isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (C := C) F S
      (ModuleCat.of k k) (q - 1) q (by lia) m b (m + b) hq rfl)).inv =
    (@asIso _ _ _ _ _ (isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (C := C) F S
      (ModuleCat.of k k) q (q + 1) rfl (m + 1) b (m + b + 1) (by lia) (by lia))).inv ≫
    ((TopTriple.ofInclusions
      (monotone_preimageSkeleton (C := C) (𝟙 B) (show q - 1 ≤ q by lia))
      (monotone_preimageSkeleton (C := C) (𝟙 B) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k) (m + 1) m ▷ ((singularHomologyFunctor _ b).obj S).obj F) := by
  exact (Iso.comp_inv_eq _).2 ((singularHomologyδ_preimageSkeleton_fst (C := C) F S
    (q - 1) q (by lia) m b hq).trans (Category.assoc _ _ _).symm)

section PrincipalIdealRing

variable [NoZeroDivisors k] [IsPrincipalIdealRing k]


/-- The key step of `singularHomologyMap_comp_singularHomologyδ_eq_zero`, for `q = c + 1`: through
the inverse of the cross product `H_{q+1}(X^{q+1}, X^q) ⊗ H_b(F) ≅ Hₙ(E_{q+1}, E_q)`, the classes
coming from `Hₙ(E_{q+1}, E_{q-1})` are killed by the connecting map of the triple
`(X^{q+1}, X^q, X⁻¹)` of the base tensored with `H_b(F)`. After the monomorphism
`H_q(X^q, X⁻¹) ⟶ H_q(X^q, X^{q-1})` tensored with `H_b(F)`, this connecting map becomes that of the
triple `(X^{q+1}, X^q, X^{q-1})`, which the cross product carries to the connecting map of
`(E_{q+1}, E_q, E_{q-1})`, and that one vanishes on the classes coming from `(E_{q+1}, E_{q-1})`. -/
private lemma singularHomologyMap_comp_inv_comp_whiskerRight_singularHomologyδ_eq_zero (q : ℤ)
    (c b : ℕ) (hc : q = c + 1) :
    TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show q - 1 ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) ≫
      (@asIso _ _ _ _ _ (isIso_singularHomologyCrossRelOfInclusion_preimageSkeleton (C := C) F S
      (ModuleCat.of k k)
        q (q + 1) rfl (c + 1 + 1) b (c + 1 + b + 1) (by lia) (by lia))).inv ≫
      ((TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (𝟙 B) (show (-1 : ℤ) ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (𝟙 B) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k) (c + 1 + 1) (c + 1) ▷
          ((singularHomologyFunctor _ b).obj S).obj F) = 0 := by
  have h₀ : (-1 : ℤ) ≤ q - 1 := by lia
  have h₁ : q - 1 ≤ q := by lia
  have h₂ : q ≤ q + 1 := by lia
  have hδ := TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter (ModuleCat.of k k)
    (monotone_preimageSkeleton (C := C) (𝟙 B) h₀) (monotone_preimageSkeleton (C := C) (𝟙 B) h₁)
    (monotone_preimageSkeleton (C := C) (𝟙 B) h₂) (c + 1 + 1) (c + 1)
  have : Mono (TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
      (monotone_preimageSkeleton (C := C) (𝟙 B) h₀)
      (monotone_preimageSkeleton (C := C) (𝟙 B) h₁))) (ModuleCat.of k k) (c + 1) ▷
        ((singularHomologyFunctor _ b).obj S).obj F) := by
    have ht : TopTriple.ofInclusions (monotone_preimageSkeleton (C := C) (𝟙 B) h₀)
        (monotone_preimageSkeleton (C := C) (𝟙 B) h₁) = skeletonBaseTriple C c := by
      unfold skeletonBaseTriple
      congr 1 <;> simp only [preimageSkeleton_def, _root_.TopCat.coe_id, preimage_id,
        show (q - 1 + 1).toNat = c + 1 by lia, show (q + 1).toNat = c + 1 + 1 by lia,
        show ((-1 : ℤ) + 1).toNat = 0 by decide]
    rw [ht, ← skeletonBasePairToSkeletonPair_succ]
    have := TauCeti.isSplitMono_singularHomologyMap_skeletonBasePairToSkeletonPair (C := C)
      (ModuleCat.of k k) (c + 1)
    let M := ((singularHomologyFunctor (ModuleCat.{u} k) b).obj S).obj F
    exact IsSplitMono.mono ((tensorRight M).map ((skeletonBasePair C (c + 1)).singularHomologyMap
      (skeletonBasePairToSkeletonPair C (c + 1)) (ModuleCat.of k k) (c + 1)))
  refine (cancel_mono (TopPair.singularHomologyMap (TopTriple.totalToOuter.app
    (TopTriple.ofInclusions (monotone_preimageSkeleton (C := C) (𝟙 B) h₀)
      (monotone_preimageSkeleton (C := C) (𝟙 B) h₁))) (ModuleCat.of k k) (c + 1) ▷
        ((singularHomologyFunctor _ b).obj S).obj F)).1 ?_
  -- The pairs are indexed through proofs of the inequalities, so the composites agree only up to
  -- unfolding and `rw` cannot rewrite inside them; the steps are composed as terms.
  refine Eq.trans ?_ zero_comp.symm
  have key := singularHomologyδ_preimageSkeleton_fst_comp_inv (C := C) F S q (c + 1) b hc
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) hδ)))))).trans ?_
  refine (congrArg (_ ≫ ·) key.symm).trans ?_
  exact (TopTriple.comp_singularHomologyδ_assoc _ _ _ _ _ _).trans zero_comp

/-- **First-page cycles of a product come from the bottom of the filtration.** For the first
projection `B × F ⟶ B` with skeletal stages `Eᵢ = p⁻¹(Xⁱ)`, `q = c + 1`, the classes of
`Hₙ(E_{q+1}, E_q)` coming from `Hₙ(E_{q+1}, E_{q-1})` lie in the kernel of the connecting map
`Hₙ(E_{q+1}, E_q) ⟶ Hₙ₋₁(E_q, E_{-1})` of the triple `(E_{q+1}, E_q, E_{-1})`, with coefficients
in `k ⊗ S`. The inclusion of cellular cycles into chains stays injective after
tensoring, allowing cancellation in the factorization of the connecting map. -/
private lemma singularHomologyMap_comp_singularHomologyδ_eq_zero (q : ℤ) (c b : ℕ)
    (hc : q = c + 1) :
    TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show q - 1 ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) ≫
      (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show (-1 : ℤ) ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))).singularHomologyδ
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) (c + 1 + b) = 0 := by
  rw [singularHomologyδ_preimageSkeleton_fst (C := C) F S (-1) q (by lia) (c + 1) b hc]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _)
      (singularHomologyMap_comp_inv_comp_whiskerRight_singularHomologyδ_eq_zero F S q c b hc)).trans
      zero_comp))

/-- **First-page cycles of a product come from the bottom of the filtration**, as an inclusion of
images: for `q = c + 1`, the classes of `Hₙ(E_{q+1}, E_q; k ⊗ S)` coming from
`Hₙ(E_{q+1}, E_{q-1}; k ⊗ S)` come from `Hₙ(E_{q+1}, E_{-1}; k ⊗ S)`. -/
private lemma range_singularHomologyMap_totalToOuter_le (q : ℤ) (c b : ℕ) (hc : q = c + 1) :
    LinearMap.range (TopPair.singularHomologyMap (TopTriple.totalToOuter.app (TopTriple.ofInclusions
        (monotone_preimageSkeleton (C := C) (fst B F) (show q - 1 ≤ q by lia))
        (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1)).hom ≤
      LinearMap.range (TopPair.singularHomologyMap (TopTriple.totalToOuter.app
        (TopTriple.ofInclusions
          (monotone_preimageSkeleton (C := C) (fst B F) (show (-1 : ℤ) ≤ q by lia))
          (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))))
        (ModuleCat.of k k ⊗ S) (c + 1 + b + 1)).hom := by
  have hex := (TopTriple.ofInclusions
    (monotone_preimageSkeleton (C := C) (fst B F) (show (-1 : ℤ) ≤ q by lia))
    (monotone_preimageSkeleton (C := C) (fst B F) (show q ≤ q + 1 by lia))
    ).singularHomology_exact_outer (ModuleCat.of k k ⊗ S) (c + 1 + b + 1) (c + 1 + b)
  rintro _ ⟨x, rfl⟩
  exact (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 hex (ConcreteCategory.congr_hom
    (singularHomologyMap_comp_singularHomologyδ_eq_zero (C := C) F S q c b hc) x)

end PrincipalIdealRing

end CommRing

variable {R : Type u} [Ring R]

variable (C) (R)

/-- **The Serre spectral sequence of a product collapses from the second page on.** For the first
projection `p : B × F ⟶ B`, a relative CW complex `C ⊆ B`, a space `F` and a ring `R`, every
differential of every page `r ≥ 3` (the second page and beyond, in the numbering of
`TauCeti.filteredSpaceSpectralSequence`) of the Serre spectral sequence of `p` vanishes. In the
classical indexing, `d_r = 0` for all `r ≥ 2`. Nothing is assumed about the homology of `F`. -/
theorem serreSpectralSequence_fst_page_d_eq_zero (r : ℤ) (hr : 3 ≤ r) (pq pq' : ℤ × ℤ) :
    ((serreSpectralSequence C (fst B F) R).page r).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  swap
  · exact ((serreSpectralSequence C (fst B F) R).page r).shape pq pq' hrel
  obtain ⟨p, q⟩ := pq
  obtain rfl : pq' = (p + r, q - r + 1) := by
    rw [← hrel]
    exact Prod.ext rfl (by simp only [Prod.snd_add]; lia)
  -- The source vanishes below the fibre degree `0`, the target below the column `0`.
  rcases le_or_gt 0 (p + 2 * q) with h | h
  · exact SpectralSequence.page_d_eq_zero_of_le _ le_rfl (Or.inl
      (isZero_serreSpectralSequence_page_two_X mem_serreFibrations_fst R C (p, q) h)) r (by lia)
  rcases le_or_gt (q - r + 1) (-2) with h' | h'
  · exact SpectralSequence.page_d_eq_zero_of_le _ le_rfl (Or.inr
      (isZero_serreSpectralSequence_page_two_X_of_snd_le_neg_two R C (p + r, q - r + 1) h')) r
      (by lia)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, q = c + 1 := ⟨(q - 1).toNat, by lia⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, p + q = -((c + 1 + b + 1 : ℕ) : ℤ) :=
    ⟨(-(p + q) - q - 1).toNat, by lia⟩
  refine filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_comp_eq_zero _ _ r hr p q (-1)
    (by lia) (c + 1 + b + 1) hb fun Z φ hφ ↦ ?_
  -- Over `ℤ`, with the abelian group `R` as coefficients, the first-page cycles at `(p, q)` lift
  -- to `(E_{q+1}, E_{-1})`; images on homology do not depend on the ring of scalars.
  have hle := RingHom.range_relativeHomologyMap_le_of_restrictScalars
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) (ModuleCat.of R R) (λ_ _)
    (c + 1 + b + 1) _ _
    (range_singularHomologyMap_totalToOuter_le (C := C) F _ q c b hc)
  ext x
  obtain ⟨z, hz⟩ := hle ⟨x, rfl⟩
  exact (congrArg φ.hom hz).symm.trans (ConcreteCategory.congr_hom hφ z)

/-- **The Serre spectral sequence of a product degenerates at the second page.** For the first
projection `p : B × F ⟶ B`, a relative CW complex `C ⊆ B`, a space `F` and a ring `R`, the Serre
spectral sequence of `p` degenerates at the page numbered `3`, the classical `E²` page. -/
theorem serreSpectralSequence_fst_degeneratesAt :
    (serreSpectralSequence C (fst B F) R).DegeneratesAt 3 :=
  ((serreSpectralSequence C (fst B F) R).degeneratesAt_iff 3).2
    fun r hr _ _ ↦ serreSpectralSequence_fst_page_d_eq_zero F C R r hr _ _

end TopCat
