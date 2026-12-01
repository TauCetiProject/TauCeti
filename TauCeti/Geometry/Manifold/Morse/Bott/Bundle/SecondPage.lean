/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Bundle.IndexFiltration
import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Geometry.Manifold.Morse.Bott.Product

/-!
# The second page of the index spectral sequence of a pulled-back Morse function

Let `π : Z → B` be a fibre bundle with `n`-dimensional fibres over a manifold carrying a Morse
function with critical points `ι` of indices `λ_C`, and let `TauCeti.BottChainData.morseBundle`
be the Bott data of the pullback: chains `N C` on the fibre over `C`, graded by `S C`, and
transports `T C D : N C → N D` along the base trajectories. Every transport lowers the index, so
the Bott complex is filtered by the index (`TauCeti.BottChainData.indexSpectralSequence`), and
its first page is `⊕_(λ_C = l) H_m(N C)` with first differential induced by the signed transports
(`TauCeti.Geometry.Manifold.Morse.Bott.Bundle.IndexFiltration`). This file computes the second
page when the fibre chains have zero boundary, as for chains given by the fibre homology itself.

* **The base Morse complex with coefficients in the fibre chains.** For each fibre degree `m`,
  the chains on the critical points of index `l` with coefficients in the fibre chains of degree
  `m` (`TauCeti.morseBundleChains`) form a chain complex under the twisted Morse differential
  `x ↦ (D ↦ ∑_C T C D (x C))` (`TauCeti.morseBundleCoefficientComplex`). When `N C = H_*(Z_C)`
  and `T C D` is the signed sum of the maps induced by parallel transport along the base
  trajectories, this is the Morse complex of the base with coefficients in the system
  `L_m(C) = H_m(Z_C)`.
* **The first page is this complex.** The first page at `(p, q)`, in total degree `k` with
  `p + q = -k`, is its term of degree `l = q + 1` with `m = k - l`
  (`TauCeti.BottChainData.morseBundleIndexFirstPageXIso`), and the first differential is its
  differential (`TauCeti.BottChainData.page_two_d_comp_morseBundleIndexFirstPageXIso_hom`). The
  identification multiplies the chains on `C` by the twist sign `TauCeti.morseProdTwistSign`,
  which removes the signs `(-1)^((λ_D + 1) n)` of the correspondences of the pulled-back data.
* **The second page is its homology**: `E²_(l, m) = H_l(B; L_m)`
  (`TauCeti.BottChainData.morseBundleIndexPageThreeXIso`), the second page being numbered `3`
  as in `CochainComplex.spectralSequence`.

For the point fibre, whose chains on every critical point are `R` in degree `0` and whose
transports are the multiplications by the trajectory counts `c C D`, the coefficient system is
`R` in fibre degree `0` and zero in every other degree. Then every row of fibre degree `m ≠ 0`
vanishes already on the first page
(`TauCeti.BottChainData.isZero_morsePointIndexSpectralSequence_page_two_X`), so every later
differential, which changes the fibre degree, vanishes
(`TauCeti.BottChainData.morsePointIndexSpectralSequence_page_d_eq_zero`), and in fibre degree `0`
the base Morse complex with coefficients is the Morse complex of the base
(`TauCeti.BottChainData.morseBundleCoefficientComplexPointIso`). Hence
`E^r_(l, 0) = E²_(l, 0) = H_l(B; R)` for every `r ≥ 2` in the homological numbering
(`TauCeti.BottChainData.morsePointIndexPageXIso`).

Identifying the transports of the Bott complex of geometric chains of a pulled-back Bott function
with the maps that parallel transport induces on the homology of the fibres, through the
horizontal-lift identification of its trajectory spaces, is not part of this file.

## Main definitions

* `TauCeti.morseBundleCoefficientComplex`: the base Morse complex with coefficients in the fibre
  chains of a given degree.
* `TauCeti.BottChainData.morseBundleIndexFirstPageXIso`: the first page as its terms.
* `TauCeti.BottChainData.morseBundleIndexPageThreeXIso`: the second page as its homology.
* `TauCeti.BottChainData.morsePointIndexPageXIso`: for the point fibre, every page from the
  second on as the Morse homology of the base.

## Main results

* `TauCeti.BottChainData.page_two_d_comp_morseBundleIndexFirstPageXIso_hom`: the first
  differential is the twisted Morse differential.
* `TauCeti.BottChainData.isZero_morsePointIndexSpectralSequence_page_two_X` and
  `TauCeti.BottChainData.morsePointIndexSpectralSequence_page_d_eq_zero`: for the point fibre the
  rows of nonzero fibre degree vanish and the spectral sequence collapses at the second page.

## Implementation notes

`CategoryTheory.SpectralSequence.pageThreeXIsoHomology` computes a second page along a line
`(-k - 2p, p)` with `p : ℕ` from a chain complex indexed by `ℕ`, provided the object at `p = -1`
vanishes. In the index filtration the critical points of index `l` sit at `q = l - 1`, so those of
index `0` occupy the point `q = -1`, which need not vanish; the identification here is therefore
built from an isomorphism of the short complexes around `(p, q)` with those of the base Morse
complex with coefficients, which is indexed by `ℤ`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5 (the second page of the Leray–Serre spectral sequence as the homology of the base with
  local coefficients in the homology of the fibre).
-/

public section

open CategoryTheory Limits Set

namespace TauCeti

variable {ι : Type*}

/-! ### The base Morse complex with coefficients in the fibre chains -/

section CoefficientComplex

variable {R : Type*} [Ring R] {N : ι → Type*} [∀ C, AddCommGroup (N C)]
  [∀ C, Module R (N C)] (rank : ι → ℕ) (S : ∀ C, ℤ → Submodule R (N C))

/-- **The chains of index `l` with coefficients of degree `m`**: the elements of `∏_C N C`
supported on the critical points `C` of index `λ_C = l`, with their `C`-component of degree `m` in
the fibre chains `N C`. -/
def morseBundleChains (l m : ℤ) : Submodule R (∀ C, N C) :=
  Submodule.pi Set.univ fun C ↦ BottChainData.restrictGrading (fun C ↦ (rank C : ℤ) = l) S C m

@[simp]
theorem mem_morseBundleChains_iff {l m : ℤ} {x : ∀ C, N C} :
    x ∈ morseBundleChains rank S l m ↔
      ∀ C, x C ∈ BottChainData.restrictGrading (fun C ↦ (rank C : ℤ) = l) S C m := by
  simp [morseBundleChains]

variable {rank S}

/-- A chain of index `l` vanishes on the critical points of index other than `l`. -/
theorem apply_eq_zero_of_mem_morseBundleChains {l m : ℤ} {x : ∀ C, N C}
    (hx : x ∈ morseBundleChains rank S l m) {C : ι} (hC : (rank C : ℤ) ≠ l) : x C = 0 :=
  BottChainData.eq_zero_of_mem_restrictGrading S ((mem_morseBundleChains_iff rank S).1 hx C) hC

variable [Fintype ι] {transport : ∀ C D, N C →ₗ[R] N D}
  (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1)
  (htS : ∀ C D j, ∀ x ∈ S C j, transport C D x ∈ S D j)
  (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0)

include htransport htS in
/-- The twisted Morse differential of chains with zero fibre boundary lowers the index by one and
keeps the fibre degree. -/
theorem morseBundleDifferential_zero_mem_morseBundleChains {l m : ℤ} {x : ∀ C, N C}
    (hx : x ∈ morseBundleChains rank S (l + 1) m) :
    morseBundleDifferential rank 0 transport x ∈ morseBundleChains rank S l m := by
  rw [mem_morseBundleChains_iff]
  intro D
  simp only [morseBundleDifferential_apply, Pi.zero_apply, LinearMap.zero_apply, smul_zero,
    add_zero]
  by_cases hD : (rank D : ℤ) = l
  · rw [BottChainData.restrictGrading_of_pos S hD]
    refine Submodule.sum_mem _ fun C _ ↦ ?_
    by_cases hC : (rank C : ℤ) = l + 1
    · exact htS C D m _ (by simpa [hC] using (mem_morseBundleChains_iff rank S).1 hx C)
    · rw [apply_eq_zero_of_mem_morseBundleChains hx hC, map_zero]
      exact zero_mem _
  · rw [BottChainData.restrictGrading_of_neg S hD, Submodule.mem_bot]
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    by_cases hT : transport C D = 0
    · rw [hT, LinearMap.zero_apply]
    · rw [apply_eq_zero_of_mem_morseBundleChains hx (by have := htransport C D hT; omega),
        map_zero]

variable (rank S transport) in
/-- **The base Morse complex with coefficients in the fibre chains of degree `m`.** Its term of
degree `l` is the module `morseBundleChains rank S l m` of chains on the critical points of index
`l` with coefficients in the fibre chains of degree `m`, and its differential is the twisted Morse
differential `x ↦ (D ↦ ∑_C T C D (x C))`, each base trajectory acting by transport. When the fibre
chains are the homology of the fibres `Z_C`, this is the Morse complex of the base with
coefficients in the system `L_m(C) = H_m(Z_C)`. -/
-- The body is exposed so that the terms of the complex compute to the modules of chains, on
-- which the identification of the second page below is built, as for
-- `TauCeti.BottChainData.chainComplex`.
@[expose] noncomputable def morseBundleCoefficientComplex (m : ℤ) : ChainComplex (ModuleCat R) ℤ :=
  ChainComplex.of (fun l ↦ ModuleCat.of R (morseBundleChains rank S l m))
    (fun l ↦ ModuleCat.ofHom ((morseBundleDifferential rank 0 transport).restrict fun _ hx ↦
      morseBundleDifferential_zero_mem_morseBundleChains htransport htS hx))
    (fun l ↦ by
      ext x : 2
      exact Subtype.ext (LinearMap.congr_fun
        (morseBundleDifferential_comp_morseBundleDifferential rank 0 transport
          (fun _ ↦ LinearMap.zero_comp 0) htransport (fun _ _ ↦ by simp) hcomp) x.val))

variable (rank S transport) in
/-- The term of degree `l` of the base Morse complex with coefficients in the fibre chains of
degree `m` is the module of chains of index `l` with coefficients of degree `m`. -/
@[simp]
theorem morseBundleCoefficientComplex_X (m l : ℤ) :
    (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).X l =
      ModuleCat.of R (morseBundleChains rank S l m) :=
  (rfl)

variable (rank S transport) in
/-- The differential of the base Morse complex with coefficients in the fibre chains is the twisted
Morse differential `x ↦ (D ↦ ∑_C T C D (x C))`. -/
@[simp]
theorem morseBundleCoefficientComplex_d_apply (m l : ℤ)
    (x : (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).X (l + 1))
    (D : ι) :
    (((morseBundleCoefficientComplex rank S transport htransport htS hcomp m).d (l + 1) l).hom
        x).val D =
      ∑ C, transport C D (x.val C) := by
  simp only [morseBundleCoefficientComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact (congrFun (LinearMap.coe_restrict_apply _ x) D).trans (by simp)

/-- The base Morse complex with coefficients in the fibre chains of degree `m` vanishes in degree
`l` when no critical point of index `l` has nonzero fibre chains of degree `m`. -/
theorem isZero_morseBundleCoefficientComplex_X {l m : ℤ}
    (h : ∀ C, (rank C : ℤ) = l → S C m = ⊥) :
    IsZero ((morseBundleCoefficientComplex rank S transport htransport htS hcomp m).X l) :=
  ModuleCat.isZero_of_forall_mem_eq_zero fun x hx ↦ funext fun C ↦ by
    by_cases hC : (rank C : ℤ) = l
    · simpa [hC, h C hC] using (mem_morseBundleChains_iff rank S).1 hx C
    · exact apply_eq_zero_of_mem_morseBundleChains hx hC

end CoefficientComplex

namespace BottChainData

/-! ### The second page -/

section SecondPage

variable [Fintype ι] {R : Type*} [Ring R] {N : ι → Type*} [∀ C, AddCommGroup (N C)]
  [∀ C, Module R (N C)] (rank : ι → ℕ) (n : ℕ) (boundary : ∀ C, N C →ₗ[R] N C)
  (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0) (transport : ∀ C D, N C →ₗ[R] N D)
  (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1)
  (hchain : ∀ C D, boundary D ∘ₗ transport C D = transport C D ∘ₗ boundary C)
  (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0)
  {S : ∀ C, ℤ → Submodule R (N C)}
  (hbS : ∀ C j, ∀ x ∈ S C j, boundary C x ∈ S C (j - 1))
  (htS : ∀ C D j, ∀ x ∈ S C j, transport C D x ∈ S D j)

/-- **The index spectral sequence of the Bott data of a pulled-back Morse function**
(`TauCeti.BottChainData.morseBundle`), in the indexing of `CochainComplex.spectralSequence`: the
first page is numbered `2`, and the object at `(p, q)` lies over the critical points of index
`q + 1` in total degree `-(p + q)`. -/
noncomputable abbrev morseBundleIndexSpectralSequence :=
  (morseBundle rank n boundary hboundary transport htransport hchain hcomp).indexSpectralSequence
    (boundary_morseBundle_mem hbS) (pushforward_morseBundle_mem htS)
    pushforward_morseBundle_eq_zero_of_rank_le

include htransport in
/-- On a chain supported on the critical points of index `l + 1`, the signed transports into the
critical points of index `l`, followed by the twist signs `TauCeti.morseProdTwistSign`, are the
transports of the twisted chain. -/
private theorem morseProdTwistSign_smul_ite_eq_sum (l : ℤ) (y : ∀ C, N C)
    (hy : ∀ C, (rank C : ℤ) ≠ l + 1 → y C = 0) (D : ι) :
    morseProdTwistSign rank n D • (if (rank D : ℤ) = l then
        ((rank D + 1 : ℤ) * n).negOnePow • ∑ C, transport C D (y C) else 0) =
      ∑ C, transport C D (morseProdTwistSign rank n C • y C) := by
  split_ifs with hD
  · rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [LinearMap.map_smul_of_tower]
    by_cases hT : transport C D = 0
    · simp [hT]
    · -- the twist signs of the two ends multiply to the sign of the correspondence
      rw [← morseProdTwistSign_mul_morseProdTwistSign rank n (htransport C D hT), ← mul_assoc,
        mul_comm (morseProdTwistSign rank n D), mul_assoc, Int.units_mul_self, mul_one]
  · rw [smul_zero]
    refine (Finset.sum_eq_zero fun C _ ↦ ?_).symm
    by_cases hT : transport C D = 0
    · simp [hT]
    · rw [hy C (by have := htransport C D hT; omega), smul_zero, map_zero]

variable (hB : ∀ C, boundary C = 0)

/-- **The first page as chains with coefficients in the fibre chains.** For fibre chains with
zero boundary, the object of the first page (numbered `2`) at `(p, q)`, in total degree `k` with
`p + q = -k`, is the module of chains on the critical points of index `l = q + 1` with
coefficients in the fibre chains of degree `m = k - l`, the term of degree `l` of the base Morse
complex with coefficients `TauCeti.morseBundleCoefficientComplex`. The identification is that of
`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX`, followed by the twist signs
`TauCeti.morseProdTwistSign` which remove the signs of the correspondences. -/
noncomputable def morseBundleIndexFirstPageXIso (pq : ℤ × ℤ) (k l m : ℤ) (hk : pq.1 + pq.2 = -k)
    (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain hcomp
      hbS htS).page 2).X pq ≅ (morseBundleCoefficientComplex rank S transport htransport htS hcomp
        m).X l :=
  (morseBundle rank n boundary hboundary transport htransport hchain
      hcomp).indexSpectralSequenceFirstPageXIsoX (boundary_morseBundle_mem hbS)
      (pushforward_morseBundle_mem htS) pushforward_morseBundle_eq_zero_of_rank_le
      (morseBundle_boundary_eq_zero hB) pq k hk ≪≫
    (LinearEquiv.ofSubmodules (LinearEquiv.piCongrRight fun C ↦
      DistribMulAction.toLinearEquiv R (N C) (morseProdTwistSign rank n C)) _ _ (by
        ext x
        rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_totalDegree_iff,
          mem_morseBundleChains_iff]
        refine forall_congr' fun C ↦ ?_
        simp only [restrict_rank, morseBundle_rank, LinearEquiv.piCongrRight_symm,
          LinearEquiv.coe_coe, LinearEquiv.piCongrRight_apply,
          DistribMulAction.toLinearEquiv_symm_apply]
        by_cases hC : (rank C : ℤ) = l
        · rw [restrictGrading_of_pos (p := fun C ↦ ((rank C : ℕ) : ℝ) ∈
              Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ)) S
              ((natCast_mem_Ioc_intCast_iff (K := ℝ) _ _).2 (by omega)),
            restrictGrading_of_pos (p := fun C ↦ (rank C : ℤ) = l) S hC,
            show k - (rank C : ℤ) = m by omega, Submodule.smul_mem_iff']
        · rw [restrictGrading_of_neg (p := fun C ↦ ((rank C : ℕ) : ℝ) ∈
              Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ)) S
              (mt (natCast_mem_Ioc_intCast_iff (K := ℝ) _ _).1 (by omega)),
            restrictGrading_of_neg (p := fun C ↦ (rank C : ℤ) = l) S hC, Submodule.mem_bot,
            Submodule.mem_bot, smul_eq_zero_iff_eq])).toModuleIso

/-- The identification of the first page with chains with coefficients multiplies the chain of
the band (`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX`) on each critical point `C`
by its twist sign `TauCeti.morseProdTwistSign`. -/
theorem morseBundleIndexFirstPageXIso_hom_apply (pq : ℤ × ℤ) (k l m : ℤ) (hk : pq.1 + pq.2 = -k)
    (hl : pq.2 + 1 = l) (hm : l + m = k)
    (x : ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain
      hcomp hbS htS).page 2).X pq) (C : ι) :
    ((morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB pq k l m hk hl hm).hom.hom x).val C =
      morseProdTwistSign rank n C •
        (((morseBundle rank n boundary hboundary transport htransport hchain
          hcomp).indexSpectralSequenceFirstPageXIsoX (boundary_morseBundle_mem hbS)
          (pushforward_morseBundle_mem htS) pushforward_morseBundle_eq_zero_of_rank_le
          (morseBundle_boundary_eq_zero hB) pq k hk).hom.hom x).val C :=
  (rfl)

/-- **The first differential is the twisted Morse differential.** Under the identifications of
the first page with chains with coefficients in the fibre chains
(`TauCeti.BottChainData.morseBundleIndexFirstPageXIso`), the differential of the first page from
`pq` to `pq' = pq + (2, -1)`, from index `l` to index `l' = l - 1`, is the differential of the base
Morse complex with coefficients `TauCeti.morseBundleCoefficientComplex`: the twist signs remove
the signs `(-1)^((λ_D + 1) n)` of
`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX_hom_page_two_d_morseBundle`. -/
theorem page_two_d_comp_morseBundleIndexFirstPageXIso_hom {pq pq' : ℤ × ℤ} {k k' l l' m : ℤ}
    (hp : pq'.1 = pq.1 + 2) (hq : pq.2 = pq'.2 + 1) (hk : pq.1 + pq.2 = -k)
    (hk' : pq'.1 + pq'.2 = -k') (hl : pq.2 + 1 = l) (hl' : pq'.2 + 1 = l') (hm : l + m = k)
    (hm' : l' + m = k') :
    ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain hcomp
        hbS htS).page 2).d pq pq' ≫
      (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB pq' k' l' m hk' hl' hm').hom =
      (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB pq k l m hk hl hm).hom ≫
        (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).d l l' := by
  obtain rfl : l = l' + 1 := by omega
  ext x : 2
  refine Subtype.ext (funext fun D ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [morseBundleIndexFirstPageXIso_hom_apply,
    indexSpectralSequenceFirstPageXIsoX_hom_page_two_d_morseBundle _ _ _ _ _ _ _ _ hbS htS hB hp
      hq hk hk', morseBundleCoefficientComplex_d_apply]
  simp only [morseBundleIndexFirstPageXIso_hom_apply, hl']
  refine morseProdTwistSign_smul_ite_eq_sum rank n transport htransport l' _ (fun C hC ↦ ?_) D
  exact apply_eq_zero_of_mem_restrict_totalDegree _ _ _ (Subtype.property _)
    (mt (natCast_mem_Ioc_intCast_iff (K := ℝ) _ _).1 (by rw [morseBundle_rank, hl]; exact hC))

/-- **The second page of the index spectral sequence of a pulled-back Morse function.** For fibre
chains with zero boundary, the object of the second page (numbered `3`) at `(p, q)`, in total
degree `k` with `p + q = -k`, is the homology in degree `l = q + 1` of the base Morse complex with
coefficients in the fibre chains of degree `m = k - l`
(`TauCeti.morseBundleCoefficientComplex`). In the homological indexing this is
`E²_(l, m) = H_l(B; L_m)`, the Morse homology of the base with coefficients in the fibre chains
of degree `m`, each base trajectory acting by transport. -/
noncomputable def morseBundleIndexPageThreeXIso (pq : ℤ × ℤ) (k l m : ℤ) (hk : pq.1 + pq.2 = -k)
    (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain hcomp
      hbS htS).page 3).X pq ≅
      (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).homology l :=
  ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain hcomp
      hbS htS).iso 2 3 pq).symm ≪≫
    ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain hcomp
      hbS htS).page 2).homologyIsoSc' (pq.1 - 2, pq.2 + 1) pq (pq.1 + 2, pq.2 - 1)
      ((ComplexShape.up' _).prev_eq' (Prod.ext (by simp) (by simp)))
      ((ComplexShape.up' _).next_eq' (Prod.ext (by simp) (by simp; ring))) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk
      (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB (pq.1 - 2, pq.2 + 1) (k + 1) (l + 1) m (by dsimp; omega) (by dsimp; omega)
        (by omega))
      (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB pq k l m hk hl hm)
      (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB (pq.1 + 2, pq.2 - 1) (k - 1) (l - 1) m (by dsimp; omega) (by dsimp; omega)
        (by omega))
      (page_two_d_comp_morseBundleIndexFirstPageXIso_hom rank n boundary hboundary transport
        htransport hchain hcomp hbS htS hB (by simp) (by simp) _ _ _ _ _ _).symm
      (page_two_d_comp_morseBundleIndexFirstPageXIso_hom rank n boundary hboundary transport
        htransport hchain hcomp hbS htS hB (by simp) (by simp) _ _ _ _ _ _).symm) ≪≫
    ((morseBundleCoefficientComplex rank S transport htransport htS hcomp m).homologyIsoSc'
      (l + 1) l (l - 1) (ChainComplex.prev ℤ l) (ChainComplex.next ℤ l)).symm

/-- A cycle of the first page at `pq`, read as a chain with coefficients, is a cycle of the base
Morse complex with coefficients: the first differential is its differential. -/
theorem iCycles_comp_morseBundleIndexFirstPageXIso_hom_comp_d (pq : ℤ × ℤ) (k l m : ℤ)
    (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k) :
    (((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain
        hcomp hbS htS).page 2).iCycles pq ≫
      (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB pq k l m hk hl hm).hom) ≫
      (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).d l (l - 1) = 0 := by
  rw [Category.assoc, ← page_two_d_comp_morseBundleIndexFirstPageXIso_hom rank n boundary
    hboundary transport htransport hchain hcomp hbS htS hB (pq' := (pq.1 + 2, pq.2 - 1))
    (k' := k - 1) rfl (by simp) hk (by simp; omega) hl (by simp; omega) hm (by omega),
    HomologicalComplex.iCycles_d_assoc, zero_comp]

/-- **The second page on classes.** The identification of the second page
(`TauCeti.BottChainData.morseBundleIndexPageThreeXIso`) sends the class of a cycle `x` of the
first page at `pq`, carried to the second page by `CategoryTheory.SpectralSequence.iso`, to the
homology class of the cycle of the base Morse complex with coefficients that corresponds to `x`
under the identification of the first page
(`TauCeti.BottChainData.morseBundleIndexFirstPageXIso`). -/
theorem homologyπ_comp_iso_hom_comp_morseBundleIndexPageThreeXIso_hom (pq : ℤ × ℤ)
    (k l m : ℤ) (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain hcomp
        hbS htS).page 2).homologyπ pq ≫
      ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain
        hcomp hbS htS).iso 2 3 pq).hom ≫
      (morseBundleIndexPageThreeXIso rank n boundary hboundary transport htransport hchain hcomp
        hbS htS hB pq k l m hk hl hm).hom =
      (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).liftCycles
          (((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain
            hcomp hbS htS).page 2).iCycles pq ≫
            (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain
              hcomp hbS htS hB pq k l m hk hl hm).hom) (l - 1) (ChainComplex.next ℤ l)
          (iCycles_comp_morseBundleIndexFirstPageXIso_hom_comp_d rank n boundary hboundary
            transport htransport hchain hcomp hbS htS hB pq k l m hk hl hm) ≫
        (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).homologyπ l := by
  -- `rw` rather than `simp`, which would unfold the spectral sequence into private proofs
  rw [morseBundleIndexPageThreeXIso, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc, ShortComplex.homologyMapIso_hom, Iso.symm_hom,
    HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality_assoc,
    HomologicalComplex.π_homologyIsoSc'_inv, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((morseBundleCoefficientComplex rank S transport htransport htS hcomp m).iCycles
    l)]
  simp [HomologicalComplex.liftCycles_i]

end SecondPage

/-! ### The point fibre -/

section PointFibre

variable [Fintype ι] {R : Type*} [CommRing R] (rank : ι → ℕ) {c : ι → ι → R}
  (hc : ∀ C D, c C D ≠ 0 → rank C = rank D + 1) (hcc : ∀ C D, ∑ E, c C E * c E D = 0)

omit [Fintype ι] in
include hc in
/-- The transports `c C D • id` of the point fibre lower the index by one where they are nonzero. -/
theorem rank_eq_add_one_of_smul_id_ne_zero (C D : ι) (h : c C D • (LinearMap.id : R →ₗ[R] R) ≠ 0) :
    rank C = rank D + 1 :=
  hc C D fun h' ↦ h (by rw [h', zero_smul])

omit [Fintype ι] in
/-- The transports `c C D • id` of the point fibre keep the degree `0` of its chains. -/
theorem smul_id_mem_pointGrading (c : ι → ι → R) (C D : ι) (j : ℤ) (x : R)
    (hx : x ∈ (if j = 0 then ⊤ else ⊥ : Submodule R R)) :
    (c C D • (LinearMap.id : R →ₗ[R] R)) x ∈ (if j = 0 then ⊤ else ⊥ : Submodule R R) := by
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  exact Submodule.smul_mem _ _ hx

include hcc in
/-- The transports `c C D • id` of the point fibre satisfy the twisted relation, since the
trajectory counts `c` satisfy `∂ ∘ ∂ = 0`. -/
theorem sum_smul_id_comp_smul_id_eq_zero (C D : ι) :
    ∑ E, (c E D • (LinearMap.id : R →ₗ[R] R)) ∘ₗ (c C E • LinearMap.id) = 0 := by
  ext
  simp [mul_comm (c _ D), hcc C D]

/-- **The index spectral sequence of a Morse function with point fibre**: the Bott data
`TauCeti.BottChainData.morseBundle` of the pullback of a Morse function to the bundle with point
fibres, whose chains on each critical point are `R` in degree `0` and whose transports are the
multiplications by the trajectory counts `c C D`. -/
noncomputable abbrev morsePointIndexSpectralSequence :=
  morseBundleIndexSpectralSequence rank 0 (fun _ ↦ (0 : R →ₗ[R] R))
    (fun _ ↦ LinearMap.zero_comp 0) (fun C D ↦ c C D • LinearMap.id)
    (rank_eq_add_one_of_smul_id_ne_zero rank hc)
    (fun _ _ ↦ by rw [LinearMap.zero_comp, LinearMap.comp_zero])
    (sum_smul_id_comp_smul_id_eq_zero hcc) (S := fun _ j ↦ if j = 0 then ⊤ else ⊥)
    (fun _ _ _ _ ↦ by rw [LinearMap.zero_apply]; exact zero_mem _)
    (smul_id_mem_pointGrading c)

/-- **The fibre rows of the point fibre vanish.** The first page of the index spectral sequence
with point fibre vanishes at `(p, q)` off the row of fibre degree `m = -(p + q) - (q + 1) = 0`: the
chains on each critical point sit in degree `0`. -/
theorem isZero_morsePointIndexSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h : pq.1 + 2 * pq.2 + 1 ≠ 0) :
    IsZero (((morsePointIndexSpectralSequence rank hc hcc).page 2).X pq) :=
  IsZero.of_iso (isZero_morseBundleCoefficientComplex_X _ _ _ fun _ _ ↦ by simp; omega)
    (morseBundleIndexFirstPageXIso rank 0 _ _ _ _ _ _ _ _ (fun _ ↦ rfl) pq (-(pq.1 + pq.2))
      (pq.2 + 1) (-(pq.1 + 2 * pq.2 + 1)) (by ring) rfl (by ring))

/-- **The spectral sequence of the point fibre collapses at the second page.** Every differential
of the page `r ≥ 3` of the index spectral sequence with point fibre vanishes: it changes the fibre
degree by `r - 2`, and only the row of fibre degree `0` is nonzero. -/
theorem morsePointIndexSpectralSequence_page_d_eq_zero (r : ℤ) (hr : 3 ≤ r) (pq pq' : ℤ × ℤ) :
    ((morsePointIndexSpectralSequence rank hc hcc).page r).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · simp only [ComplexShape.up'] at hrel
    have hp : pq'.1 = pq.1 + r := by simp [← hrel]
    have hq : pq'.2 = pq.2 + (1 - r) := by simp [← hrel]
    refine (morsePointIndexSpectralSequence rank hc hcc).page_d_eq_zero_of_le (r := 2) le_rfl ?_ r
      (by omega)
    by_cases h : pq.1 + 2 * pq.2 + 1 = 0
    · exact Or.inr (isZero_morsePointIndexSpectralSequence_page_two_X rank hc hcc pq' (by omega))
    · exact Or.inl (isZero_morsePointIndexSpectralSequence_page_two_X rank hc hcc pq h)
  · exact HomologicalComplex.shape _ _ _ hrel

include hc in
/-- The pushforwards of the Bott data of a Morse function respect the grading of its chains in
degree `0`, as `TauCeti.BottChainData.chainComplex` requires. -/
theorem ofMorse_pushforward_mem_pointGrading (C D : ι) (j : ℤ) (x : R)
    (hx : x ∈ (if j = 0 then ⊤ else ⊥ : Submodule R R)) :
    (ofMorse rank c hc hcc).pushforward C D x ∈
      (if j + bottDegreeShift (ofMorse rank c hc hcc).rank C D = 0 then ⊤ else ⊥ :
        Submodule R R) := by
  rw [ofMorse_pushforward]
  by_cases h : c C D = 0
  · simp [h]
  · rw [ofMorse_rank, bottDegreeShift_eq_zero_of_eq_add_one rank (hc C D h), add_zero]
    exact smul_id_mem_pointGrading c C D j x hx

/-- The boundaries of the Bott data of a Morse function vanish, so they respect any grading. -/
theorem ofMorse_boundary_mem_pointGrading (C : ι) (j : ℤ) (x : R)
    (_ : x ∈ (if j = 0 then ⊤ else ⊥ : Submodule R R)) :
    (ofMorse rank c hc hcc).boundary C x ∈ (if j - 1 = 0 then ⊤ else ⊥ : Submodule R R) := by
  rw [ofMorse_boundary, LinearMap.zero_apply]
  exact zero_mem _

/-- In fibre degree `0`, the chains of index `l` with coefficients in the point fibre are the
chains of total degree `l` of the Bott complex of the Morse function: both are the chains supported
on the critical points of index `l`. -/
theorem morseBundleChains_pointGrading_eq_totalDegree_ofMorse (l : ℤ) :
    morseBundleChains rank (fun _ j ↦ (if j = 0 then ⊤ else ⊥ : Submodule R R)) l 0 =
      (ofMorse rank c hc hcc).totalDegree (fun _ j ↦ if j = 0 then ⊤ else ⊥) l := by
  ext x
  rw [mem_morseBundleChains_iff, mem_totalDegree_ofMorse_iff]
  refine forall_congr' fun C ↦ ?_
  by_cases hC : (rank C : ℤ) = l <;> simp [hC]

/-- **The base Morse complex with coefficients in the point fibre is the Morse complex.** In fibre
degree `0`, the base Morse complex with coefficients in the point fibre
(`TauCeti.morseBundleCoefficientComplex`) is the Bott complex
`TauCeti.BottChainData.chainComplex` of the Morse function
(`TauCeti.BottChainData.ofMorse`), whose term of degree `l` consists of the chains on the
critical points of index `l` and whose differential is the Morse differential `x ↦ x ᵥ* c`. -/
noncomputable def morseBundleCoefficientComplexPointIso :
    morseBundleCoefficientComplex rank (fun _ j ↦ if j = 0 then ⊤ else ⊥)
        (fun C D ↦ c C D • (LinearMap.id : R →ₗ[R] R)) (rank_eq_add_one_of_smul_id_ne_zero rank hc)
        (smul_id_mem_pointGrading c) (sum_smul_id_comp_smul_id_eq_zero hcc) 0 ≅
      (ofMorse rank c hc hcc).chainComplex (ofMorse_boundary_mem_pointGrading rank hc hcc)
        (ofMorse_pushforward_mem_pointGrading rank hc hcc) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun l ↦ (LinearEquiv.ofEq _ _
      (morseBundleChains_pointGrading_eq_totalDegree_ofMorse rank hc hcc l)).toModuleIso)
    (by
      rintro i j (rfl : j + 1 = i)
      ext x : 2
      refine Subtype.ext (funext fun D ↦ ?_)
      have h₁ := congrFun (chainComplex_d_apply (ofMorse rank c hc hcc)
        (ofMorse_boundary_mem_pointGrading rank hc hcc)
        (ofMorse_pushforward_mem_pointGrading rank hc hcc) j (LinearEquiv.ofEq _ _
          (morseBundleChains_pointGrading_eq_totalDegree_ofMorse rank hc hcc (j + 1)) x)) D
      have h₂ := morseBundleCoefficientComplex_d_apply rank _ _ (rank_eq_add_one_of_smul_id_ne_zero
        rank hc) (smul_id_mem_pointGrading c) (sum_smul_id_comp_smul_id_eq_zero hcc) 0 j x D
      -- both sides are the values of the two differentials on the same chain
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      simp only [differential_ofMorse, Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum,
        Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, smul_eq_mul, LinearMap.smul_apply,
        LinearMap.id_apply, mul_comm]
      -- the chain `x` and its image under the identification `LinearEquiv.ofEq` are the same
      rfl)

/-- **The second page of the point fibre is the Morse homology of the base.** For the index
spectral sequence with point fibre, from the second page (numbered `3`) on, the object at `(p, q)`
in the row of fibre degree `p + 2 q + 1 = 0` is the homology in degree `l = q + 1` of the Morse
complex of the base (`TauCeti.BottChainData.ofMorse`): `E^r_(l, 0) = E²_(l, 0) = H_l(B)` for every
`r ≥ 2` in the homological numbering, while every other row vanishes
(`TauCeti.BottChainData.isZero_morsePointIndexSpectralSequence_page_two_X`). -/
noncomputable def morsePointIndexPageXIso (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) (l : ℤ)
    (hl : pq.2 + 1 = l) (h : pq.1 + 2 * pq.2 + 1 = 0) :
    ((morsePointIndexSpectralSequence rank hc hcc).page r).X pq ≅
      ((ofMorse rank c hc hcc).chainComplex (ofMorse_boundary_mem_pointGrading rank hc hcc)
        (ofMorse_pushforward_mem_pointGrading rank hc hcc)).homology l :=
  ((morsePointIndexSpectralSequence rank hc hcc).pageXIsoOfStabilises pq 3 (by norm_num)
      (((morsePointIndexSpectralSequence rank hc hcc).stabilisesAt_iff_forall_d_eq_zero pq 3).2
        fun r' hr' pq' ↦
          ⟨morsePointIndexSpectralSequence_page_d_eq_zero rank hc hcc r' hr' pq pq',
            morsePointIndexSpectralSequence_page_d_eq_zero rank hc hcc r' hr' pq' pq⟩) r hr).symm ≪≫
    morseBundleIndexPageThreeXIso rank 0 _ _ _ _ _ _ _ _ (fun _ ↦ rfl) pq (-(pq.1 + pq.2)) l 0
      (by ring) hl (by omega) ≪≫
    HomologicalComplex.homologyMapIso (morseBundleCoefficientComplexPointIso rank hc hcc) l

end PointFibre

end BottChainData

end TauCeti
