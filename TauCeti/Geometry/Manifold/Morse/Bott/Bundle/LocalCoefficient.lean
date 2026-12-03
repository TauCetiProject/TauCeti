/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.Bott.Bundle.SecondPage

/-!
# The index spectral sequence of a bundle with coefficients in the fibre homology

Let `π : Z → B` be a fibre bundle with `n`-dimensional closed fibres over a compact manifold `B`
carrying a Morse function `f` with an adapted Morse–Smale pseudo-gradient `X` and orientations `𝔬`
of its unstable manifolds. Parallel transport along paths in `B` acts on the homology of the
fibres, so the fibre homology in each degree `m` is a local coefficient system `L m` on `B`, with
`(L m)(b) = H_m(Z_b)`. On the fibre over a critical point `p`, the fibre homology is the graded
module `⨁ m, (L m)(p)`, and a base trajectory from `p` to `q` acts on it by the parallel transport
along the trajectory in each degree. Summed with the signs of the trajectories, these transports
are the components of the Morse boundaries with coefficients in the systems `L m`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap`), taken in every degree at once
(`TauCeti.IsAdaptedPseudoGradient.gradedTwistedMorseBoundaryMap`).

These are the data of `TauCeti.BottChainData.morseBundle` with zero fibre boundary, so the
pulled-back Bott complex built from them carries the index spectral sequence
(`TauCeti.IsAdaptedPseudoGradient.localCoefficientIndexSpectralSequence`). This file identifies
its first two pages with the Morse complexes of the base with coefficients in the systems `L m`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`), written in the cohomological grading
`C^{-l} = C_l`:

* the first page at `(p, q)`, in total degree `k` with `p + q = -k`, is the module of Morse
  chains of index `l = q + 1` of the base with coefficients in `L m`, `m = k - l`
  (`TauCeti.IsAdaptedPseudoGradient.localCoefficientIndexFirstPageXIso`), and the first
  differential is the Morse boundary with coefficients in `L m`
  (`TauCeti.IsAdaptedPseudoGradient.page_two_d_comp_localCoefficientIndexFirstPageXIso_hom`);
* the second page at `(p, q)` is the Morse homology of the base in degree `l` with coefficients
  in `L m` (`TauCeti.IsAdaptedPseudoGradient.localCoefficientIndexPageThreeXIso`): in the
  homological numbering, `E²_(l, m) = H_l(B; L_m)`.

Both rest on the identification of the chains of index `l` with coefficients in the fibre
homology of degree `m` with the families supported on the critical points of index `l` with values
in `L m` (`TauCeti.morseBundleChainsEquivTwistedMorseGrading`), and on the twisted relation of
the graded transports, which is the vanishing of the squares of the Morse boundaries with
coefficients in the systems `L m`
(`TauCeti.IsAdaptedPseudoGradient.sum_gradedTwistedMorseBoundaryMap_comp_eq_zero`).

That the endpoint pushforwards of the Bott complex of geometric chains of a pulled-back Bott
function induce these graded transports on the homology of the fibres, through the horizontal-lift
identification of its trajectory spaces, is not part of this file; neither is the comparison of
the Morse homology with local coefficients with singular homology with local coefficients.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `gradedTwistedMorseBoundaryMap`: the components of the Morse boundaries with coefficients in a
  family of local systems, acting in every degree of the direct sum.
* `localCoefficientIndexSpectralSequence`: the index spectral sequence of the pulled-back Bott
  data with these transports.
* `localCoefficientIndexFirstPageXIso`, `localCoefficientIndexPageThreeXIso`: its first and second
  pages as the Morse chains and the Morse homology of the base with local coefficients.

In the namespace `TauCeti`:

* `morseBundleChainsEquivTwistedMorseGrading`: the chains with coefficients in the fibre homology
  of a given degree as the Morse chains with coefficients in the local system of that degree.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.page_two_d_comp_localCoefficientIndexFirstPageXIso_hom`: the
  first differential is the Morse boundary with local coefficients.
* `homologyπ_comp_iso_hom_comp_localCoefficientIndexPageThreeXIso_hom`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the identification of the second page on classes.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5 (the second page of the Leray–Serre spectral sequence as the homology of the base with
  local coefficients in the homology of the fibre).
-/

public section

open CategoryTheory DirectSum
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

/-! ### Chains with coefficients in the fibre homology of one degree -/

section Chains

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

variable (L : ℤ → LocalCoefficientSystem.{u, v, w} R (TopCat.of M))

/-- **The chains with coefficients in the fibre homology of degree `m` are the Morse chains with
coefficients in `L m`.** On the fibre over each critical point `p` take the graded module
`⨁ m, (L m)(p)`, graded by its summands. The chains of index `l` with coefficients of degree `m`
(`TauCeti.morseBundleChains`), supported on the critical points of index `l` with values in the
summand of degree `m`, are the families supported on the critical points of index `l` with values
in `L m`, the term of cohomological degree `-l` of the Morse grading with coefficients in `L m`
(`TauCeti.twistedMorseGrading`). -/
noncomputable def morseBundleChainsEquivTwistedMorseGrading (l m : ℤ) :
    morseBundleChains (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
        (fun p ↦ summand R fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M))) l m ≃ₗ[R]
      twistedMorseGrading (E := E) f (L m) (-l) where
  toFun x := ⟨fun p ↦ x.val p m, mem_twistedMorseGrading_iff.2 fun p hp ↦ by
    rw [apply_eq_zero_of_mem_morseBundleChains x.property (by omega), DirectSum.zero_apply]⟩
  invFun c := ⟨fun p ↦ lof R ℤ (fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M))) m (c.val p),
    (mem_morseBundleChains_iff _ _).2 fun p ↦ by
      by_cases hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = l
      · simpa only [BottChainData.restrictGrading_of_pos, hp] using lof_mem_summand m _
      · simp only [BottChainData.restrictGrading_of_neg, hp, not_false_eq_true, Submodule.mem_bot,
          mem_twistedMorseGrading_iff.1 c.property p (by omega), map_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ add_apply _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ smul_apply _ _ _)
  left_inv x := Subtype.ext (funext fun p ↦ by
    by_cases hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = l
    · have hx := (mem_morseBundleChains_iff _ _).1 x.property p
      simp only [BottChainData.restrictGrading_of_pos, hp] at hx
      obtain ⟨a, ha⟩ := mem_summand.1 hx
      simp only [← ha, ← lof_eq_of R, lof_apply]
    · simp only [apply_eq_zero_of_mem_morseBundleChains x.property hp, DirectSum.zero_apply,
        map_zero])
  right_inv c := Subtype.ext (funext fun p ↦
    lof_apply (M := fun m ↦ ((L m).obj (FundamentalGroupoid.mk (p : M)) : Type w)) R m (c.val p))

variable {L}

/-- The identification of the chains takes the component of degree `m` of the value of a chain at
each critical point. -/
@[simp]
theorem coe_morseBundleChainsEquivTwistedMorseGrading_apply {l m : ℤ}
    (x : morseBundleChains (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
      (fun p ↦ summand R fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M))) l m)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    (morseBundleChainsEquivTwistedMorseGrading L l m x : (p : criticalPoints 𝓘(ℝ, E) f) →
      (L m).obj (FundamentalGroupoid.mk (p : M))) p = x.val p m :=
  (rfl)

/-- The inverse identification of the chains places the value of a family at each critical point
in the summand of degree `m`. -/
@[simp]
theorem coe_morseBundleChainsEquivTwistedMorseGrading_symm_apply {l m : ℤ}
    (c : twistedMorseGrading (E := E) f (L m) (-l)) (p : criticalPoints 𝓘(ℝ, E) f) :
    ((morseBundleChainsEquivTwistedMorseGrading L l m).symm c).val p =
      lof R ℤ (fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M))) m (c.val p) :=
  (rfl)

end Chains

namespace IsAdaptedPseudoGradient

/-! ### The graded transports -/

section Transport

variable (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X)
  (L : ℤ → LocalCoefficientSystem.{u, v, w} R (TopCat.of M))

/-- **The graded transport from `p` to `q`.** For a family of local systems `L m` on the base, the
map from `⨁ m, (L m)(p)` to `⨁ m, (L m)(q)` acting in each degree `m` by the component from `p`
to `q` of the Morse boundary with coefficients in `L m`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap`): when `ind p = ind q + 1`, the sum over
the trajectories from `p` to `q` of their signs times the parallel transports along them. For the
fibre homology of a bundle, `(L m)(b) = H_m(Z_b)`, it is the signed sum of the maps that parallel
transport along the base trajectories induces on the homology of the fibres. -/
noncomputable def gradedTwistedMorseBoundaryMap (p q : criticalPoints 𝓘(ℝ, E) f) :
    (⨁ m, (L m).obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      ⨁ m, (L m).obj (FundamentalGroupoid.mk (q : M)) :=
  lmap fun m ↦ hX.twistedMorseBoundaryMap 𝔬 (L m) p q

variable {hX 𝔬 L}

/-- The graded transport acts in each degree `m` by the component of the Morse boundary with
coefficients in `L m`. -/
@[simp]
theorem gradedTwistedMorseBoundaryMap_apply {p q : criticalPoints 𝓘(ℝ, E) f}
    (x : ⨁ m, (L m).obj (FundamentalGroupoid.mk (p : M))) (m : ℤ) :
    hX.gradedTwistedMorseBoundaryMap 𝔬 L p q x m = hX.twistedMorseBoundaryMap 𝔬 (L m) p q (x m) :=
  (rfl)

/-- The graded transport of an element of the summand of degree `m` is the component of the Morse
boundary with coefficients in `L m`, placed in the summand of degree `m`. -/
@[simp]
theorem gradedTwistedMorseBoundaryMap_lof {p q : criticalPoints 𝓘(ℝ, E) f} (m : ℤ)
    (a : (L m).obj (FundamentalGroupoid.mk (p : M))) :
    hX.gradedTwistedMorseBoundaryMap 𝔬 L p q
        (lof R ℤ (fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M))) m a) =
      lof R ℤ (fun m ↦ (L m).obj (FundamentalGroupoid.mk (q : M))) m
        (hX.twistedMorseBoundaryMap 𝔬 (L m) p q a) := by
  rw [gradedTwistedMorseBoundaryMap, lmap_lof]

/-- The graded transport vanishes unless the index drops by one. -/
@[simp]
theorem gradedTwistedMorseBoundaryMap_of_not_morseIndex_eq_add_one
    {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : ¬manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.gradedTwistedMorseBoundaryMap 𝔬 L p q = 0 :=
  LinearMap.ext fun x ↦ DFinsupp.ext fun m ↦ by
    simp [twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hpq]

/-- A nonzero graded transport lowers the index by one. -/
theorem manifoldMorseIndex_eq_add_one_of_gradedTwistedMorseBoundaryMap_ne_zero
    {p q : criticalPoints 𝓘(ℝ, E) f} (h : hX.gradedTwistedMorseBoundaryMap 𝔬 L p q ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 :=
  not_not.1 (mt gradedTwistedMorseBoundaryMap_of_not_morseIndex_eq_add_one h)

/-- The graded transport preserves the degree: it sends the summand of degree `m` into the summand
of degree `m`. -/
theorem gradedTwistedMorseBoundaryMap_mem_summand {p q : criticalPoints 𝓘(ℝ, E) f} {m : ℤ}
    {x : ⨁ m, (L m).obj (FundamentalGroupoid.mk (p : M))}
    (hx : x ∈ summand R (fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M))) m) :
    hX.gradedTwistedMorseBoundaryMap 𝔬 L p q x ∈
      summand R (fun m ↦ (L m).obj (FundamentalGroupoid.mk (q : M))) m := by
  obtain ⟨a, rfl⟩ := mem_summand.1 hx
  rw [← lof_eq_of R, gradedTwistedMorseBoundaryMap_lof]
  exact lof_mem_summand m _

/-- **The twisted relation of the graded transports.** When the Morse boundary with coefficients
in every system `L m` squares to zero, the sum over the critical points `q` of the composites of
the graded transports from `p` to `q` and from `q` to `r` vanishes. -/
theorem sum_gradedTwistedMorseBoundaryMap_comp_eq_zero [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hsq : ∀ m, hX.twistedMorseBoundary 𝔬 (L m) hf ∘ₗ hX.twistedMorseBoundary 𝔬 (L m) hf = 0)
    (p r : criticalPoints 𝓘(ℝ, E) f) :
    ∑ q, hX.gradedTwistedMorseBoundaryMap 𝔬 L q r ∘ₗ hX.gradedTwistedMorseBoundaryMap 𝔬 L p q =
      0 := by
  refine LinearMap.ext fun x ↦ DFinsupp.ext fun m ↦ ?_
  have h := LinearMap.congr_fun (finsum_twistedMorseBoundaryMap_comp_eq_zero hf (hsq m) p r) (x m)
  rw [finsum_eq_sum_of_fintype] at h
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.sum_apply,
    gradedTwistedMorseBoundaryMap_apply, DirectSum.zero_apply] using h

end Transport

/-! ### The first two pages -/

section Pages

variable (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X)
  (L : ℤ → LocalCoefficientSystem.{u, v, w} R (TopCat.of M))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] (hf : IsMorse 𝓘(ℝ, E) f)
  (hsq : ∀ m, hX.twistedMorseBoundary 𝔬 (L m) hf ∘ₗ hX.twistedMorseBoundary 𝔬 (L m) hf = 0)
  (n : ℕ)

/-- **The index spectral sequence of a bundle with coefficients in the fibre homology.** The
index spectral sequence (`TauCeti.BottChainData.morseBundleIndexSpectralSequence`) of the Bott
data of a Morse function pulled back to a bundle with `n`-dimensional fibres
(`TauCeti.BottChainData.morseBundle`), whose chains on the fibre over each critical point `p` are
the graded module `⨁ m, (L m)(p)` with zero boundary, and whose transports are the graded
transports `TauCeti.IsAdaptedPseudoGradient.gradedTwistedMorseBoundaryMap`. For the fibre homology,
`(L m)(b) = H_m(Z_b)`, these are the data the pulled-back Bott complex is expected to induce on
the homology of the critical fibres, once its endpoint pushforwards are identified with parallel
transport; that identification is not proved here. It is indexed as
`CochainComplex.spectralSequence`: the first page is numbered `2`, and the object at `(p, q)` lies
over the critical points of index `q + 1` in total degree `-(p + q)`. -/
noncomputable abbrev localCoefficientIndexSpectralSequence :=
  BottChainData.morseBundleIndexSpectralSequence
    (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p) n (fun _ ↦ 0)
    (fun _ ↦ LinearMap.zero_comp 0) (hX.gradedTwistedMorseBoundaryMap 𝔬 L)
    (fun _ _ ↦ manifoldMorseIndex_eq_add_one_of_gradedTwistedMorseBoundaryMap_ne_zero)
    (fun _ _ ↦ by rw [LinearMap.zero_comp, LinearMap.comp_zero])
    (sum_gradedTwistedMorseBoundaryMap_comp_eq_zero hf hsq)
    (S := fun p ↦ summand R fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M)))
    (fun _ _ _ _ ↦ by rw [LinearMap.zero_apply]; exact zero_mem _)
    (fun _ _ _ _ ↦ gradedTwistedMorseBoundaryMap_mem_summand)

/-- The base Morse complex with coefficients in the summands of degree `m` of the graded transports
(`TauCeti.morseBundleCoefficientComplex`), through which the pages are identified. -/
private noncomputable abbrev coefficientComplex (m : ℤ) :=
  morseBundleCoefficientComplex
    (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
    (fun p ↦ summand R fun m ↦ (L m).obj (FundamentalGroupoid.mk (p : M)))
    (hX.gradedTwistedMorseBoundaryMap 𝔬 L)
    (fun _ _ ↦ manifoldMorseIndex_eq_add_one_of_gradedTwistedMorseBoundaryMap_ne_zero)
    (fun _ _ _ _ ↦ gradedTwistedMorseBoundaryMap_mem_summand)
    (sum_gradedTwistedMorseBoundaryMap_comp_eq_zero hf hsq) m

/-- The term of degree `l` of the base Morse complex with coefficients in the summands of degree
`m` as the term of degree `-l` of the Morse complex with coefficients in `L m`. -/
private noncomputable def coefficientComplexXIso (l m : ℤ) :
    (coefficientComplex hX 𝔬 L hf hsq m).X l ≅ (hX.twistedMorseComplex 𝔬 (L m) hf (hsq m)).X (-l) :=
  ((morseBundleChainsEquivTwistedMorseGrading L l m).trans
    (twistedMorseComplexXEquiv hf (hsq m) (-l)).symm).toModuleIso

/-- The identification of the terms applies the identification of the chains followed by the
inverse of `TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexXEquiv`; this holds by the
definitions of `LinearEquiv.toModuleIso` and `LinearEquiv.trans`. -/
private theorem coefficientComplexXIso_hom_apply (l m : ℤ)
    (x : (coefficientComplex hX 𝔬 L hf hsq m).X l) :
    (coefficientComplexXIso hX 𝔬 L hf hsq l m).hom.hom x =
      (twistedMorseComplexXEquiv hf (hsq m) (-l)).symm
        (morseBundleChainsEquivTwistedMorseGrading L l m x) :=
  (rfl)

/-- Read through `TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexXEquiv`, the identification
of the terms takes the component of degree `m` of the value of a chain at each critical point. -/
private theorem twistedMorseComplexXEquiv_coefficientComplexXIso_hom_apply (l m : ℤ)
    (x : (coefficientComplex hX 𝔬 L hf hsq m).X l) (p : criticalPoints 𝓘(ℝ, E) f) :
    (twistedMorseComplexXEquiv hf (hsq m) (-l)
        ((coefficientComplexXIso hX 𝔬 L hf hsq l m).hom.hom x) :
          (p : criticalPoints 𝓘(ℝ, E) f) → (L m).obj (FundamentalGroupoid.mk (p : M))) p =
      x.val p m := by
  rw [coefficientComplexXIso_hom_apply, LinearEquiv.apply_symm_apply]
  exact coe_morseBundleChainsEquivTwistedMorseGrading_apply x p

/-- The identification of the terms commutes with the differentials. -/
private theorem coefficientComplex_d_comp_coefficientComplexXIso_hom {l l' : ℤ} (m : ℤ)
    (hl : l' + 1 = l) :
    (coefficientComplex hX 𝔬 L hf hsq m).d l l' ≫ (coefficientComplexXIso hX 𝔬 L hf hsq l' m).hom =
      (coefficientComplexXIso hX 𝔬 L hf hsq l m).hom ≫
        (hX.twistedMorseComplex 𝔬 (L m) hf (hsq m)).d (-l) (-l') := by
  subst hl
  ext x : 2
  refine (twistedMorseComplexXEquiv hf (hsq m) (-l')).injective (Subtype.ext (funext fun q ↦ ?_))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedMorseComplexXEquiv_d_of_add_one_eq hf (hsq m) (by ring)]
  simp only [twistedMorseBoundary_apply, finsum_eq_sum_of_fintype,
    morseBundleCoefficientComplex_d_apply, DirectSum.sum_apply, gradedTwistedMorseBoundaryMap_apply,
    twistedMorseComplexXEquiv_coefficientComplexXIso_hom_apply]

/-- **The first page as Morse chains with local coefficients.** The object of the first page
(numbered `2`) of the index spectral sequence with coefficients in the fibre homology at `(p, q)`,
in total degree `k` with `p + q = -k`, is the module of Morse chains of index `l = q + 1` of the
base with coefficients in `L m`, `m = k - l`: the term of cohomological degree `-l` of the Morse
complex with coefficients in `L m` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`). -/
noncomputable def localCoefficientIndexFirstPageXIso (pq : ℤ × ℤ) (k l m : ℤ)
    (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).page 2).X pq ≅
      (hX.twistedMorseComplex 𝔬 (L m) hf (hsq m)).X (-l) :=
  BottChainData.morseBundleIndexFirstPageXIso _ n _ _ _ _ _ _ _ _ (fun _ ↦ rfl) pq k l m hk hl hm ≪≫
    coefficientComplexXIso hX 𝔬 L hf hsq l m

/-- Read through `TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexXEquiv`, the identification
of the first page takes the component of degree `m` of the value at each critical point of the
chain given by the identification of the first page with the base Morse complex with coefficients
in the fibre chains (`TauCeti.BottChainData.morseBundleIndexFirstPageXIso`). -/
theorem twistedMorseComplexXEquiv_localCoefficientIndexFirstPageXIso_hom_apply (pq : ℤ × ℤ)
    (k l m : ℤ) (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k)
    (x : ((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).page 2).X pq)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    (twistedMorseComplexXEquiv hf (hsq m) (-l)
        ((hX.localCoefficientIndexFirstPageXIso 𝔬 L hf hsq n pq k l m hk hl hm).hom.hom x) :
          (p : criticalPoints 𝓘(ℝ, E) f) → (L m).obj (FundamentalGroupoid.mk (p : M))) p =
      ((BottChainData.morseBundleIndexFirstPageXIso _ n _ _ _ _ _ _ _ _ (fun _ ↦ rfl) pq k l m hk
        hl hm).hom.hom x).val p m := by
  rw [localCoefficientIndexFirstPageXIso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedMorseComplexXEquiv_coefficientComplexXIso_hom_apply]

/-- **The first differential is the Morse boundary with local coefficients.** Under the
identifications of the first page with the Morse chains with coefficients in `L m`
(`TauCeti.IsAdaptedPseudoGradient.localCoefficientIndexFirstPageXIso`), the differential of the
first page from `pq` to `pq' = pq + (2, -1)`, from index `l` to index `l' = l - 1`, is the
differential of the Morse complex with coefficients in `L m`, from cohomological degree `-l` to
`-l'`. -/
theorem page_two_d_comp_localCoefficientIndexFirstPageXIso_hom {pq pq' : ℤ × ℤ} {k k' l l' m : ℤ}
    (hp : pq'.1 = pq.1 + 2) (hq : pq.2 = pq'.2 + 1) (hk : pq.1 + pq.2 = -k)
    (hk' : pq'.1 + pq'.2 = -k') (hl : pq.2 + 1 = l) (hl' : pq'.2 + 1 = l') (hm : l + m = k)
    (hm' : l' + m = k') :
    ((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).page 2).d pq pq' ≫
        (hX.localCoefficientIndexFirstPageXIso 𝔬 L hf hsq n pq' k' l' m hk' hl' hm').hom =
      (hX.localCoefficientIndexFirstPageXIso 𝔬 L hf hsq n pq k l m hk hl hm).hom ≫
        (hX.twistedMorseComplex 𝔬 (L m) hf (hsq m)).d (-l) (-l') := by
  simp only [localCoefficientIndexFirstPageXIso, Iso.trans_hom]
  rw [← Category.assoc, BottChainData.page_two_d_comp_morseBundleIndexFirstPageXIso_hom _ n _ _ _ _
    _ _ _ _ (fun _ ↦ rfl) hp hq hk hk' hl hl' hm hm', Category.assoc, Category.assoc,
    coefficientComplex_d_comp_coefficientComplexXIso_hom hX 𝔬 L hf hsq m (by omega)]

/-- **The second page is the Morse homology of the base with local coefficients.** The object of
the second page (numbered `3`) of the index spectral sequence with coefficients in the fibre
homology at `(p, q)`, in total degree `k` with `p + q = -k`, is the Morse homology of the base in
degree `l = q + 1` with coefficients in `L m`, `m = k - l`: the cohomology in degree `-l` of the
Morse complex with coefficients in `L m`. In the homological numbering this is
`E²_(l, m) = H_l(B; L_m)`; for the fibre homology of a bundle, `L_m(b) = H_m(Z_b)`. -/
noncomputable def localCoefficientIndexPageThreeXIso (pq : ℤ × ℤ) (k l m : ℤ)
    (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).page 3).X pq ≅
      (hX.twistedMorseComplex 𝔬 (L m) hf (hsq m)).homology (-l) :=
  ((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).iso 2 3 pq).symm ≪≫
    HomologicalComplex.homologyIsoOfScMap _ _
      ((ComplexShape.up' _).prev_eq' (Prod.ext (by simp) (by simp)))
      ((ComplexShape.up' _).next_eq' (Prod.ext (by simp) (by simp; ring)))
      ((ComplexShape.up ℤ).prev_eq' (show -(l + 1) + 1 = -l by ring))
      ((ComplexShape.up ℤ).next_eq' (show -l + 1 = -(l - 1) by ring))
      (ShortComplex.isoMk
        (hX.localCoefficientIndexFirstPageXIso 𝔬 L hf hsq n (pq.1 - 2, pq.2 + 1) (k + 1) (l + 1) m
          (by dsimp; omega) (by dsimp; omega) (by omega))
        (hX.localCoefficientIndexFirstPageXIso 𝔬 L hf hsq n pq k l m hk hl hm)
        (hX.localCoefficientIndexFirstPageXIso 𝔬 L hf hsq n (pq.1 + 2, pq.2 - 1) (k - 1) (l - 1) m
          (by dsimp; omega) (by dsimp; omega) (by omega))
        (page_two_d_comp_localCoefficientIndexFirstPageXIso_hom hX 𝔬 L hf hsq n (by simp)
          (by simp) _ _ _ _ _ _).symm
        (page_two_d_comp_localCoefficientIndexFirstPageXIso_hom hX 𝔬 L hf hsq n (by simp)
          (by simp) _ _ _ _ _ _).symm).hom

/-- **The second page on classes.** The identification of the second page
(`TauCeti.IsAdaptedPseudoGradient.localCoefficientIndexPageThreeXIso`) sends the class of a cycle
`x` of the first page at `pq`, carried to the second page by `CategoryTheory.SpectralSequence.iso`,
to the class of the cycle of the Morse complex with coefficients in `L m` that corresponds to `x`
under the identification of the first page
(`TauCeti.IsAdaptedPseudoGradient.localCoefficientIndexFirstPageXIso`). -/
theorem homologyπ_comp_iso_hom_comp_localCoefficientIndexPageThreeXIso_hom (pq : ℤ × ℤ)
    (k l m : ℤ) (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).page 2).homologyπ pq ≫
      ((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).iso 2 3 pq).hom ≫
      (hX.localCoefficientIndexPageThreeXIso 𝔬 L hf hsq n pq k l m hk hl hm).hom =
      (hX.twistedMorseComplex 𝔬 (L m) hf (hsq m)).liftCycles
          (((hX.localCoefficientIndexSpectralSequence 𝔬 L hf hsq n).page 2).iCycles pq ≫
            (hX.localCoefficientIndexFirstPageXIso 𝔬 L hf hsq n pq k l m hk hl hm).hom)
          (-(l - 1)) ((ComplexShape.up ℤ).next_eq' (show -l + 1 = -(l - 1) by ring))
          (by
            rw [Category.assoc, ← page_two_d_comp_localCoefficientIndexFirstPageXIso_hom hX 𝔬 L hf
              hsq n (pq' := (pq.1 + 2, pq.2 - 1)) (k' := k - 1) rfl (by simp) hk (by simp; omega)
              hl (by simp; omega) hm (by omega),
              HomologicalComplex.iCycles_d_assoc, Limits.zero_comp]) ≫
        (hX.twistedMorseComplex 𝔬 (L m) hf (hsq m)).homologyπ (-l) := by
  -- `rw` rather than `simp`, which would unfold the spectral sequence into private proofs
  rw [localCoefficientIndexPageThreeXIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  exact HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom _ _ _ _ _ _ _

end Pages

end IsAdaptedPseudoGradient

end TauCeti
