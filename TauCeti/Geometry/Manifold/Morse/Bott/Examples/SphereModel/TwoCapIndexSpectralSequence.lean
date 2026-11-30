/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.SpectralSequence
public import TauCeti.Geometry.Manifold.Morse.Bott.HigherDifferential
public import TauCeti.Geometry.Manifold.Morse.Bott.IndexFiltration

/-!
# The index spectral sequence of the two-cap sphere model

The finite Bott model `TauCeti.BottChainData.twoCapSphere` of `z²` on the round sphere has the
equator `C`, of negative-normal rank `0`, and the two poles `N` and `S`, of rank `2`, and both
correspondences from the poles send their generator to the fundamental class `[C]`. Its pushforwards
strictly lower the rank, so its Bott complex is filtered by the rank
(`TauCeti.BottChainData.twoCapSphereIndexSpectralSequence`, an instance of
`TauCeti.BottChainData.indexSpectralSequence`). This file computes that spectral sequence page by
page. No component has rank `1`, so the trajectories from the poles to the equator, which lower the
rank by two, are seen by the second differential rather than the first.

The indexing is that of `CochainComplex.spectralSequence`: the first page is numbered `2`, and the
object at `(p, q)` lies in the band `Ioc q (q + 1)` of the rank and in total degree `-(p + q)`.
Below, `Eʳ_(s,t)` denotes the classical homological indexing, with `s` the rank, `s + t` the total
degree and `Eʳ` the page numbered `r + 1`, so that `(p, q)` is `(s, t) = (q + 1, -p - 2q - 1)`.

* **The first page** is `R²` at `(-3, 1)`, spanned by the poles, and `R` at `(0, -1)` and
  `(1, -1)`, spanned by `[C]` and the point class of the equator; it vanishes elsewhere
  (`TauCeti.BottChainData.isZero_twoCapSphereIndexSpectralSequence_page_two_X`). These are
  `E¹_(2,0) = R²`, `E¹_(0,1) = R` and `E¹_(0,0) = R`. They lie in the bands `1` and `-1`, two
  apart, so the first differential vanishes, and so does every other differential except the second
  differential out of the poles
  (`TauCeti.BottChainData.twoCapSphereIndexSpectralSequence_page_d_eq_zero`).
* **The second page** (numbered `3`) at the poles and at `(0, -1)` is identified with the chains
  on the poles and on the equator, through the representatives of
  `TauCeti.BottChainData.toSpectralSequencePageX`, which are faithful here: no component has
  rank `1` or `3` (`TauCeti.BottChainData.twoCapSphereIndexPolesPageThreeEquiv`,
  `TauCeti.BottChainData.twoCapSphereIndexEquatorPageThreeEquiv`).
* **The second differential** `d₂ : E²_(2,0) = R² → E²_(0,1) = R` is `(a, b) ↦ a + b`
  (`TauCeti.BottChainData.twoCapSphereIndexEquatorPageThreeEquiv_page_three_d`): by
  `TauCeti.BottChainData.page_d_toSpectralSequencePageX_homologyπ` it is read off the Bott
  differential `(a + b) [C]` of the chain `a N + b S`. It is onto, with kernel spanned by `N - S`.
  In the critical-value filtration the same map is the first differential
  (`TauCeti.BottChainData.twoCapSphereEquatorOneEquiv_page_two_d`).
* **`E³ = E^∞`.** From the page numbered `4` on, only `R` at `(-3, 1)`, the multiples of `N - S`,
  and `R` at `(1, -1)`, the point class of the equator, survive
  (`TauCeti.BottChainData.isZero_twoCapSphereIndexSpectralSequence_page_X`,
  `TauCeti.BottChainData.twoCapSphereIndexPolesPageEquiv`,
  `TauCeti.BottChainData.twoCapSphereIndexEquatorZeroPageEquiv`). By the convergence of the
  spectral sequence (`TauCeti.BottChainData.spectralSequencePageXIsoGraded`) these are the graded
  pieces of the homology of the Bott complex: `R` in total degrees `2` and `0` and zero in total
  degree `1`, as computed directly in
  `TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.Basic`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R]

open TwoCapSphereComponent

/-- The pushforwards of the two-cap model strictly lower the negative-normal rank. -/
theorem twoCapSphere_pushforward_eq_zero_of_rank_le (C D : TwoCapSphereComponent)
    (h : (twoCapSphere R).rank C ≤ (twoCapSphere R).rank D) :
    (twoCapSphere R).pushforward C D = 0 := by
  cases C <;> cases D <;> simp [twoCapSphere_pushforward_of_ne_equator] <;> simp_all

variable (R) in
/-- **The index spectral sequence of the two-cap model**: the spectral sequence of the filtration
of its Bott complex by the negative-normal rank (`TauCeti.BottChainData.indexSpectralSequence`). -/
noncomputable abbrev twoCapSphereIndexSpectralSequence :=
  (twoCapSphere R).indexSpectralSequence
    (S := fun C ↦ coordinateGrading R (TwoCapSphereComponent.dim C)) twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem twoCapSphere_pushforward_eq_zero_of_rank_le

/-- The rank of a component lies in the band `Ioc q (q + 1)` of the index filtration exactly when
it is `q + 1`. -/
private theorem natCast_mem_band_iff {m : ℕ} {q : ℤ} :
    (m : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ) ↔ (m : ℤ) = q + 1 := by
  rw [show (m : ℝ) = ((m : ℤ) : ℝ) by norm_cast, show (q : ℝ) = ((q + 1 : ℤ) : ℝ) - 1 by
    push_cast; ring, intCast_mem_Ioc_sub_one_iff]

/-- Components in the same band of the index filtration have the same rank. -/
private theorem rank_eq_of_mem_band (q : ℤ) (C D : TwoCapSphereComponent)
    (hC : ((twoCapSphere R).rank C : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ))
    (hD : ((twoCapSphere R).rank D : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ)) :
    ((twoCapSphere R).rank C : ℝ) = (twoCapSphere R).rank D := by
  rw [natCast_mem_band_iff] at hC hD
  exact_mod_cast hC.trans hD.symm

/-- The poles are the components of rank in `Ioc 0 2`. -/
theorem twoCapSphere_rank_mem_Ioc_zero_two_iff (D : TwoCapSphereComponent) :
    ((twoCapSphere R).rank D : ℝ) ∈ Ioc ((0 : ℤ) : ℝ) ((2 : ℤ) : ℝ) ↔ D ≠ equator := by
  cases D <;> norm_num

/-- The equator is the component of rank in `Ioc (-2) 0`. -/
theorem twoCapSphere_rank_mem_Ioc_neg_two_zero_iff (D : TwoCapSphereComponent) :
    ((twoCapSphere R).rank D : ℝ) ∈ Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ↔ D = equator := by
  cases D <;> norm_num

variable (R) in
/-- **The first page of the index spectral sequence of the two-cap model** at `(p, q)`, with
`p + q = -n`, is the module of chains of total degree `n` on the components of rank `q + 1`. -/
noncomputable def twoCapSphereIndexFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n) :
    ((twoCapSphereIndexSpectralSequence R).page 2).X pq ≅
      ((twoCapSphere R).complexOn (fun C ↦ ((twoCapSphere R).rank C : ℝ))
        ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
          twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
        twoCapSphere_pushforward_mem (Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ))).X n :=
  (twoCapSphere R).spectralSequenceFirstPageXIsoX _ _ twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (a := fun q : ℤ ↦ (q : ℝ)) Int.cast_mono twoCapSphere_boundary pq n
    hn (rank_eq_of_mem_band pq.2)

/-- **The first page of the index spectral sequence of the two-cap model vanishes off `(-3, 1)`,
`(0, -1)` and `(1, -1)`**, the positions of the poles, of `[C]` and of the point class of the
equator. -/
theorem isZero_twoCapSphereIndexSpectralSequence_page_two_X (pq : ℤ × ℤ) (h₁ : pq ≠ (-3, 1))
    (h₂ : pq ≠ (0, -1)) (h₃ : pq ≠ (1, -1)) :
    IsZero (((twoCapSphereIndexSpectralSequence R).page 2).X pq) := by
  refine IsZero.of_iso (isZero_chainComplexOn_X_coordinateGrading _ fun C hC i ↦ ?_)
    (twoCapSphereIndexFirstPageXIsoX R pq _ (neg_neg _).symm)
  rw [natCast_mem_band_iff] at hC
  obtain ⟨p, q⟩ := pq
  simp only [Prod.mk.injEq, ne_eq, twoCapSphere_rank] at h₁ h₂ h₃ hC ⊢
  cases C <;> fin_cases i <;> simp at hC ⊢ <;> omega

/-! ### The third page -/

/-- The poles form a band of a single value. -/
private theorem rank_eq_of_mem_Ioc_zero_two (C D : TwoCapSphereComponent)
    (hC : ((twoCapSphere R).rank C : ℝ) ∈ Ioc ((0 : ℤ) : ℝ) ((2 : ℤ) : ℝ))
    (hD : ((twoCapSphere R).rank D : ℝ) ∈ Ioc ((0 : ℤ) : ℝ) ((2 : ℤ) : ℝ)) :
    ((twoCapSphere R).rank C : ℝ) = (twoCapSphere R).rank D := by
  rw [twoCapSphere_rank_mem_Ioc_zero_two_iff] at hC hD
  cases C <;> cases D <;> simp_all

/-- The equator forms a band of a single value. -/
private theorem rank_eq_of_mem_Ioc_neg_two_zero (C D : TwoCapSphereComponent)
    (hC : ((twoCapSphere R).rank C : ℝ) ∈ Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ))
    (hD : ((twoCapSphere R).rank D : ℝ) ∈ Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ)) :
    ((twoCapSphere R).rank C : ℝ) = (twoCapSphere R).rank D := by
  rw [twoCapSphere_rank_mem_Ioc_neg_two_zero_iff] at hC hD
  rw [hC, hD]

variable (R) in
/-- The Bott complex of the band `Ioc 0 2` of the poles. -/
private noncomputable abbrev polesBand :=
  (twoCapSphere R).complexOn (fun C ↦ ((twoCapSphere R).rank C : ℝ))
    ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
      twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (Ioc ((0 : ℤ) : ℝ) ((2 : ℤ) : ℝ))

variable (R) in
/-- The Bott complex of the band `Ioc (-2) 0` of the equator. -/
private noncomputable abbrev equatorBand :=
  (twoCapSphere R).complexOn (fun C ↦ ((twoCapSphere R).rank C : ℝ))
    ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
      twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ))

variable (R) in
/-- The representatives of the third page at the poles, by the band `Ioc 0 2` of the poles. -/
private noncomputable abbrev polesRep :=
  (twoCapSphere R).toSpectralSequencePageX _
    ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
      twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (a := fun q : ℤ ↦ (q : ℝ)) Int.cast_mono 3 (by norm_num) (-3, 1) 0
    2 (by norm_num) (by norm_num) (-2) (by norm_num) 2 (by norm_num)

variable (R) in
/-- The representatives of the third page at `(0, -1)`, by the band `Ioc (-2) 0` of the equator. -/
private noncomputable abbrev equatorRep :=
  (twoCapSphere R).toSpectralSequencePageX _
    ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
      twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (a := fun q : ℤ ↦ (q : ℝ)) Int.cast_mono 3 (by norm_num) (0, -1)
    (-2) 0 (by norm_num) (by norm_num) (-1) (by norm_num) 1 (by norm_num)

/-- No component has rank in `Ioc 0 1` or `Ioc 2 3`, so the representatives at the poles are
faithful. -/
private theorem isIso_polesRep : IsIso (polesRep R) :=
  (twoCapSphere R).isIso_toSpectralSequencePageX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun C ↦ by cases C <;> norm_num) (fun C ↦ by cases C <;> norm_num)

/-- No component has rank in `Ioc (-2) (-1)` or `Ioc 0 1`, so the representatives at `(0, -1)` are
faithful. -/
private theorem isIso_equatorRep : IsIso (equatorRep R) :=
  (twoCapSphere R).isIso_toSpectralSequencePageX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun C ↦ by cases C <;> norm_num) (fun C ↦ by cases C <;> norm_num)

variable (R) in
/-- **The third page of the index spectral sequence of the two-cap model at the poles**, numbered
`3` as in `CochainComplex.spectralSequence`, is the module of chains of total degree `2` on the
poles: its elements are represented by the classes of the band `Ioc 0 2` of the poles
(`TauCeti.BottChainData.toSpectralSequencePageX`), and these representatives are faithful. -/
noncomputable def twoCapSphereIndexPolesPageThreeXIso :
    ((twoCapSphereIndexSpectralSequence R).page 3).X (-3, 1) ≅
      ((twoCapSphere R).complexOn (fun C ↦ ((twoCapSphere R).rank C : ℝ))
        ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
          twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
        twoCapSphere_pushforward_mem (Ioc ((0 : ℤ) : ℝ) ((2 : ℤ) : ℝ))).X 2 :=
  haveI := isIso_polesRep (R := R)
  (asIso (polesRep R)).symm ≪≫ (HomologicalComplex.XIsoHomologyOfDEqZero _ 2
    ((twoCapSphere R).complexOn_d_eq_zero _ _ _ _ twoCapSphere_boundary _
      rank_eq_of_mem_Ioc_zero_two _ _)
    ((twoCapSphere R).complexOn_d_eq_zero _ _ _ _ twoCapSphere_boundary _
      rank_eq_of_mem_Ioc_zero_two _ _)).symm

variable (R) in
/-- **The third page of the index spectral sequence of the two-cap model at `(0, -1)`** is the
module of chains of total degree `1` on the equator: its elements are represented by the classes
of the band `Ioc (-2) 0` of the equator, and these representatives are faithful. -/
noncomputable def twoCapSphereIndexEquatorPageThreeXIso :
    ((twoCapSphereIndexSpectralSequence R).page 3).X (0, -1) ≅
      ((twoCapSphere R).complexOn (fun C ↦ ((twoCapSphere R).rank C : ℝ))
        ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
          twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
        twoCapSphere_pushforward_mem (Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ))).X 1 :=
  haveI := isIso_equatorRep (R := R)
  (asIso (equatorRep R)).symm ≪≫ (HomologicalComplex.XIsoHomologyOfDEqZero _ 1
    ((twoCapSphere R).complexOn_d_eq_zero _ _ _ _ twoCapSphere_boundary _
      rank_eq_of_mem_Ioc_neg_two_zero _ _)
    ((twoCapSphere R).complexOn_d_eq_zero _ _ _ _ twoCapSphere_boundary _
      rank_eq_of_mem_Ioc_neg_two_zero _ _)).symm

variable (R) in
/-- **`E²_(2,0) = R²` for the index spectral sequence of the two-cap model**: the third page
(numbered `3`) at the poles, by the coefficients of `N` and `S`. -/
noncomputable def twoCapSphereIndexPolesPageThreeEquiv :
    ((twoCapSphereIndexSpectralSequence R).page 3).X (-3, 1) ≃ₗ[R] R × R :=
  (twoCapSphereIndexPolesPageThreeXIso R).toLinearEquiv ≪≫ₗ
    twoCapSpherePolesCoeffEquiv R _ _ twoCapSphere_rank_mem_Ioc_zero_two_iff

variable (R) in
/-- **`E²_(0,1) = R` for the index spectral sequence of the two-cap model**: the third page
(numbered `3`) at `(0, -1)`, by the coefficient of the fundamental class `[C]` of the equator. -/
noncomputable def twoCapSphereIndexEquatorPageThreeEquiv :
    ((twoCapSphereIndexSpectralSequence R).page 3).X (0, -1) ≃ₗ[R] R :=
  (twoCapSphereIndexEquatorPageThreeXIso R).toLinearEquiv ≪≫ₗ
    (twoCapSphere R).restrictTotalDegreeCoordinateEquiv _ _
      twoCapSphere_rank_mem_Ioc_neg_two_zero_iff 1 (by simp)

/-- The identification of the third page of the two-cap model at the poles with `R²` takes the
coefficients of `N` and `S` of the corresponding chain of the poles. -/
theorem twoCapSphereIndexPolesPageThreeEquiv_apply
    (x : ((twoCapSphereIndexSpectralSequence R).page 3).X (-3, 1)) :
    twoCapSphereIndexPolesPageThreeEquiv R x =
      (((twoCapSphereIndexPolesPageThreeXIso R).hom.hom x).val northPole 0,
        ((twoCapSphereIndexPolesPageThreeXIso R).hom.hom x).val southPole 0) :=
  -- the chains of the band are the terms of its complex only after unfolding `chainComplexOn`
  twoCapSpherePolesCoeffEquiv_apply _ _ twoCapSphere_rank_mem_Ioc_zero_two_iff
    ((twoCapSphereIndexPolesPageThreeXIso R).hom.hom x)

/-- The inverse of the identification of the third page of the two-cap model at the poles with
`R²` sends `(a, b)` to the element represented by the chain `a N + b S`. -/
theorem twoCapSphereIndexPolesPageThreeEquiv_symm_apply (r : R × R) :
    (twoCapSphereIndexPolesPageThreeEquiv R).symm r =
      (twoCapSphereIndexPolesPageThreeXIso R).inv.hom
        ((twoCapSpherePolesCoeffEquiv R _ _ twoCapSphere_rank_mem_Ioc_zero_two_iff).symm r) :=
  (rfl)

/-- The identification of the third page of the two-cap model at `(0, -1)` with `R` takes the
coefficient of `[C]` of the corresponding chain of the equator. -/
theorem twoCapSphereIndexEquatorPageThreeEquiv_apply
    (x : ((twoCapSphereIndexSpectralSequence R).page 3).X (0, -1)) :
    twoCapSphereIndexEquatorPageThreeEquiv R x =
      ((twoCapSphereIndexEquatorPageThreeXIso R).hom.hom x).val equator 1 :=
  -- `LinearEquiv.trans_apply` holds by definition, and the chains of the band are the terms of its
  -- complex only after unfolding `chainComplexOn`, which `rw` does not see through.
  (twoCapSphere R).restrictTotalDegreeCoordinateEquiv_apply _ _
    twoCapSphere_rank_mem_Ioc_neg_two_zero_iff 1 (by simp)
    ((twoCapSphereIndexEquatorPageThreeXIso R).hom.hom x)

/-- The inverse of the identification of the third page of the two-cap model at `(0, -1)` with `R`
sends `a` to the element represented by the chain `a [C]`. -/
theorem twoCapSphereIndexEquatorPageThreeEquiv_symm_apply (a : R) :
    (twoCapSphereIndexEquatorPageThreeEquiv R).symm a =
      (twoCapSphereIndexEquatorPageThreeXIso R).inv.hom
        (((twoCapSphere R).restrictTotalDegreeCoordinateEquiv _ _
          twoCapSphere_rank_mem_Ioc_neg_two_zero_iff 1 (by simp)).symm a) :=
  (rfl)

/-- The second differential of the two-cap model on the chain `c` of the poles representing an
element of the third page: it is represented by the part on the equator of the Bott differential of
`c`. -/
private theorem twoCapSphereIndexEquatorPageThreeXIso_hom_page_three_d
    (c : (polesBand R).X 2) :
    (((twoCapSphereIndexEquatorPageThreeXIso R).hom.hom
      (((twoCapSphereIndexSpectralSequence R).page 3).d (-3, 1) (0, -1)
        ((twoCapSphereIndexPolesPageThreeXIso R).inv.hom c))) :
        ((twoCapSphere R).restrict (fun C ↦ ((twoCapSphere R).rank C : ℝ) ∈
          Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ))
          ((twoCapSphere R).pushforward_comp_pushforward_eq_zero_of_ordConnected _
            ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
              twoCapSphere_pushforward_eq_zero_of_rank_le) _)).totalDegree
          (restrictGrading (fun C ↦ ((twoCapSphere R).rank C : ℝ) ∈
            Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ))
            fun C ↦ coordinateGrading R (TwoCapSphereComponent.dim C)) 1).val =
      restrictProj R (fun C ↦ ((twoCapSphere R).rank C : ℝ) ∈ Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ))
        ((twoCapSphere R).differential c.val) := by
  have := isIso_equatorRep (R := R)
  -- the cycle `z` of the poles with underlying chain `c`
  set z := ((polesBand R).iCyclesIso 2 _ rfl ((twoCapSphere R).complexOn_d_eq_zero _ _ _ _
    twoCapSphere_boundary _ rank_eq_of_mem_Ioc_zero_two _ _)).inv.hom c
  have hz : ((polesBand R).iCycles 2).hom z = c := by
    simp only [z, ← ModuleCat.comp_apply, iCyclesIso_inv_hom_id, ModuleCat.id_apply]
  -- the part of the Bott differential of `c` on the equator, as a chain of the equator
  obtain ⟨y, hy⟩ : ∃ y : (equatorBand R).X 1, y.val = restrictProj R
      (fun C ↦ ((twoCapSphere R).rank C : ℝ) ∈ Ioc ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ))
      ((twoCapSphere R).differential c.val) := by
    have hx := (twoCapSphere R).differential_mem_totalDegree twoCapSphere_boundary_mem
      twoCapSphere_pushforward_mem
      ((twoCapSphere R).restrict_totalDegree_le_totalDegree _ _ 2 c.property)
    refine ⟨⟨_, (mem_totalDegree_iff _ _).2 fun C ↦ restrictProj_apply_mem_restrictGrading
      (q := fun _ ↦ True) _ ?_ fun _ _ ↦ trivial⟩, rfl⟩
    rw [restrictGrading_of_pos (p := fun _ ↦ True) _ trivial]
    simpa using (mem_totalDegree_iff _ _).1 hx C
  -- the cycle `z'` of the equator with underlying chain `y`
  set z' := ((equatorBand R).iCyclesIso 1 _ rfl ((twoCapSphere R).complexOn_d_eq_zero _ _ _ _
    twoCapSphere_boundary _ rank_eq_of_mem_Ioc_neg_two_zero _ _)).inv.hom y
  have hz' : ((equatorBand R).iCycles 1).hom z' = y := by
    simp only [z', ← ModuleCat.comp_apply, iCyclesIso_inv_hom_id, ModuleCat.id_apply]
  have hd := (twoCapSphere R).page_d_toSpectralSequencePageX_homologyπ _
    ((twoCapSphere R).pushforward_eq_zero_of_natCast_rank_le
      twoCapSphere_pushforward_eq_zero_of_rank_le) twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (a := fun q : ℤ ↦ (q : ℝ)) Int.cast_mono 3 (by norm_num) (-3) 1 0
    (-1) (-2) 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-2) (-1)
    (by norm_num) (by norm_num) 2 1 (by norm_num) (by norm_num) z z' (by rw [hz', hz, hy])
  -- under the identifications of the third page with the chains, `c` is the class of `z`, and the
  -- class of `z'` is its underlying chain `y`
  simp only [twoCapSphereIndexPolesPageThreeXIso, twoCapSphereIndexEquatorPageThreeXIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, asIso_hom, asIso_inv,
    XIsoHomologyOfDEqZero_hom, XIsoHomologyOfDEqZero_inv, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  -- `hd` is stated through `ModuleCat.Hom.hom` and the representatives of
  -- `TauCeti.BottChainData.toSpectralSequencePageX`, the goal through the coercion of the concrete
  -- category and the abbreviations `polesRep` and `equatorRep`, which agree up to unfolding
  erw [hd]
  rw [← ModuleCat.comp_apply _ (inv _), IsIso.hom_inv_id, ModuleCat.id_apply,
    ← ModuleCat.comp_apply _ (Iso.inv _), isoHomologyπ_hom_inv_id, ModuleCat.id_apply, hz', hy]

/-- **The second differential of the index spectral sequence of the two-cap model**,
`d₂ : E²_(2,0) → E²_(0,1)`, is `(a, b) ↦ a + b` in the bases `(N, S)` and `[C]`: the element with
coefficients `(a, b)` is represented by the chain `a N + b S` of the band of the poles, whose Bott
differential is `(a + b) [C]`, both correspondences from the poles sending the generator to the
fundamental class `[C]` of the equator. -/
theorem twoCapSphereIndexEquatorPageThreeEquiv_page_three_d
    (x : ((twoCapSphereIndexSpectralSequence R).page 3).X (-3, 1)) :
    twoCapSphereIndexEquatorPageThreeEquiv R
        (((twoCapSphereIndexSpectralSequence R).page 3).d (-3, 1) (0, -1) x) =
      (twoCapSphereIndexPolesPageThreeEquiv R x).1 +
        (twoCapSphereIndexPolesPageThreeEquiv R x).2 := by
  obtain ⟨c, rfl⟩ : ∃ c, (twoCapSphereIndexPolesPageThreeXIso R).inv.hom c = x :=
    ⟨_, by rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]⟩
  have hc : (twoCapSphereIndexPolesPageThreeXIso R).hom.hom
      ((twoCapSphereIndexPolesPageThreeXIso R).inv.hom c) = c := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [twoCapSphereIndexEquatorPageThreeEquiv_apply, twoCapSphereIndexPolesPageThreeEquiv_apply,
    hc, twoCapSphereIndexEquatorPageThreeXIso_hom_page_three_d]
  simp only [restrictProj_apply, twoCapSphere_rank_mem_Ioc_neg_two_zero_iff, ite_true,
    differential_twoCapSphere_equator, Pi.single_eq_same]

/-- The second differential of the two-cap model vanishes exactly on the multiples of `N - S`. -/
theorem twoCapSphereIndexSpectralSequence_page_three_d_eq_zero_iff
    (x : ((twoCapSphereIndexSpectralSequence R).page 3).X (-3, 1)) :
    ((twoCapSphereIndexSpectralSequence R).page 3).d (-3, 1) (0, -1) x = 0 ↔
      (twoCapSphereIndexPolesPageThreeEquiv R x).1 +
        (twoCapSphereIndexPolesPageThreeEquiv R x).2 = 0 := by
  rw [← twoCapSphereIndexEquatorPageThreeEquiv_page_three_d]
  exact (LinearEquiv.map_eq_zero_iff _).symm

/-- The second differential of the two-cap model is onto: `[C]` bounds the north pole. -/
theorem twoCapSphereIndexSpectralSequence_page_three_d_surjective :
    Function.Surjective (((twoCapSphereIndexSpectralSequence R).page 3).d (-3, 1) (0, -1)) := by
  intro y
  refine ⟨(twoCapSphereIndexPolesPageThreeEquiv R).symm
    (twoCapSphereIndexEquatorPageThreeEquiv R y, 0),
    (twoCapSphereIndexEquatorPageThreeEquiv R).injective ?_⟩
  rw [twoCapSphereIndexEquatorPageThreeEquiv_page_three_d]
  simp

/-- **Every other differential of the index spectral sequence of the two-cap model vanishes.**
On every page `r ≥ 2` the differentials vanish, except the second differential from the poles
(page `3`, out of `(-3, 1)`): the first page lives in the bands `-1` and `1`, two apart. -/
theorem twoCapSphereIndexSpectralSequence_page_d_eq_zero (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ)
    (h : r ≠ 3 ∨ pq ≠ (-3, 1)) :
    ((twoCapSphereIndexSpectralSequence R).page r).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · simp only [ComplexShape.up'] at hrel
    have hq : pq'.2 = pq.2 + (1 - r) := by simp [← hrel]
    have hp : pq'.1 = pq.1 + r := by simp [← hrel]
    refine (twoCapSphereIndexSpectralSequence R).page_d_eq_zero_of_le le_rfl ?_ r hr
    obtain ⟨p, q⟩ := pq
    obtain ⟨p', q'⟩ := pq'
    simp only [ne_eq, Prod.mk.injEq] at h hp hq ⊢
    by_cases hs : (p = -3 ∧ q = 1) ∨ (p = 0 ∧ q = -1) ∨ (p = 1 ∧ q = -1)
    · refine Or.inr (isZero_twoCapSphereIndexSpectralSequence_page_two_X _ ?_ ?_ ?_) <;>
      · simp only [ne_eq, Prod.mk.injEq]
        omega
    · refine Or.inl (isZero_twoCapSphereIndexSpectralSequence_page_two_X _ ?_ ?_ ?_) <;>
      · simp only [ne_eq, Prod.mk.injEq]
        omega
  · exact HomologicalComplex.shape _ _ _ hrel

/-- **`E^∞` of the index spectral sequence of the two-cap model vanishes off `(-3, 1)` and
`(1, -1)`.** From the third differential on (page `4`), only the kernel of the second differential
at the poles and the point class of the equator survive: the class `[C]` at `(0, -1)` bounds. -/
theorem isZero_twoCapSphereIndexSpectralSequence_page_X (r : ℤ) (hr : 4 ≤ r) (pq : ℤ × ℤ)
    (h₁ : pq ≠ (-3, 1)) (h₂ : pq ≠ (1, -1)) :
    IsZero (((twoCapSphereIndexSpectralSequence R).page r).X pq) := by
  refine (twoCapSphereIndexSpectralSequence R).isZero_page_X_of_le (r := 4) (by norm_num) ?_ r hr
  by_cases h₃ : pq = (0, -1)
  · subst h₃
    -- `[C]` bounds the north pole, and nothing leaves `(0, -1)` on the third page
    have := (ModuleCat.epi_iff_surjective _).2
      (twoCapSphereIndexSpectralSequence_page_three_d_surjective (R := R))
    exact (twoCapSphereIndexSpectralSequence R).isZero_page_X_add_one_of_epi (r := 3)
      (by norm_num) (pq₀ := (-3, 1)) (pq₁ := (3, -3)) ((ComplexShape.up' _).prev_eq' (by norm_num))
      ((ComplexShape.up' _).next_eq' (by norm_num))
      (twoCapSphereIndexSpectralSequence_page_d_eq_zero 3 (by norm_num) _ _ (Or.inr (by simp)))
  · exact (twoCapSphereIndexSpectralSequence R).isZero_page_X_of_le le_rfl
      (isZero_twoCapSphereIndexSpectralSequence_page_two_X pq h₁ h₃ h₂) 4 (by norm_num)

/-! ### The limit page -/

private theorem two_le_three : (2 : ℤ) ≤ 3 := by norm_num

variable (R) in
/-- The coefficient of `N` of an element of the kernel of the second differential at the poles. -/
private noncomputable def twoCapSphereIndexKerCoeff :
    LinearMap.ker (((twoCapSphereIndexSpectralSequence R).page 3).d (-3, 1) (0, -1)).hom →ₗ[R] R :=
  LinearMap.fst R R R ∘ₗ (twoCapSphereIndexPolesPageThreeEquiv R).toLinearMap ∘ₗ
    Submodule.subtype _

private theorem twoCapSphereIndexKerCoeff_surjective :
    Function.Surjective (twoCapSphereIndexKerCoeff R) :=
  fun a ↦ ⟨⟨(twoCapSphereIndexPolesPageThreeEquiv R).symm (a, -a), LinearMap.mem_ker.2
    ((twoCapSphereIndexSpectralSequence_page_three_d_eq_zero_iff _).2 (by simp))⟩, by
      simp [twoCapSphereIndexKerCoeff]⟩

/-- The coefficient of `N` vanishes only at `0` on the kernel of the second differential, and
nothing enters the poles. -/
private theorem twoCapSphereIndexKerCoeff_eq_zero_iff
    (z : LinearMap.ker (((twoCapSphereIndexSpectralSequence R).page 3 two_le_three).d (-3, 1)
      (0, -1)).hom) :
    twoCapSphereIndexKerCoeff R z = 0 ↔
      (z : ((twoCapSphereIndexSpectralSequence R).page 3 two_le_three).X (-3, 1)) ∈
        LinearMap.range
          (((twoCapSphereIndexSpectralSequence R).page 3 two_le_three).d (-6, 3) (-3, 1)).hom := by
  have h₀ : ((twoCapSphereIndexSpectralSequence R).page 3).d (-6, 3) (-3, 1) = 0 :=
    twoCapSphereIndexSpectralSequence_page_d_eq_zero 3 (by norm_num) (-6, 3) (-3, 1)
      (Or.inr (by simp))
  rw [h₀, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot]
  have hz := (twoCapSphereIndexSpectralSequence_page_three_d_eq_zero_iff (R := R) z.val).1
    (LinearMap.mem_ker.1 z.property)
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [twoCapSphereIndexKerCoeff, h]⟩
  rw [twoCapSphereIndexKerCoeff, LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← (twoCapSphereIndexPolesPageThreeEquiv R).map_eq_zero_iff]
  simp only [LinearEquiv.coe_coe, Submodule.subtype_apply, LinearMap.fst_apply] at h
  exact Prod.ext h (by simpa [h] using hz)

variable (R) in
/-- **`E³_(2,0) = R` for the index spectral sequence of the two-cap model**: the page numbered `4`
at the poles is the kernel of the second differential, the multiples of `N - S`, identified with
`R` by the coefficient of `N`. -/
noncomputable def twoCapSphereIndexPolesPageFourEquiv :
    ((twoCapSphereIndexSpectralSequence R).page 4).X (-3, 1) ≃ₗ[R] R :=
  ((twoCapSphereIndexSpectralSequence R).iso 3 4 (-3, 1)).symm.toLinearEquiv ≪≫ₗ
    ((twoCapSphereIndexSpectralSequence R).page 3).homologyLinearEquivOfSurjective
      ((ComplexShape.up' _).next_eq' (by norm_num))
      ((ComplexShape.up' _).prev_eq' (by norm_num)) (twoCapSphereIndexKerCoeff R)
      twoCapSphereIndexKerCoeff_surjective twoCapSphereIndexKerCoeff_eq_zero_iff

/-- The identification of the page numbered `4` of the two-cap model at the poles with `R` sends
the class of an element of the kernel of the second differential to its coefficient of `N`. -/
@[simp]
theorem twoCapSphereIndexPolesPageFourEquiv_iso_hom
    (z : LinearMap.ker (((twoCapSphereIndexSpectralSequence R).page 3).d (-3, 1) (0, -1)).hom) :
    twoCapSphereIndexPolesPageFourEquiv R
        (((twoCapSphereIndexSpectralSequence R).iso 3 4 (-3, 1)).hom.hom
          (((twoCapSphereIndexSpectralSequence R).page 3).moduleCatKerHomologyClass
            ((ComplexShape.up' _).next_eq' (by norm_num)) z)) =
      (twoCapSphereIndexPolesPageThreeEquiv R z).1 := by
  simp [twoCapSphereIndexPolesPageFourEquiv, twoCapSphereIndexKerCoeff]

variable (R) in
/-- **The poles from the page numbered `4` on.** On every page `r ≥ 4` the object of the index
spectral sequence of the two-cap model at the poles is that of the page numbered `4`: the objects
next to it vanish. -/
noncomputable def twoCapSphereIndexPolesPageXIso (r : ℤ) (hr : 4 ≤ r) :
    ((twoCapSphereIndexSpectralSequence R).page r).X (-3, 1) ≅
      ((twoCapSphereIndexSpectralSequence R).page 4).X (-3, 1) :=
  ((twoCapSphereIndexSpectralSequence R).pageXIsoOfStabilises _ 4 (by norm_num)
    ((twoCapSphereIndexSpectralSequence R).stabilisesAt_of_forall_isZero (by norm_num)
      (fun _ _ pq' hpq' ↦ by
        refine isZero_twoCapSphereIndexSpectralSequence_page_X 4 le_rfl pq' ?_ ?_ <;>
        · rcases hpq' with h | h <;> rintro rfl <;> simp [ComplexShape.up'] at h <;> omega))
    r hr).symm

variable (R) in
/-- **`E^∞_(2,0) = R` for the index spectral sequence of the two-cap model**: on every page
`r ≥ 4` the object at the poles is the kernel of the second differential, `R`. With
`E^∞_(0,1) = 0` (`TauCeti.BottChainData.isZero_twoCapSphereIndexSpectralSequence_page_X`), these are
the graded pieces `H₂ = R` and `H₁ = 0` of the homology of the two-cap model. -/
noncomputable def twoCapSphereIndexPolesPageEquiv (r : ℤ) (hr : 4 ≤ r) :
    ((twoCapSphereIndexSpectralSequence R).page r).X (-3, 1) ≃ₗ[R] R :=
  (twoCapSphereIndexPolesPageXIso R r hr).toLinearEquiv ≪≫ₗ twoCapSphereIndexPolesPageFourEquiv R

/-- The identification of the two-cap model at the poles with `R` on the page `r ≥ 4` is that of
the page numbered `4`. -/
@[simp]
theorem twoCapSphereIndexPolesPageEquiv_apply (r : ℤ) (hr : 4 ≤ r)
    (x : ((twoCapSphereIndexSpectralSequence R).page r).X (-3, 1)) :
    twoCapSphereIndexPolesPageEquiv R r hr x =
      twoCapSphereIndexPolesPageFourEquiv R ((twoCapSphereIndexPolesPageXIso R r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the two-cap model at the poles with `R` on the page
`r ≥ 4` is that of the page numbered `4`. -/
theorem twoCapSphereIndexPolesPageEquiv_symm_apply (r : ℤ) (hr : 4 ≤ r) (a : R) :
    (twoCapSphereIndexPolesPageEquiv R r hr).symm a =
      (twoCapSphereIndexPolesPageXIso R r hr).inv.hom
        ((twoCapSphereIndexPolesPageFourEquiv R).symm a) :=
  (rfl)

variable (R) in
/-- **The point class of the equator from the first page on.** On every page `r ≥ 2` the object of
the index spectral sequence of the two-cap model at `(1, -1)` is that of the first page: the objects
next to it vanish. -/
noncomputable def twoCapSphereIndexEquatorZeroPageXIso (r : ℤ) (hr : 2 ≤ r) :
    ((twoCapSphereIndexSpectralSequence R).page r).X (1, -1) ≅
      ((twoCapSphereIndexSpectralSequence R).page 2).X (1, -1) :=
  ((twoCapSphereIndexSpectralSequence R).pageXIsoOfStabilises _ 2 le_rfl
    ((twoCapSphereIndexSpectralSequence R).stabilisesAt_of_forall_isZero le_rfl
      (fun _ _ pq' hpq' ↦ by
        refine isZero_twoCapSphereIndexSpectralSequence_page_two_X pq' ?_ ?_ ?_ <;>
        · rcases hpq' with h | h <;> rintro rfl <;> simp [ComplexShape.up'] at h <;> omega))
    r hr).symm

variable (R) in
/-- **`E^∞_(0,0) = R` for the index spectral sequence of the two-cap model**: on every page
`r ≥ 2` the object at `(1, -1)` is the first page, spanned by the point class of the equator. This
is the graded piece `H₀ = R` of the homology of the two-cap model. -/
noncomputable def twoCapSphereIndexEquatorZeroPageEquiv (r : ℤ) (hr : 2 ≤ r) :
    ((twoCapSphereIndexSpectralSequence R).page r).X (1, -1) ≃ₗ[R] R :=
  (twoCapSphereIndexEquatorZeroPageXIso R r hr).toLinearEquiv ≪≫ₗ
    (twoCapSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).toLinearEquiv ≪≫ₗ
    (twoCapSphere R).restrictTotalDegreeCoordinateEquiv _ _ (C := equator)
      (fun D ↦ by rw [natCast_mem_band_iff]; cases D <;> simp) 0 (by simp)

/-- The identification of the two-cap model at `(1, -1)` with `R` on the page `r ≥ 2` takes the
coefficient of the point class of the equator of the corresponding chain of the first page. -/
theorem twoCapSphereIndexEquatorZeroPageEquiv_apply (r : ℤ) (hr : 2 ≤ r)
    (x : ((twoCapSphereIndexSpectralSequence R).page r).X (1, -1)) :
    twoCapSphereIndexEquatorZeroPageEquiv R r hr x =
      ((twoCapSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).hom.hom
        ((twoCapSphereIndexEquatorZeroPageXIso R r hr).hom.hom x)).val equator 0 :=
  -- as for `twoCapSphereIndexEquatorPageThreeEquiv_apply`, the chains of the band are the terms of
  -- its complex only after unfolding `chainComplexOn`
  (twoCapSphere R).restrictTotalDegreeCoordinateEquiv_apply _ _ (C := equator)
    (fun D ↦ by rw [natCast_mem_band_iff]; cases D <;> simp) 0 (by simp) _

end BottChainData

end TauCeti
