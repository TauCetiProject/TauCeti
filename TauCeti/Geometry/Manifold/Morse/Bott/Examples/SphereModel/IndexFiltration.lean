/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.SpectralSequence
public import TauCeti.Geometry.Manifold.Morse.Bott.IndexFiltration

/-!
# The index spectral sequence of the four-component sphere model

The finite Bott model `TauCeti.BottChainData.fourComponentSphere` of `5z/4 - z³` on the round
sphere has the critical components `C₀`, `S`, `N` and `C₃`, of negative-normal ranks
`λ = 0, 2, 0, 1`. Its pushforwards run from `S` to `C₀` and from `C₃` to `C₀` and to `N`, so every
nonzero pushforward strictly lowers the negative-normal rank
(`TauCeti.BottChainData.fourComponentSphere_pushforward_eq_zero_of_rank_le`). This is the
index-monotonicity hypothesis of the index filtration, the filtration of the Bott complex by the
negative-normal rank (`TauCeti.BottChainData.indexSpectralSequence`). This file computes its
spectral sequence for this model page by page
(`TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence`); the critical-value filtration
of the same model is computed in
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.SpectralSequence`.

The spectral sequence is indexed as in `CochainComplex.spectralSequence`: the first page is the page
numbered `2`, and the object at `(p, q)` lies in total degree `n = -(p + q)` and in the band `q` of
the integer cut values, which consists of the components of rank `λ = q + 1`. Below, `Eʳ_(s,t)`
denotes the classical homological indexing, with `s = λ` the negative-normal rank, `s + t` the total
degree and `Eʳ` the page numbered `r + 1`; the position `(p, q)` is `(s, t) = (q + 1, -p - 2q - 1)`.
Unlike the critical-value filtration, the band of rank `0` contains two components, `C₀` and `N`.

* **The first page.** The model has zero internal boundary, so the first page is the module of
  chains of the bands. It is `R²` at `(1, -1)`, spanned by the point classes of `C₀` and `N`
  (`TauCeti.BottChainData.fourComponentSphereIndexPointsEquiv`), and `R` at `(0, -1)`, spanned by
  `[C₀]` (`TauCeti.BottChainData.fourComponentSphereIndexLowCircleOneEquiv`), at `(-1, 0)` and
  `(-2, 0)`, spanned by the point class and the fundamental class of `C₃`, and at `(-3, 1)`,
  spanned by `S` (`TauCeti.BottChainData.fourComponentSphereIndexFirstPageEquiv`); it vanishes
  elsewhere
  (`TauCeti.BottChainData.isZero_fourComponentSphereIndexSpectralSequence_page_two_X_of_ne`).
  These are `E¹_(0,0) = R²` and `E¹_(s,t) = R` at `(0,1)`, `(1,0)`, `(1,1)` and `(2,0)`.
* **The first differential.** From the point class of `C₃` it is `c ↦ (-c, c)` in the basis of
  the point classes of `C₀` and `N`
  (`TauCeti.BottChainData.fourComponentSphereIndexPointsEquiv_page_two_d`), and from `[C₃]` to
  `[C₀]` it is `-1`
  (`TauCeti.BottChainData.fourComponentSphereIndexLowCircleOneEquiv_page_two_d`): these are the
  correspondences `-φ_*` from `C₃` to `C₀` and the augmentation from `C₃` to `N`. No trajectory
  runs from `S` to `C₃`, so the first differential from `S` vanishes:
  `TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero`.
* **The second page.** The first differential from the point class of `C₃` is injective with image
  the pairs `(a, b)` with `a + b = 0`, and that from `[C₃]` is bijective. So the second page is
  `R` at `(1, -1)`, by the sum of the coefficients of the point classes of `C₀` and `N`
  (`TauCeti.BottChainData.fourComponentSphereIndexPointsPageThreeEquiv`), and `R` at `(-3, 1)`,
  spanned by `S` (`TauCeti.BottChainData.fourComponentSphereIndexSouthPolePageThreeEquiv`), and
  vanishes elsewhere
  (`TauCeti.BottChainData.isZero_fourComponentSphereIndexSpectralSequence_page_X`).
  In particular the second differential from `S`, induced by the correspondence of rank drop two
  from `S` to `C₀`, has target `E²_(0,1) = 0`: the class `[C₀]` was already killed by the first
  differential from `[C₃]`.
* **Degeneration.** The two survivors sit in the total degrees `0` and `2`, so every differential
  from the second page on vanishes
  (`TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence_page_d_eq_zero`). Hence
  `E² = E^∞`, with `R` at `(1, -1)` and `(-3, 1)`, that is at `E^∞_(0,0)` and `E^∞_(2,0)`, and zero
  elsewhere (`TauCeti.BottChainData.fourComponentSphereIndexPointsPageEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexSouthPolePageEquiv`). By the convergence of the
  spectral sequence (`TauCeti.BottChainData.spectralSequencePageXIsoGraded`) these are the graded
  pieces of `H₀ = R` and `H₂ = R`.

So the survivor in total degree `2` is the fundamental class of `C₃` for the critical-value
filtration and the south pole `S` for the index filtration, the two ends of the generating cycle
`[C₃] + S` of `H₂` (`TauCeti.BottChainData.fourComponentSphereCycleTwo`). The identification of
the two induced filtrations on the homology is not formalized here.

## Main definitions

* `TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence`: the spectral sequence of the
  index filtration of the four-component model.
* `TauCeti.BottChainData.fourComponentSphereIndexPointsEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexLowCircleOneEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexFirstPageEquiv`: its first page.
* `TauCeti.BottChainData.fourComponentSphereIndexPointsPageThreeEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexSouthPolePageThreeEquiv`: its second page.
* `TauCeti.BottChainData.fourComponentSphereIndexPointsPageEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexSouthPolePageEquiv`: its later pages.

## Main results

* `TauCeti.BottChainData.fourComponentSphereIndexPointsEquiv_page_two_d`,
  `TauCeti.BottChainData.fourComponentSphereIndexLowCircleOneEquiv_page_two_d`: the first
  differentials `c ↦ (-c, c)` and `-1`.
* `TauCeti.BottChainData.isZero_fourComponentSphereIndexSpectralSequence_page_X`,
  `TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence_page_d_eq_zero`: `E² = E^∞`, with
  survivors at `(1, -1)` and `(-3, 1)`.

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

open FourComponentSphereComponent

/-- **The pushforwards of the four-component model strictly lower the negative-normal rank**: the
index-monotonicity hypothesis of the index filtration. -/
theorem fourComponentSphere_pushforward_eq_zero_of_rank_le (C D : FourComponentSphereComponent)
    (h : (fourComponentSphere R).rank C ≤ (fourComponentSphere R).rank D) :
    (fourComponentSphere R).pushforward C D = 0 := by
  cases C <;> cases D <;> simp_all [fourComponentSphere_pushforward_southPole_of_ne_lowCircle]

variable (R) in
/-- **The index spectral sequence of the four-component model**: the spectral sequence of the
filtration of its Bott complex by the negative-normal ranks `0, 2, 0, 1` of `C₀, S, N, C₃`. -/
noncomputable abbrev fourComponentSphereIndexSpectralSequence :=
  (fourComponentSphere R).indexSpectralSequence
    (S := fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C))
    fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem
    fourComponentSphere_pushforward_eq_zero_of_rank_le

variable (R) in
/-- **The first page of the index spectral sequence of the four-component model** at `(p, q)`, with
`p + q = -n`, is the module of chains of total degree `n` on the components of negative-normal
rank `q + 1` (`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX`). -/
noncomputable abbrev fourComponentSphereIndexFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X pq ≅
      ((fourComponentSphere R).complexOn (fun C ↦ ((fourComponentSphere R).rank C : ℝ))
        ((fourComponentSphere R).pushforward_eq_zero_of_natCast_rank_le
          fourComponentSphere_pushforward_eq_zero_of_rank_le)
        fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem
        (Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ))).X n :=
  (fourComponentSphere R).indexSpectralSequenceFirstPageXIsoX fourComponentSphere_boundary_mem
    fourComponentSphere_pushforward_mem fourComponentSphere_pushforward_eq_zero_of_rank_le
    fourComponentSphere_boundary pq n hn

/-- The band of negative-normal rank `0` of the four-component model consists of `C₀` and `N`. -/
theorem fourComponentSphere_mem_indexBand_neg_one_iff (D : FourComponentSphereComponent) :
    ((fourComponentSphere R).rank D : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ) ↔
      D = lowCircle ∨ D = northPole := by
  rw [natCast_rank_mem_indexBand_iff]
  cases D <;> simp

/-- The bands of the negative-normal ranks `2` of `S` and `1` of `C₃` consist of that component. -/
theorem fourComponentSphere_mem_indexBand_iff {C : FourComponentSphereComponent}
    (hC : C = southPole ∨ C = highCircle) (D : FourComponentSphereComponent) :
    ((fourComponentSphere R).rank D : ℝ) ∈
        Ioc (((FourComponentSphereComponent.rank C : ℤ) - 1 : ℤ) : ℝ)
          (((FourComponentSphereComponent.rank C : ℤ) - 1 + 1 : ℤ) : ℝ) ↔
      D = C := by
  rw [natCast_rank_mem_indexBand_iff]
  rcases hC with rfl | rfl <;> cases D <;> simp

/-- **The first page of the index spectral sequence of the four-component model vanishes off the
coordinates of the chains**: the object at `(p, q)` is zero unless it is the position
`(1 - (i + λ_C) - λ_C, λ_C - 1)` of the coordinate `i` of the chains on some component `C`. -/
theorem isZero_fourComponentSphereIndexSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h : ∀ (C : FourComponentSphereComponent) (i : Fin (FourComponentSphereComponent.dim C + 1)),
      pq ≠ (1 - ((i : ℤ) + FourComponentSphereComponent.rank C) -
        FourComponentSphereComponent.rank C, (FourComponentSphereComponent.rank C : ℤ) - 1)) :
    IsZero (((fourComponentSphereIndexSpectralSequence R).page 2).X pq) := by
  refine IsZero.of_iso (isZero_chainComplexOn_X_coordinateGrading _ fun C hC i hi ↦ ?_)
    (fourComponentSphereIndexFirstPageXIsoX R pq _ (neg_neg _).symm)
  rw [natCast_rank_mem_indexBand_iff, fourComponentSphere_rank] at hC
  rw [fourComponentSphere_rank] at hi
  exact h C i (Prod.ext (by simp only; omega) (by simp only; omega))

/-- The first page of the index spectral sequence of the four-component model vanishes off the
five positions `(1, -1)`, `(0, -1)`, `(-1, 0)`, `(-2, 0)` and `(-3, 1)`. -/
theorem isZero_fourComponentSphereIndexSpectralSequence_page_two_X_of_ne (pq : ℤ × ℤ)
    (h₀ : pq ≠ (1, -1)) (h₁ : pq ≠ (0, -1)) (h₂ : pq ≠ (-1, 0)) (h₃ : pq ≠ (-2, 0))
    (h₄ : pq ≠ (-3, 1)) :
    IsZero (((fourComponentSphereIndexSpectralSequence R).page 2).X pq) :=
  isZero_fourComponentSphereIndexSpectralSequence_page_two_X pq fun C i ↦ by
    cases C <;> fin_cases i <;> simpa

/-! ### The first page -/

/-- On the components `C₀` and `N` of the band of rank `0`, the grading of the chains of the band is
that of the chains of the component. -/
private theorem fourComponentSphere_restrictGrading_indexBand_neg_one
    {D : FourComponentSphereComponent} (hD : D = lowCircle ∨ D = northPole) (j : ℤ) :
    restrictGrading
        (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ))
        (fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C)) D j =
      coordinateGrading R (FourComponentSphereComponent.dim D) j :=
  restrictGrading_of_pos (p := fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈
    Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ)) _
    ((fourComponentSphere_mem_indexBand_neg_one_iff D).2 hD) j

/-- A chain of the band of rank `0` vanishes on `S` and `C₃`. -/
private theorem fourComponentSphere_apply_eq_zero_of_mem_indexBand_neg_one {k : ℤ}
    {x : ∀ C, Fin (FourComponentSphereComponent.dim C + 1) → R}
    (hx : x ∈ ((fourComponentSphere R).restrict
      (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ))
      ((fourComponentSphere R).pushforward_comp_pushforward_eq_zero_of_ordConnected _
        ((fourComponentSphere R).pushforward_eq_zero_of_natCast_rank_le
          fourComponentSphere_pushforward_eq_zero_of_rank_le) _)).totalDegree
      (restrictGrading
        (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ))
        fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C)) k)
    {C : FourComponentSphereComponent} (hC : C = southPole ∨ C = highCircle) : x C = 0 :=
  (fourComponentSphere R).apply_eq_zero_of_mem_restrict_totalDegree _ _ hx fun h ↦ by
    rcases hC with rfl | rfl <;> simpa using (fourComponentSphere_mem_indexBand_neg_one_iff _).1 h

variable (R) in
/-- **The chains of total degree `0` on the band of rank `0`** are `R²`, by the coefficients of the
point classes of `C₀` and `N`. -/
noncomputable def fourComponentSphereIndexPointsCoeffEquiv :
    ((fourComponentSphere R).restrict
      (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ))
      ((fourComponentSphere R).pushforward_comp_pushforward_eq_zero_of_ordConnected _
        ((fourComponentSphere R).pushforward_eq_zero_of_natCast_rank_le
          fourComponentSphere_pushforward_eq_zero_of_rank_le) _)).totalDegree
      (restrictGrading
        (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ))
        fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C)) 0 ≃ₗ[R]
      R × R where
  toFun x := (x.val lowCircle 0, x.val northPole 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Pi.single lowCircle (Pi.single 0 r.1) + Pi.single northPole (fun _ ↦ r.2),
    (mem_totalDegree_iff _ _).2 fun C ↦ by
      cases C
      · rw [fourComponentSphere_restrictGrading_indexBand_neg_one (Or.inl rfl),
          mem_coordinateGrading_iff]
        intro i hi
        fin_cases i <;> simp_all
      · simp
      · rw [fourComponentSphere_restrictGrading_indexBand_neg_one (Or.inr rfl)]
        simp
      · simp⟩
  left_inv x := by
    refine Subtype.ext (funext fun C ↦ funext fun i ↦ ?_)
    have hx := (mem_totalDegree_iff _ _).1 x.property C
    cases C
    · rw [fourComponentSphere_restrictGrading_indexBand_neg_one (Or.inl rfl)] at hx
      fin_cases i
      · simp
      · simpa using (mem_coordinateGrading_iff.1 hx 1 (by simp)).symm
    · simp [fourComponentSphere_apply_eq_zero_of_mem_indexBand_neg_one x.property (Or.inl rfl)]
    · simp [Fin.fin_one_eq_zero i]
    · simp [fourComponentSphere_apply_eq_zero_of_mem_indexBand_neg_one x.property (Or.inr rfl)]
  right_inv r := by simp

/-- The identification of the chains of total degree `0` on the band of rank `0` with `R²` takes the
coefficients of the point classes of `C₀` and `N`. -/
@[simp]
theorem fourComponentSphereIndexPointsCoeffEquiv_apply (x) :
    fourComponentSphereIndexPointsCoeffEquiv R x = (x.val lowCircle 0, x.val northPole 0) :=
  (rfl)

/-- The inverse of the identification of the chains of total degree `0` on the band of rank `0`
with `R²` sends `(a, b)` to `a pt_(C₀) + b N`. -/
@[simp]
theorem fourComponentSphereIndexPointsCoeffEquiv_symm_apply_coe (r : R × R) :
    ((fourComponentSphereIndexPointsCoeffEquiv R).symm r).val =
      Pi.single lowCircle (Pi.single 0 r.1) + Pi.single northPole (fun _ ↦ r.2) :=
  (rfl)

variable (R) in
/-- **The first page of the index spectral sequence of the four-component model at `(1, -1)`**,
`E¹_(0,0) = R²`: the coefficients of the point classes of `C₀` and `N`. -/
noncomputable def fourComponentSphereIndexPointsEquiv :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X (1, -1) ≃ₗ[R] R × R :=
  (fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).toLinearEquiv ≪≫ₗ
    fourComponentSphereIndexPointsCoeffEquiv R

/-- The identification of the first page at `(1, -1)` with `R²` takes the coefficients of the point
classes of `C₀` and `N` of the corresponding chain of the band. -/
theorem fourComponentSphereIndexPointsEquiv_apply
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (1, -1)) :
    fourComponentSphereIndexPointsEquiv R x =
      (((fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).hom.hom x).val
          lowCircle 0,
        ((fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).hom.hom x).val
          northPole 0) :=
  (rfl)

/-- The inverse of the identification of the first page at `(1, -1)` with `R²` sends `(a, b)` to the
class of the chain `a pt_(C₀) + b N`. -/
theorem fourComponentSphereIndexPointsEquiv_symm_apply (r : R × R) :
    (fourComponentSphereIndexPointsEquiv R).symm r =
      (fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).inv.hom
        ((fourComponentSphereIndexPointsCoeffEquiv R).symm r) :=
  (rfl)

variable (R) in
/-- **The chains of total degree `1` on the band of rank `0`** are `R`, by the coefficient of the
fundamental class `[C₀]`: the north pole carries no chains of degree `1`. -/
noncomputable def fourComponentSphereIndexLowCircleOneCoeffEquiv :
    ((fourComponentSphere R).restrict
      (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ))
      ((fourComponentSphere R).pushforward_comp_pushforward_eq_zero_of_ordConnected _
        ((fourComponentSphere R).pushforward_eq_zero_of_natCast_rank_le
          fourComponentSphere_pushforward_eq_zero_of_rank_le) _)).totalDegree
      (restrictGrading
        (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ))
        fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C)) 1 ≃ₗ[R]
      R where
  toFun x := x.val lowCircle 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Pi.single lowCircle (Pi.single 1 r),
    (mem_totalDegree_iff _ _).2 fun C ↦ by
      cases C
      · rw [fourComponentSphere_restrictGrading_indexBand_neg_one (Or.inl rfl),
          mem_coordinateGrading_iff]
        intro i hi
        fin_cases i <;> simp_all
      all_goals simp⟩
  left_inv x := by
    refine Subtype.ext (funext fun C ↦ funext fun i ↦ ?_)
    have hx := (mem_totalDegree_iff _ _).1 x.property C
    cases C
    · rw [fourComponentSphere_restrictGrading_indexBand_neg_one (Or.inl rfl)] at hx
      fin_cases i
      · simpa using (mem_coordinateGrading_iff.1 hx 0 (by simp)).symm
      · simp
    · simp [fourComponentSphere_apply_eq_zero_of_mem_indexBand_neg_one x.property (Or.inl rfl)]
    · rw [fourComponentSphere_restrictGrading_indexBand_neg_one (Or.inr rfl)] at hx
      simpa using (mem_coordinateGrading_iff.1 hx i (by simp)).symm
    · simp [fourComponentSphere_apply_eq_zero_of_mem_indexBand_neg_one x.property (Or.inr rfl)]
  right_inv r := by simp

/-- The identification of the chains of total degree `1` on the band of rank `0` with `R` takes the
coefficient of `[C₀]`. -/
@[simp]
theorem fourComponentSphereIndexLowCircleOneCoeffEquiv_apply (x) :
    fourComponentSphereIndexLowCircleOneCoeffEquiv R x = x.val lowCircle 1 :=
  (rfl)

/-- The inverse of the identification of the chains of total degree `1` on the band of rank `0`
with `R` sends `a` to `a [C₀]`. -/
@[simp]
theorem fourComponentSphereIndexLowCircleOneCoeffEquiv_symm_apply_coe (r : R) :
    ((fourComponentSphereIndexLowCircleOneCoeffEquiv R).symm r).val =
      Pi.single lowCircle (Pi.single 1 r) :=
  (rfl)

variable (R) in
/-- **The first page of the index spectral sequence of the four-component model at `(0, -1)`**,
`E¹_(0,1) = R`: the coefficient of the fundamental class `[C₀]`. -/
noncomputable def fourComponentSphereIndexLowCircleOneEquiv :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X (0, -1) ≃ₗ[R] R :=
  (fourComponentSphereIndexFirstPageXIsoX R (0, -1) 1 (by norm_num)).toLinearEquiv ≪≫ₗ
    fourComponentSphereIndexLowCircleOneCoeffEquiv R

/-- The identification of the first page at `(0, -1)` with `R` takes the coefficient of `[C₀]` of
the corresponding chain of the band. -/
theorem fourComponentSphereIndexLowCircleOneEquiv_apply
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (0, -1)) :
    fourComponentSphereIndexLowCircleOneEquiv R x =
      ((fourComponentSphereIndexFirstPageXIsoX R (0, -1) 1 (by norm_num)).hom.hom x).val
        lowCircle 1 :=
  (rfl)

/-- The inverse of the identification of the first page at `(0, -1)` with `R` sends `a` to the
class of the chain `a [C₀]`. -/
theorem fourComponentSphereIndexLowCircleOneEquiv_symm_apply (r : R) :
    (fourComponentSphereIndexLowCircleOneEquiv R).symm r =
      (fourComponentSphereIndexFirstPageXIsoX R (0, -1) 1 (by norm_num)).inv.hom
        ((fourComponentSphereIndexLowCircleOneCoeffEquiv R).symm r) :=
  (rfl)

variable (R) in
/-- **The first page of the index spectral sequence of the four-component model at a coordinate of
`S` or `C₃`**: at the position `pq = (1 - n - λ_C, λ_C - 1)` of the coordinate `i` of the chains on
the component `C`, alone in its band, in total degree `n = i + λ_C`, the first page is `R`, by the
coefficient of that coordinate. These are `E¹_(1,0)`, `E¹_(1,1)` and `E¹_(2,0)`. -/
noncomputable def fourComponentSphereIndexFirstPageEquiv (C : FourComponentSphereComponent)
    (hC : C = southPole ∨ C = highCircle) (i : Fin (FourComponentSphereComponent.dim C + 1))
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = i + FourComponentSphereComponent.rank C)
    (hpq : pq = (1 - n - FourComponentSphereComponent.rank C,
      (FourComponentSphereComponent.rank C : ℤ) - 1)) :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X pq ≃ₗ[R] R :=
  (fourComponentSphereIndexFirstPageXIsoX R pq n (by rw [hpq]; ring)).toLinearEquiv ≪≫ₗ
    (fourComponentSphere R).restrictTotalDegreeCoordinateEquiv _ _
      (by rw [hpq]; exact fourComponentSphere_mem_indexBand_iff hC) i (by simpa using hn)

/-- The identification of the first page at the coordinate `i` on `C` with `R` takes the
coefficient of that coordinate of the corresponding chain of the band. -/
theorem fourComponentSphereIndexFirstPageEquiv_apply (C : FourComponentSphereComponent)
    (hC : C = southPole ∨ C = highCircle) (i : Fin (FourComponentSphereComponent.dim C + 1))
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = i + FourComponentSphereComponent.rank C)
    (hpq : pq = (1 - n - FourComponentSphereComponent.rank C,
      (FourComponentSphereComponent.rank C : ℤ) - 1))
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X pq) :
    fourComponentSphereIndexFirstPageEquiv R C hC i pq n hn hpq x =
      ((fourComponentSphereIndexFirstPageXIsoX R pq n (by rw [hpq]; ring)).hom.hom x).val C i :=
  -- `LinearEquiv.trans_apply` holds by definition, and the chains of the band are the terms of its
  -- complex only after unfolding `chainComplexOn`, which `rw` does not see through.
  (fourComponentSphere R).restrictTotalDegreeCoordinateEquiv_apply _ _ _ i _ _

/-- The inverse of the identification of the first page at the coordinate `i` on `C` with `R` sends
`a` to the class of `a` times that coordinate. -/
theorem fourComponentSphereIndexFirstPageEquiv_symm_apply (C : FourComponentSphereComponent)
    (hC : C = southPole ∨ C = highCircle) (i : Fin (FourComponentSphereComponent.dim C + 1))
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = i + FourComponentSphereComponent.rank C)
    (hpq : pq = (1 - n - FourComponentSphereComponent.rank C,
      (FourComponentSphereComponent.rank C : ℤ) - 1)) (a : R) :
    (fourComponentSphereIndexFirstPageEquiv R C hC i pq n hn hpq).symm a =
      (fourComponentSphereIndexFirstPageXIsoX R pq n (by rw [hpq]; ring)).inv.hom
        (((fourComponentSphere R).restrictTotalDegreeCoordinateEquiv _ _
          (by rw [hpq]; exact fourComponentSphere_mem_indexBand_iff hC) i
          (by simpa using hn)).symm a) :=
  (rfl)

/-! ### The first differential -/

/-- The chain of the band of `C₃` corresponding to an element of the first page vanishes on `S`. -/
private theorem fourComponentSphereIndexFirstPageXIsoX_hom_apply_southPole {pq : ℤ × ℤ}
    (hq : pq.2 = 0) (n : ℤ) (hn : pq.1 + pq.2 = -n)
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X pq) :
    ((fourComponentSphereIndexFirstPageXIsoX R pq n hn).hom.hom x).val southPole = 0 :=
  (fourComponentSphere R).apply_eq_zero_of_mem_restrict_totalDegree _ _
    ((fourComponentSphereIndexFirstPageXIsoX R pq n hn).hom.hom x).property
    (C := southPole) fun h ↦ by
      rw [hq] at h
      simp at h

/-- **The first differential from the point class of `C₃`**, `E¹_(1,0) → E¹_(0,0)`, is
`c ↦ (-c, c)` in the bases given by the point classes of `C₃`, `C₀` and `N`: the correspondence from
`C₃` to `C₀` is `-φ_*` and that from `C₃` to `N` is the augmentation. -/
theorem fourComponentSphereIndexPointsEquiv_page_two_d
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (-1, 0)) :
    fourComponentSphereIndexPointsEquiv R
        (((fourComponentSphereIndexSpectralSequence R).page 2).d (-1, 0) (1, -1) x) =
      (-fourComponentSphereIndexFirstPageEquiv R highCircle (Or.inr rfl) 0 (-1, 0) 1 (by simp)
          (by simp) x,
        fourComponentSphereIndexFirstPageEquiv R highCircle (Or.inr rfl) 0 (-1, 0) 1 (by simp)
          (by simp) x) := by
  have h := (fourComponentSphere R).indexSpectralSequenceFirstPageXIsoX_hom_page_two_d
    fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem
    fourComponentSphere_pushforward_eq_zero_of_rank_le fourComponentSphere_boundary
    (pq := (-1, 0)) (pq' := (1, -1)) (n := 1) (n' := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) x
  rw [fourComponentSphereIndexPointsEquiv_apply, fourComponentSphereIndexFirstPageEquiv_apply, h]
  simp [fourComponentSphereIndexFirstPageXIsoX_hom_apply_southPole (pq := (-1, 0)) rfl 1
    (by norm_num) x]

/-- **The first differential from `[C₃]`**, `E¹_(1,1) → E¹_(0,1)`, is `-1` in the bases given by
the fundamental classes `[C₃]` and `[C₀]`: the correspondence from `C₃` to `C₀` is `-φ_*`. -/
theorem fourComponentSphereIndexLowCircleOneEquiv_page_two_d
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (-2, 0)) :
    fourComponentSphereIndexLowCircleOneEquiv R
        (((fourComponentSphereIndexSpectralSequence R).page 2).d (-2, 0) (0, -1) x) =
      -fourComponentSphereIndexFirstPageEquiv R highCircle (Or.inr rfl) 1 (-2, 0) 2 (by simp)
        (by simp) x := by
  have h := (fourComponentSphere R).indexSpectralSequenceFirstPageXIsoX_hom_page_two_d
    fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem
    fourComponentSphere_pushforward_eq_zero_of_rank_le fourComponentSphere_boundary
    (pq := (-2, 0)) (pq' := (0, -1)) (n := 2) (n' := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) x
  rw [fourComponentSphereIndexLowCircleOneEquiv_apply,
    fourComponentSphereIndexFirstPageEquiv_apply, h]
  simp [fourComponentSphereIndexFirstPageXIsoX_hom_apply_southPole (pq := (-2, 0)) rfl 2
    (by norm_num) x]

/-- **The first differential from `S` vanishes**, `E¹_(2,0) → E¹_(1,0)`: no trajectory runs from `S`
to `C₃`. -/
theorem fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero :
    ((fourComponentSphereIndexSpectralSequence R).page 2).d (-3, 1) (-1, 0) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (fourComponentSphereIndexFirstPageEquiv R highCircle (Or.inr rfl) 0 (-1, 0) 1 (by simp)
      (by simp)).injective ?_)
  have h := (fourComponentSphere R).indexSpectralSequenceFirstPageXIsoX_hom_page_two_d
    fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem
    fourComponentSphere_pushforward_eq_zero_of_rank_le fourComponentSphere_boundary
    (pq := (-3, 1)) (pq' := (-1, 0)) (n := 2) (n' := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) x
  rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
    fourComponentSphereIndexFirstPageEquiv_apply, h]
  simp

/-- The first differential from the point class of `C₃` is injective. -/
theorem fourComponentSphereIndexSpectralSequence_page_two_d_neg_one_zero_injective :
    Function.Injective
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (-1, 0) (1, -1)) := by
  intro x y hxy
  have h := congrArg (fun z ↦ (fourComponentSphereIndexPointsEquiv R z).2) hxy
  simp only [fourComponentSphereIndexPointsEquiv_page_two_d] at h
  exact (fourComponentSphereIndexFirstPageEquiv R highCircle (Or.inr rfl) 0 (-1, 0) 1 (by simp)
    (by simp)).injective h

/-- The first differential from `[C₃]` to `[C₀]` is bijective. -/
theorem fourComponentSphereIndexSpectralSequence_page_two_d_neg_two_zero_bijective :
    Function.Bijective
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (-2, 0) (0, -1)) := by
  -- the differential followed by one linear equivalence is minus another one
  refine (EquivLike.comp_bijective _ (fourComponentSphereIndexLowCircleOneEquiv R)).1 ?_
  rw [Function.comp_def, funext fourComponentSphereIndexLowCircleOneEquiv_page_two_d]
  exact (LinearEquiv.neg R).bijective.comp (LinearEquiv.bijective _)

/-- A pair of coefficients of the point classes of `C₀` and `N` is the first differential of a
multiple of the point class of `C₃` exactly when its sum vanishes. -/
theorem mem_range_fourComponentSphereIndexSpectralSequence_page_two_d_iff
    (z : ((fourComponentSphereIndexSpectralSequence R).page 2).X (1, -1)) :
    z ∈ LinearMap.range
        (((fourComponentSphereIndexSpectralSequence R).page 2).d (-1, 0) (1, -1)).hom ↔
      (fourComponentSphereIndexPointsEquiv R z).1 + (fourComponentSphereIndexPointsEquiv R z).2 =
        0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [fourComponentSphereIndexPointsEquiv_page_two_d]
    exact neg_add_cancel _
  · intro hz
    refine ⟨(fourComponentSphereIndexFirstPageEquiv R highCircle (Or.inr rfl) 0 (-1, 0) 1 (by simp)
      (by simp)).symm (fourComponentSphereIndexPointsEquiv R z).2,
      (fourComponentSphereIndexPointsEquiv R).injective ?_⟩
    rw [fourComponentSphereIndexPointsEquiv_page_two_d, LinearEquiv.apply_symm_apply]
    exact Prod.ext (eq_neg_of_add_eq_zero_left hz).symm rfl

/-! ### The second page -/

variable (R) in
/-- The sum of the coefficients of the point classes of `C₀` and `N` on the first page at
`(1, -1)`. -/
private noncomputable def fourComponentSphereIndexPointsSum :
    LinearMap.ker
        (((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1) (3, -2)).hom →ₗ[R]
      R :=
  (LinearMap.fst R R R + LinearMap.snd R R R) ∘ₗ
    (fourComponentSphereIndexPointsEquiv R).toLinearMap ∘ₗ Submodule.subtype _

private theorem fourComponentSphereIndexPointsSum_apply
    (z : LinearMap.ker
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1) (3, -2)).hom) :
    fourComponentSphereIndexPointsSum R z =
      (fourComponentSphereIndexPointsEquiv R z).1 + (fourComponentSphereIndexPointsEquiv R z).2 :=
  (rfl)

private theorem fourComponentSphereIndexPointsSum_surjective :
    Function.Surjective (fourComponentSphereIndexPointsSum R) :=
  fun a ↦ ⟨⟨(fourComponentSphereIndexPointsEquiv R).symm (a, 0), by
      -- nothing leaves `(1, -1)` on the first page
      rw [LinearMap.mem_ker,
        (isZero_fourComponentSphereIndexSpectralSequence_page_two_X_of_ne (3, -2) (by simp)
          (by simp) (by simp) (by simp) (by simp)).eq_of_tgt
          (((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1) (3, -2)) 0,
        ModuleCat.hom_zero, LinearMap.zero_apply]⟩, by
    simp [fourComponentSphereIndexPointsSum_apply]⟩

variable (R) in
/-- **`E²_(0,0) = R` for the index spectral sequence of the four-component model**: the second page
(numbered `3`) at `(1, -1)` is the quotient of `R²` by the image `{(-c, c)}` of the first
differential, identified with `R` by the sum of the coefficients of the point classes of `C₀` and
`N`. -/
noncomputable def fourComponentSphereIndexPointsPageThreeEquiv :
    ((fourComponentSphereIndexSpectralSequence R).page 3).X (1, -1) ≃ₗ[R] R :=
  ((fourComponentSphereIndexSpectralSequence R).iso 2 3 (1, -1)).symm.toLinearEquiv ≪≫ₗ
    ((fourComponentSphereIndexSpectralSequence R).page 2).homologyLinearEquivOfSurjective
      ((ComplexShape.up' _).next_eq' (j := (3, -2)) (by norm_num))
      ((ComplexShape.up' _).prev_eq' (j := (-1, 0)) (by norm_num))
      (fourComponentSphereIndexPointsSum R)
      fourComponentSphereIndexPointsSum_surjective fun z ↦ by
        rw [fourComponentSphereIndexPointsSum_apply,
          mem_range_fourComponentSphereIndexSpectralSequence_page_two_d_iff]

/-- The identification of the second page at `(1, -1)` with `R` sends the class of a chain of the
first page to the sum of its coefficients of the point classes of `C₀` and `N`. -/
@[simp]
theorem fourComponentSphereIndexPointsPageThreeEquiv_iso_hom
    (z : LinearMap.ker
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1) (3, -2)).hom) :
    fourComponentSphereIndexPointsPageThreeEquiv R
        (((fourComponentSphereIndexSpectralSequence R).iso 2 3 (1, -1)).hom.hom
          (((fourComponentSphereIndexSpectralSequence R).page 2).moduleCatKerHomologyClass
            ((ComplexShape.up' _).next_eq' (by norm_num)) z)) =
      (fourComponentSphereIndexPointsEquiv R z).1 +
        (fourComponentSphereIndexPointsEquiv R z).2 := by
  simp [fourComponentSphereIndexPointsPageThreeEquiv, fourComponentSphereIndexPointsSum_apply]

variable (R) in
/-- The coefficient of `S` on the first page at `(-3, 1)`, on the kernel of the first
differential. -/
private noncomputable def fourComponentSphereIndexSouthPoleCoeff :
    LinearMap.ker
        (((fourComponentSphereIndexSpectralSequence R).page 2).d (-3, 1) (-1, 0)).hom →ₗ[R]
      R :=
  (fourComponentSphereIndexFirstPageEquiv R southPole (Or.inl rfl) 0 (-3, 1) 2 (by simp)
    (by simp)).toLinearMap ∘ₗ Submodule.subtype _

private theorem fourComponentSphereIndexSouthPoleCoeff_surjective :
    Function.Surjective (fourComponentSphereIndexSouthPoleCoeff R) :=
  fun a ↦ ⟨⟨(fourComponentSphereIndexFirstPageEquiv R southPole (Or.inl rfl) 0 (-3, 1) 2 (by simp)
      (by simp)).symm a, by
      rw [LinearMap.mem_ker,
        fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero,
        ModuleCat.hom_zero, LinearMap.zero_apply]⟩, by
    simp [fourComponentSphereIndexSouthPoleCoeff]⟩

/-- The coefficient of `S` vanishes only at `0`, and nothing enters `(-3, 1)` on the first page. -/
private theorem fourComponentSphereIndexSouthPoleCoeff_eq_zero_iff
    (z : LinearMap.ker
      (((fourComponentSphereIndexSpectralSequence R).page 2 le_rfl).d (-3, 1) (-1, 0)).hom) :
    fourComponentSphereIndexSouthPoleCoeff R z = 0 ↔
      (z : ((fourComponentSphereIndexSpectralSequence R).page 2 le_rfl).X (-3, 1)) ∈
        LinearMap.range
          (((fourComponentSphereIndexSpectralSequence R).page 2 le_rfl).d (-5, 2) (-3, 1)).hom := by
  have h₀ : ((fourComponentSphereIndexSpectralSequence R).page 2 le_rfl).d (-5, 2) (-3, 1) = 0 :=
    (isZero_fourComponentSphereIndexSpectralSequence_page_two_X_of_ne (-5, 2) (by simp) (by simp)
      (by simp) (by simp) (by simp)).eq_of_src _ _
  rw [h₀, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot,
    fourComponentSphereIndexSouthPoleCoeff, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]

variable (R) in
/-- **`E²_(2,0) = R` for the index spectral sequence of the four-component model**: the second page
(numbered `3`) at `(-3, 1)` is the first page, spanned by `S`, since the first differentials into
and out of it vanish. -/
noncomputable def fourComponentSphereIndexSouthPolePageThreeEquiv :
    ((fourComponentSphereIndexSpectralSequence R).page 3).X (-3, 1) ≃ₗ[R] R :=
  ((fourComponentSphereIndexSpectralSequence R).iso 2 3 (-3, 1)).symm.toLinearEquiv ≪≫ₗ
    ((fourComponentSphereIndexSpectralSequence R).page 2).homologyLinearEquivOfSurjective
      ((ComplexShape.up' _).next_eq' (j := (-1, 0)) (by norm_num))
      ((ComplexShape.up' _).prev_eq' (j := (-5, 2)) (by norm_num))
      (fourComponentSphereIndexSouthPoleCoeff R)
      fourComponentSphereIndexSouthPoleCoeff_surjective
      fourComponentSphereIndexSouthPoleCoeff_eq_zero_iff

/-- The identification of the second page at `(-3, 1)` with `R` sends the class of a chain of the
first page to its coefficient of `S`. -/
@[simp]
theorem fourComponentSphereIndexSouthPolePageThreeEquiv_iso_hom
    (z : LinearMap.ker
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (-3, 1) (-1, 0)).hom) :
    fourComponentSphereIndexSouthPolePageThreeEquiv R
        (((fourComponentSphereIndexSpectralSequence R).iso 2 3 (-3, 1)).hom.hom
          (((fourComponentSphereIndexSpectralSequence R).page 2).moduleCatKerHomologyClass
            ((ComplexShape.up' _).next_eq' (by norm_num)) z)) =
      fourComponentSphereIndexFirstPageEquiv R southPole (Or.inl rfl) 0 (-3, 1) 2 (by simp)
        (by simp) z := by
  simp [fourComponentSphereIndexSouthPolePageThreeEquiv, fourComponentSphereIndexSouthPoleCoeff]

/-! ### Degeneration -/

/-- **`E^∞` of the index spectral sequence of the four-component model vanishes off `(1, -1)` and
`(-3, 1)`.** From the second page (numbered `3`) on, only the class of the point classes of `C₀`
and `N` and the class of `S` survive: the first differential from the point class of `C₃` is
injective, and that from `[C₃]` to `[C₀]` is bijective. -/
theorem isZero_fourComponentSphereIndexSpectralSequence_page_X (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (h₀ : pq ≠ (1, -1)) (h₄ : pq ≠ (-3, 1)) :
    IsZero (((fourComponentSphereIndexSpectralSequence R).page r).X pq) := by
  set E := fourComponentSphereIndexSpectralSequence R
  have hz (pq' : ℤ × ℤ) (h : pq'.2 < -1 ∨ 1 < pq'.2) : IsZero ((E.page 2).X pq') := by
    refine isZero_fourComponentSphereIndexSpectralSequence_page_two_X_of_ne pq' ?_ ?_ ?_ ?_ ?_ <;>
    · rintro rfl
      simp at h
  refine E.isZero_page_X_of_le (r := 3) (by norm_num) ?_ r hr
  -- the first differential from the point class of `C₃` is a monomorphism, and that from `[C₃]`
  -- an isomorphism; the other ends of the differentials at their positions are zero
  have hi := fourComponentSphereIndexSpectralSequence_page_two_d_neg_one_zero_injective (R := R)
  have hb := fourComponentSphereIndexSpectralSequence_page_two_d_neg_two_zero_bijective (R := R)
  have := (ModuleCat.mono_iff_injective _).2 hi
  have := (ModuleCat.epi_iff_surjective _).2 hb.2
  have := (ModuleCat.mono_iff_injective _).2 hb.1
  have hprev (a b : ℤ × ℤ) (h : a + (2, -1) = b) :
      (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).prev b = a :=
    (ComplexShape.up' _).prev_eq' (by simp [ComplexShape.up', ← h])
  have hnext (a b : ℤ × ℤ) (h : a + (2, -1) = b) :
      (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).next a = b :=
    (ComplexShape.up' _).next_eq' (by simp [ComplexShape.up', ← h])
  by_cases h₁ : pq = (0, -1)
  · subst h₁
    exact E.isZero_page_X_add_one_of_epi le_rfl (hprev (-2, 0) _ (by norm_num))
      (hnext _ (2, -2) (by norm_num)) ((hz _ (by norm_num)).eq_of_tgt _ _)
  by_cases h₂ : pq = (-1, 0)
  · subst h₂
    exact E.isZero_page_X_add_one_of_mono le_rfl (hprev (-3, 1) _ (by norm_num))
      (hnext _ (1, -1) (by norm_num))
      fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero
  by_cases h₃ : pq = (-2, 0)
  · subst h₃
    exact E.isZero_page_X_add_one_of_mono le_rfl (hprev (-4, 1) _ (by norm_num))
      (hnext _ (0, -1) (by norm_num))
      ((isZero_fourComponentSphereIndexSpectralSequence_page_two_X_of_ne _ (by simp) (by simp)
        (by simp) (by simp) (by simp)).eq_of_src _ _)
  exact E.isZero_page_X_of_le le_rfl
    (isZero_fourComponentSphereIndexSpectralSequence_page_two_X_of_ne pq h₀ h₁ h₂ h₃ h₄) 3
    (by norm_num)

/-- **The index spectral sequence of the four-component model degenerates at `E²`.** Every
differential from the second page (numbered `3`) on vanishes: the second page lives at `(1, -1)`
and `(-3, 1)`, in the total degrees `0` and `2`, and a differential raises `p + q` by one. In
particular the correspondence of rank drop two from `S` to `C₀` induces no differential. -/
theorem fourComponentSphereIndexSpectralSequence_page_d_eq_zero (r : ℤ) (hr : 3 ≤ r)
    (pq pq' : ℤ × ℤ) : ((fourComponentSphereIndexSpectralSequence R).page r).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · simp only [ComplexShape.up'] at hrel
    have h₁ : pq'.1 = pq.1 + r := by simp [← hrel]
    have h₂ : pq'.2 = pq.2 + (1 - r) := by simp [← hrel]
    refine (fourComponentSphereIndexSpectralSequence R).page_d_eq_zero_of_le (r := 3)
      (by norm_num) ?_ r hr
    by_cases h : pq = (1, -1) ∨ pq = (-3, 1)
    · refine Or.inr (isZero_fourComponentSphereIndexSpectralSequence_page_X 3 le_rfl pq' ?_ ?_) <;>
      · rintro rfl
        rcases h with rfl | rfl <;> simp at h₁ h₂ <;> omega
    · exact Or.inl (isZero_fourComponentSphereIndexSpectralSequence_page_X 3 le_rfl pq
        (fun h' ↦ h (Or.inl h')) (fun h' ↦ h (Or.inr h')))
  · exact HomologicalComplex.shape _ _ _ hrel

variable (R) in
/-- **The survivors from the second page on.** On every page `r ≥ 3` the objects of the index
spectral sequence of the four-component model at `(1, -1)` and `(-3, 1)` are those of the second
page (numbered `3`): the objects next to them vanish. -/
noncomputable def fourComponentSphereIndexPageXIso (pq : ℤ × ℤ)
    (hpq : pq = (1, -1) ∨ pq = (-3, 1)) (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereIndexSpectralSequence R).page r).X pq ≅
      ((fourComponentSphereIndexSpectralSequence R).page 3).X pq :=
  ((fourComponentSphereIndexSpectralSequence R).pageXIsoOfStabilises _ 3 (by norm_num)
    ((fourComponentSphereIndexSpectralSequence R).stabilisesAt_of_forall_isZero (by norm_num)
      (fun _ _ pq' hpq' ↦ by
        refine isZero_fourComponentSphereIndexSpectralSequence_page_X 3 le_rfl pq' ?_ ?_ <;>
        · rcases hpq with rfl | rfl <;> rcases hpq' with h | h <;> rintro rfl <;>
            simp [ComplexShape.up'] at h <;> omega))
    r hr).symm

variable (R) in
/-- **`E^∞_(0,0) = R` for the index spectral sequence of the four-component model**: on every page
`r ≥ 3` the object at `(1, -1)` is the second page, identified with `R` by the sum of the
coefficients of the point classes of `C₀` and `N`. -/
noncomputable def fourComponentSphereIndexPointsPageEquiv (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereIndexSpectralSequence R).page r).X (1, -1) ≃ₗ[R] R :=
  (fourComponentSphereIndexPageXIso R (1, -1) (Or.inl rfl) r hr).toLinearEquiv ≪≫ₗ
    fourComponentSphereIndexPointsPageThreeEquiv R

/-- The identification of the index spectral sequence at `(1, -1)` with `R` on the page `r ≥ 3` is
that of the second page. -/
@[simp]
theorem fourComponentSphereIndexPointsPageEquiv_apply (r : ℤ) (hr : 3 ≤ r)
    (x : ((fourComponentSphereIndexSpectralSequence R).page r).X (1, -1)) :
    fourComponentSphereIndexPointsPageEquiv R r hr x =
      fourComponentSphereIndexPointsPageThreeEquiv R
        ((fourComponentSphereIndexPageXIso R (1, -1) (Or.inl rfl) r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the index spectral sequence at `(1, -1)` with `R` on the
page `r ≥ 3` is that of the second page. -/
theorem fourComponentSphereIndexPointsPageEquiv_symm_apply (r : ℤ) (hr : 3 ≤ r) (a : R) :
    (fourComponentSphereIndexPointsPageEquiv R r hr).symm a =
      (fourComponentSphereIndexPageXIso R (1, -1) (Or.inl rfl) r hr).inv.hom
        ((fourComponentSphereIndexPointsPageThreeEquiv R).symm a) :=
  (rfl)

variable (R) in
/-- **`E^∞_(2,0) = R` for the index spectral sequence of the four-component model**: on every page
`r ≥ 3` the object at `(-3, 1)` is the second page, spanned by `S`. -/
noncomputable def fourComponentSphereIndexSouthPolePageEquiv (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereIndexSpectralSequence R).page r).X (-3, 1) ≃ₗ[R] R :=
  (fourComponentSphereIndexPageXIso R (-3, 1) (Or.inr rfl) r hr).toLinearEquiv ≪≫ₗ
    fourComponentSphereIndexSouthPolePageThreeEquiv R

/-- The identification of the index spectral sequence at `(-3, 1)` with `R` on the page `r ≥ 3` is
that of the second page. -/
@[simp]
theorem fourComponentSphereIndexSouthPolePageEquiv_apply (r : ℤ) (hr : 3 ≤ r)
    (x : ((fourComponentSphereIndexSpectralSequence R).page r).X (-3, 1)) :
    fourComponentSphereIndexSouthPolePageEquiv R r hr x =
      fourComponentSphereIndexSouthPolePageThreeEquiv R
        ((fourComponentSphereIndexPageXIso R (-3, 1) (Or.inr rfl) r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the index spectral sequence at `(-3, 1)` with `R` on the
page `r ≥ 3` is that of the second page. -/
theorem fourComponentSphereIndexSouthPolePageEquiv_symm_apply (r : ℤ) (hr : 3 ≤ r) (a : R) :
    (fourComponentSphereIndexSouthPolePageEquiv R r hr).symm a =
      (fourComponentSphereIndexPageXIso R (-3, 1) (Or.inr rfl) r hr).inv.hom
        ((fourComponentSphereIndexSouthPolePageThreeEquiv R).symm a) :=
  (rfl)

end BottChainData

end TauCeti
