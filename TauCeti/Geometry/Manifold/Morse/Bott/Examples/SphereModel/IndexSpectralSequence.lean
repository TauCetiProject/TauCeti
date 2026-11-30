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

The finite Bott model `TauCeti.BottChainData.fourComponentSphere` of `5z/4 - z³` on the round sphere
has the critical components `C₀`, `S`, `N` and `C₃`, of negative-normal ranks `0, 2, 0, 1`, and each
of its nonzero pushforwards strictly lowers this rank
(`TauCeti.BottChainData.fourComponentSphere_pushforward_eq_zero_of_rank_le`). Its Bott complex is
therefore filtered by the rank (`TauCeti.BottChainData.indexSpectralSequence`), and this file
computes the spectral sequence of this index filtration page by page, over every ring `R`. Unlike
the critical-value filtration of
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.SpectralSequence`, the index filtration
puts the two components `C₀` and `N` of rank `0` in one band, although their critical values
differ.

The spectral sequence is indexed as in `CochainComplex.spectralSequence`: the first page is the
page numbered `2`, and the object at `(p, q)` lies in the band `q`, of the components of rank
`q + 1`, and in total degree `n = -(p + q)`. Below, `Eʳ_(s,t)` denotes the classical homological
indexing, with `s` the rank, `s + t` the total degree and `Eʳ` the page numbered `r + 1`; the
position `(p, q)` is `(s, t) = (q + 1, -p - 2q - 1)`. The model has zero internal boundary, so the
first page is the module of chains of the bands
(`TauCeti.BottChainData.fourComponentSphereIndexFirstPageXIsoX`).

* **The first page** is `R²` at `(1, -1)`, spanned by the point classes of `C₀` and `N`, and `R`
  at `(0, -1)`, `(-1, 0)`, `(-2, 0)` and `(-3, 1)`, spanned by `[C₀]`, the point class of `C₃`,
  `[C₃]` and `S`; it vanishes elsewhere
  (`TauCeti.BottChainData.isZero_fourComponentSphereIndexSpectralSequence_page_two_X`,
  `TauCeti.BottChainData.fourComponentSphereIndexPointEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexFundamentalEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexFirstPageEquiv`). In the homological indexing this
  is `E¹_(0,0) = R²` and `E¹_(0,1) = E¹_(1,0) = E¹_(1,1) = E¹_(2,0) = R`.
* **The first differentials.** The differential `E¹_(1,0) → E¹_(0,0)` is `c ↦ (-c, c)`: the
  correspondence from `C₃` to `C₀` is `-φ_*` and the one to `N` is the augmentation
  (`TauCeti.BottChainData.fourComponentSphereIndexPointEquiv_page_two_d`). The differential
  `E¹_(1,1) → E¹_(0,1)` is `-1`
  (`TauCeti.BottChainData.fourComponentSphereIndexFundamentalEquiv_page_two_d`).
  The differential out of `S` vanishes, since the only trajectories from `S` go to `C₀`, two ranks
  lower:
  `TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero`.
* **The second page.** The classes `[C₃]` and `[C₀]` cancel, the point class of `C₃` dies since
  its differential is injective and nothing reaches it, and `S` survives. At `(1, -1)` the second
  page is the quotient of `R²` by the boundaries `(-c, c)`, identified with `R` by the sum of the
  two coefficients (`TauCeti.BottChainData.fourComponentSphereIndexPointPageThreeEquiv`). So the
  second page lives at `(1, -1)` and `(-3, 1)`, in the total degrees `0` and `2`
  (`TauCeti.BottChainData.isZero_fourComponentSphereIndexSpectralSequence_page_X`), and every
  later differential vanishes
  (`TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence_page_d_eq_zero`). In particular
  the correspondence of rank drop two from `S` to `C₀` induces no second differential: its target
  `[C₀]` was already killed by the first differential. Hence `E² = E^∞`, with `R` at `E^∞_(0,0)` and
  `E^∞_(2,0)` and zero elsewhere
  (`TauCeti.BottChainData.fourComponentSphereIndexPointPageEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexSouthPolePageEquiv`): the graded pieces of
  `H₀ = R` and `H₂ = R`.

The two filtrations thus place the top class differently: the cycle `[C₃] + S` generating `H₂`
(`TauCeti.BottChainData.fourComponentSphereCycleTwo`) has its component of highest rank on `S`,
which survives at `E^∞_(2,0)` here, and its component of highest critical value on `C₃`, which
survives at `E^∞_(3,-1)` in the critical-value spectral sequence.

## Main definitions

* `TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence`: the index spectral sequence of
  the four-component model.
* `TauCeti.BottChainData.fourComponentSphereIndexFirstPageXIsoX`: its first page, as the chains of
  the bands.
* `TauCeti.BottChainData.fourComponentSphereIndexPointEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexFundamentalEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexFirstPageEquiv`: the coefficients on the first
  page.
* `TauCeti.BottChainData.fourComponentSphereIndexPointPageEquiv`,
  `TauCeti.BottChainData.fourComponentSphereIndexSouthPolePageEquiv`: the survivors on every page
  `r ≥ 3`.

## Main results

* `TauCeti.BottChainData.fourComponentSphereIndexPointEquiv_page_two_d`,
  `TauCeti.BottChainData.fourComponentSphereIndexFundamentalEquiv_page_two_d`,
  `TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero`:
  the first differentials.
* `TauCeti.BottChainData.isZero_fourComponentSphereIndexSpectralSequence_page_X`,
  `TauCeti.BottChainData.fourComponentSphereIndexSpectralSequence_page_d_eq_zero`: degeneration at
  `E²`.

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

namespace FourComponentSphereComponent

/-- `C₃` is the only critical component of `5z/4 - z³` of negative-normal rank `1`. -/
theorem eq_highCircle_of_rank_eq {D : FourComponentSphereComponent}
    (h : rank D = rank highCircle) : D = highCircle := by
  cases D <;> simp_all

/-- `S` is the only critical component of `5z/4 - z³` of negative-normal rank `2`. -/
theorem eq_southPole_of_rank_eq {D : FourComponentSphereComponent}
    (h : rank D = rank southPole) : D = southPole := by
  cases D <;> simp_all

end FourComponentSphereComponent

namespace BottChainData

variable {R : Type*} [Ring R]

open FourComponentSphereComponent

/-- The pushforwards of the four-component model strictly lower the negative-normal rank: the
nonzero ones go from `C₃` and `S`, of ranks `1` and `2`, to `C₀` and `N`, of rank `0`. -/
theorem fourComponentSphere_pushforward_eq_zero_of_rank_le (C D : FourComponentSphereComponent)
    (h : (fourComponentSphere R).rank C ≤ (fourComponentSphere R).rank D) :
    (fourComponentSphere R).pushforward C D = 0 := by
  cases C <;> cases D <;> simp [fourComponentSphere_pushforward_southPole_of_ne_lowCircle] at h ⊢

variable (R) in
/-- **The index spectral sequence of the four-component model**: the spectral sequence of the
filtration of its Bott complex by the components of negative-normal rank at most `q`. -/
noncomputable abbrev fourComponentSphereIndexSpectralSequence :=
  (fourComponentSphere R).indexSpectralSequence
    (S := fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C))
    fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem
    fourComponentSphere_pushforward_eq_zero_of_rank_le

variable (R) in
/-- **The first page of the index spectral sequence of the four-component model** at `(p, q)`,
with `p + q = -n`, is the module of chains of total degree `n` on the components of rank `q + 1`.
-/
noncomputable def fourComponentSphereIndexFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X pq ≅
      ((fourComponentSphere R).complexOn (fun C ↦ ((fourComponentSphere R).rank C : ℝ))
        ((fourComponentSphere R).pushforward_eq_zero_of_natCast_rank_le
          fourComponentSphere_pushforward_eq_zero_of_rank_le)
        fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem
        (Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ))).X n :=
  (fourComponentSphere R).spectralSequenceFirstPageXIsoX _ _ _ _ Int.cast_mono
    fourComponentSphere_boundary pq n hn fun _ _ ↦
      (fourComponentSphere R).natCast_rank_eq_of_mem_Ioc pq.2

/-- **The first page of the index spectral sequence of the four-component model vanishes off
`(1, -1)`, `(0, -1)`, `(-1, 0)`, `(-2, 0)` and `(-3, 1)`**, the positions of the point classes of
`C₀` and `N`, of `[C₀]`, of the point class of `C₃`, of `[C₃]` and of `S`. -/
theorem isZero_fourComponentSphereIndexSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h₀ : pq ≠ (1, -1)) (h₁ : pq ≠ (0, -1)) (h₂ : pq ≠ (-1, 0)) (h₃ : pq ≠ (-2, 0))
    (h₄ : pq ≠ (-3, 1)) :
    IsZero (((fourComponentSphereIndexSpectralSequence R).page 2).X pq) := by
  refine IsZero.of_iso (isZero_chainComplexOn_X_coordinateGrading _ fun C hC i hi ↦ ?_)
    (fourComponentSphereIndexFirstPageXIsoX R pq _ (neg_neg _).symm)
  rw [natCast_mem_Ioc_intCast_iff] at hC
  obtain ⟨p, q⟩ := pq
  simp only [Prod.mk.injEq, ne_eq, fourComponentSphere_rank] at h₀ h₁ h₂ h₃ h₄ hC hi ⊢
  cases C <;> fin_cases i <;> simp at hC hi ⊢ <;> omega

section Coefficients

variable (p : FourComponentSphereComponent → Prop) [DecidablePred p]
  (hp : ∀ C E D, p C → p D → ¬p E →
    (fourComponentSphere R).pushforward E D ∘ₗ (fourComponentSphere R).pushforward C E = 0)

variable (R) in
/-- **The chains of total degree `0` on `C₀` and `N`** are `R²`, by the coefficients of the point
classes of `C₀` and `N`. -/
noncomputable def fourComponentSpherePointCoeffEquiv (hC₀ : p lowCircle) (hN : p northPole)
    (hS : ¬p southPole) (hC₃ : ¬p highCircle) :
    ((fourComponentSphere R).restrict p hp).totalDegree
      (restrictGrading p fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C)) 0 ≃ₗ[R]
      R × R where
  toFun x := (x.val lowCircle 0, x.val northPole 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Pi.single lowCircle (Pi.single 0 r.1) + Pi.single northPole (fun _ ↦ r.2),
    (mem_totalDegree_iff _ _).2 fun C ↦ by
      cases C
      · rw [restrictGrading_of_pos _ hC₀, mem_coordinateGrading_iff]
        intro i hi
        fin_cases i <;> simp_all
      · rw [restrictGrading_of_neg _ hS]
        simp
      · rw [restrictGrading_of_pos _ hN]
        simp
      · rw [restrictGrading_of_neg _ hC₃]
        simp⟩
  left_inv x := by
    refine Subtype.ext (funext fun C ↦ funext fun i ↦ ?_)
    have hx := (mem_totalDegree_iff _ _).1 x.property C
    cases C
    · rw [restrictGrading_of_pos _ hC₀, restrict_rank, mem_coordinateGrading_iff] at hx
      fin_cases i
      · simp
      · simp [hx 1 (by simp)]
    · simp [eq_zero_of_mem_restrictGrading _ hx hS]
    · simp [Fin.fin_one_eq_zero i]
    · simp [eq_zero_of_mem_restrictGrading _ hx hC₃]
  right_inv r := by simp

/-- The identification of the chains of total degree `0` on `C₀` and `N` with `R²` takes the
coefficients of the point classes of `C₀` and `N`. -/
@[simp]
theorem fourComponentSpherePointCoeffEquiv_apply (hC₀ : p lowCircle) (hN : p northPole)
    (hS : ¬p southPole) (hC₃ : ¬p highCircle) (x) :
    fourComponentSpherePointCoeffEquiv R p hp hC₀ hN hS hC₃ x =
      (x.val lowCircle 0, x.val northPole 0) :=
  (rfl)

/-- The inverse of the identification of the chains of total degree `0` on `C₀` and `N` with `R²`
sends `(a, b)` to `a` times the point class of `C₀` plus `b` times `N`. -/
@[simp]
theorem fourComponentSpherePointCoeffEquiv_symm_apply_coe (hC₀ : p lowCircle) (hN : p northPole)
    (hS : ¬p southPole) (hC₃ : ¬p highCircle) (r : R × R) :
    ((fourComponentSpherePointCoeffEquiv R p hp hC₀ hN hS hC₃).symm r).val =
      Pi.single lowCircle (Pi.single 0 r.1) + Pi.single northPole (fun _ ↦ r.2) :=
  (rfl)

variable (R) in
/-- **The chains of total degree `1` on `C₀` and `N`** are `R`, by the coefficient of `[C₀]`: the
point `N` carries no chain of degree `1`. -/
noncomputable def fourComponentSphereFundamentalCoeffEquiv (hC₀ : p lowCircle)
    (hS : ¬p southPole) (hC₃ : ¬p highCircle) :
    ((fourComponentSphere R).restrict p hp).totalDegree
      (restrictGrading p fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C)) 1 ≃ₗ[R]
      R where
  toFun x := x.val lowCircle 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Pi.single lowCircle (Pi.single 1 r),
    (mem_totalDegree_iff _ _).2 fun C ↦ by
      cases C
      · rw [restrictGrading_of_pos _ hC₀, mem_coordinateGrading_iff]
        intro i hi
        fin_cases i <;> simp_all
      · rw [restrictGrading_of_neg _ hS]
        simp
      · by_cases hN : p northPole
        · rw [restrictGrading_of_pos _ hN]
          simp
        · rw [restrictGrading_of_neg _ hN]
          simp
      · rw [restrictGrading_of_neg _ hC₃]
        simp⟩
  left_inv x := by
    refine Subtype.ext (funext fun C ↦ funext fun i ↦ ?_)
    have hx := (mem_totalDegree_iff _ _).1 x.property C
    cases C
    · rw [restrictGrading_of_pos _ hC₀, restrict_rank, mem_coordinateGrading_iff] at hx
      fin_cases i
      · simp [hx 0 (by simp)]
      · simp
    · simp [eq_zero_of_mem_restrictGrading _ hx hS]
    · by_cases hN : p northPole
      · rw [restrictGrading_of_pos _ hN, restrict_rank, mem_coordinateGrading_iff] at hx
        simp [hx i (by simp)]
      · simp [eq_zero_of_mem_restrictGrading _ hx hN]
    · simp [eq_zero_of_mem_restrictGrading _ hx hC₃]
  right_inv r := by simp

/-- The identification of the chains of total degree `1` on `C₀` and `N` with `R` takes the
coefficient of `[C₀]`. -/
@[simp]
theorem fourComponentSphereFundamentalCoeffEquiv_apply (hC₀ : p lowCircle) (hS : ¬p southPole)
    (hC₃ : ¬p highCircle) (x) :
    fourComponentSphereFundamentalCoeffEquiv R p hp hC₀ hS hC₃ x = x.val lowCircle 1 :=
  (rfl)

/-- The inverse of the identification of the chains of total degree `1` on `C₀` and `N` with `R`
sends `a` to `a [C₀]`. -/
@[simp]
theorem fourComponentSphereFundamentalCoeffEquiv_symm_apply_coe (hC₀ : p lowCircle)
    (hS : ¬p southPole) (hC₃ : ¬p highCircle) (r : R) :
    ((fourComponentSphereFundamentalCoeffEquiv R p hp hC₀ hS hC₃).symm r).val =
      Pi.single lowCircle (Pi.single 1 r) :=
  (rfl)

end Coefficients

/-- `C₀` lies in the band `-1` of the index filtration of the four-component model, of the
components of rank `0`. -/
theorem natCast_fourComponentSphere_rank_lowCircle_mem_Ioc :
    ((fourComponentSphere R).rank lowCircle : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ) :=
  (natCast_mem_Ioc_intCast_iff _ _).2 (by simp)

/-- `N` lies in the band `-1` of the index filtration of the four-component model, of the
components of rank `0`. -/
theorem natCast_fourComponentSphere_rank_northPole_mem_Ioc :
    ((fourComponentSphere R).rank northPole : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ) :=
  (natCast_mem_Ioc_intCast_iff _ _).2 (by simp)

/-- `S`, of rank `2`, does not lie in the band `-1` of the index filtration of the four-component
model. -/
theorem natCast_fourComponentSphere_rank_southPole_notMem_Ioc :
    ((fourComponentSphere R).rank southPole : ℝ) ∉ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ) :=
  (natCast_mem_Ioc_intCast_iff _ _).not.2 (by simp)

/-- `C₃`, of rank `1`, does not lie in the band `-1` of the index filtration of the four-component
model. -/
theorem natCast_fourComponentSphere_rank_highCircle_notMem_Ioc :
    ((fourComponentSphere R).rank highCircle : ℝ) ∉ Ioc ((-1 : ℤ) : ℝ) ((-1 + 1 : ℤ) : ℝ) :=
  (natCast_mem_Ioc_intCast_iff _ _).not.2 (by simp)

/-- If no other component of the four-component model has the rank `λ_C` of `C`, then `C` is the
only component in the band `λ_C - 1` of its index filtration. -/
theorem natCast_fourComponentSphere_rank_mem_Ioc_iff {C : FourComponentSphereComponent}
    (hC : ∀ D, FourComponentSphereComponent.rank D = FourComponentSphereComponent.rank C → D = C)
    {q : ℤ} (hq : q = FourComponentSphereComponent.rank C - 1) (D : FourComponentSphereComponent) :
    ((fourComponentSphere R).rank D : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ) ↔ D = C := by
  rw [natCast_mem_Ioc_intCast_iff, hq, sub_add_cancel, fourComponentSphere_rank, Nat.cast_inj]
  exact ⟨hC D, by rintro rfl; rfl⟩

variable (R) in
/-- **The first page of the index spectral sequence at `(1, -1)`**, `E¹_(0,0) = R²`: the
coefficients of the point classes of `C₀` and `N`, the two components of rank `0`. -/
noncomputable def fourComponentSphereIndexPointEquiv :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X (1, -1) ≃ₗ[R] R × R :=
  (fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).toLinearEquiv ≪≫ₗ
    fourComponentSpherePointCoeffEquiv R _ _ natCast_fourComponentSphere_rank_lowCircle_mem_Ioc
      natCast_fourComponentSphere_rank_northPole_mem_Ioc
      natCast_fourComponentSphere_rank_southPole_notMem_Ioc
      natCast_fourComponentSphere_rank_highCircle_notMem_Ioc

/-- The identification of the first page at `(1, -1)` with `R²` takes the coefficients of the
point classes of `C₀` and `N` of the corresponding chain. -/
theorem fourComponentSphereIndexPointEquiv_apply
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (1, -1)) :
    fourComponentSphereIndexPointEquiv R x =
      (((fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).hom.hom x).val
          lowCircle 0,
        ((fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).hom.hom x).val
          northPole 0) :=
  (rfl)

/-- The inverse of the identification of the first page at `(1, -1)` with `R²` sends `(a, b)` to
the class of the chain `a` times the point class of `C₀` plus `b` times `N`. -/
theorem fourComponentSphereIndexPointEquiv_symm_apply (r : R × R) :
    (fourComponentSphereIndexPointEquiv R).symm r =
      (fourComponentSphereIndexFirstPageXIsoX R (1, -1) 0 (by norm_num)).inv.hom
        ((fourComponentSpherePointCoeffEquiv R _ _
          natCast_fourComponentSphere_rank_lowCircle_mem_Ioc
          natCast_fourComponentSphere_rank_northPole_mem_Ioc
          natCast_fourComponentSphere_rank_southPole_notMem_Ioc
          natCast_fourComponentSphere_rank_highCircle_notMem_Ioc).symm r) :=
  (rfl)

variable (R) in
/-- **The first page of the index spectral sequence at `(0, -1)`**, `E¹_(0,1) = R`: the coefficient
of the fundamental class `[C₀]`. -/
noncomputable def fourComponentSphereIndexFundamentalEquiv :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X (0, -1) ≃ₗ[R] R :=
  (fourComponentSphereIndexFirstPageXIsoX R (0, -1) 1 (by norm_num)).toLinearEquiv ≪≫ₗ
    fourComponentSphereFundamentalCoeffEquiv R _ _
      natCast_fourComponentSphere_rank_lowCircle_mem_Ioc
      natCast_fourComponentSphere_rank_southPole_notMem_Ioc
      natCast_fourComponentSphere_rank_highCircle_notMem_Ioc

/-- The identification of the first page at `(0, -1)` with `R` takes the coefficient of `[C₀]` of
the corresponding chain. -/
theorem fourComponentSphereIndexFundamentalEquiv_apply
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (0, -1)) :
    fourComponentSphereIndexFundamentalEquiv R x =
      ((fourComponentSphereIndexFirstPageXIsoX R (0, -1) 1 (by norm_num)).hom.hom x).val
        lowCircle 1 :=
  (rfl)

/-- The inverse of the identification of the first page at `(0, -1)` with `R` sends `a` to the
class of `a [C₀]`. -/
theorem fourComponentSphereIndexFundamentalEquiv_symm_apply (r : R) :
    (fourComponentSphereIndexFundamentalEquiv R).symm r =
      (fourComponentSphereIndexFirstPageXIsoX R (0, -1) 1 (by norm_num)).inv.hom
        ((fourComponentSphereFundamentalCoeffEquiv R _ _
          natCast_fourComponentSphere_rank_lowCircle_mem_Ioc
          natCast_fourComponentSphere_rank_southPole_notMem_Ioc
          natCast_fourComponentSphere_rank_highCircle_notMem_Ioc).symm r) :=
  (rfl)

variable (R) in
/-- **The first page of the index spectral sequence at a coordinate of a component alone in its
rank**: if no other component has the rank of `C`, then at the position
`pq = (-n - λ_C + 1, λ_C - 1)` of the coordinate `i` of the chains on `C`, in total degree
`n = i + λ_C`, the first page is `R`, by the coefficient of that coordinate. This applies to `C₃`
and `S`. -/
noncomputable def fourComponentSphereIndexFirstPageEquiv (C : FourComponentSphereComponent)
    (hC : ∀ D, FourComponentSphereComponent.rank D = FourComponentSphereComponent.rank C → D = C)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C)
    (hpq : pq = (-n - FourComponentSphereComponent.rank C + 1,
      (FourComponentSphereComponent.rank C : ℤ) - 1)) :
    ((fourComponentSphereIndexSpectralSequence R).page 2).X pq ≃ₗ[R] R :=
  (fourComponentSphereIndexFirstPageXIsoX R pq n (by rw [hpq]; ring)).toLinearEquiv ≪≫ₗ
    (fourComponentSphere R).restrictTotalDegreeCoordinateEquiv _ _
      (natCast_fourComponentSphere_rank_mem_Ioc_iff hC (congrArg Prod.snd hpq)) i
      (by simpa using hn)

/-- The identification of the first page at a coordinate of a component alone in its rank with `R`
takes the coefficient of that coordinate of the corresponding chain. -/
theorem fourComponentSphereIndexFirstPageEquiv_apply (C : FourComponentSphereComponent)
    (hC : ∀ D, FourComponentSphereComponent.rank D = FourComponentSphereComponent.rank C → D = C)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C)
    (hpq : pq = (-n - FourComponentSphereComponent.rank C + 1,
      (FourComponentSphereComponent.rank C : ℤ) - 1))
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X pq) :
    fourComponentSphereIndexFirstPageEquiv R C hC i pq n hn hpq x =
      ((fourComponentSphereIndexFirstPageXIsoX R pq n (by rw [hpq]; ring)).hom.hom x).val C i :=
  -- `LinearEquiv.trans_apply` holds by definition, and the chains of the band are the terms of its
  -- complex only after unfolding `chainComplexOn`, which `rw` does not see through.
  (fourComponentSphere R).restrictTotalDegreeCoordinateEquiv_apply _ _ _ i _ _

/-- The inverse of the identification of the first page at a coordinate of a component alone in its
rank with `R` sends `a` to the class of `a` times that coordinate. -/
theorem fourComponentSphereIndexFirstPageEquiv_symm_apply (C : FourComponentSphereComponent)
    (hC : ∀ D, FourComponentSphereComponent.rank D = FourComponentSphereComponent.rank C → D = C)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C)
    (hpq : pq = (-n - FourComponentSphereComponent.rank C + 1,
      (FourComponentSphereComponent.rank C : ℤ) - 1))
    (a : R) :
    (fourComponentSphereIndexFirstPageEquiv R C hC i pq n hn hpq).symm a =
      (fourComponentSphereIndexFirstPageXIsoX R pq n (by rw [hpq]; ring)).inv.hom
        (((fourComponentSphere R).restrictTotalDegreeCoordinateEquiv _ _
          (natCast_fourComponentSphere_rank_mem_Ioc_iff hC (congrArg Prod.snd hpq)) i
          (by simpa using hn)).symm a) :=
  (rfl)

/-- **The first differential of the index spectral sequence of the four-component model.** Under
the identifications of the first page with the chains of the bands
(`TauCeti.BottChainData.fourComponentSphereIndexFirstPageXIsoX`), the differential from `pq` to
`pq'` sends the class of a chain `x` of the upper band to the part on the lower band of its Bott
differential. -/
theorem fourComponentSphereIndexFirstPageXIsoX_hom_page_two_d (pq pq' : ℤ × ℤ) (n n' : ℤ)
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X pq)
    (hp : pq'.1 = pq.1 + 2 := by norm_num) (hq : pq.2 = pq'.2 + 1 := by norm_num)
    (hn : pq.1 + pq.2 = -n := by norm_num) (hn' : pq'.1 + pq'.2 = -n' := by norm_num) :
    ((fourComponentSphereIndexFirstPageXIsoX R pq' n' hn').hom.hom
        (((fourComponentSphereIndexSpectralSequence R).page 2).d pq pq' x)).val =
      restrictProj R (fun C ↦ ((fourComponentSphere R).rank C : ℝ) ∈
          Ioc (pq'.2 : ℝ) ((pq'.2 + 1 : ℤ) : ℝ))
        ((fourComponentSphere R).differential
          ((fourComponentSphereIndexFirstPageXIsoX R pq n hn).hom.hom x).val) :=
  (fourComponentSphere R).spectralSequenceFirstPageXIsoX_hom_page_two_d _ _ _ _
    Int.cast_mono fourComponentSphere_boundary hp hq hn hn'
    (fun _ _ ↦ natCast_rank_eq_of_mem_Ioc _ _) (fun _ _ ↦ natCast_rank_eq_of_mem_Ioc _ _) x

/-- **The first differential of the index spectral sequence from `C₃` to the components of rank
`0`**, `E¹_(1,0) → E¹_(0,0)`, is `c ↦ (-c, c)` in the bases given by the point classes of `C₃`, and
of `C₀` and `N`: the correspondence `-φ_*` to `C₀` and the augmentation to `N`. -/
theorem fourComponentSphereIndexPointEquiv_page_two_d
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (-1, 0)) :
    fourComponentSphereIndexPointEquiv R
        (((fourComponentSphereIndexSpectralSequence R).page 2).d (-1, 0) (1, -1) x) =
      (-fourComponentSphereIndexFirstPageEquiv R highCircle (fun _ ↦ eq_highCircle_of_rank_eq) 0
          (-1, 0) 1 (by simp) (by simp) x,
        fourComponentSphereIndexFirstPageEquiv R highCircle (fun _ ↦ eq_highCircle_of_rank_eq) 0
          (-1, 0) 1 (by simp) (by simp) x) := by
  rw [fourComponentSphereIndexPointEquiv_apply, fourComponentSphereIndexFirstPageEquiv_apply,
    fourComponentSphereIndexFirstPageXIsoX_hom_page_two_d (-1, 0) (1, -1) 1 0]
  simp [restrictProj_apply]

/-- **The first differential of the index spectral sequence from `[C₃]` to `[C₀]`**,
`E¹_(1,1) → E¹_(0,1)`, is `-1` in the bases given by the fundamental classes: the correspondence
from `C₃` to `C₀` is `-φ_*`. -/
theorem fourComponentSphereIndexFundamentalEquiv_page_two_d
    (x : ((fourComponentSphereIndexSpectralSequence R).page 2).X (-2, 0)) :
    fourComponentSphereIndexFundamentalEquiv R
        (((fourComponentSphereIndexSpectralSequence R).page 2).d (-2, 0) (0, -1) x) =
      -fourComponentSphereIndexFirstPageEquiv R highCircle (fun _ ↦ eq_highCircle_of_rank_eq) 1
        (-2, 0) 2 (by simp) (by simp) x := by
  -- the chain of `x` on the band of `C₃` vanishes on `S`
  have hS := (fourComponentSphere R).apply_eq_zero_of_mem_restrict_totalDegree _ _
    ((fourComponentSphereIndexFirstPageXIsoX R (-2, 0) 2 (by norm_num)).hom.hom x).property
    (C := southPole) ((natCast_mem_Ioc_intCast_iff _ _).not.2 (by simp))
  rw [fourComponentSphereIndexFundamentalEquiv_apply, fourComponentSphereIndexFirstPageEquiv_apply,
    fourComponentSphereIndexFirstPageXIsoX_hom_page_two_d (-2, 0) (0, -1) 2 1]
  simp [restrictProj_apply, hS]

/-- **The first differential of the index spectral sequence out of `S` vanishes**: `S` has rank
`2` and its only trajectories go to `C₀`, of rank `0`, so none reaches the component `C₃` of rank
`1`. -/
theorem fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero :
    ((fourComponentSphereIndexSpectralSequence R).page 2).d (-3, 1) (-1, 0) = 0 := by
  ext x
  refine (fourComponentSphereIndexFirstPageEquiv R highCircle (fun _ ↦ eq_highCircle_of_rank_eq) 0
    (-1, 0) 1 (by simp) (by simp)).injective ?_
  rw [fourComponentSphereIndexFirstPageEquiv_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    map_zero, fourComponentSphereIndexFirstPageXIsoX_hom_page_two_d (-3, 1) (-1, 0) 2 1]
  simp [restrictProj_apply]

/-- The first differential of the index spectral sequence out of the point classes of `C₀` and `N`
vanishes: its target at `(3, -2)` is zero. -/
theorem fourComponentSphereIndexSpectralSequence_page_two_d_one_neg_one_eq_zero :
    ((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1) (3, -2) = 0 :=
  (isZero_fourComponentSphereIndexSpectralSequence_page_two_X (3, -2) (by simp) (by simp)
    (by simp) (by simp) (by simp)).eq_of_tgt _ _

/-- The first differential of the index spectral sequence from `[C₃]` to `[C₀]` is bijective. -/
theorem fourComponentSphereIndexSpectralSequence_page_two_d_neg_two_zero_bijective :
    Function.Bijective
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (-2, 0) (0, -1)) := by
  -- the differential followed by one linear equivalence is another one, up to sign
  refine (EquivLike.comp_bijective _ (fourComponentSphereIndexFundamentalEquiv R)).1 ?_
  rw [Function.comp_def, funext fourComponentSphereIndexFundamentalEquiv_page_two_d]
  exact (LinearEquiv.neg R).bijective.comp (LinearEquiv.bijective _)

/-- The first differential of the index spectral sequence from the point class of `C₃` to the
components of rank `0` is injective. -/
theorem fourComponentSphereIndexSpectralSequence_page_two_d_neg_one_zero_injective :
    Function.Injective
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (-1, 0) (1, -1)) := by
  intro x y hxy
  have h := congrArg (fun z ↦ (fourComponentSphereIndexPointEquiv R z).2) hxy
  simp only [fourComponentSphereIndexPointEquiv_page_two_d] at h
  exact (LinearEquiv.injective _) h

/-- **`E^∞` of the index spectral sequence of the four-component model vanishes off `(1, -1)` and
`(-3, 1)`.** From the second page (numbered `3`) on, only the point classes of the components of
rank `0` modulo the boundary of the point class of `C₃`, and `S`, survive: the first differential
from `[C₃]` to `[C₀]` is an isomorphism, and the one from the point class of `C₃` is injective while
nothing reaches it. -/
theorem isZero_fourComponentSphereIndexSpectralSequence_page_X (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) (h₀ : pq ≠ (1, -1)) (h₄ : pq ≠ (-3, 1)) :
    IsZero (((fourComponentSphereIndexSpectralSequence R).page r).X pq) := by
  set E := fourComponentSphereIndexSpectralSequence R
  have hz (pq' : ℤ × ℤ) (h : pq'.2 < -1 ∨ 1 < pq'.2) : IsZero ((E.page 2).X pq') := by
    refine isZero_fourComponentSphereIndexSpectralSequence_page_two_X pq' ?_ ?_ ?_ ?_ ?_ <;>
    · rintro rfl
      simp at h
  refine E.isZero_page_X_of_le (r := 3) (by norm_num) ?_ r hr
  have hb := fourComponentSphereIndexSpectralSequence_page_two_d_neg_two_zero_bijective (R := R)
  have := (ModuleCat.epi_iff_surjective _).2 hb.2
  have := (ModuleCat.mono_iff_injective _).2 hb.1
  have := (ModuleCat.mono_iff_injective _).2
    (fourComponentSphereIndexSpectralSequence_page_two_d_neg_one_zero_injective (R := R))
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
      ((isZero_fourComponentSphereIndexSpectralSequence_page_two_X _ (by simp) (by simp)
        (by simp) (by simp) (by simp)).eq_of_src _ _)
  exact E.isZero_page_X_of_le le_rfl
    (isZero_fourComponentSphereIndexSpectralSequence_page_two_X pq h₀ h₁ h₂ h₃ h₄) 3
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

/-- On the second page (numbered `3`) of the index spectral sequence of the four-component model,
every object joined to `(1, -1)` or `(-3, 1)` by a differential vanishes. -/
private theorem isZero_fourComponentSphereIndexSpectralSequence_page_three_X_of_rel (r : ℤ)
    {pq pq' : ℤ × ℤ} (hpq : pq = (1, -1) ∨ pq = (-3, 1))
    (h : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq' pq) :
    IsZero (((fourComponentSphereIndexSpectralSequence R).page 3).X pq') := by
  refine isZero_fourComponentSphereIndexSpectralSequence_page_X 3 le_rfl pq' ?_ ?_ <;>
  · rcases hpq with rfl | rfl <;> rcases h with h | h <;> rintro rfl <;>
      simp [ComplexShape.up'] at h <;> omega

variable (R) in
/-- **`S` from the first page on.** On every page `r ≥ 3` the object of the index spectral sequence
of the four-component model at `(-3, 1)` is that of the first page: on the first page the
differential out of it vanishes and the object before it is zero, and from the second page
(numbered `3`) on the objects next to it vanish. -/
noncomputable def fourComponentSphereIndexSouthPolePageXIso (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereIndexSpectralSequence R).page r).X (-3, 1) ≅
      ((fourComponentSphereIndexSpectralSequence R).page 2).X (-3, 1) :=
  ((fourComponentSphereIndexSpectralSequence R).pageXIsoOfStabilises _ 3 (by norm_num)
      ((fourComponentSphereIndexSpectralSequence R).stabilisesAt_of_forall_isZero (by norm_num)
        fun s _ _ h ↦ isZero_fourComponentSphereIndexSpectralSequence_page_three_X_of_rel s
          (Or.inr rfl) h)
      r hr).symm ≪≫
    ((fourComponentSphereIndexSpectralSequence R).iso 2 3 (-3, 1)).symm ≪≫
    (((fourComponentSphereIndexSpectralSequence R).page 2).isoHomologyπ (-5, 2) (-3, 1)
      ((ComplexShape.up' _).prev_eq' (by simp [ComplexShape.up']))
      ((isZero_fourComponentSphereIndexSpectralSequence_page_two_X _ (by simp) (by simp)
        (by simp) (by simp) (by simp)).eq_of_src _ _)).symm ≪≫
    ((fourComponentSphereIndexSpectralSequence R).page 2).iCyclesIso (-3, 1) (-1, 0)
      ((ComplexShape.up' _).next_eq' (by simp [ComplexShape.up']))
      fourComponentSphereIndexSpectralSequence_page_two_d_neg_three_one_eq_zero

variable (R) in
/-- **`E^∞_(2,0) = R` for the index spectral sequence of the four-component model**: on every page
`r ≥ 3` the object at `(-3, 1)` is the first page, spanned by `S`. -/
noncomputable def fourComponentSphereIndexSouthPolePageEquiv (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereIndexSpectralSequence R).page r).X (-3, 1) ≃ₗ[R] R :=
  (fourComponentSphereIndexSouthPolePageXIso R r hr).toLinearEquiv ≪≫ₗ
    fourComponentSphereIndexFirstPageEquiv R southPole (fun _ ↦ eq_southPole_of_rank_eq) 0 (-3, 1) 2
      (by simp) (by simp)

/-- The identification of the index spectral sequence of the four-component model at `(-3, 1)` with
`R` on the page `r ≥ 3` is that of the first page. -/
@[simp]
theorem fourComponentSphereIndexSouthPolePageEquiv_apply (r : ℤ) (hr : 3 ≤ r)
    (x : ((fourComponentSphereIndexSpectralSequence R).page r).X (-3, 1)) :
    fourComponentSphereIndexSouthPolePageEquiv R r hr x =
      fourComponentSphereIndexFirstPageEquiv R southPole (fun _ ↦ eq_southPole_of_rank_eq) 0 (-3, 1)
        2 (by simp) (by simp) ((fourComponentSphereIndexSouthPolePageXIso R r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the index spectral sequence of the four-component model
at `(-3, 1)` with `R` on the page `r ≥ 3` is that of the first page. -/
theorem fourComponentSphereIndexSouthPolePageEquiv_symm_apply (r : ℤ) (hr : 3 ≤ r) (a : R) :
    (fourComponentSphereIndexSouthPolePageEquiv R r hr).symm a =
      (fourComponentSphereIndexSouthPolePageXIso R r hr).inv.hom
        ((fourComponentSphereIndexFirstPageEquiv R southPole (fun _ ↦ eq_southPole_of_rank_eq) 0
          (-3, 1) 2 (by simp) (by simp)).symm a) :=
  (rfl)

variable (R) in
/-- The sum of the coefficients of the point classes of `C₀` and `N` of an element of the kernel of
the first differential at `(1, -1)`. -/
private noncomputable def fourComponentSphereIndexPointSum :
    LinearMap.ker
      (((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1) (3, -2)).hom →ₗ[R] R :=
  (LinearMap.fst R R R + LinearMap.snd R R R) ∘ₗ
    (fourComponentSphereIndexPointEquiv R).toLinearMap ∘ₗ Submodule.subtype _

private theorem fourComponentSphereIndexPointSum_apply
    (z : LinearMap.ker (((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1)
      (3, -2)).hom) :
    fourComponentSphereIndexPointSum R z =
      (fourComponentSphereIndexPointEquiv R z).1 + (fourComponentSphereIndexPointEquiv R z).2 :=
  (rfl)

private theorem fourComponentSphereIndexPointSum_surjective :
    Function.Surjective (fourComponentSphereIndexPointSum R) :=
  fun a ↦ ⟨⟨(fourComponentSphereIndexPointEquiv R).symm (a, 0), by
    simp [fourComponentSphereIndexSpectralSequence_page_two_d_one_neg_one_eq_zero]⟩, by
      simp [fourComponentSphereIndexPointSum_apply]⟩

/-- The sum of the coefficients of the point classes of `C₀` and `N` vanishes exactly on the
boundaries `(-c, c)` of the point class of `C₃`. -/
private theorem fourComponentSphereIndexPointSum_eq_zero_iff
    (z : LinearMap.ker (((fourComponentSphereIndexSpectralSequence R).page 2 le_rfl).d (1, -1)
      (3, -2)).hom) :
    fourComponentSphereIndexPointSum R z = 0 ↔
      (z : ((fourComponentSphereIndexSpectralSequence R).page 2 le_rfl).X (1, -1)) ∈
        LinearMap.range (((fourComponentSphereIndexSpectralSequence R).page 2 le_rfl).d (-1, 0)
          (1, -1)).hom := by
  rw [fourComponentSphereIndexPointSum_apply, LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨(fourComponentSphereIndexFirstPageEquiv R highCircle
      (fun _ ↦ eq_highCircle_of_rank_eq) 0 (-1, 0) 1 (by simp) (by simp)).symm
        (fourComponentSphereIndexPointEquiv R z).2,
      (fourComponentSphereIndexPointEquiv R).injective ?_⟩
    rw [fourComponentSphereIndexPointEquiv_page_two_d, LinearEquiv.apply_symm_apply]
    exact Prod.ext (eq_neg_of_add_eq_zero_left h).symm rfl
  · rintro ⟨w, hw⟩
    have := fourComponentSphereIndexPointEquiv_page_two_d (R := R) w
    rw [hw] at this
    simp [this]

variable (R) in
/-- **`E²_(0,0) = R` for the index spectral sequence of the four-component model**: the second page
(numbered `3`) at `(1, -1)` is the quotient of `R²`, spanned by the point classes of `C₀` and `N`,
by the boundaries `(-c, c)` of the point class of `C₃`, identified with `R` by the sum of the two
coefficients. -/
noncomputable def fourComponentSphereIndexPointPageThreeEquiv :
    ((fourComponentSphereIndexSpectralSequence R).page 3).X (1, -1) ≃ₗ[R] R :=
  ((fourComponentSphereIndexSpectralSequence R).iso 2 3 (1, -1)).symm.toLinearEquiv ≪≫ₗ
    ((fourComponentSphereIndexSpectralSequence R).page 2).homologyLinearEquivOfSurjective
      ((ComplexShape.up' _).next_eq' (by simp [ComplexShape.up']))
      ((ComplexShape.up' _).prev_eq' (by simp [ComplexShape.up']))
      (fourComponentSphereIndexPointSum R) fourComponentSphereIndexPointSum_surjective
      fourComponentSphereIndexPointSum_eq_zero_iff

/-- The identification of the second page at `(1, -1)` with `R` sends the class of an element of
the kernel of the first differential to the sum of its coefficients of the point classes of `C₀`
and `N`. -/
@[simp]
theorem fourComponentSphereIndexPointPageThreeEquiv_iso_hom
    (z : LinearMap.ker (((fourComponentSphereIndexSpectralSequence R).page 2).d (1, -1)
      (3, -2)).hom) :
    fourComponentSphereIndexPointPageThreeEquiv R
        (((fourComponentSphereIndexSpectralSequence R).iso 2 3 (1, -1)).hom.hom
          (((fourComponentSphereIndexSpectralSequence R).page 2).moduleCatKerHomologyClass
            ((ComplexShape.up' _).next_eq' (by simp [ComplexShape.up'])) z)) =
      (fourComponentSphereIndexPointEquiv R z).1 + (fourComponentSphereIndexPointEquiv R z).2 := by
  simp [fourComponentSphereIndexPointPageThreeEquiv, fourComponentSphereIndexPointSum_apply]

/-- The inverse of the identification of the second page at `(1, -1)` with `R` sends `a` to the
class of `a` times the point class of `C₀`. -/
theorem fourComponentSphereIndexPointPageThreeEquiv_symm_apply (a : R) :
    (fourComponentSphereIndexPointPageThreeEquiv R).symm a =
      ((fourComponentSphereIndexSpectralSequence R).iso 2 3 (1, -1)).hom.hom
        (((fourComponentSphereIndexSpectralSequence R).page 2).moduleCatKerHomologyClass
          (m := (3, -2)) ((ComplexShape.up' _).next_eq' (by simp [ComplexShape.up']))
          ⟨(fourComponentSphereIndexPointEquiv R).symm (a, 0), by
            simp [fourComponentSphereIndexSpectralSequence_page_two_d_one_neg_one_eq_zero]⟩) := by
  rw [LinearEquiv.symm_apply_eq, fourComponentSphereIndexPointPageThreeEquiv_iso_hom]
  simp

variable (R) in
/-- **The point classes from the second page on.** On every page `r ≥ 3` the object of the index
spectral sequence of the four-component model at `(1, -1)` is that of the second page (numbered
`3`): from that page on the objects next to it vanish. -/
noncomputable def fourComponentSphereIndexPointPageXIso (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereIndexSpectralSequence R).page r).X (1, -1) ≅
      ((fourComponentSphereIndexSpectralSequence R).page 3).X (1, -1) :=
  ((fourComponentSphereIndexSpectralSequence R).pageXIsoOfStabilises _ 3 (by norm_num)
    ((fourComponentSphereIndexSpectralSequence R).stabilisesAt_of_forall_isZero (by norm_num)
      fun s _ _ h ↦ isZero_fourComponentSphereIndexSpectralSequence_page_three_X_of_rel s
        (Or.inl rfl) h)
    r hr).symm

variable (R) in
/-- **`E^∞_(0,0) = R` for the index spectral sequence of the four-component model**: on every page
`r ≥ 3` the object at `(1, -1)` is that of the second page (numbered `3`), identified with `R` by
the sum of the coefficients of the point classes of `C₀` and `N`. -/
noncomputable def fourComponentSphereIndexPointPageEquiv (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereIndexSpectralSequence R).page r).X (1, -1) ≃ₗ[R] R :=
  (fourComponentSphereIndexPointPageXIso R r hr).toLinearEquiv ≪≫ₗ
    fourComponentSphereIndexPointPageThreeEquiv R

/-- The identification of the index spectral sequence of the four-component model at `(1, -1)` with
`R` on the page `r ≥ 3` is that of the second page (numbered `3`). -/
@[simp]
theorem fourComponentSphereIndexPointPageEquiv_apply (r : ℤ) (hr : 3 ≤ r)
    (x : ((fourComponentSphereIndexSpectralSequence R).page r).X (1, -1)) :
    fourComponentSphereIndexPointPageEquiv R r hr x =
      fourComponentSphereIndexPointPageThreeEquiv R
        ((fourComponentSphereIndexPointPageXIso R r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the index spectral sequence of the four-component model
at `(1, -1)` with `R` on the page `r ≥ 3` is that of the second page (numbered `3`). -/
theorem fourComponentSphereIndexPointPageEquiv_symm_apply (r : ℤ) (hr : 3 ≤ r) (a : R) :
    (fourComponentSphereIndexPointPageEquiv R r hr).symm a =
      (fourComponentSphereIndexPointPageXIso R r hr).inv.hom
        ((fourComponentSphereIndexPointPageThreeEquiv R).symm a) :=
  (rfl)

end BottChainData

end TauCeti
