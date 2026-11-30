/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.FirstDifferential
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Data.Int.Interval

/-!
# The critical-value spectral sequences of the two-cap and four-component sphere models

The finite Bott models `TauCeti.BottChainData.twoCapSphere` and
`TauCeti.BottChainData.fourComponentSphere` of `z²` and of `5z/4 - z³` on the round sphere are
filtered by critical values (`TauCeti.BottChainData.spectralSequence`). This file computes their
spectral sequences page by page. The filtration only sees the order of the critical values, so the
critical value of a component `C` is replaced by its *level*, the position `p` of `f(C)` among the
critical values `a₀ < ⋯ < a_N` (`TauCeti.TwoCapSphereComponent.level`,
`TauCeti.FourComponentSphereComponent.level`); for `z²` the levels are the values `0` and `1`
themselves. The cut values `q - 1` put the components of level `q` in the `q`th band.

The spectral sequences are indexed as in `CochainComplex.spectralSequence`: the first page is the
page numbered `2`, and the object at `(p, q)` lies in the band `q` and total degree
`n = -(p + q)`. Below, `Eʳ_(s,t)` denotes the classical homological indexing, with `s` the level,
`s + t` the total degree and `Eʳ` the page numbered `r + 1`; the position `(p, q)` is
`(s, t) = (q, -p - 2q)`. Both models have zero internal boundary, so the first page is
the module of chains of the bands (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`), and the
first differential is the part of the Bott differential between adjacent bands
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_page_two_d`).

* **Two caps.** The first page is `R²` at `(-3, 1)`, spanned by the poles `N` and `S`, and `R` at
  `(-1, 0)` and `(0, 0)`, spanned by the fundamental class `[C]` and the point class of the
  equator; it vanishes elsewhere
  (`TauCeti.BottChainData.isZero_twoCapSphereSpectralSequence_page_two_X`).
  In the homological indexing these are `E¹_(1,1) = R²`, `E¹_(0,1) = R` and `E¹_(0,0) = R`. The
  first differential `E¹_(1,1) → E¹_(0,1)` is `(a, b) ↦ a + b`
  (`TauCeti.BottChainData.twoCapSphereEquatorOneEquiv_page_two_d`). It is onto, so `E²_(0,1) = 0`,
  and its kernel, spanned by `N - S`, is `E²_(1,1) = R`
  (`TauCeti.BottChainData.twoCapSpherePolesPageThreeEquiv`). Every later differential vanishes
  (`TauCeti.BottChainData.twoCapSphereSpectralSequence_page_d_eq_zero`), so `E² = E^∞`, with `R` at
  `(-3, 1)` and `(0, 0)` and zero elsewhere
  (`TauCeti.BottChainData.isZero_twoCapSphereSpectralSequence_page_X`,
  `TauCeti.BottChainData.twoCapSpherePolesPageEquiv`,
  `TauCeti.BottChainData.twoCapSphereEquatorZeroPageEquiv`, built on the identifications
  `TauCeti.BottChainData.twoCapSpherePolesPageXIso` and
  `TauCeti.BottChainData.twoCapSphereEquatorZeroPageXIso` of the later pages with the earlier
  ones). By the convergence of the spectral sequence
  (`TauCeti.BottChainData.spectralSequencePageXIsoGraded`) these are the graded pieces of the
  homology of the Bott complex, `R` in the total degrees `2` and `0` and zero in total degree `1`,
  as computed directly in `TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.Basic`.
* **Four components.** Every band contains a single component. The first page is `R` at the
  positions of the coordinates `i` of the chains on the components `C`, the position of total
  degree `i + λ_C` in the band `level C`, and vanishes elsewhere
  (`TauCeti.BottChainData.isZero_fourComponentSphereSpectralSequence_page_two_X`,
  `TauCeti.BottChainData.fourComponentSphereFirstPageEquiv`). These are `(0, 0)` and `(-1, 0)` on
  `C₀`, `(-3, 1)` on `S`, `(-2, 2)` on `N` and `(-4, 3)` and `(-5, 3)` on `C₃`, that is
  `E¹_(s,t) = R` at `(0,0)`, `(0,1)`, `(1,1)`, `(2,-2)`, `(3,-2)` and `(3,-1)`, and zero elsewhere
  (`TauCeti.BottChainData.isZero_fourComponentSphereSpectralSequence_page_two_X_of_ne`). The first
  differentials `E¹_(1,1) → E¹_(0,1)` and `E¹_(3,-2) → E¹_(2,-2)` are `+1` in these bases: the
  correspondence from `S` to `C₀` sends the generator to `[C₀]`, and the augmentation from `C₃` to
  `N` keeps the point class
  (`TauCeti.BottChainData.fourComponentSphereFirstPageEquiv_page_two_d_neg_three_one`,
  `TauCeti.BottChainData.fourComponentSphereFirstPageEquiv_page_two_d_neg_four_three`). They are
  isomorphisms, so on the second page only `(0, 0)` and `(-5, 3)` survive, the point class of `C₀`
  and the fundamental class of `C₃`. These sit in the total degrees `0` and `2`, so every later
  differential vanishes
  (`TauCeti.BottChainData.fourComponentSphereSpectralSequence_page_d_eq_zero`). In particular
  the correspondence of level drop three from `C₃` to `C₀` induces no differential. Its two pieces
  would go from the point class of `C₃` at `(-4, 3)`, killed by the first differential, to the
  surviving point class of `C₀` at `(0, 0)`, and from the surviving `[C₃]` at `(-5, 3)` to `[C₀]`
  at `(-1, 0)`, killed by the first differential. Hence `E² = E^∞`, with `R` at `(0, 0)` and
  `(-5, 3)`, that is at `E^∞_(0,0)` and `E^∞_(3,-1)`, and zero elsewhere
  (`TauCeti.BottChainData.isZero_fourComponentSphereSpectralSequence_page_X`,
  `TauCeti.BottChainData.fourComponentSpherePageEquiv`, built on the identification
  `TauCeti.BottChainData.fourComponentSpherePageXIso` of the later pages with the first): the
  graded pieces of `H₀ = R` and `H₂ = R`.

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

namespace TwoCapSphereComponent

/-- **The levels of the critical components of `z²`**: the values `0` on the equator and `1` at the
poles. -/
def level : TwoCapSphereComponent → ℤ
  | equator => 0
  | northPole => 1
  | southPole => 1

@[simp]
theorem level_equator : level equator = 0 :=
  (rfl)

@[simp]
theorem level_northPole : level northPole = 1 :=
  (rfl)

@[simp]
theorem level_southPole : level southPole = 1 :=
  (rfl)

end TwoCapSphereComponent

namespace FourComponentSphereComponent

/-- **The levels of the critical components of `5z/4 - z³`**: the positions `0, 1, 2, 3` of their
critical values `-5a/6 < -1/4 < 1/4 < 5a/6`, for `a = √(5/12)`. -/
def level : FourComponentSphereComponent → ℤ
  | lowCircle => 0
  | southPole => 1
  | northPole => 2
  | highCircle => 3

@[simp]
theorem level_lowCircle : level lowCircle = 0 :=
  (rfl)

@[simp]
theorem level_southPole : level southPole = 1 :=
  (rfl)

@[simp]
theorem level_northPole : level northPole = 2 :=
  (rfl)

@[simp]
theorem level_highCircle : level highCircle = 3 :=
  (rfl)

end FourComponentSphereComponent

namespace BottChainData

variable {R : Type*} [Ring R]

/-- `TauCeti.intCast_mem_Ioc_sub_one_iff` for the band `q` of the cut values `q ↦ q - 1`, in the
form in which the spectral sequence writes it. -/
private theorem intCast_mem_band_iff {m q : ℤ} :
    (m : ℝ) ∈ Ioc ((q : ℝ) - 1) (((q + 1 : ℤ) : ℝ) - 1) ↔ m = q := by
  rw [Int.cast_add, Int.cast_one, add_sub_cancel_right, intCast_mem_Ioc_sub_one_iff]

/-- Integers in the same band `(q - 1, q]` are equal. -/
private theorem eq_of_intCast_mem_Ioc {ι : Type*} (f : ι → ℤ) (q : ℤ) (C D : ι)
    (hC : (f C : ℝ) ∈ Ioc ((q : ℝ) - 1) (((q + 1 : ℤ) : ℝ) - 1))
    (hD : (f D : ℝ) ∈ Ioc ((q : ℝ) - 1) (((q + 1 : ℤ) : ℝ) - 1)) : (f C : ℝ) = f D := by
  rw [intCast_mem_band_iff] at hC hD
  rw [hC, hD]

/-! ### The two-cap sphere -/

section TwoCap

open TwoCapSphereComponent

/-- The boundaries of the two-cap model preserve the coordinate grading: they vanish. -/
theorem twoCapSphere_boundary_mem (C : TwoCapSphereComponent) (j : ℤ)
    (x : Fin (TwoCapSphereComponent.dim C + 1) → R)
    (_ : x ∈ coordinateGrading R (TwoCapSphereComponent.dim C) j) :
    (twoCapSphere R).boundary C x ∈ coordinateGrading R (TwoCapSphereComponent.dim C) (j - 1) := by
  simp [twoCapSphere_boundary]

/-- The pushforwards of the two-cap model strictly lower the level. -/
theorem twoCapSphere_pushforward_eq_zero_of_level_le (C D : TwoCapSphereComponent)
    (h : (level C : ℝ) ≤ level D) : (twoCapSphere R).pushforward C D = 0 := by
  cases C <;> cases D <;> simp [twoCapSphere_pushforward_of_ne_equator] <;> norm_num at h

variable (R) in
/-- **The critical-value spectral sequence of the two-cap model**, for the levels `0` of the
equator and `1` of the poles and the cut values `q - 1`. -/
noncomputable abbrev twoCapSphereSpectralSequence :=
  (twoCapSphere R).spectralSequence (fun C ↦ (level C : ℝ))
    twoCapSphere_pushforward_eq_zero_of_level_le
    (S := fun C ↦ coordinateGrading R (TwoCapSphereComponent.dim C)) twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (monotone_intCast_sub 1)

variable (R) in
/-- **The first page of the two-cap model** at `(p, q)`, with `p + q = -n`, is the module of chains
of total degree `n` on the components of level `q`. -/
noncomputable def twoCapSphereFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n) :
    ((twoCapSphereSpectralSequence R).page 2).X pq ≅
      ((twoCapSphere R).complexOn (fun C ↦ (level C : ℝ))
        twoCapSphere_pushforward_eq_zero_of_level_le twoCapSphere_boundary_mem
        twoCapSphere_pushforward_mem (Ioc ((pq.2 : ℝ) - 1) (((pq.2 + 1 : ℤ) : ℝ) - 1))).X n :=
  (twoCapSphere R).spectralSequenceFirstPageXIsoX (fun C ↦ (level C : ℝ))
    twoCapSphere_pushforward_eq_zero_of_level_le twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (monotone_intCast_sub 1)
    twoCapSphere_boundary pq n hn
    (eq_of_intCast_mem_Ioc level pq.2)

/-- **The first page of the two-cap model vanishes off `(-3, 1)`, `(-1, 0)` and `(0, 0)`**, the
positions of the poles, of `[C]` and of the point class of the equator. -/
theorem isZero_twoCapSphereSpectralSequence_page_two_X (pq : ℤ × ℤ) (h₁ : pq ≠ (-3, 1))
    (h₂ : pq ≠ (-1, 0)) (h₃ : pq ≠ (0, 0)) :
    IsZero (((twoCapSphereSpectralSequence R).page 2).X pq) := by
  refine IsZero.of_iso (isZero_chainComplexOn_X_coordinateGrading _ fun C hC i ↦ ?_)
    (twoCapSphereFirstPageXIsoX R pq _ (neg_neg _).symm)
  rw [intCast_mem_band_iff] at hC
  obtain ⟨p, q⟩ := pq
  simp only [Prod.mk.injEq, ne_eq, twoCapSphere_rank] at h₁ h₂ h₃ hC ⊢
  cases C <;> fin_cases i <;> simp at hC ⊢ <;> omega

variable (R) in
/-- **The chains of total degree `2` on the poles** are `R²`, by the coefficients of `N` and
`S`, for any set `p` of components consisting of the two poles. -/
noncomputable def twoCapSpherePolesCoeffEquiv (p : TwoCapSphereComponent → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E →
      (twoCapSphere R).pushforward E D ∘ₗ (twoCapSphere R).pushforward C E = 0)
    (hpoles : ∀ D, p D ↔ D ≠ equator) :
    ((twoCapSphere R).restrict p hp).totalDegree
      (restrictGrading p fun C ↦ coordinateGrading R (TwoCapSphereComponent.dim C)) 2 ≃ₗ[R]
      R × R where
  toFun x := (x.val northPole 0, x.val southPole 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Pi.single northPole (fun _ ↦ r.1) + Pi.single southPole (fun _ ↦ r.2),
    (mem_totalDegree_iff _ _).2 fun C ↦ by
      cases C
      · simp
      all_goals
        rw [restrictGrading_of_pos (p := p) _ ((hpoles _).2 (by decide))]
        simp⟩
  left_inv x := by
    refine Subtype.ext (funext fun C ↦ funext fun i ↦ ?_)
    have hx := (mem_totalDegree_iff _ _).1 x.property C
    cases C
    · simp [eq_zero_of_mem_restrictGrading _ hx fun h ↦ absurd rfl ((hpoles _).1 h)]
    · simp [Fin.fin_one_eq_zero i]
    · simp [Fin.fin_one_eq_zero i]
  right_inv r := by simp

/-- The identification of the chains of total degree `2` on the poles with `R²` takes the
coefficients of `N` and `S`. -/
@[simp]
theorem twoCapSpherePolesCoeffEquiv_apply (p : TwoCapSphereComponent → Prop) [DecidablePred p]
    (hp : ∀ C E D, p C → p D → ¬p E →
      (twoCapSphere R).pushforward E D ∘ₗ (twoCapSphere R).pushforward C E = 0)
    (hpoles : ∀ D, p D ↔ D ≠ equator) (x) :
    twoCapSpherePolesCoeffEquiv R p hp hpoles x = (x.val northPole 0, x.val southPole 0) :=
  (rfl)

/-- The inverse of the identification of the chains of total degree `2` on the poles with `R²` sends
`(a, b)` to `a N + b S`. -/
@[simp]
theorem twoCapSpherePolesCoeffEquiv_symm_apply_coe (p : TwoCapSphereComponent → Prop)
    [DecidablePred p] (hp : ∀ C E D, p C → p D → ¬p E →
      (twoCapSphere R).pushforward E D ∘ₗ (twoCapSphere R).pushforward C E = 0)
    (hpoles : ∀ D, p D ↔ D ≠ equator) (r : R × R) :
    ((twoCapSpherePolesCoeffEquiv R p hp hpoles).symm r).val =
      Pi.single northPole (fun _ ↦ r.1) + Pi.single southPole (fun _ ↦ r.2) :=
  (rfl)

/-- The band of the poles consists of the poles. -/
theorem twoCapSphere_mem_band_one_iff (D : TwoCapSphereComponent) :
    (level D : ℝ) ∈ Ioc (((1 : ℤ) : ℝ) - 1) (((1 + 1 : ℤ) : ℝ) - 1) ↔ D ≠ equator := by
  rw [intCast_mem_band_iff]
  cases D <;> simp

variable (R) in
/-- **The first page of the two-cap model at the poles**, `E¹_(1,1) = R²`: the coefficients of `N`
and `S`. -/
noncomputable def twoCapSpherePolesEquiv :
    ((twoCapSphereSpectralSequence R).page 2).X (-3, 1) ≃ₗ[R] R × R :=
  (twoCapSphereFirstPageXIsoX R (-3, 1) 2 (by norm_num)).toLinearEquiv ≪≫ₗ
    twoCapSpherePolesCoeffEquiv R _ _ twoCapSphere_mem_band_one_iff

/-- The identification of the first page of the two-cap model at the poles with `R²` takes the
coefficients of `N` and `S` of the corresponding chain of the band. -/
theorem twoCapSpherePolesEquiv_apply (x : ((twoCapSphereSpectralSequence R).page 2).X (-3, 1)) :
    twoCapSpherePolesEquiv R x =
      (((twoCapSphereFirstPageXIsoX R (-3, 1) 2 (by norm_num)).hom.hom x).val northPole 0,
        ((twoCapSphereFirstPageXIsoX R (-3, 1) 2 (by norm_num)).hom.hom x).val southPole 0) :=
  (rfl)

/-- The inverse of the identification of the first page of the two-cap model at the poles with `R²`
sends `(a, b)` to the class of the chain `a N + b S`. -/
theorem twoCapSpherePolesEquiv_symm_apply (r : R × R) :
    (twoCapSpherePolesEquiv R).symm r =
      (twoCapSphereFirstPageXIsoX R (-3, 1) 2 (by norm_num)).inv.hom
        ((twoCapSpherePolesCoeffEquiv R _ _ twoCapSphere_mem_band_one_iff).symm r) :=
  (rfl)

/-- The band of the equator consists of the equator. -/
theorem twoCapSphere_mem_band_zero_iff (D : TwoCapSphereComponent) :
    (level D : ℝ) ∈ Ioc (((0 : ℤ) : ℝ) - 1) (((0 + 1 : ℤ) : ℝ) - 1) ↔ D = equator := by
  rw [intCast_mem_band_iff]
  cases D <;> simp

variable (R) in
/-- **The first page of the two-cap model at `(-1, 0)`**, `E¹_(0,1) = R`: the coefficient of the
fundamental class `[C]` of the equator. -/
noncomputable def twoCapSphereEquatorOneEquiv :
    ((twoCapSphereSpectralSequence R).page 2).X (-1, 0) ≃ₗ[R] R :=
  (twoCapSphereFirstPageXIsoX R (-1, 0) 1 (by norm_num)).toLinearEquiv ≪≫ₗ
    (twoCapSphere R).restrictTotalDegreeCoordinateEquiv _ _ twoCapSphere_mem_band_zero_iff 1
      (by simp)

/-- The identification of the first page of the two-cap model at `(-1, 0)` with `R` takes the
coefficient of `[C]` of the corresponding chain of the band. -/
theorem twoCapSphereEquatorOneEquiv_apply
    (x : ((twoCapSphereSpectralSequence R).page 2).X (-1, 0)) :
    twoCapSphereEquatorOneEquiv R x =
      ((twoCapSphereFirstPageXIsoX R (-1, 0) 1 (by norm_num)).hom.hom x).val equator 1 := by
  -- `LinearEquiv.trans_apply` holds by definition, and the chains of the band are the terms of its
  -- complex only after unfolding `chainComplexOn`, which `rw` does not see through.
  exact (twoCapSphere R).restrictTotalDegreeCoordinateEquiv_apply _ _ twoCapSphere_mem_band_zero_iff
    1 (by simp) ((twoCapSphereFirstPageXIsoX R (-1, 0) 1 (by norm_num)).hom.hom x)

/-- The inverse of the identification of the first page of the two-cap model at `(-1, 0)` with `R`
sends `a` to the class of the chain `a [C]`. -/
theorem twoCapSphereEquatorOneEquiv_symm_apply (r : R) :
    (twoCapSphereEquatorOneEquiv R).symm r =
      (twoCapSphereFirstPageXIsoX R (-1, 0) 1 (by norm_num)).inv.hom
        (((twoCapSphere R).restrictTotalDegreeCoordinateEquiv _ _ twoCapSphere_mem_band_zero_iff 1
          (by simp)).symm r) :=
  (rfl)

variable (R) in
/-- **The first page of the two-cap model at `(0, 0)`**, `E¹_(0,0) = R`: the coefficient of the
point class of the equator. -/
noncomputable def twoCapSphereEquatorZeroEquiv :
    ((twoCapSphereSpectralSequence R).page 2).X (0, 0) ≃ₗ[R] R :=
  (twoCapSphereFirstPageXIsoX R (0, 0) 0 (by norm_num)).toLinearEquiv ≪≫ₗ
    (twoCapSphere R).restrictTotalDegreeCoordinateEquiv _ _ twoCapSphere_mem_band_zero_iff 0
      (by simp)

/-- The identification of the first page of the two-cap model at `(0, 0)` with `R` takes the
coefficient of the point class of the equator of the corresponding chain of the band. -/
theorem twoCapSphereEquatorZeroEquiv_apply
    (x : ((twoCapSphereSpectralSequence R).page 2).X (0, 0)) :
    twoCapSphereEquatorZeroEquiv R x =
      ((twoCapSphereFirstPageXIsoX R (0, 0) 0 (by norm_num)).hom.hom x).val equator 0 := by
  -- `LinearEquiv.trans_apply` holds by definition, and the chains of the band are the terms of its
  -- complex only after unfolding `chainComplexOn`, which `rw` does not see through.
  exact (twoCapSphere R).restrictTotalDegreeCoordinateEquiv_apply _ _ twoCapSphere_mem_band_zero_iff
    0 (by simp) ((twoCapSphereFirstPageXIsoX R (0, 0) 0 (by norm_num)).hom.hom x)

/-- The inverse of the identification of the first page of the two-cap model at `(0, 0)` with `R`
sends `a` to the class of `a` times the point class of the equator. -/
theorem twoCapSphereEquatorZeroEquiv_symm_apply (r : R) :
    (twoCapSphereEquatorZeroEquiv R).symm r =
      (twoCapSphereFirstPageXIsoX R (0, 0) 0 (by norm_num)).inv.hom
        (((twoCapSphere R).restrictTotalDegreeCoordinateEquiv _ _ twoCapSphere_mem_band_zero_iff 0
          (by simp)).symm r) :=
  (rfl)

/-- **The first differential of the two-cap model**, `E¹_(1,1) → E¹_(0,1)`, is `(a, b) ↦ a + b`
in the bases `(N, S)` and `[C]`: both correspondences from the poles send the generator to the
fundamental class `[C]` of the equator. -/
theorem twoCapSphereEquatorOneEquiv_page_two_d
    (x : ((twoCapSphereSpectralSequence R).page 2).X (-3, 1)) :
    twoCapSphereEquatorOneEquiv R (((twoCapSphereSpectralSequence R).page 2).d (-3, 1) (-1, 0) x) =
      (twoCapSpherePolesEquiv R x).1 + (twoCapSpherePolesEquiv R x).2 := by
  have h := (twoCapSphere R).spectralSequenceFirstPageXIsoX_hom_page_two_d _
    twoCapSphere_pushforward_eq_zero_of_level_le twoCapSphere_boundary_mem
    twoCapSphere_pushforward_mem (monotone_intCast_sub 1)
    twoCapSphere_boundary
    (pq := (-3, 1)) (pq' := (-1, 0)) (n := 2) (n' := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (eq_of_intCast_mem_Ioc level _) (eq_of_intCast_mem_Ioc level _) x
  rw [twoCapSphereEquatorOneEquiv_apply, twoCapSpherePolesEquiv_apply]
  simp only [twoCapSphereFirstPageXIsoX] at h ⊢
  rw [h]
  simp

/-- The first differential of the two-cap model vanishes exactly on the multiples of `N - S`. -/
theorem twoCapSphereSpectralSequence_page_two_d_eq_zero_iff
    (x : ((twoCapSphereSpectralSequence R).page 2).X (-3, 1)) :
    ((twoCapSphereSpectralSequence R).page 2).d (-3, 1) (-1, 0) x = 0 ↔
      (twoCapSpherePolesEquiv R x).1 + (twoCapSpherePolesEquiv R x).2 = 0 := by
  rw [← twoCapSphereEquatorOneEquiv_page_two_d]
  exact (LinearEquiv.map_eq_zero_iff _).symm

/-- The first differential of the two-cap model is onto: `[C]` bounds the north pole. -/
theorem twoCapSphereSpectralSequence_page_two_d_surjective :
    Function.Surjective (((twoCapSphereSpectralSequence R).page 2).d (-3, 1) (-1, 0)) := by
  intro y
  refine ⟨(twoCapSpherePolesEquiv R).symm (twoCapSphereEquatorOneEquiv R y, 0),
    (twoCapSphereEquatorOneEquiv R).injective ?_⟩
  rw [twoCapSphereEquatorOneEquiv_page_two_d]
  simp

/-- **The two-cap model degenerates at `E²`.** Every differential from the second page (numbered
`3`) on vanishes: it changes the band by at least two, while the first page lives in the bands `0`
and `1`. -/
theorem twoCapSphereSpectralSequence_page_d_eq_zero (r : ℤ) (hr : 3 ≤ r) (pq pq' : ℤ × ℤ) :
    ((twoCapSphereSpectralSequence R).page r).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · simp only [ComplexShape.up'] at hrel
    have hq : pq'.2 = pq.2 + (1 - r) := by simp [← hrel]
    refine (twoCapSphereSpectralSequence R).page_d_eq_zero_of_le le_rfl ?_ r (by lia)
    by_cases h : pq.2 = 0 ∨ pq.2 = 1
    · refine Or.inr (isZero_twoCapSphereSpectralSequence_page_two_X pq' ?_ ?_ ?_) <;>
      · rintro rfl
        simp only at hq
        omega
    · refine Or.inl (isZero_twoCapSphereSpectralSequence_page_two_X pq ?_ ?_ ?_) <;>
      · rintro rfl
        simp at h
  · exact HomologicalComplex.shape _ _ _ hrel

/-- **`E^∞` of the two-cap model vanishes off `(-3, 1)` and `(0, 0)`.** From the second page
(numbered `3`) on, only the kernel of the first differential at the poles and the point class of the
equator survive: the class `[C]` at `(-1, 0)` bounds. -/
theorem isZero_twoCapSphereSpectralSequence_page_X (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₁ : pq ≠ (-3, 1)) (h₂ : pq ≠ (0, 0)) :
    IsZero (((twoCapSphereSpectralSequence R).page r).X pq) := by
  refine (twoCapSphereSpectralSequence R).isZero_page_X_of_le (r := 3) (by norm_num) ?_ r hr
  by_cases h₃ : pq = (-1, 0)
  · subst h₃
    -- `[C]` bounds the north pole, and nothing leaves `(-1, 0)`
    have := (ModuleCat.epi_iff_surjective _).2
      (twoCapSphereSpectralSequence_page_two_d_surjective (R := R))
    exact (twoCapSphereSpectralSequence R).isZero_page_X_add_one_of_epi le_rfl (pq₀ := (-3, 1))
      (pq₁ := (1, -1)) ((ComplexShape.up' _).prev_eq' (by norm_num))
      ((ComplexShape.up' _).next_eq' (by norm_num))
      ((isZero_twoCapSphereSpectralSequence_page_two_X (1, -1) (by simp) (by simp)
        (by simp)).eq_of_tgt _ _)
  · exact (twoCapSphereSpectralSequence R).isZero_page_X_of_le le_rfl
      (isZero_twoCapSphereSpectralSequence_page_two_X pq h₁ h₃ h₂) 3 (by norm_num)

variable (R) in
/-- The coefficient of `N` of an element of the kernel of the first differential at the poles. -/
private noncomputable def twoCapSphereKerCoeff :
    LinearMap.ker (((twoCapSphereSpectralSequence R).page 2).d (-3, 1) (-1, 0)).hom →ₗ[R] R :=
  LinearMap.fst R R R ∘ₗ (twoCapSpherePolesEquiv R).toLinearMap ∘ₗ Submodule.subtype _

private theorem twoCapSphereKerCoeff_surjective : Function.Surjective (twoCapSphereKerCoeff R) :=
  fun a ↦ ⟨⟨(twoCapSpherePolesEquiv R).symm (a, -a), LinearMap.mem_ker.2
    ((twoCapSphereSpectralSequence_page_two_d_eq_zero_iff _).2 (by simp))⟩, by
      simp [twoCapSphereKerCoeff]⟩

/-- The coefficient of `N` vanishes only at `0` on the kernel of the first differential, and
nothing enters the poles. -/
private theorem twoCapSphereKerCoeff_eq_zero_iff
    (z : LinearMap.ker (((twoCapSphereSpectralSequence R).page 2 le_rfl).d (-3, 1) (-1, 0)).hom) :
    twoCapSphereKerCoeff R z = 0 ↔
      (z : ((twoCapSphereSpectralSequence R).page 2 le_rfl).X (-3, 1)) ∈
        LinearMap.range
          (((twoCapSphereSpectralSequence R).page 2 le_rfl).d (-5, 2) (-3, 1)).hom := by
  have h₀ : ((twoCapSphereSpectralSequence R).page 2).d (-5, 2) (-3, 1) = 0 :=
    (isZero_twoCapSphereSpectralSequence_page_two_X (-5, 2) (by simp) (by simp)
      (by simp)).eq_of_src _ _
  rw [h₀, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot]
  have hz := (twoCapSphereSpectralSequence_page_two_d_eq_zero_iff (R := R) z.val).1
    (LinearMap.mem_ker.1 z.property)
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [twoCapSphereKerCoeff, h]⟩
  rw [twoCapSphereKerCoeff, LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [← (twoCapSpherePolesEquiv R).map_eq_zero_iff]
  simp only [LinearEquiv.coe_coe, Submodule.subtype_apply, LinearMap.fst_apply] at h
  exact Prod.ext h (by simpa [h] using hz)

variable (R) in
/-- **`E²_(1,1) = R` for the two-cap model**: the second page (numbered `3`) at the poles is the
kernel of the first differential, the multiples of `N - S`, identified with `R` by the coefficient
of `N`. -/
noncomputable def twoCapSpherePolesPageThreeEquiv :
    ((twoCapSphereSpectralSequence R).page 3).X (-3, 1) ≃ₗ[R] R :=
  ((twoCapSphereSpectralSequence R).iso 2 3 (-3, 1)).symm.toLinearEquiv ≪≫ₗ
    ((twoCapSphereSpectralSequence R).page 2).homologyLinearEquivOfSurjective
      ((ComplexShape.up' _).next_eq' (by norm_num))
      ((ComplexShape.up' _).prev_eq' (by norm_num)) (twoCapSphereKerCoeff R)
      twoCapSphereKerCoeff_surjective twoCapSphereKerCoeff_eq_zero_iff

/-- The identification of the second page of the two-cap model at the poles with `R` sends the
class of an element of the kernel of the first differential to its coefficient of `N`. -/
@[simp]
theorem twoCapSpherePolesPageThreeEquiv_iso_hom
    (z : LinearMap.ker (((twoCapSphereSpectralSequence R).page 2).d (-3, 1) (-1, 0)).hom) :
    twoCapSpherePolesPageThreeEquiv R (((twoCapSphereSpectralSequence R).iso 2 3 (-3, 1)).hom.hom
      (((twoCapSphereSpectralSequence R).page 2).moduleCatKerHomologyClass
        ((ComplexShape.up' _).next_eq' (by norm_num)) z)) = (twoCapSpherePolesEquiv R z).1 := by
  simp [twoCapSpherePolesPageThreeEquiv, twoCapSphereKerCoeff]

variable (R) in
/-- **The poles from the second page on.** On every page `r ≥ 3` the object of the two-cap model at
the poles is that of the second page (numbered `3`): the objects next to it vanish. -/
noncomputable def twoCapSpherePolesPageXIso (r : ℤ) (hr : 3 ≤ r) :
    ((twoCapSphereSpectralSequence R).page r).X (-3, 1) ≅
      ((twoCapSphereSpectralSequence R).page 3).X (-3, 1) :=
  ((twoCapSphereSpectralSequence R).pageXIsoOfStabilises _ 3 (by norm_num)
    ((twoCapSphereSpectralSequence R).stabilisesAt_of_forall_isZero (by norm_num)
      (fun _ _ pq' hpq' ↦ by
        refine isZero_twoCapSphereSpectralSequence_page_X 3 le_rfl pq' ?_ ?_ <;>
        · rcases hpq' with h | h <;> rintro rfl <;> simp [ComplexShape.up'] at h <;> omega))
    r hr).symm

variable (R) in
/-- **`E^∞_(1,1) = R` for the two-cap model**: on every page `r ≥ 3` the object at the poles is
the second page, `R`. -/
noncomputable def twoCapSpherePolesPageEquiv (r : ℤ) (hr : 3 ≤ r) :
    ((twoCapSphereSpectralSequence R).page r).X (-3, 1) ≃ₗ[R] R :=
  (twoCapSpherePolesPageXIso R r hr).toLinearEquiv ≪≫ₗ twoCapSpherePolesPageThreeEquiv R

/-- The identification of the two-cap model at the poles with `R` on the page `r ≥ 3` is that of
the second page. -/
@[simp]
theorem twoCapSpherePolesPageEquiv_apply (r : ℤ) (hr : 3 ≤ r)
    (x : ((twoCapSphereSpectralSequence R).page r).X (-3, 1)) :
    twoCapSpherePolesPageEquiv R r hr x =
      twoCapSpherePolesPageThreeEquiv R ((twoCapSpherePolesPageXIso R r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the two-cap model at the poles with `R` on the page
`r ≥ 3` is that of the second page. -/
theorem twoCapSpherePolesPageEquiv_symm_apply (r : ℤ) (hr : 3 ≤ r) (a : R) :
    (twoCapSpherePolesPageEquiv R r hr).symm a =
      (twoCapSpherePolesPageXIso R r hr).inv.hom ((twoCapSpherePolesPageThreeEquiv R).symm a) :=
  (rfl)

variable (R) in
/-- **The point class of the equator from the first page on.** On every page `r ≥ 2` the object of
the two-cap model at `(0, 0)` is that of the first page: the objects next to it vanish. -/
noncomputable def twoCapSphereEquatorZeroPageXIso (r : ℤ) (hr : 2 ≤ r) :
    ((twoCapSphereSpectralSequence R).page r).X (0, 0) ≅
      ((twoCapSphereSpectralSequence R).page 2).X (0, 0) :=
  ((twoCapSphereSpectralSequence R).pageXIsoOfStabilises _ 2 le_rfl
    ((twoCapSphereSpectralSequence R).stabilisesAt_of_forall_isZero le_rfl
      (fun _ _ pq' hpq' ↦ by
        refine isZero_twoCapSphereSpectralSequence_page_two_X pq' ?_ ?_ ?_ <;>
        · rcases hpq' with h | h <;> rintro rfl <;> simp [ComplexShape.up'] at h <;> omega))
    r hr).symm

variable (R) in
/-- **`E^∞_(0,0) = R` for the two-cap model**: on every page `r ≥ 2` the object at `(0, 0)` is the
first page, spanned by the point class of the equator. -/
noncomputable def twoCapSphereEquatorZeroPageEquiv (r : ℤ) (hr : 2 ≤ r) :
    ((twoCapSphereSpectralSequence R).page r).X (0, 0) ≃ₗ[R] R :=
  (twoCapSphereEquatorZeroPageXIso R r hr).toLinearEquiv ≪≫ₗ twoCapSphereEquatorZeroEquiv R

/-- The identification of the two-cap model at `(0, 0)` with `R` on the page `r ≥ 2` is that of
the first page. -/
@[simp]
theorem twoCapSphereEquatorZeroPageEquiv_apply (r : ℤ) (hr : 2 ≤ r)
    (x : ((twoCapSphereSpectralSequence R).page r).X (0, 0)) :
    twoCapSphereEquatorZeroPageEquiv R r hr x =
      twoCapSphereEquatorZeroEquiv R ((twoCapSphereEquatorZeroPageXIso R r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the two-cap model at `(0, 0)` with `R` on the page
`r ≥ 2` is that of the first page. -/
theorem twoCapSphereEquatorZeroPageEquiv_symm_apply (r : ℤ) (hr : 2 ≤ r) (a : R) :
    (twoCapSphereEquatorZeroPageEquiv R r hr).symm a =
      (twoCapSphereEquatorZeroPageXIso R r hr).inv.hom ((twoCapSphereEquatorZeroEquiv R).symm a) :=
  (rfl)

end TwoCap

/-! ### The four-component sphere -/

section FourComponent

open FourComponentSphereComponent

/-- The boundaries of the four-component model preserve the coordinate grading: they vanish. -/
theorem fourComponentSphere_boundary_mem (C : FourComponentSphereComponent) (j : ℤ)
    (x : Fin (FourComponentSphereComponent.dim C + 1) → R)
    (_ : x ∈ coordinateGrading R (FourComponentSphereComponent.dim C) j) :
    (fourComponentSphere R).boundary C x ∈
      coordinateGrading R (FourComponentSphereComponent.dim C) (j - 1) := by
  simp [fourComponentSphere_boundary]

/-- The pushforwards of the four-component model strictly lower the level. -/
theorem fourComponentSphere_pushforward_eq_zero_of_level_le (C D : FourComponentSphereComponent)
    (h : (level C : ℝ) ≤ level D) : (fourComponentSphere R).pushforward C D = 0 := by
  cases C <;> cases D <;> simp [fourComponentSphere_pushforward_southPole_of_ne_lowCircle] <;>
    norm_num at h

variable (R) in
/-- **The critical-value spectral sequence of the four-component model**, for the levels
`0, 1, 2, 3` of `C₀, S, N, C₃` and the cut values `q - 1`. -/
noncomputable abbrev fourComponentSphereSpectralSequence :=
  (fourComponentSphere R).spectralSequence (fun C ↦ (level C : ℝ))
    fourComponentSphere_pushforward_eq_zero_of_level_le
    (S := fun C ↦ coordinateGrading R (FourComponentSphereComponent.dim C))
    fourComponentSphere_boundary_mem fourComponentSphere_pushforward_mem (monotone_intCast_sub 1)

variable (R) in
/-- **The first page of the four-component model** at `(p, q)`, with `p + q = -n`, is the module of
chains of total degree `n` on the component of level `q`. -/
noncomputable def fourComponentSphereFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) :
    ((fourComponentSphereSpectralSequence R).page 2).X pq ≅
      ((fourComponentSphere R).complexOn (fun C ↦ (level C : ℝ))
        fourComponentSphere_pushforward_eq_zero_of_level_le fourComponentSphere_boundary_mem
        fourComponentSphere_pushforward_mem
        (Ioc ((pq.2 : ℝ) - 1) (((pq.2 + 1 : ℤ) : ℝ) - 1))).X n :=
  (fourComponentSphere R).spectralSequenceFirstPageXIsoX (fun C ↦ (level C : ℝ))
    fourComponentSphere_pushforward_eq_zero_of_level_le fourComponentSphere_boundary_mem
    fourComponentSphere_pushforward_mem (monotone_intCast_sub 1)
    fourComponentSphere_boundary pq n
    hn (eq_of_intCast_mem_Ioc level pq.2)

/-- The band of the level of a component of the four-component model consists of that component. -/
theorem fourComponentSphere_mem_band_iff (C D : FourComponentSphereComponent) :
    (level D : ℝ) ∈ Ioc ((level C : ℝ) - 1) (((level C + 1 : ℤ) : ℝ) - 1) ↔ D = C := by
  rw [intCast_mem_band_iff]
  cases C <;> cases D <;> simp

/-- **The first page of the four-component model vanishes off the coordinates of the chains**: the
object at `(p, q)` is zero unless it is the position `(-(i + λ_C) - level C, level C)` of the
coordinate `i` of the chains on some component `C`. -/
theorem isZero_fourComponentSphereSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h : ∀ (C : FourComponentSphereComponent) (i : Fin (FourComponentSphereComponent.dim C + 1)),
      pq ≠ (-((i : ℤ) + FourComponentSphereComponent.rank C) - level C, level C)) :
    IsZero (((fourComponentSphereSpectralSequence R).page 2).X pq) := by
  refine IsZero.of_iso (isZero_chainComplexOn_X_coordinateGrading _ fun C hC i hi ↦ ?_)
    (fourComponentSphereFirstPageXIsoX R pq _ (neg_neg _).symm)
  rw [intCast_mem_band_iff] at hC
  refine h C i (Prod.ext ?_ hC.symm)
  rw [fourComponentSphere_rank] at hi
  simp only
  omega

variable (R) in
/-- **The first page of the four-component model at a coordinate**: at the position
`pq = (-n - level C, level C)` of the coordinate `i` of the chains on the component `C`, in total
degree `n = i + λ_C`, the first page is `R`, by the coefficient of that coordinate. -/
noncomputable def fourComponentSphereFirstPageEquiv (C : FourComponentSphereComponent)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C) (hpq : pq = (-n - level C, level C)) :
    ((fourComponentSphereSpectralSequence R).page 2).X pq ≃ₗ[R] R :=
  (fourComponentSphereFirstPageXIsoX R pq n (by rw [hpq]; ring)).toLinearEquiv ≪≫ₗ
    (fourComponentSphere R).restrictTotalDegreeCoordinateEquiv _ _
      (by rw [hpq]; exact fun D ↦ fourComponentSphere_mem_band_iff C D) i (by simpa using hn)

/-- The identification of the first page of the four-component model at the coordinate `i` on `C`
with `R` takes the coefficient of that coordinate of the corresponding chain of the band. -/
theorem fourComponentSphereFirstPageEquiv_apply (C : FourComponentSphereComponent)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C) (hpq : pq = (-n - level C, level C))
    (x : ((fourComponentSphereSpectralSequence R).page 2).X pq) :
    fourComponentSphereFirstPageEquiv R C i pq n hn hpq x =
      ((fourComponentSphereFirstPageXIsoX R pq n (by rw [hpq]; ring)).hom.hom x).val C i :=
  -- `LinearEquiv.trans_apply` holds by definition, and the chains of the band are the terms of its
  -- complex only after unfolding `chainComplexOn`, which `rw` does not see through.
  (fourComponentSphere R).restrictTotalDegreeCoordinateEquiv_apply _ _ _ i _ _

/-- The inverse of the identification of the first page of the four-component model at the
coordinate `i` on `C` with `R` sends `a` to the class of `a` times that coordinate. -/
theorem fourComponentSphereFirstPageEquiv_symm_apply (C : FourComponentSphereComponent)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C) (hpq : pq = (-n - level C, level C))
    (a : R) :
    (fourComponentSphereFirstPageEquiv R C i pq n hn hpq).symm a =
      (fourComponentSphereFirstPageXIsoX R pq n (by rw [hpq]; ring)).inv.hom
        (((fourComponentSphere R).restrictTotalDegreeCoordinateEquiv _ _
          (by rw [hpq]; exact fun D ↦ fourComponentSphere_mem_band_iff C D) i
          (by simpa using hn)).symm a) :=
  (rfl)

/-- **The first differential of the four-component model from `S` to `C₀`**,
`E¹_(1,1) → E¹_(0,1)`, is `+1` in the bases given by `S` and `[C₀]`: the correspondence from `S` to
`C₀` sends the generator to `[C₀]`. -/
theorem fourComponentSphereFirstPageEquiv_page_two_d_neg_three_one
    (x : ((fourComponentSphereSpectralSequence R).page 2).X (-3, 1)) :
    fourComponentSphereFirstPageEquiv R lowCircle 1 (-1, 0) 1 (by simp) (by simp)
        (((fourComponentSphereSpectralSequence R).page 2).d (-3, 1) (-1, 0) x) =
      fourComponentSphereFirstPageEquiv R southPole 0 (-3, 1) 2 (by simp) (by simp) x := by
  have h := (fourComponentSphere R).spectralSequenceFirstPageXIsoX_hom_page_two_d _
    fourComponentSphere_pushforward_eq_zero_of_level_le fourComponentSphere_boundary_mem
    fourComponentSphere_pushforward_mem (monotone_intCast_sub 1)
    fourComponentSphere_boundary
    (pq := (-3, 1)) (pq' := (-1, 0)) (n := 2) (n' := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (eq_of_intCast_mem_Ioc level _) (eq_of_intCast_mem_Ioc level _) x
  -- the chain of `x` on the band of `S` vanishes on `C₃`
  have hC₃ := (fourComponentSphere R).apply_eq_zero_of_mem_restrict_totalDegree _ _
    ((fourComponentSphereFirstPageXIsoX R (-3, 1) 2 (by norm_num)).hom.hom x).property
    ((fourComponentSphere_mem_band_iff southPole highCircle).not.2 (by simp))
  rw [fourComponentSphereFirstPageEquiv_apply, fourComponentSphereFirstPageEquiv_apply]
  simp only [fourComponentSphereFirstPageXIsoX] at h hC₃ ⊢
  rw [h]
  simp [hC₃]

/-- **The first differential of the four-component model from `C₃` to `N`**,
`E¹_(3,-2) → E¹_(2,-2)`, is `+1` in the bases given by the point classes of `C₃` and `N`: the
correspondence from `C₃` to `N` is the augmentation. -/
theorem fourComponentSphereFirstPageEquiv_page_two_d_neg_four_three
    (x : ((fourComponentSphereSpectralSequence R).page 2).X (-4, 3)) :
    fourComponentSphereFirstPageEquiv R northPole 0 (-2, 2) 0 (by simp) (by simp)
        (((fourComponentSphereSpectralSequence R).page 2).d (-4, 3) (-2, 2) x) =
      fourComponentSphereFirstPageEquiv R highCircle 0 (-4, 3) 1 (by simp) (by simp) x := by
  have h := (fourComponentSphere R).spectralSequenceFirstPageXIsoX_hom_page_two_d _
    fourComponentSphere_pushforward_eq_zero_of_level_le fourComponentSphere_boundary_mem
    fourComponentSphere_pushforward_mem (monotone_intCast_sub 1)
    fourComponentSphere_boundary
    (pq := (-4, 3)) (pq' := (-2, 2)) (n := 1) (n' := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (eq_of_intCast_mem_Ioc level _) (eq_of_intCast_mem_Ioc level _) x
  rw [fourComponentSphereFirstPageEquiv_apply, fourComponentSphereFirstPageEquiv_apply]
  simp only [fourComponentSphereFirstPageXIsoX] at h ⊢
  rw [h]
  norm_num

/-- The first differential of the four-component model from `S` to `C₀` is bijective. -/
theorem fourComponentSphereSpectralSequence_page_two_d_neg_three_one_bijective :
    Function.Bijective (((fourComponentSphereSpectralSequence R).page 2).d (-3, 1) (-1, 0)) := by
  -- the differential followed by one linear equivalence is another one
  refine (EquivLike.comp_bijective _
    (fourComponentSphereFirstPageEquiv R lowCircle 1 (-1, 0) 1 (by simp) (by simp))).1 ?_
  rw [Function.comp_def, funext fourComponentSphereFirstPageEquiv_page_two_d_neg_three_one]
  exact LinearEquiv.bijective _

/-- The first differential of the four-component model from `C₃` to `N` is bijective. -/
theorem fourComponentSphereSpectralSequence_page_two_d_neg_four_three_bijective :
    Function.Bijective (((fourComponentSphereSpectralSequence R).page 2).d (-4, 3) (-2, 2)) := by
  -- the differential followed by one linear equivalence is another one
  refine (EquivLike.comp_bijective _
    (fourComponentSphereFirstPageEquiv R northPole 0 (-2, 2) 0 (by simp) (by simp))).1 ?_
  rw [Function.comp_def, funext fourComponentSphereFirstPageEquiv_page_two_d_neg_four_three]
  exact LinearEquiv.bijective _

/-- The first page of the four-component model vanishes off the six positions `(0, 0)`,
`(-1, 0)`, `(-3, 1)`, `(-2, 2)`, `(-4, 3)` and `(-5, 3)`. -/
theorem isZero_fourComponentSphereSpectralSequence_page_two_X_of_ne (pq : ℤ × ℤ)
    (h₀ : pq ≠ (0, 0)) (h₁ : pq ≠ (-1, 0)) (h₂ : pq ≠ (-3, 1)) (h₃ : pq ≠ (-2, 2))
    (h₄ : pq ≠ (-4, 3)) (h₅ : pq ≠ (-5, 3)) :
    IsZero (((fourComponentSphereSpectralSequence R).page 2).X pq) :=
  isZero_fourComponentSphereSpectralSequence_page_two_X pq fun C i ↦ by
    cases C <;> fin_cases i <;> simpa

/-- **`E^∞` of the four-component model vanishes off `(0, 0)` and `(-5, 3)`.** From the second
page (numbered `3`) on, only the point class of `C₀` and the fundamental class of `C₃` survive: the
first differentials from `S` to `C₀` and from `C₃` to `N` are isomorphisms. -/
theorem isZero_fourComponentSphereSpectralSequence_page_X (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ)
    (h₀ : pq ≠ (0, 0)) (h₅ : pq ≠ (-5, 3)) :
    IsZero (((fourComponentSphereSpectralSequence R).page r).X pq) := by
  set E := fourComponentSphereSpectralSequence R
  have hz (pq' : ℤ × ℤ) (h : pq'.2 < 0 ∨ 3 < pq'.2) : IsZero ((E.page 2).X pq') := by
    refine isZero_fourComponentSphereSpectralSequence_page_two_X_of_ne pq' ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · rintro rfl
      simp at h
  refine E.isZero_page_X_of_le (r := 3) (by norm_num) ?_ r hr
  -- the first differentials from `S` to `C₀` and from `C₃` to `N` are isomorphisms, and the other
  -- ends of the differentials at their four positions are zero
  have hb := fourComponentSphereSpectralSequence_page_two_d_neg_three_one_bijective (R := R)
  have hb' := fourComponentSphereSpectralSequence_page_two_d_neg_four_three_bijective (R := R)
  have := (ModuleCat.epi_iff_surjective _).2 hb.2
  have := (ModuleCat.mono_iff_injective _).2 hb.1
  have := (ModuleCat.epi_iff_surjective _).2 hb'.2
  have := (ModuleCat.mono_iff_injective _).2 hb'.1
  have hprev (a b : ℤ × ℤ) (h : a + (2, -1) = b) :
      (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).prev b = a :=
    (ComplexShape.up' _).prev_eq' (by simp [ComplexShape.up', ← h])
  have hnext (a b : ℤ × ℤ) (h : a + (2, -1) = b) :
      (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).next a = b :=
    (ComplexShape.up' _).next_eq' (by simp [ComplexShape.up', ← h])
  by_cases h₁ : pq = (-1, 0)
  · subst h₁
    exact E.isZero_page_X_add_one_of_epi le_rfl (hprev (-3, 1) _ (by norm_num))
      (hnext _ (1, -1) (by norm_num)) ((hz _ (by norm_num)).eq_of_tgt _ _)
  by_cases h₂ : pq = (-3, 1)
  · subst h₂
    exact E.isZero_page_X_add_one_of_mono le_rfl (hprev (-5, 2) _ (by norm_num))
      (hnext _ (-1, 0) (by norm_num))
      ((isZero_fourComponentSphereSpectralSequence_page_two_X_of_ne _ (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)).eq_of_src _ _)
  by_cases h₃ : pq = (-2, 2)
  · subst h₃
    exact E.isZero_page_X_add_one_of_epi le_rfl (hprev (-4, 3) _ (by norm_num))
      (hnext _ (0, 1) (by norm_num))
      ((isZero_fourComponentSphereSpectralSequence_page_two_X_of_ne _ (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)).eq_of_tgt _ _)
  by_cases h₄ : pq = (-4, 3)
  · subst h₄
    exact E.isZero_page_X_add_one_of_mono le_rfl (hprev (-6, 4) _ (by norm_num))
      (hnext _ (-2, 2) (by norm_num)) ((hz _ (by norm_num)).eq_of_src _ _)
  exact E.isZero_page_X_of_le le_rfl
    (isZero_fourComponentSphereSpectralSequence_page_two_X_of_ne pq h₀ h₁ h₂ h₃ h₄ h₅) 3
    (by norm_num)

/-- **The four-component model degenerates at `E²`.** Every differential from the second page
(numbered `3`) on vanishes: the second page lives at `(0, 0)` and `(-5, 3)`, in the total degrees
`0` and `2`, and a differential raises `p + q` by one. In particular the correspondence of level
drop three from `C₃` to `C₀` induces no differential. -/
theorem fourComponentSphereSpectralSequence_page_d_eq_zero (r : ℤ) (hr : 3 ≤ r)
    (pq pq' : ℤ × ℤ) : ((fourComponentSphereSpectralSequence R).page r).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · simp only [ComplexShape.up'] at hrel
    have h₁ : pq'.1 = pq.1 + r := by simp [← hrel]
    have h₂ : pq'.2 = pq.2 + (1 - r) := by simp [← hrel]
    refine (fourComponentSphereSpectralSequence R).page_d_eq_zero_of_le (r := 3) (by norm_num) ?_ r
      hr
    by_cases h : pq = (0, 0) ∨ pq = (-5, 3)
    · refine Or.inr (isZero_fourComponentSphereSpectralSequence_page_X 3 le_rfl pq' ?_ ?_) <;>
      · rintro rfl
        rcases h with rfl | rfl <;> simp at h₁ h₂ <;> omega
    · exact Or.inl (isZero_fourComponentSphereSpectralSequence_page_X 3 le_rfl pq
        (fun h' ↦ h (Or.inl h')) (fun h' ↦ h (Or.inr h')))
  · exact HomologicalComplex.shape _ _ _ hrel

variable (R) in
/-- **The survivors from the second page on.** On every page `r ≥ 3` the objects of the
four-component model at `(0, 0)` and `(-5, 3)` are those of the first page: the objects next to them
vanish on the first page for the first differential, and on the second page (numbered `3`) for the
later ones. -/
noncomputable def fourComponentSpherePageXIso (pq : ℤ × ℤ) (hpq : pq = (0, 0) ∨ pq = (-5, 3))
    (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereSpectralSequence R).page r).X pq ≅
      ((fourComponentSphereSpectralSequence R).page 2).X pq :=
  ((fourComponentSphereSpectralSequence R).pageXIsoOfStabilises _ 3 (by norm_num)
      ((fourComponentSphereSpectralSequence R).stabilisesAt_of_forall_isZero (by norm_num)
        (fun _ _ pq' hpq' ↦ by
          refine isZero_fourComponentSphereSpectralSequence_page_X 3 le_rfl pq' ?_ ?_ <;>
          · rcases hpq with rfl | rfl <;> rcases hpq' with h | h <;> rintro rfl <;>
              simp [ComplexShape.up'] at h <;> omega))
      r hr).symm ≪≫
    (fourComponentSphereSpectralSequence R).pageXIsoOfLEOfIsZeroOfLT (r := 2) le_rfl 3
      (by norm_num) (fun s hs hs' pq' hpq' ↦ by
        obtain rfl : s = 2 := by omega
        refine isZero_fourComponentSphereSpectralSequence_page_two_X_of_ne pq' ?_ ?_ ?_ ?_ ?_ ?_ <;>
        · rintro rfl
          rcases hpq with rfl | rfl <;> rcases hpq' with h | h <;> simp [ComplexShape.up'] at h)

variable (R) in
/-- **`E^∞` of the four-component model at the survivors.** On every page `r ≥ 3` the objects at
`(0, 0)`, spanned by the point class of `C₀`, and at `(-5, 3)`, spanned by the fundamental class of
`C₃`, are `R`: at the position `pq` of the coordinate `i` on `C`, by the coefficient of that
coordinate on the first page. These are `E^∞_(0,0) = R` and `E^∞_(3,-1) = R`. -/
noncomputable def fourComponentSpherePageEquiv (C : FourComponentSphereComponent)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C) (hpq : pq = (-n - level C, level C))
    (hsurv : pq = (0, 0) ∨ pq = (-5, 3)) (r : ℤ) (hr : 3 ≤ r) :
    ((fourComponentSphereSpectralSequence R).page r).X pq ≃ₗ[R] R :=
  (fourComponentSpherePageXIso R pq hsurv r hr).toLinearEquiv ≪≫ₗ
    fourComponentSphereFirstPageEquiv R C i pq n hn hpq

/-- The identification of the four-component model at a survivor with `R` on the page `r ≥ 3` is
that of the first page. -/
@[simp]
theorem fourComponentSpherePageEquiv_apply (C : FourComponentSphereComponent)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C) (hpq : pq = (-n - level C, level C))
    (hsurv : pq = (0, 0) ∨ pq = (-5, 3)) (r : ℤ) (hr : 3 ≤ r)
    (x : ((fourComponentSphereSpectralSequence R).page r).X pq) :
    fourComponentSpherePageEquiv R C i pq n hn hpq hsurv r hr x =
      fourComponentSphereFirstPageEquiv R C i pq n hn hpq
        ((fourComponentSpherePageXIso R pq hsurv r hr).hom.hom x) :=
  (rfl)

/-- The inverse of the identification of the four-component model at a survivor with `R` on the
page `r ≥ 3` is that of the first page. -/
theorem fourComponentSpherePageEquiv_symm_apply (C : FourComponentSphereComponent)
    (i : Fin (FourComponentSphereComponent.dim C + 1)) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = i + FourComponentSphereComponent.rank C) (hpq : pq = (-n - level C, level C))
    (hsurv : pq = (0, 0) ∨ pq = (-5, 3)) (r : ℤ) (hr : 3 ≤ r) (a : R) :
    (fourComponentSpherePageEquiv R C i pq n hn hpq hsurv r hr).symm a =
      (fourComponentSpherePageXIso R pq hsurv r hr).inv.hom
        ((fourComponentSphereFirstPageEquiv R C i pq n hn hpq).symm a) :=
  (rfl)

end FourComponent

end BottChainData

end TauCeti
