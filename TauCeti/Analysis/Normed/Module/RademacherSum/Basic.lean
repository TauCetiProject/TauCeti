/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Second moments of finite Rademacher sums

The Rademacher second moment `R₂(y) = (𝔼_ε ‖∑ i, εᵢ yᵢ‖²)^(1/2)` of a finite family `y` in a
seminormed group is the quadratic mean of the norms of its signed sums, the signs `ε : ι → ℤˣ`
being averaged uniformly over the finite sign cube. It agrees with `TauCeti.rademacherMoment 2 y`
and is the quantity in which Rademacher type and cotype are defined. Being a finite average, it
needs neither completeness, nor scalars, nor a measure space.

Sign-cube orthogonality and the Rademacher Fourier coefficient map `TauCeti.rademacherCoeff` live
in `TauCeti.Analysis.Normed.Module.RademacherSum.Signs`, and the general `p`-th moment `K_p(y)`
lives in `TauCeti.Analysis.Normed.Module.RademacherSum.Moment`.

Here we record the specialization of the general moment API to `R₂` — absolute homogeneity,
invariance under reindexing, zero-padding and zero extension, comparison along bounded additive
maps, the value on `Pi.single i x`, and the summand bounds `‖yᵢ‖ ≤ R₂(y) ≤ ∑ i, ‖yᵢ‖` — and evaluate
`R₂` in inner product spaces. Because distinct signs are orthogonal on average, in an inner product
space `R₂(y)` is the `ℓ²` norm `(∑ i, ‖yᵢ‖²)^(1/2)` of the family; in particular `n` copies of a
vector `y` of a real normed space have `R₂ = √n ‖y‖`. In an inner product space, a uniform bound on
the norms of signed sums also bounds the sum of squared norms. The universal square-root bound
and the identities for signs within and between blocks support finite-dimensional type estimates.

## Main declarations

* `TauCeti.rademacherSecondMoment`: the Rademacher second moment `R₂(y)`.
* `TauCeti.rademacherMoment_two`: `rademacherMoment 2 y = rademacherSecondMoment y`.
* `TauCeti.rademacherSecondMoment_comp_equiv`: invariance under reindexing.
* `TauCeti.rademacherSecondMoment_sumElim_zero` and `TauCeti.rademacherSecondMoment_extend_zero`:
  invariance under padding with zeros and under zero extension along an injection.
* `TauCeti.rademacherSecondMoment_single`: `R₂(Pi.single i x) = ‖x‖`.
* `TauCeti.rademacherSecondMoment_comp_separationQuotient`: invariance under passing to the
  separation quotient.
* `TauCeti.rademacherSecondMoment_smul_const`: `R₂(aᵢ • y) = R₂(a) ‖y‖`.
* `TauCeti.norm_le_rademacherSecondMoment` and `TauCeti.rademacherSecondMoment_le_sum_norm`:
  `‖yᵢ‖ ≤ R₂(y) ≤ ∑ i, ‖yᵢ‖`, the lower bound in real normed spaces.
* `TauCeti.rademacherSecondMoment_le_sqrt_card_mul`: the universal bound by the quadratic
  coefficient norm times the square root of the number of terms.
* `TauCeti.rademacherSecondMoment_uncurry_sq` and
  `TauCeti.expect_norm_sum_units_smul_row_sq`: second-moment identities for block randomization.
* `TauCeti.rademacherSecondMoment_eq_norm_toLp_two`: in an inner product space `R₂(y)` is the
  `ℓ²` norm of `y`.
* `TauCeti.sum_norm_sq_le_sq_of_forall_norm_sum_units_smul_le`: a uniform bound `M` on signed
  sums over a finite set in an inner product space bounds the sum of squared norms by `M ^ 2`.
* `TauCeti.rademacherSecondMoment_const`: `card ι` copies of `y` have `R₂ = √(card ι) ‖y‖`.

## References

* G. Pisier, *Grothendieck's theorem, past and present*, Bull. Amer. Math. Soc. 49 (2012), §9.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §6.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8 (block randomization).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι κ 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [SeminormedAddCommGroup E]

/-- The Rademacher second moment `R₂(y) = (𝔼_ε ‖∑ i, εᵢ yᵢ‖²)^(1/2)` of a finite family, the
signs `ε : ι → ℤˣ` being averaged uniformly over the sign cube. -/
def rademacherSecondMoment (y : ι → E) : ℝ :=
  √(𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2)

/-- The defining average of the Rademacher second moment. -/
theorem rademacherSecondMoment_def (y : ι → E) :
    rademacherSecondMoment y = √(𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2) :=
  (rfl)

/-- At exponent `2`, `rademacherMoment` agrees with `rademacherSecondMoment`. -/
theorem rademacherMoment_two (y : ι → E) :
    rademacherMoment 2 y = rademacherSecondMoment y := by
  rw [rademacherMoment_def, rademacherSecondMoment_def, Real.sqrt_eq_rpow]
  simp

/-- Rademacher second moments are nonnegative. -/
theorem rademacherSecondMoment_nonneg (y : ι → E) : 0 ≤ rademacherSecondMoment y :=
  Real.sqrt_nonneg _

/-- Squaring the Rademacher second moment recovers the average squared norm of the signed
sums. -/
theorem rademacherSecondMoment_sq (y : ι → E) :
    rademacherSecondMoment y ^ 2 = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 :=
  Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)

/-- A bound on the average squared norm of the signed sums bounds the Rademacher second
moment. -/
theorem rademacherSecondMoment_le_of_sq_le {y : ι → E} {c : ℝ} (hc : 0 ≤ c)
    (h : 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 ≤ c ^ 2) : rademacherSecondMoment y ≤ c :=
  Real.sqrt_le_iff.2 ⟨hc, h⟩

/-- If every signed sum of `y` is at most `K` times the corresponding signed sum of `z`, then
`R₂(y) ≤ K R₂(z)`. -/
theorem rademacherSecondMoment_le_mul {F : Type*} [SeminormedAddCommGroup F] {y : ι → E}
    {z : ι → F} {K : ℝ} (h : ∀ ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ≤ K * ‖∑ i, ε i • z i‖) :
    rademacherSecondMoment y ≤ K * rademacherSecondMoment z := by
  simpa only [rademacherMoment_two] using rademacherMoment_le_mul two_pos h

/-- An additive map with `‖f x‖ ≤ M ‖x‖` multiplies Rademacher second moments by at most
`M`. -/
theorem rademacherSecondMoment_map_le {F 𝓕 : Type*} [SeminormedAddCommGroup F] [FunLike 𝓕 E F]
    [AddMonoidHomClass 𝓕 E F] (f : 𝓕) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) (y : ι → E) :
    rademacherSecondMoment (fun i ↦ f (y i)) ≤ M * rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_map_le two_pos f hM y

/-- An additive map with `‖x‖ ≤ K ‖f x‖` divides Rademacher second moments by at most `K`. -/
theorem rademacherSecondMoment_le_mul_map {F 𝓕 : Type*} [SeminormedAddCommGroup F]
    [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] (f : 𝓕) {K : ℝ} (hK : ∀ x, ‖x‖ ≤ K * ‖f x‖)
    (y : ι → E) :
    rademacherSecondMoment y ≤ K * rademacherSecondMoment (fun i ↦ f (y i)) := by
  simpa only [rademacherMoment_two] using rademacherMoment_le_mul_map two_pos f hK y

/-- Passing to the separation quotient preserves the Rademacher second moment. -/
@[simp]
theorem rademacherSecondMoment_comp_separationQuotient (y : ι → E) :
    rademacherSecondMoment (fun i ↦ SeparationQuotient.mk (y i)) =
      rademacherSecondMoment y :=
  le_antisymm
    (by
      simpa using rademacherSecondMoment_map_le
        (SeparationQuotient.mkAddMonoidHom (M := E)) (M := 1)
        (fun x ↦ by simp [SeparationQuotient.norm_mk]) y)
    (by
      simpa using rademacherSecondMoment_le_mul_map
        (SeparationQuotient.mkAddMonoidHom (M := E)) (K := 1)
        (fun x ↦ by simp [SeparationQuotient.norm_mk]) y)

/-- The zero family has Rademacher second moment zero. -/
@[simp]
theorem rademacherSecondMoment_zero : rademacherSecondMoment (0 : ι → E) = 0 := by
  simpa only [rademacherMoment_two] using rademacherMoment_zero (ι := ι) (E := E) two_ne_zero

/-- An empty Rademacher sum has second moment zero. -/
@[simp]
theorem rademacherSecondMoment_of_isEmpty [IsEmpty ι] (y : ι → E) :
    rademacherSecondMoment y = 0 := by
  simpa only [rademacherMoment_two] using rademacherMoment_of_isEmpty two_ne_zero y

/-- Reindexing a family along an equivalence does not change its Rademacher second moment. -/
theorem rademacherSecondMoment_comp_equiv (e : κ ≃ ι) (y : ι → E) :
    rademacherSecondMoment (y ∘ e) = rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_comp_equiv e 2 y

/-- Padding a family with zeros does not change its Rademacher second moment. -/
theorem rademacherSecondMoment_sumElim_zero (y : ι → E) :
    rademacherSecondMoment (Sum.elim y (0 : κ → E)) = rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_sumElim_zero (κ := κ) 2 y

/-- Extending a family by zero along an injection does not change its Rademacher second
moment. -/
theorem rademacherSecondMoment_extend_zero {f : κ → ι} (hf : Function.Injective f) (y : κ → E) :
    rademacherSecondMoment (Function.extend f y 0) = rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_extend_zero hf 2 y

/-- The Rademacher second moment of `Pi.single i x` is `‖x‖`. -/
@[simp]
theorem rademacherSecondMoment_single (i : ι) (x : E) :
    rademacherSecondMoment (Pi.single i x) = ‖x‖ := by
  simpa only [rademacherMoment_two] using rademacherMoment_single two_ne_zero i x

/-- Multiplying a family by a scalar multiplies its Rademacher second moment by the norm of
that scalar. -/
theorem rademacherSecondMoment_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (y : ι → E) :
    rademacherSecondMoment (fun i ↦ c • y i) = ‖c‖ * rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_smul two_ne_zero c y

/-- The Rademacher second moment of a family of multiples of one vector is that of the family of
coefficients times the norm of the vector. -/
theorem rademacherSecondMoment_smul_const [NormedField 𝕜] [NormedSpace 𝕜 E] (a : ι → 𝕜)
    (y : E) : rademacherSecondMoment (fun i ↦ a i • y) = rademacherSecondMoment a * ‖y‖ := by
  simpa only [rademacherMoment_two] using rademacherMoment_smul_const two_ne_zero a y

/-- The Rademacher second moment is at most the sum of the norms, the norm of every signed
sum being at most that sum. -/
theorem rademacherSecondMoment_le_sum_norm (y : ι → E) :
    rademacherSecondMoment y ≤ ∑ i, ‖y i‖ := by
  simpa only [rademacherMoment_two] using rademacherMoment_le_sum_norm two_pos y

/-- Every member of a family has norm at most the Rademacher second moment of the family: the
signed sums for `ε` and for the sign pattern agreeing with `-ε` off `i` add up to `2 εᵢ yᵢ`. -/
theorem norm_le_rademacherSecondMoment [NormedSpace ℝ E] (y : ι → E) (i : ι) :
    ‖y i‖ ≤ rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using norm_le_rademacherMoment one_le_two y i

/-- The universal square-root bound for a finite Rademacher second moment. -/
theorem rademacherSecondMoment_le_sqrt_card_mul (y : ι → E) :
    rademacherSecondMoment y ≤ √(Fintype.card ι : ℝ) * ‖WithLp.toLp 2 y‖ :=
  (rademacherSecondMoment_le_sum_norm y).trans
    (PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 y))

/-- Block randomization preserves the second moment after averaging the independent
signs inside the blocks. The outer moment randomizes the blocks themselves. -/
theorem rademacherSecondMoment_uncurry_sq (y : ι → κ → E) :
    rademacherSecondMoment (Function.uncurry y) ^ 2 =
      𝔼 δ : ι × κ → ℤˣ,
        rademacherSecondMoment (fun i ↦ ∑ j, δ (i, j) • y i j) ^ 2 := by
  simp_rw [rademacherSecondMoment_sq]
  rw [expect_comm]
  have h (ε : ι → ℤˣ) :
      (𝔼 δ : ι × κ → ℤˣ, ‖∑ i, ε i • ∑ j, δ (i, j) • y i j‖ ^ 2) =
        𝔼 δ : ι × κ → ℤˣ, ‖∑ k, δ k • Function.uncurry y k‖ ^ 2 := by
    calc
      _ = 𝔼 δ : ι × κ → ℤˣ, ‖∑ k, δ k • ε k.1 • Function.uncurry y k‖ ^ 2 := by
        congr 1
        funext δ
        congr 2
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl fun i _ ↦ ?_
        rw [smul_sum]
        exact sum_congr rfl fun j _ ↦ smul_comm _ _ _
      _ = _ := expect_sum_units_smul_units_smul (fun k : ι × κ ↦ ε k.1)
        (fun z : E ↦ ‖z‖ ^ 2) (Function.uncurry y)
  simp_rw [h]
  simp

/-- Averaging signs on a finite product gives the second moment of any fixed row. -/
theorem expect_norm_sum_units_smul_row_sq (y : ι → κ → E) (i : ι) :
    (𝔼 δ : ι × κ → ℤˣ, ‖∑ j, δ (i, j) • y i j‖ ^ 2) =
      rademacherSecondMoment (y i) ^ 2 := by
  let f : κ → ι × κ := fun j ↦ (i, j)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  have he (δ : ι × κ → ℤˣ) :
      (∑ k, δ k • Function.extend f (y i) 0 k) = ∑ j, δ (i, j) • y i j := by
    exact (Fintype.sum_of_injective f hf _ _
      (by intro k hk; simp [Function.extend_apply' _ _ _ hk])
      (by intro j; simp [hf.extend_apply, f])).symm
  rw [rademacherSecondMoment_sq, ← expect_sum_units_smul_extend_zero hf
    (fun z : E ↦ ‖z‖ ^ 2) (y i)]
  simp_rw [he]

section InnerProductSpace

variable [RCLike 𝕜] {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
include 𝕜 in
/-- In an inner product space the average squared norm of the signed sums of a family is the sum
of the squared norms of its members. -/
theorem expect_norm_sum_units_smul_sq (y : ι → H) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  have h (ε : ι → ℤˣ) : ‖∑ i, ε i • y i‖ ^ 2 =
      ∑ i, ∑ j, ((ε i : ℤ) : ℝ) * (ε j : ℤ) * RCLike.re (inner 𝕜 (y i) (y j)) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, inner_smul_left, inner_smul_right]
    ring
  simp_rw [h, expect_sum_comm, ← expect_mul, expect_units_apply_mul_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true, norm_sq_eq_re_inner (𝕜 := 𝕜)]

variable (𝕜) in
include 𝕜 in
/-- If all signed sums of the vectors `w i` over `s` have norm at most `M`, then the sum of
their squared norms is at most `M ^ 2`. The signs are the units of `ℤ`. -/
theorem sum_norm_sq_le_sq_of_forall_norm_sum_units_smul_le {α : Type*} {s : Finset α}
    (w : α → H) {M : ℝ} (h : ∀ ε : α → ℤˣ, ‖∑ i ∈ s, ε i • w i‖ ≤ M) :
    ∑ i ∈ s, ‖w i‖ ^ 2 ≤ M ^ 2 := by
  classical
  have hsigned (ε : s → ℤˣ) : ‖∑ i : s, ε i • w i‖ ≤ M := by
    let δ (i : α) : ℤˣ := if hi : i ∈ s then ε ⟨i, hi⟩ else 1
    have hδ (i : s) : δ i = ε i := dite_eq_left i.property
    have hsum : ∑ i ∈ s, δ i • w i = ∑ i : s, ε i • w i := by
      calc
        ∑ i ∈ s, δ i • w i = ∑ i : s, δ i • w i :=
          Finset.sum_subtype s (fun _ ↦ Iff.rfl) _
        _ = _ := by simp only [hδ]
    rw [← hsum]
    exact h δ
  have havg : (𝔼 ε : s → ℤˣ, ‖∑ i : s, ε i • w i‖ ^ 2) ≤ M ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun ε _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hsigned ε) _
  rwa [expect_norm_sum_units_smul_sq 𝕜,
    ← Finset.sum_subtype s (fun _ ↦ Iff.rfl) (fun i ↦ ‖w i‖ ^ 2)] at havg

variable (𝕜) in
include 𝕜 in
/-- In an inner product space the Rademacher second moment of a family is its `ℓ²` norm. -/
theorem rademacherSecondMoment_eq_norm_toLp_two (y : ι → H) :
    rademacherSecondMoment y = ‖WithLp.toLp 2 y‖ := by
  rw [rademacherSecondMoment, expect_norm_sum_units_smul_sq 𝕜, PiLp.norm_eq_of_L2]

end InnerProductSpace

/-- In a real normed space the Rademacher second moment of `card ι` copies of a vector `y` is
`√(card ι) ‖y‖`. -/
theorem rademacherSecondMoment_const [NormedSpace ℝ E] (y : E) :
    rademacherSecondMoment (fun _ : ι ↦ y) = √(Fintype.card ι) * ‖y‖ := by
  have h := rademacherSecondMoment_smul_const (fun _ : ι ↦ (1 : ℝ)) y
  simp only [one_smul] at h
  rw [h, rademacherSecondMoment_eq_norm_toLp_two ℝ, PiLp.norm_eq_of_L2]
  simp

end TauCeti
