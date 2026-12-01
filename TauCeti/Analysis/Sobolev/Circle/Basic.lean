/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PSeries.Shifted

/-!
# Fourier-coefficient Sobolev spaces on the circle

For a real number `s` and a complex normed space `E`, the Sobolev space `H^s` of `E`-valued
functions on a circle is described through Fourier coefficients: it consists of the sequences
`a : ℤ → E` with

`‖a‖² = ∑ₙ (1 + |n|) ^ (2 s) ‖a n‖² < ∞`.

The order `s` is an arbitrary real number, so this covers the fractional and negative orders
needed for boundary traces. These spaces are the boundary function spaces on which the Hardy
decompositions of a cut Riemann surface are carried out (Robbin–Salamon).

The space is `TauCeti.CircleSobolev s E`, an extensional structure recording the coefficient
sequence `coeff`. Multiplication by the weights `(1 + |n|) ^ s` identifies it isometrically with
`ℓ²(ℤ, E)` (`CircleSobolev.toℓ2ₗᵢ`), which supplies its norm, and its completeness and inner
product when `E` has them.

## Main definitions

* `TauCeti.CircleSobolev.weight s n = (1 + |n|) ^ s`, the Sobolev weight of the frequency `n`.
* `TauCeti.CircleSobolev s E`: the Sobolev space of order `s`, with norm
  `‖a‖² = ∑ₙ weight (2 s) n * ‖a.coeff n‖²` (`CircleSobolev.hasSum_norm_sq`).
* `TauCeti.CircleSobolev.single n x`: the Fourier monomial `x e^{inθ}`.
* `TauCeti.CircleSobolev.reflect`: the linear isometric reflection `n ↦ -n` of the Fourier
  coefficients.
* `TauCeti.CircleSobolev.inclusion`: the continuous inclusion `H^s → H^t` for `t ≤ s`.
* `TauCeti.CircleSobolev.fourierMultiplierOfBound g hg`: the Fourier multiplier `H^s → H^t`
  multiplying the `n`-th coefficient by `g n`, for a symbol with
  `(1 + |n|) ^ t ‖g n‖ ≤ C (1 + |n|) ^ s` with an explicit constant `C`. The multipliers with a
  symbol of a given order are `TauCeti.CircleSobolev.fourierMultiplier`, in
  `TauCeti/Analysis/Sobolev/Circle/FourierMultiplier.lean`.
* `TauCeti.CircleSobolev.restrict`: a continuous linear map `H^t → H^t'` carrying `H^s` into
  `H^s'`, as a continuous linear map `H^s → H^s'` (by the closed graph theorem), and
  `TauCeti.CircleSobolev.restrictEquiv`, its analogue for continuous linear isomorphisms.
* `TauCeti.CircleSobolev.toContinuousMap`: for `s > 1/2`, the continuous function on
  `AddCircle T` given by the uniformly convergent Fourier series.
* `TauCeti.CircleSobolev.mapCLM` and `TauCeti.CircleSobolev.prodEquiv`: functorial action of
  `E →L[ℂ] F` on `H^s` and the equivalence `H^s(E × F) ≃L[ℂ] H^s(E) × H^s(F)`.

## Main statements

* `TauCeti.CircleSobolev.weight_add_le`: Peetre's inequality
  `(1 + |m + n|) ^ s ≤ (1 + |m|) ^ |s| (1 + |n|) ^ s`, for every real `s`.
* `TauCeti.CircleSobolev.hasSum_single`: the Fourier series of an element converges to it in
  `H^s`, so trigonometric polynomials are dense (`CircleSobolev.dense_finite_support_coeff`).
  Continuous linear maps out of `H^s` are therefore determined by their values on Fourier
  monomials (`CircleSobolev.continuousLinearMap_ext_single`).
* `TauCeti.CircleSobolev.tendsto_of_tendsto_coeff`: dominated convergence in `H^s`, convergence
  in `H^s` from convergence of the Fourier coefficients under a summable domination.
* `TauCeti.CircleSobolev.isCompactOperator_inclusion`: for `t < s` and finite-dimensional `E`,
  the inclusion `H^s → H^t` is compact (Rellich's theorem).
* `TauCeti.CircleSobolev.exists_norm_inclusion_le`: for `r ≤ t < s`,
  `‖a‖_{H^t} ≤ ε ‖a‖_{H^s} + C_ε ‖a‖_{H^r}` for every `ε > 0` (Ehrling's inequality).
* `TauCeti.CircleSobolev.tsum_norm_coeff_le`: for `s > 1/2`, the Fourier coefficients are
  absolutely summable, with `∑ₙ ‖a.coeff n‖ ≤ (∑ₙ (1 + |n|) ^ (-2 s)) ^ (1/2) ‖a‖`.
* `TauCeti.CircleSobolev.fourierCoeff_toContinuousMap`: for `s > 1/2`, the continuous function
  attached to `a` has Fourier coefficients `a.coeff`; in particular `H^s` embeds continuously
  into the continuous functions on the circle.
* `TauCeti.CircleSobolev.denseRange_toContinuousMap`: for `s > 1/2` and finite-dimensional `E`,
  the continuous functions attached to the elements of `H^s` are uniformly dense.
* `TauCeti.CircleSobolev.toContinuousMap_equivAddCircle`: the continuous functions attached to `a`
  on circles of different lengths correspond under rescaling.

## References

* M. E. Taylor, *Partial Differential Equations I*, Chapter 3 (Sobolev spaces on the torus via
  Fourier series).
* J. W. Robbin and D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. **8** (2006), 611–699 (boundary Sobolev spaces of Hardy decompositions).
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

namespace CircleSobolev

/-- The Sobolev weight `(1 + |n|) ^ s` of the frequency `n`. -/
def weight (s : ℝ) (n : ℤ) : ℝ :=
  (1 + |(n : ℝ)|) ^ s

theorem weight_def (s : ℝ) (n : ℤ) : weight s n = (1 + |(n : ℝ)|) ^ s :=
  (rfl)

/-- At a natural-number order `k` the weight is the ordinary power `(1 + |n|) ^ k`. -/
theorem weight_natCast (k : ℕ) (n : ℤ) : weight k n = (1 + |(n : ℝ)|) ^ k :=
  Real.rpow_natCast _ k

theorem weight_ofNat (k : ℕ) [k.AtLeastTwo] (n : ℤ) :
    weight (OfNat.ofNat k) n = (1 + |(n : ℝ)|) ^ (OfNat.ofNat k : ℕ) :=
  weight_natCast k n

private theorem one_le_one_add_abs (n : ℤ) : 1 ≤ 1 + |(n : ℝ)| :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem weight_pos (s : ℝ) (n : ℤ) : 0 < weight s n :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_abs n)) s

theorem weight_nonneg (s : ℝ) (n : ℤ) : 0 ≤ weight s n :=
  (weight_pos s n).le

theorem norm_weight (s : ℝ) (n : ℤ) : ‖weight s n‖ = weight s n :=
  Real.norm_of_nonneg (weight_nonneg s n)

@[simp]
theorem weight_zero_left (n : ℤ) : weight 0 n = 1 :=
  Real.rpow_zero _

/-- The constant mode has weight `1` in every `H^s`. -/
@[simp]
theorem weight_zero_right (s : ℝ) : weight s 0 = 1 := by
  simp [weight_def]

theorem weight_add (s t : ℝ) (n : ℤ) : weight (s + t) n = weight s n * weight t n :=
  Real.rpow_add (zero_lt_one.trans_le (one_le_one_add_abs n)) s t

theorem weight_add_one (s : ℝ) (n : ℤ) : weight (s + 1) n = weight s n * (1 + |(n : ℝ)|) := by
  rw [weight_add, weight_def 1, Real.rpow_one]

theorem weight_add_two (s : ℝ) (n : ℤ) :
    weight (s + 2) n = weight s n * (1 + |(n : ℝ)|) ^ 2 := by
  rw [weight_add, weight_def 2, Real.rpow_two]

theorem weight_neg (s : ℝ) (n : ℤ) : weight (-s) n = (weight s n)⁻¹ :=
  Real.rpow_neg (zero_le_one.trans (one_le_one_add_abs n)) s

theorem weight_mul_weight_neg (s : ℝ) (n : ℤ) : weight s n * weight (-s) n = 1 := by
  rw [weight_neg, mul_inv_cancel₀ (weight_pos s n).ne']

theorem one_le_weight {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 1 ≤ weight s n :=
  Real.one_le_rpow (one_le_one_add_abs n) hs

theorem weight_le_weight {s t : ℝ} (h : t ≤ s) (n : ℤ) : weight t n ≤ weight s n :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_abs n) h

@[simp]
theorem weight_neg_right (s : ℝ) (n : ℤ) : weight s (-n) = weight s n := by
  simp [weight_def]

private theorem weight_add_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) (m n : ℤ) :
    weight s (m + n) ≤ weight s m * weight s n := by
  simp only [weight_def]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hs
  push_cast
  nlinarith [abs_add_le (m : ℝ) n, abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]

/-- **Peetre's inequality**: `(1 + |m + n|) ^ s ≤ (1 + |m|) ^ |s| (1 + |n|) ^ s` for every real
`s`. Shifting frequencies by `m` therefore changes the weights of every order `s` by at most the
factor `(1 + |m|) ^ |s|`. -/
theorem weight_add_le (s : ℝ) (m n : ℤ) : weight s (m + n) ≤ weight |s| m * weight s n := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact weight_add_le_of_nonneg hs m n
  · rw [abs_of_neg hs]
    have h := weight_add_le_of_nonneg (neg_nonneg.2 hs.le) (-m) (m + n)
    rw [neg_add_cancel_left, weight_neg_right, weight_neg, weight_neg s (m + n)] at h
    have hmn := weight_pos s (m + n)
    have hn := weight_pos s n
    rw [inv_le_iff_one_le_mul₀ hn] at h
    calc weight s (m + n) ≤ weight (-s) m * (weight s (m + n))⁻¹ * weight s n *
        weight s (m + n) := le_mul_of_one_le_left hmn.le h
      _ = weight (-s) m * weight s n := by field_simp

/-- For `s ≤ 0`, the weight at a frequency `|n| ≥ N` is at most `(1 + N) ^ s`. -/
theorem weight_le_of_le_abs {s : ℝ} (hs : s ≤ 0) {N : ℕ} {n : ℤ} (hn : (N : ℝ) ≤ |(n : ℝ)|) :
    weight s n ≤ (1 + N) ^ s :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs

/-- The weights `(1 + |n|) ^ r` are summable over `ℤ` for `r < -1`. -/
theorem summable_weight {r : ℝ} (hr : r < -1) : Summable (weight r) :=
  (summable_one_add_abs_int_rpow hr).congr fun n ↦ (weight_def r n).symm

/-- Exponential decay beats every polynomial weight: `∑ₙ (1 + |n|) ^ r e^{-a |n|} < ∞` for
`a > 0` and every real `r`. -/
theorem summable_weight_mul_exp_neg (r : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ ↦ weight r n * Real.exp (-(a * |(n : ℝ)|)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, r ≤ N := ⟨⌈r⌉₊, Nat.le_ceil r⟩
  have hF : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ N * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul N ha)
  have hle (n : ℤ) : weight r n * Real.exp (-(a * |(n : ℝ)|)) ≤
      Real.exp a * ((1 + |(n : ℝ)|) ^ N * Real.exp (-a * (1 + |(n : ℝ)|))) := by
    have hw : weight r n ≤ (1 + |(n : ℝ)|) ^ N := by
      rw [← Real.rpow_natCast, ← weight_def]
      exact weight_le_weight hN n
    calc _ ≤ (1 + |(n : ℝ)|) ^ N * Real.exp (-(a * |(n : ℝ)|)) :=
          mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (weight_nonneg r n) (Real.exp_pos _).le)
    hle ((Summable.of_nat_of_neg
      (f := fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ N * Real.exp (-a * (1 + |(n : ℝ)|))) ?_ ?_).mul_left _)
  · simpa [add_comm] using hF
  · simpa [add_comm] using hF

end CircleSobolev

open CircleSobolev in
/-- The Sobolev space `H^s` of `E`-valued functions on the circle, described by Fourier
coefficients: a sequence `coeff : ℤ → E` with `∑ₙ (1 + |n|) ^ (2 s) ‖coeff n‖² < ∞`. -/
@[ext]
structure CircleSobolev (s : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The `n`-th Fourier coefficient. -/
  coeff : ℤ → E
  /-- The weighted coefficients `(1 + |n|) ^ s • coeff n` are square-summable. -/
  memℓp_weight_smul_coeff : Memℓp (fun n ↦ weight s n • coeff n) 2

namespace CircleSobolev

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem coeff_injective : Function.Injective (coeff : CircleSobolev s E → ℤ → E) :=
  fun _ _ ↦ CircleSobolev.ext

/-! ### The vector space structure -/

instance : Zero (CircleSobolev s E) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

instance : Add (CircleSobolev s E) :=
  ⟨fun a b ↦ ⟨a.coeff + b.coeff, by
    convert a.memℓp_weight_smul_coeff.add b.memℓp_weight_smul_coeff using 1
    ext n
    simp [smul_add]⟩⟩

instance : Neg (CircleSobolev s E) :=
  ⟨fun a ↦ ⟨-a.coeff, by
    convert a.memℓp_weight_smul_coeff.neg using 1
    ext n
    simp⟩⟩

instance : Sub (CircleSobolev s E) :=
  ⟨fun a b ↦ ⟨a.coeff - b.coeff, by
    convert a.memℓp_weight_smul_coeff.sub b.memℓp_weight_smul_coeff using 1
    ext n
    simp [smul_sub]⟩⟩

instance : SMul ℂ (CircleSobolev s E) :=
  ⟨fun c a ↦ ⟨c • a.coeff, by
    convert a.memℓp_weight_smul_coeff.const_smul c using 1
    ext n
    simp [smul_comm _ c]⟩⟩

instance : SMul ℕ (CircleSobolev s E) :=
  ⟨fun k a ↦ (k : ℂ) • a⟩

instance : SMul ℤ (CircleSobolev s E) :=
  ⟨fun k a ↦ (k : ℂ) • a⟩

@[simp] theorem coeff_zero : (0 : CircleSobolev s E).coeff = 0 := (rfl)

@[simp] theorem coeff_add (a b : CircleSobolev s E) : (a + b).coeff = a.coeff + b.coeff := (rfl)

@[simp] theorem coeff_neg (a : CircleSobolev s E) : (-a).coeff = -a.coeff := (rfl)

@[simp] theorem coeff_sub (a b : CircleSobolev s E) : (a - b).coeff = a.coeff - b.coeff := (rfl)

@[simp] theorem coeff_smul (c : ℂ) (a : CircleSobolev s E) : (c • a).coeff = c • a.coeff := (rfl)

instance : AddCommGroup (CircleSobolev s E) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

@[simp]
theorem coeff_nsmul (k : ℕ) (a : CircleSobolev s E) : (k • a).coeff = k • a.coeff :=
  funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _

@[simp]
theorem coeff_zsmul (k : ℤ) (a : CircleSobolev s E) : (k • a).coeff = k • a.coeff :=
  funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _

instance : Module ℂ (CircleSobolev s E) :=
  coeff_injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- The real scalar multiplication, restricted from the complex one, acts on the coefficients. -/
@[simp]
theorem coeff_real_smul (r : ℝ) (a : CircleSobolev s E) : (r • a).coeff = r • a.coeff := by
  rw [← Complex.coe_smul, coeff_smul]
  exact funext fun n ↦ Complex.coe_smul r (a.coeff n)

/-- The Fourier coefficient sequence, as a linear map. -/
def coeffₗ : CircleSobolev s E →ₗ[ℂ] ℤ → E where
  toFun := coeff
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp] theorem coeffₗ_apply (a : CircleSobolev s E) : coeffₗ a = a.coeff := (rfl)

@[simp]
theorem coeff_sum {ι : Type*} (S : Finset ι) (a : ι → CircleSobolev s E) :
    (∑ i ∈ S, a i).coeff = ∑ i ∈ S, (a i).coeff :=
  map_sum coeffₗ a S

/-! ### The identification with `ℓ²` -/

/-- An element of `ℓ²(ℤ, E)` divided by the weights `(1 + |n|) ^ s` is a Fourier-coefficient
sequence of order `s`. -/
def ofℓ2 (f : lp (fun _ : ℤ ↦ E) 2) : CircleSobolev s E where
  coeff n := weight (-s) n • f n
  memℓp_weight_smul_coeff := by
    convert lp.memℓp f using 1
    ext n
    simp [smul_smul, weight_mul_weight_neg]

@[simp]
theorem coeff_ofℓ2 (f : lp (fun _ : ℤ ↦ E) 2) (n : ℤ) :
    (ofℓ2 (s := s) f).coeff n = weight (-s) n • f n :=
  (rfl)

/-- Multiplication by the weights `(1 + |n|) ^ s`, an isometric isomorphism onto `ℓ²(ℤ, E)`
(see `CircleSobolev.toℓ2ₗᵢ`). -/
def toℓ2 : CircleSobolev s E ≃ₗ[ℂ] lp (fun _ : ℤ ↦ E) 2 where
  toFun a := ⟨fun n ↦ weight s n • a.coeff n, a.memℓp_weight_smul_coeff⟩
  map_add' a b := by ext n; exact smul_add _ _ _
  map_smul' c a := by ext n; exact smul_comm _ _ _
  invFun := ofℓ2
  left_inv a := by ext n; simp [smul_smul, mul_comm (weight (-s) n), weight_mul_weight_neg]
  right_inv f := by ext n; simp [smul_smul, weight_mul_weight_neg]

@[simp]
theorem toℓ2_apply (a : CircleSobolev s E) (n : ℤ) : toℓ2 a n = weight s n • a.coeff n :=
  (rfl)

@[simp]
theorem toℓ2_symm_apply (f : lp (fun _ : ℤ ↦ E) 2) : toℓ2.symm f = ofℓ2 (s := s) f :=
  (rfl)

/-- A sequence is the coefficient sequence of an element of `H^s` exactly when its weighted
sequence is square-summable. -/
theorem exists_coeff_eq_iff (c : ℤ → E) :
    (∃ a : CircleSobolev s E, a.coeff = c) ↔ Memℓp (fun n ↦ weight s n • c n) 2 :=
  ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.memℓp_weight_smul_coeff, fun h ↦ ⟨⟨c, h⟩, rfl⟩⟩

/-- A sequence lies in `H^s` exactly when its weighted norms are square-summable. -/
theorem memℓp_weight_smul_iff (c : ℤ → E) :
    Memℓp (fun n ↦ weight s n • c n) 2 ↔ Summable fun n ↦ (weight s n * ‖c n‖) ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [norm_smul, abs_of_nonneg (weight_nonneg s _)]

instance : NormedAddCommGroup (CircleSobolev s E) :=
  NormedAddCommGroup.induced _ _ (toℓ2 : CircleSobolev s E ≃ₗ[ℂ] _) toℓ2.injective

instance : NormedSpace ℂ (CircleSobolev s E) :=
  NormedSpace.induced ℂ _ _ (toℓ2 : CircleSobolev s E ≃ₗ[ℂ] _)

@[simp]
theorem norm_toℓ2 (a : CircleSobolev s E) : ‖toℓ2 a‖ = ‖a‖ :=
  (rfl)

/-- The isometric identification of `H^s` with `ℓ²(ℤ, E)` by the weights `(1 + |n|) ^ s`. -/
def toℓ2ₗᵢ : CircleSobolev s E ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ E) 2 :=
  { toℓ2 with norm_map' := norm_toℓ2 }

@[simp]
theorem coe_toℓ2ₗᵢ : ⇑(toℓ2ₗᵢ : CircleSobolev s E ≃ₗᵢ[ℂ] _) = toℓ2 :=
  (rfl)

@[simp]
theorem coe_toℓ2ₗᵢ_symm : ⇑(toℓ2ₗᵢ : CircleSobolev s E ≃ₗᵢ[ℂ] _).symm = toℓ2.symm :=
  (rfl)

instance [CompleteSpace E] : CompleteSpace (CircleSobolev s E) :=
  (toℓ2ₗᵢ (s := s) (E := E)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- The squared norm of `H^s` is the sum of the squared weighted coefficient norms. -/
theorem hasSum_sq_weight_mul_norm_coeff (a : CircleSobolev s E) :
    HasSum (fun n ↦ (weight s n * ‖a.coeff n‖) ^ 2) (‖a‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 a)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_smul,
    norm_weight, norm_toℓ2] using h

/-- The squared norm of `H^s` is `∑ₙ (1 + |n|) ^ (2 s) ‖a.coeff n‖²`. -/
theorem hasSum_norm_sq (a : CircleSobolev s E) :
    HasSum (fun n ↦ weight (2 * s) n * ‖a.coeff n‖ ^ 2) (‖a‖ ^ 2) := by
  convert hasSum_sq_weight_mul_norm_coeff a using 2 with n
  rw [two_mul, weight_add]
  ring

theorem norm_sq_eq_tsum (a : CircleSobolev s E) :
    ‖a‖ ^ 2 = ∑' n, weight (2 * s) n * ‖a.coeff n‖ ^ 2 :=
  (hasSum_norm_sq a).tsum_eq.symm

/-- Parseval's identity for `H^s` in `ℝ≥0∞`: the squared norm is the weighted sum of the squared
coefficient norms. -/
theorem ofReal_norm_sq_eq_tsum (a : CircleSobolev s E) :
    ENNReal.ofReal (‖a‖ ^ 2) = ∑' n, ENNReal.ofReal (weight (2 * s) n * ‖a.coeff n‖ ^ 2) := by
  rw [← (hasSum_norm_sq a).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ by positivity [weight_nonneg (2 * s) n]) (hasSum_norm_sq a).summable]

/-- A coefficientwise bound of weighted norms gives the corresponding bound on the norms, possibly
between different orders and target spaces. -/
theorem norm_le_of_forall_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a : CircleSobolev s E} {b : CircleSobolev t F} {C : ℝ}
    (h : ∀ n, weight t n * ‖b.coeff n‖ ≤ C * (weight s n * ‖a.coeff n‖)) :
    ‖b‖ ≤ C * ‖a‖ := by
  rcases lt_or_ge C 0 with hC | hC
  · -- For `C < 0` both sides of `h` vanish, so `a = 0` and `b = 0`.
    have hx (n : ℤ) : weight s n * ‖a.coeff n‖ = 0 := by
      have := (mul_nonneg (weight_nonneg t n) (norm_nonneg (b.coeff n))).trans (h n)
      nlinarith [mul_nonneg (weight_nonneg s n) (norm_nonneg (a.coeff n))]
    have hy (n : ℤ) : weight t n * ‖b.coeff n‖ = 0 :=
      le_antisymm (by simpa [hx n] using h n) (mul_nonneg (weight_nonneg t n) (norm_nonneg _))
    have ha0 : ‖a‖ = 0 := (pow_eq_zero_iff two_ne_zero).1
      ((hasSum_sq_weight_mul_norm_coeff a).unique (by simp [hx]))
    have hb0 : ‖b‖ = 0 := (pow_eq_zero_iff two_ne_zero).1
      ((hasSum_sq_weight_mul_norm_coeff b).unique (by simp [hy]))
    simp [ha0, hb0]
  have hle : ‖b‖ ^ 2 ≤ (C * ‖a‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n ↦ ?_) (hasSum_sq_weight_mul_norm_coeff b)
      ((hasSum_sq_weight_mul_norm_coeff a).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (weight_nonneg t n) (norm_nonneg _)) (h n) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

/-- The `n`-th Fourier coefficient of an element of `H^s` is bounded by `(1 + |n|) ^ (-s)` times
its norm. -/
theorem norm_coeff_le (a : CircleSobolev s E) (n : ℤ) : ‖a.coeff n‖ ≤ weight (-s) n * ‖a‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 a) n
  rw [toℓ2_apply, norm_smul, norm_weight, norm_toℓ2] at h
  rw [weight_neg, le_inv_mul_iff₀ (weight_pos s n)]
  exact h

/-- The `n`-th Fourier coefficient is a continuous linear functional on `H^s`. -/
def coeffCLM (n : ℤ) : CircleSobolev s E →L[ℂ] E :=
  (LinearMap.proj n ∘ₗ coeffₗ).mkContinuous (weight (-s) n) fun a ↦ norm_coeff_le a n

@[simp]
theorem coeffCLM_apply (n : ℤ) (a : CircleSobolev s E) : coeffCLM n a = a.coeff n :=
  (rfl)

theorem opNorm_coeffCLM_le (n : ℤ) : ‖(coeffCLM n : CircleSobolev s E →L[ℂ] E)‖ ≤ weight (-s) n :=
  ContinuousLinearMap.opNorm_le_bound _ (weight_nonneg (-s) n) fun a ↦ norm_coeff_le a n

/-- A sequence whose weighted norms of order `t` are bounded by a multiple of the weighted norms of
order `s` of an element of `H^s` is the coefficient sequence of an element of `H^t`. -/
theorem memℓp_of_forall_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a : CircleSobolev s E} {c : ℤ → F} {C : ℝ}
    (h : ∀ n, weight t n * ‖c n‖ ≤ C * (weight s n * ‖a.coeff n‖)) :
    Memℓp (fun n ↦ weight t n • c n) 2 := by
  refine (a.memℓp_weight_smul_coeff.const_smul C).mono' fun n ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_weight, norm_weight, Real.norm_eq_abs]
  exact (h n).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (weight_nonneg s n) (norm_nonneg _)))

private theorem hasSum_sq_weight_mul_norm_coeff_neg (a : CircleSobolev s E) :
    HasSum (fun n ↦ (weight s n * ‖a.coeff (-n)‖) ^ 2) (‖a‖ ^ 2) := by
  have h := (Equiv.neg ℤ).hasSum_iff.2 (hasSum_sq_weight_mul_norm_coeff a)
  simpa only [Function.comp_def, Equiv.neg_apply, weight_neg_right] using h

/-- The element of `H^s` with the Fourier coefficients of `a` reflected across frequency zero. -/
private def reflectFun (a : CircleSobolev s E) : CircleSobolev s E :=
  ⟨fun n ↦ a.coeff (-n),
    (memℓp_weight_smul_iff _).2 (hasSum_sq_weight_mul_norm_coeff_neg a).summable⟩

/-- The reflection `n ↦ -n` of the Fourier coefficients, as a linear isometric automorphism of
`H^s`. It corresponds to the reflection `x ↦ -x` of the circle. -/
def reflect : CircleSobolev s E ≃ₗᵢ[ℂ] CircleSobolev s E where
  toFun := reflectFun
  invFun := reflectFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := CircleSobolev.ext <| funext fun n ↦ congrArg a.coeff (neg_neg n)
  right_inv a := CircleSobolev.ext <| funext fun n ↦ congrArg a.coeff (neg_neg n)
  norm_map' a := by
    have h := (hasSum_sq_weight_mul_norm_coeff (reflectFun a)).unique
      (hasSum_sq_weight_mul_norm_coeff_neg a)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

@[simp]
theorem coeff_reflect (a : CircleSobolev s E) (n : ℤ) : (reflect a).coeff n = a.coeff (-n) :=
  (rfl)

@[simp]
theorem reflect_symm : (reflect : CircleSobolev s E ≃ₗᵢ[ℂ] CircleSobolev s E).symm = reflect :=
  (rfl)

/-- Dominated convergence in `H^s`: if the Fourier coefficients of `b x` converge to those of `a`
and the squared weighted norms `((1 + |n|) ^ s ‖(b x).coeff n - a.coeff n‖) ^ 2` are eventually
dominated by a summable sequence, then `b x` converges to `a` in `H^s`. -/
theorem tendsto_of_tendsto_coeff {α : Type*} {l : Filter α} {b : α → CircleSobolev s E}
    {a : CircleSobolev s E} {bound : ℤ → ℝ} (hbound : Summable bound)
    (hcoeff : ∀ n, Tendsto (fun x ↦ (b x).coeff n) l (𝓝 (a.coeff n)))
    (hle : ∀ᶠ x in l, ∀ n, (weight s n * ‖(b x).coeff n - a.coeff n‖) ^ 2 ≤ bound n) :
    Tendsto b l (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun x ↦ ‖b x - a‖ ^ 2) l (𝓝 0) := by
    have hlim (n : ℤ) : Tendsto (fun x ↦ (weight s n * ‖(b x).coeff n - a.coeff n‖) ^ 2) l
        (𝓝 0) := by
      have h := ((hcoeff n).sub_const (a.coeff n)).norm
      rw [sub_self, norm_zero] at h
      simpa using ((h.const_mul (weight s n)).pow 2)
    have h := tendsto_tsum_of_dominated_convergence hbound hlim
      (hle.mono fun x hx n ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hx n)
    simp only [tsum_zero] at h
    refine h.congr fun x ↦ ?_
    rw [← (hasSum_sq_weight_mul_norm_coeff (b x - a)).tsum_eq]
    simp
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-! ### Hilbert structure -/

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

instance : InnerProductSpace ℂ (CircleSobolev s F) :=
  InnerProductSpace.induced (toℓ2 : CircleSobolev s F ≃ₗ[ℂ] _)

@[simp]
theorem inner_toℓ2 (a b : CircleSobolev s F) : inner ℂ (toℓ2 a) (toℓ2 b) = inner ℂ a b :=
  (rfl)

/-- The inner product of `H^s` is `∑ₙ (1 + |n|) ^ (2 s) ⟪a.coeff n, b.coeff n⟫`. -/
theorem hasSum_inner (a b : CircleSobolev s F) :
    HasSum (fun n ↦ (weight (2 * s) n : ℂ) * inner ℂ (a.coeff n) (b.coeff n)) (inner ℂ a b) := by
  convert lp.hasSum_inner (toℓ2 a) (toℓ2 b) using 1
  · ext n
    simp only [toℓ2_apply, two_mul, weight_add, ← Complex.coe_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
    ring

theorem inner_eq_tsum (a b : CircleSobolev s F) :
    inner ℂ a b = ∑' n, (weight (2 * s) n : ℂ) * inner ℂ (a.coeff n) (b.coeff n) :=
  (hasSum_inner a b).tsum_eq.symm

/-- The real Hilbert structure of `H^s`, the real part of its complex inner product. Operators
with real-linear coefficients, such as the linearized Hamiltonian operators on loops, are
symmetric only for this inner product. -/
noncomputable instance instInnerProductSpaceReal : InnerProductSpace ℝ (CircleSobolev s F) :=
  InnerProductSpace.complexToReal

theorem real_inner_eq_re_inner (a b : CircleSobolev s F) : inner ℝ a b = (inner ℂ a b).re :=
  (rfl)

end Inner

/-! ### Fourier monomials and density of trigonometric polynomials -/

/-- The weighted coefficients of the Fourier monomial `x e^{inθ}` form the `ℓ²` monomial
`(1 + |n|) ^ s • x` at `n`. -/
private theorem weight_smul_piSingle (n m : ℤ) (x : E) :
    weight s m • Pi.single (M := fun _ : ℤ ↦ E) n x m =
      lp.single (E := fun _ : ℤ ↦ E) 2 n (weight s n • x) m := by
  rcases eq_or_ne m n with rfl | hm
  · simp
  · simp [hm]

/-- The Fourier monomial `x e^{inθ}` in `H^s`, as a linear map in `x`. -/
private def singleₗ (n : ℤ) : E →ₗ[ℂ] CircleSobolev s E where
  toFun x := ⟨Pi.single n x, by
    convert lp.memℓp (lp.single (E := fun _ : ℤ ↦ E) 2 n (weight s n • x)) using 1
    exact funext fun m ↦ weight_smul_piSingle n m x⟩
  map_add' x y := CircleSobolev.ext (Pi.single_add (f := fun _ : ℤ ↦ E) n x y)
  map_smul' c x := CircleSobolev.ext (Pi.single_smul' n c x)

private theorem toℓ2_singleₗ (n : ℤ) (x : E) :
    toℓ2 (singleₗ (s := s) n x) = lp.single 2 n (weight s n • x) :=
  lp.ext (funext fun m ↦ weight_smul_piSingle n m x)

private theorem norm_singleₗ (n : ℤ) (x : E) : ‖singleₗ (s := s) n x‖ = weight s n * ‖x‖ := by
  rw [← norm_toℓ2, toℓ2_singleₗ, lp.norm_single (by norm_num), norm_smul, norm_weight]

/-- The Fourier monomial `x e^{inθ}` in `H^s`, as a continuous linear map in `x`. -/
def single (n : ℤ) : E →L[ℂ] CircleSobolev s E :=
  (singleₗ n).mkContinuous (weight s n) fun x ↦ (norm_singleₗ n x).le

@[simp]
theorem coeff_single (n : ℤ) (x : E) : (single (s := s) n x).coeff = Pi.single n x :=
  (rfl)

@[simp]
theorem toℓ2_single (n : ℤ) (x : E) :
    toℓ2 (single (s := s) n x) = lp.single 2 n (weight s n • x) :=
  toℓ2_singleₗ n x

@[simp]
theorem norm_single (n : ℤ) (x : E) : ‖single (s := s) n x‖ = weight s n * ‖x‖ :=
  norm_singleₗ n x

/-- The Fourier series of an element of `H^s` converges to it in `H^s`. -/
theorem hasSum_single (a : CircleSobolev s E) : HasSum (fun n ↦ single n (a.coeff n)) a := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) (toℓ2 a)).mapL
    ((toℓ2ₗᵢ (s := s) (E := E)).symm.toContinuousLinearEquiv : _ →L[ℂ] CircleSobolev s E)
  convert h using 1
  · funext n
    apply toℓ2.injective
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      coe_toℓ2ₗᵢ_symm, LinearEquiv.apply_symm_apply, toℓ2_apply, toℓ2_single]
  · simp

/-- Continuous linear maps out of `H^s` are determined by their values on the Fourier monomials. -/
theorem continuousLinearMap_ext_single {F : Type*} [AddCommMonoid F] [Module ℂ F]
    [TopologicalSpace F] [T2Space F] {f g : CircleSobolev s E →L[ℂ] F}
    (h : ∀ n x, f (single n x) = g (single n x)) : f = g :=
  ContinuousLinearMap.ext fun a ↦
    ((hasSum_single a).mapL f).unique (by simpa only [h] using (hasSum_single a).mapL g)

/-- Trigonometric polynomials, the elements of `H^s` with finitely many nonzero Fourier
coefficients, are dense in `H^s`. -/
theorem dense_finite_support_coeff :
    Dense {a : CircleSobolev s E | (Function.support a.coeff).Finite} := by
  refine fun a ↦ mem_closure_of_tendsto (hasSum_single a) (Eventually.of_forall fun S ↦ ?_)
  refine S.finite_toSet.subset fun m hm ↦ ?_
  by_contra hmS
  refine hm ?_
  simp [Finset.sum_apply, Pi.single_apply, Finset.mem_coe.not.1 hmS]

/-! ### Inclusions between the Sobolev spaces -/

private theorem weight_mul_norm_le_of_le (h : t ≤ s) (a : CircleSobolev s E) (n : ℤ) :
    weight t n * ‖a.coeff n‖ ≤ 1 * (weight s n * ‖a.coeff n‖) := by
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (weight_le_weight h n) (norm_nonneg _)

/-- The continuous inclusion `H^s → H^t` for `t ≤ s`, which keeps the Fourier coefficients. -/
def inclusion (h : t ≤ s) : CircleSobolev s E →L[ℂ] CircleSobolev t E :=
  LinearMap.mkContinuous
    { toFun a := ⟨a.coeff, memℓp_of_forall_le (weight_mul_norm_le_of_le h a)⟩
      map_add' _ _ := (rfl)
      map_smul' _ _ := (rfl) }
    1 fun a ↦ norm_le_of_forall_le (weight_mul_norm_le_of_le h a)

@[simp]
theorem coeff_inclusion (h : t ≤ s) (a : CircleSobolev s E) :
    (inclusion h a).coeff = a.coeff := by
  simp [inclusion]

@[simp]
theorem inclusion_refl (a : CircleSobolev s E) : inclusion le_rfl a = a :=
  CircleSobolev.ext (by simp)

@[simp]
theorem inclusion_inclusion {u : ℝ} (h₁ : u ≤ t) (h₂ : t ≤ s) (a : CircleSobolev s E) :
    inclusion h₁ (inclusion h₂ a) = inclusion (h₁.trans h₂) a :=
  CircleSobolev.ext (by simp)

@[simp]
theorem inclusion_single (h : t ≤ s) (n : ℤ) (x : E) :
    inclusion h (single n x) = single n x :=
  CircleSobolev.ext (by simp)

theorem inclusion_injective (h : t ≤ s) :
    Function.Injective (inclusion (E := E) h) :=
  fun _ _ hab ↦ CircleSobolev.ext (by simpa using congr_arg coeff hab)

theorem norm_inclusion_le (h : t ≤ s) (a : CircleSobolev s E) : ‖inclusion h a‖ ≤ ‖a‖ := by
  simpa using norm_le_of_forall_le (a := a) (b := inclusion h a) (C := 1)
    (by simpa using weight_mul_norm_le_of_le h a)

/-! ### Fourier multipliers -/

section FourierMultiplier

variable {g : ℤ → ℂ} {C : ℝ}

private theorem weight_mul_norm_smul_coeff_le (hg : ∀ n, weight t n * ‖g n‖ ≤ C * weight s n)
    (a : CircleSobolev s E) (n : ℤ) :
    weight t n * ‖g n • a.coeff n‖ ≤ C * (weight s n * ‖a.coeff n‖) := by
  rw [norm_smul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)

/-- The **Fourier multiplier** with symbol `g` and an explicit bound, as a bounded operator
`H^s → H^t`: it multiplies the `n`-th Fourier coefficient by `g n`. It is bounded, with norm at
most `C`, as soon as `(1 + |n|) ^ t ‖g n‖ ≤ C (1 + |n|) ^ s` for every `n`. -/
def fourierMultiplierOfBound (g : ℤ → ℂ) (hg : ∀ n, weight t n * ‖g n‖ ≤ C * weight s n) :
    CircleSobolev s E →L[ℂ] CircleSobolev t E :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ g n • a.coeff n, memℓp_of_forall_le (weight_mul_norm_smul_coeff_le hg a)⟩
      map_add' a b := CircleSobolev.ext (funext fun n ↦ smul_add _ (a.coeff n) (b.coeff n))
      map_smul' c a := CircleSobolev.ext (funext fun n ↦ smul_comm _ c (a.coeff n)) }
    C fun a ↦ norm_le_of_forall_le (weight_mul_norm_smul_coeff_le hg a)

@[simp]
theorem coeff_fourierMultiplierOfBound (hg : ∀ n, weight t n * ‖g n‖ ≤ C * weight s n)
    (a : CircleSobolev s E) (n : ℤ) :
    (fourierMultiplierOfBound g hg a).coeff n = g n • a.coeff n :=
  (rfl)

theorem norm_fourierMultiplierOfBound_le (hg : ∀ n, weight t n * ‖g n‖ ≤ C * weight s n)
    (a : CircleSobolev s E) : ‖fourierMultiplierOfBound g hg a‖ ≤ C * ‖a‖ :=
  norm_le_of_forall_le (weight_mul_norm_smul_coeff_le hg a)

@[simp]
theorem fourierMultiplierOfBound_single (hg : ∀ n, weight t n * ‖g n‖ ≤ C * weight s n) (n : ℤ)
    (x : E) : fourierMultiplierOfBound g hg (single n x) = single n (g n • x) :=
  CircleSobolev.ext (funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hm
    · simp
    · simp [hm])

end FourierMultiplier

section Restrict

variable {s' t' : ℝ} (h : t ≤ s) (h' : t' ≤ s')
  (P : CircleSobolev t E →L[ℂ] CircleSobolev t' E)
  (hP : ∀ a : CircleSobolev s E, ∃ b : CircleSobolev s' E, inclusion h' b = P (inclusion h a))

/-- A map `P` carrying `H^s` into `H^s'`, as a function `H^s → H^s'`. -/
private def restrictFun (a : CircleSobolev s E) : CircleSobolev s' E :=
  (hP a).choose

private theorem inclusion_restrictFun (a : CircleSobolev s E) :
    inclusion h' (restrictFun h h' P hP a) = P (inclusion h a) :=
  (hP a).choose_spec

/-- A map `P` carrying `H^s` into `H^s'`, as a linear map `H^s → H^s'`. -/
private def restrictLinear : CircleSobolev s E →ₗ[ℂ] CircleSobolev s' E where
  toFun := restrictFun h h' P hP
  map_add' a b := inclusion_injective h' (by
    simp only [map_add, inclusion_restrictFun])
  map_smul' z a := inclusion_injective h' (by
    simp only [map_smul, inclusion_restrictFun, RingHom.id_apply])

/-- The graph of `restrictLinear` is closed: it is the set of pairs `(u, v)` with
`v = P u` in `H^t'`. -/
private theorem isClosed_graph_restrictLinear :
    IsClosed ((restrictLinear h h' P hP).graph : Set (CircleSobolev s E × CircleSobolev s' E)) := by
  have hgr : ((restrictLinear h h' P hP).graph : Set (CircleSobolev s E × CircleSobolev s' E)) =
      {p | inclusion h' p.2 = P (inclusion h p.1)} := by
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
    refine ⟨fun hb ↦ hb ▸ inclusion_restrictFun h h' P hP a, fun hb ↦ ?_⟩
    exact inclusion_injective h' (hb.trans (inclusion_restrictFun h h' P hP a).symm)
  rw [hgr]
  exact isClosed_eq ((inclusion _).continuous.comp continuous_snd)
    ((P.continuous.comp (inclusion _).continuous).comp continuous_fst)

/-- **Restriction of an operator to smaller Sobolev spaces.** A continuous linear map
`P : H^t → H^t'` carrying `H^s` into `H^s'`, for `t ≤ s` and `t' ≤ s'`, as a continuous linear map
`H^s → H^s'`. It is continuous by the closed graph theorem. -/
def restrict [CompleteSpace E] : CircleSobolev s E →L[ℂ] CircleSobolev s' E :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_restrictLinear h h' P hP)

/-- In `H^t'`, `restrict` is `P`: the inclusion of the image of `u` is `P` applied to the inclusion
of `u`. -/
@[simp]
theorem inclusion_restrict [CompleteSpace E] (a : CircleSobolev s E) :
    inclusion h' (restrict h h' P hP a) = P (inclusion h a) :=
  inclusion_restrictFun h h' P hP a

end Restrict

section RestrictEquiv

variable {s' t' : ℝ} (h : t ≤ s) (h' : t' ≤ s') (P : CircleSobolev t E ≃L[ℂ] CircleSobolev t' E)
  (hP : ∀ a : CircleSobolev s E, ∃ b : CircleSobolev s' E, inclusion h' b = P (inclusion h a))
  (hP' : ∀ b : CircleSobolev s' E, ∃ a : CircleSobolev s E,
    inclusion h a = P.symm (inclusion h' b))

/-- **Restriction of an isomorphism to smaller Sobolev spaces.** A continuous linear isomorphism
`P : H^t → H^t'` such that `P` carries `H^s` into `H^s'` and `P⁻¹` carries `H^s'` into `H^s`, for
`t ≤ s` and `t' ≤ s'`, as a continuous linear isomorphism `H^s → H^s'`. -/
def restrictEquiv [CompleteSpace E] : CircleSobolev s E ≃L[ℂ] CircleSobolev s' E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (restrict h h' P fun a ↦ by simpa using hP a)
    (restrict h' h P.symm fun b ↦ by simpa using hP' b)
    (ContinuousLinearMap.ext fun b ↦ inclusion_injective h' (by simp))
    (ContinuousLinearMap.ext fun a ↦ inclusion_injective h (by simp))

/-- In `H^t'`, `restrictEquiv` is `P`. -/
@[simp]
theorem inclusion_restrictEquiv [CompleteSpace E] (a : CircleSobolev s E) :
    inclusion h' (restrictEquiv h h' P hP hP' a) = P (inclusion h a) :=
  inclusion_restrict h h' (P : CircleSobolev t E →L[ℂ] CircleSobolev t' E) _ a

/-- In `H^t`, the inverse of `restrictEquiv` is the inverse of `P`. -/
@[simp]
theorem inclusion_restrictEquiv_symm [CompleteSpace E] (b : CircleSobolev s' E) :
    inclusion h ((restrictEquiv h h' P hP hP').symm b) = P.symm (inclusion h' b) :=
  inclusion_restrict h' h (P.symm : CircleSobolev t' E →L[ℂ] CircleSobolev t E) _ b

end RestrictEquiv

/-- **Rellich's theorem** on the circle: the inclusion `H^s → H^t` is a compact operator for
`t < s` when `E` is finite-dimensional. -/
theorem isCompactOperator_inclusion [FiniteDimensional ℂ E] (h : t < s) :
    IsCompactOperator (inclusion (E := E) h.le) := by
  have := FiniteDimensional.completeSpace ℂ E
  have := FiniteDimensional.proper ℂ E
  -- The inclusion is the operator-norm limit of the truncations `F N` of the Fourier series to the
  -- frequencies `|n| ≤ N`, which factor through finitely many copies of `E`.
  set F : ℕ → CircleSobolev s E →L[ℂ] CircleSobolev t E :=
    fun N ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (single n).comp (coeffCLM n) with hF
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall fun N ↦ ?_)
  · have hlim : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)) ^ (t - s)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.2 h)).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    refine norm_le_of_forall_le fun m ↦ ?_
    have hw : 0 ≤ weight s m * ‖a.coeff m‖ := mul_nonneg (weight_nonneg s m) (norm_nonneg _)
    by_cases hm : m ∈ Finset.Icc (-(N : ℤ)) N
    · simp [hF, Finset.sum_apply, Pi.single_apply, hm,
        mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + N) (t - s)) hw]
    · have hN : (N : ℝ) ≤ |(m : ℝ)| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
        rw [← Int.cast_natCast, ← Int.cast_abs, Int.cast_le, le_abs]
        omega
      have hcoeff :
          ((F N - inclusion h.le : CircleSobolev s E →L[ℂ] CircleSobolev t E) a).coeff m =
            -a.coeff m := by
        simp [hF, Finset.sum_apply, Pi.single_apply, hm]
      have hweight : weight t m = weight (t - s) m * weight s m := by
        rw [← weight_add, sub_add_cancel]
      rw [hcoeff, norm_neg, hweight, mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_le_of_le_abs (by linarith) hN) hw
  · refine Finset.sum_induction _ (fun G : CircleSobolev s E →L[ℂ] CircleSobolev t E ↦
      IsCompactOperator G) (fun G G' hG hG' ↦ ?_) ?_ fun n _ ↦ ?_
    · simpa using hG.add hG'
    · simpa using isCompactOperator_zero
    · rw [ContinuousLinearMap.coe_comp]
      exact (isCompactOperator_of_locallyCompactSpace_dom (coeffCLM n)).clm_comp (single n)

/-- **Ehrling's inequality** on the circle: for `r ≤ t < s`, the `H^t` norm is bounded by an
arbitrarily small multiple of the `H^s` norm plus a multiple of the weaker `H^r` norm. -/
theorem exists_norm_inclusion_le {r : ℝ} (hrt : r ≤ t) (hts : t < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ a : CircleSobolev s E,
      ‖inclusion hts.le a‖ ≤ ε * ‖a‖ + C * ‖inclusion (hrt.trans hts.le) a‖ := by
  -- High frequencies `|n| ≥ N` are controlled by `H^s`, the finitely many low ones by `H^r`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 + (N : ℝ)) ^ (t - s) ≤ ε := by
    have hlim : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)) ^ (t - s)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.2 hts)).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)
    exact (hlim.eventually (ge_mem_nhds hε)).exists
  set C := (1 + (N : ℝ)) ^ (t - r) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun a ↦ ?_⟩
  have hpt : ∀ n, (weight t n * ‖a.coeff n‖) ^ 2 ≤
      ε ^ 2 * (weight s n * ‖a.coeff n‖) ^ 2 + C ^ 2 * (weight r n * ‖a.coeff n‖) ^ 2 := by
    intro n
    have hw (u : ℝ) : 0 ≤ weight u n * ‖a.coeff n‖ :=
      mul_nonneg (weight_nonneg u n) (norm_nonneg _)
    have hsplit (u : ℝ) : weight t n = weight (t - u) n * weight u n := by
      rw [← weight_add, sub_add_cancel]
    rcases le_or_gt (N : ℝ) |(n : ℝ)| with hn | hn
    · have h : weight t n * ‖a.coeff n‖ ≤ ε * (weight s n * ‖a.coeff n‖) := by
        rw [hsplit s, mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((weight_le_of_le_abs (by linarith) hn).trans hN) (hw s)
      calc (weight t n * ‖a.coeff n‖) ^ 2 ≤ (ε * (weight s n * ‖a.coeff n‖)) ^ 2 :=
            pow_le_pow_left₀ (hw t) h 2
        _ ≤ _ := by rw [mul_pow]; exact le_add_of_nonneg_right (by positivity)
    · have h : weight t n * ‖a.coeff n‖ ≤ C * (weight r n * ‖a.coeff n‖) := by
        rw [hsplit r, mul_assoc, weight_def, hC]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (hw r)
      calc (weight t n * ‖a.coeff n‖) ^ 2 ≤ (C * (weight r n * ‖a.coeff n‖)) ^ 2 :=
            pow_le_pow_left₀ (hw t) h 2
        _ ≤ _ := by rw [mul_pow]; exact le_add_of_nonneg_left (by positivity)
  have hsum := ((hasSum_sq_weight_mul_norm_coeff a).mul_left (ε ^ 2)).add
    ((hasSum_sq_weight_mul_norm_coeff (inclusion (hrt.trans hts.le) a)).mul_left (C ^ 2))
  have hle := hasSum_le (fun n ↦ by simpa using hpt n)
    (hasSum_sq_weight_mul_norm_coeff (inclusion hts.le a)) hsum
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (hle.trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hε.le (norm_nonneg a)) (mul_nonneg hC0 (norm_nonneg
    (inclusion (hrt.trans hts.le) a)))]

/-! ### Absolute convergence and continuity for `s > 1/2` -/

private theorem summable_norm_coeff_and_tsum_le (hs : 1 / 2 < s) (a : CircleSobolev s E) :
    Summable (fun n ↦ ‖a.coeff n‖) ∧
      ∑' n, ‖a.coeff n‖ ≤ √(∑' n, weight (-(2 * s)) n) * ‖a‖ := by
  have hsq (n : ℤ) : weight (-s) n ^ (2 : ℝ) = weight (-(2 * s)) n := by
    rw [Real.rpow_two, sq, ← weight_add]
    ring_nf
  have hf : Summable fun n ↦ weight (-s) n ^ (2 : ℝ) := by
    simpa only [hsq] using summable_weight (r := -(2 * s)) (by linarith)
  have hg := hasSum_sq_weight_mul_norm_coeff a
  simp only [← Real.rpow_two] at hg
  obtain ⟨h₁, h₂⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun n ↦ weight_nonneg (-s) n)
    (fun n ↦ mul_nonneg (weight_nonneg s n) (norm_nonneg _)) hf hg.summable
  have key (n : ℤ) : weight (-s) n * (weight s n * ‖a.coeff n‖) = ‖a.coeff n‖ := by
    rw [← mul_assoc, mul_comm (weight (-s) n), weight_mul_weight_neg, one_mul]
  simp only [key] at h₁ h₂
  refine ⟨h₁, h₂.trans_eq ?_⟩
  rw [hg.tsum_eq, tsum_congr hsq, ← Real.rpow_mul (norm_nonneg _), Real.sqrt_eq_rpow]
  norm_num

/-- For `s > 1/2` the Fourier coefficients of an element of `H^s` are absolutely summable. -/
theorem summable_norm_coeff (hs : 1 / 2 < s) (a : CircleSobolev s E) :
    Summable fun n ↦ ‖a.coeff n‖ :=
  (summable_norm_coeff_and_tsum_le hs a).1

/-- For `s > 1/2`, the `ℓ¹` norm of the Fourier coefficients is bounded by the `H^s` norm:
`∑ₙ ‖a.coeff n‖ ≤ (∑ₙ (1 + |n|) ^ (-2 s)) ^ (1/2) ‖a‖`. -/
theorem tsum_norm_coeff_le (hs : 1 / 2 < s) (a : CircleSobolev s E) :
    ∑' n, ‖a.coeff n‖ ≤ √(∑' n, weight (-(2 * s)) n) * ‖a‖ :=
  (summable_norm_coeff_and_tsum_le hs a).2

section Continuous

variable (T : ℝ) [Fact (0 < T)]

private theorem summable_norm_fourier_smul_const_and_tsum_le (hs : 1 / 2 < s)
    (a : CircleSobolev s E) :
    Summable (fun n ↦ ‖fourier (T := T) n • ContinuousMap.const (AddCircle T) (a.coeff n)‖) ∧
      ∑' n, ‖fourier (T := T) n • ContinuousMap.const (AddCircle T) (a.coeff n)‖ ≤
        √(∑' n, weight (-(2 * s)) n) * ‖a‖ := by
  simp only [ContinuousMap.norm_smul_const, fourier_norm, one_mul]
  exact summable_norm_coeff_and_tsum_le hs a

private theorem norm_tsum_fourier_smul_const_le (hs : 1 / 2 < s) (a : CircleSobolev s E) :
    ‖∑' n, fourier (T := T) n • ContinuousMap.const (AddCircle T) (a.coeff n)‖ ≤
      √(∑' n, weight (-(2 * s)) n) * ‖a‖ :=
  have h := summable_norm_fourier_smul_const_and_tsum_le T hs a
  (norm_tsum_le_tsum_norm h.1).trans h.2

variable [CompleteSpace E]

private theorem summable_fourier_smul_const (hs : 1 / 2 < s) (a : CircleSobolev s E) :
    Summable fun n ↦ fourier (T := T) n • ContinuousMap.const (AddCircle T) (a.coeff n) :=
  (summable_norm_fourier_smul_const_and_tsum_le T hs a).1.of_norm

/-- For `s > 1/2`, the continuous function on `AddCircle T` attached to an element of `H^s`:
the sum of its uniformly convergent Fourier series `∑ₙ a.coeff n e^{2πinx/T}`. -/
def toContinuousMap (hs : 1 / 2 < s) : CircleSobolev s E →L[ℂ] C(AddCircle T, E) :=
  LinearMap.mkContinuous
    { toFun a := ∑' n, fourier (T := T) n • ContinuousMap.const (AddCircle T) (a.coeff n)
      map_add' a b := by
        rw [← (summable_fourier_smul_const T hs a).tsum_add (summable_fourier_smul_const T hs b)]
        congr 1 with n
        simp [ContinuousMap.smul_apply', smul_add]
      map_smul' c a := by
        rw [RingHom.id_apply, ← (summable_fourier_smul_const T hs a).tsum_const_smul c]
        congr 1 with n
        simp [ContinuousMap.smul_apply', smul_comm c] }
    (√(∑' n, weight (-(2 * s)) n)) (norm_tsum_fourier_smul_const_le T hs)

/-- The Fourier series of an element of `H^s`, `s > 1/2`, converges uniformly to its continuous
function. -/
theorem hasSum_toContinuousMap (hs : 1 / 2 < s) (a : CircleSobolev s E) :
    HasSum (fun n ↦ fourier (T := T) n • ContinuousMap.const (AddCircle T) (a.coeff n))
      (toContinuousMap T hs a) := by
  simpa [toContinuousMap] using (summable_fourier_smul_const T hs a).hasSum

theorem toContinuousMap_apply (hs : 1 / 2 < s) (a : CircleSobolev s E) (x : AddCircle T) :
    toContinuousMap T hs a x = ∑' n, fourier n x • a.coeff n :=
  (((hasSum_toContinuousMap T hs a).mapL (ContinuousMap.evalCLM ℂ x)).tsum_eq).symm

theorem norm_toContinuousMap_le (hs : 1 / 2 < s) (a : CircleSobolev s E) :
    ‖toContinuousMap T hs a‖ ≤ √(∑' n, weight (-(2 * s)) n) * ‖a‖ := by
  rw [← (hasSum_toContinuousMap T hs a).tsum_eq]
  exact norm_tsum_fourier_smul_const_le T hs a

@[simp]
theorem toContinuousMap_single (hs : 1 / 2 < s) (n : ℤ) (x : E) :
    toContinuousMap T hs (single n x) =
      fourier (T := T) n • ContinuousMap.const (AddCircle T) x := by
  rw [← (hasSum_toContinuousMap T hs (single n x)).tsum_eq, tsum_eq_single n fun m hm ↦ by
    simp [hm]]
  simp

/-- For `1/2 < t ≤ s`, the continuous function attached to `a ∈ H^s` does not depend on whether
`a` is regarded as an element of `H^s` or of `H^t`. -/
@[simp]
theorem toContinuousMap_inclusion (ht : 1 / 2 < t) (h : t ≤ s) (a : CircleSobolev s E) :
    toContinuousMap T ht (inclusion h a) = toContinuousMap T (ht.trans_le h) a :=
  (hasSum_toContinuousMap T ht (inclusion h a)).unique
    (by simpa using hasSum_toContinuousMap T (ht.trans_le h) a)

/-- For `s > 1/2`, the continuous function attached to `a ∈ H^s` has Fourier coefficients
`a.coeff`. -/
@[simp]
theorem fourierCoeff_toContinuousMap (hs : 1 / 2 < s) (a : CircleSobolev s E) (n : ℤ) :
    fourierCoeff (toContinuousMap T hs a) n = a.coeff n := by
  have hint (m : ℤ) : MeasureTheory.Integrable
      (fun x ↦ fourier (-n) x • fourier m x • a.coeff m) AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun x : AddCircle T ↦ fourier (-n) x • fourier m x • a.coeff m)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm (m : ℤ) : ∫ x, ‖fourier (T := T) (-n) x • fourier m x • a.coeff m‖
      ∂AddCircle.haarAddCircle = ‖a.coeff m‖ := by
    simp [norm_smul, fourier_apply]
  have hterm (m : ℤ) : ∫ x, fourier (T := T) (-n) x • fourier m x • a.coeff m
      ∂AddCircle.haarAddCircle = (Pi.single (M := fun _ : ℤ ↦ ℂ) m 1 n) • a.coeff m := by
    rw [← fourierCoeff_fourier (T := T) m, fourierCoeff, ← integral_smul_const]
    simp_rw [smul_assoc]
  have hsmul (x : AddCircle T) : fourier (-n) x • toContinuousMap T hs a x =
      ∑' m, fourier (-n) x • fourier m x • a.coeff m := by
    rw [toContinuousMap_apply, Summable.tsum_const_smul]
    exact (summable_norm_coeff hs a).of_norm_bounded fun m ↦ by simp [norm_smul, fourier_apply]
  rw [fourierCoeff, funext hsmul, ← MeasureTheory.integral_tsum_of_summable_integral_norm hint
    (by simpa only [hnorm] using summable_norm_coeff hs a), tsum_congr hterm,
    tsum_eq_single n fun m hm ↦ by simp [Ne.symm hm]]
  simp

theorem toContinuousMap_injective (hs : 1 / 2 < s) :
    Function.Injective (toContinuousMap (E := E) T hs) := fun a b hab ↦
  CircleSobolev.ext <| funext fun n ↦ by
    rw [← fourierCoeff_toContinuousMap T hs a, hab, fourierCoeff_toContinuousMap]

/-- For `s > 1/2` and a finite-dimensional `E`, the continuous representatives of the elements of
`H^s` are uniformly dense in the continuous functions on the circle: trigonometric polynomials with
coefficients in `E` are, coordinatewise by `span_fourier_closure_eq_top`. -/
theorem denseRange_toContinuousMap [FiniteDimensional ℂ E] (hs : 1 / 2 < s) :
    DenseRange (toContinuousMap (E := E) T hs) := by
  set R := LinearMap.range (toContinuousMap (E := E) T hs).toLinearMap
  set P : Submodule ℂ C(AddCircle T, E) := R.topologicalClosure
  -- The loops `g(x) v`, for `g` scalar and `v ∈ E`, are uniform limits of trigonometric
  -- polynomials with coefficients in `ℂ v`, which are continuous representatives.
  have hsmul (v : E) (g : C(AddCircle T, ℂ)) :
      ContinuousLinearMap.compLeftContinuous ℂ (AddCircle T)
        ((ContinuousLinearMap.id ℂ ℂ).smulRight v) g ∈ P := by
    set m := ContinuousLinearMap.compLeftContinuous ℂ (AddCircle T)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
    have hle : Submodule.span ℂ (Set.range (fourier (T := T))) ≤ P.comap m.toLinearMap :=
      Submodule.span_le.2 <| by
        rintro _ ⟨n, rfl⟩
        refine R.le_topologicalClosure (LinearMap.mem_range.2 ⟨single n v, ?_⟩)
        ext x
        simp [m]
    have hcl : (P.comap m.toLinearMap).topologicalClosure = P.comap m.toLinearMap :=
      (R.isClosed_topologicalClosure.preimage m.continuous).submodule_topologicalClosure_eq
    have := Submodule.topologicalClosure_mono hle
    rw [span_fourier_closure_eq_top, hcl] at this
    exact this Submodule.mem_top
  -- Every continuous loop is a sum of such loops, through the coordinates in a basis of `E`.
  set b := Module.finBasis ℂ E
  have hP : P = ⊤ := by
    refine eq_top_iff.2 fun ψ _ ↦ ?_
    have hψ : ψ = ∑ j, ContinuousLinearMap.compLeftContinuous ℂ (AddCircle T)
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (b j))
          (ContinuousLinearMap.compLeftContinuous ℂ (AddCircle T)
            (LinearMap.toContinuousLinearMap (b.coord j)) ψ) := by
      ext x
      simp
    rw [hψ]
    exact P.sum_mem fun j _ ↦ hsmul _ _
  have := Submodule.dense_iff_topologicalClosure_eq_top.2 hP
  rwa [LinearMap.coe_range] at this

/-- For `s > 1/2`, the continuous representatives of `a ∈ H^s` on circles of different lengths
correspond under the rescaling `AddCircle.equivAddCircle`. -/
@[simp]
theorem toContinuousMap_equivAddCircle (T' : ℝ) [hT' : Fact (0 < T')] (hs : 1 / 2 < s)
    (a : CircleSobolev s E) (x : AddCircle T) :
    toContinuousMap T' hs a
        (AddCircle.equivAddCircle T T' (Fact.out : 0 < T).ne' hT'.out.ne' x) =
      toContinuousMap T hs a x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Fact.out : 0 < T).ne'
  have hT'c : (T' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'.out.ne'
  rw [AddCircle.equivAddCircle_apply_mk, toContinuousMap_apply,
    toContinuousMap_apply]
  refine tsum_congr fun n ↦ ?_
  rw [fourier_coe_apply, fourier_coe_apply]
  congr 2
  push_cast
  field_simp

/-- For `s > 1/2` and an open set `U`, the elements of `H^s` whose continuous representatives take
values in `U` form an open subset of `H^s`. -/
theorem isOpen_setOf_forall_toContinuousMap_mem (hs : 1 / 2 < s) {U : Set E} (hU : IsOpen U) :
    IsOpen {a : CircleSobolev s E | ∀ x, toContinuousMap T hs a x ∈ U} := by
  simpa [Set.MapsTo] using (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU).preimage
    (toContinuousMap T hs).continuous

/-- For `s > 1/2` and an open set `U ⊆ ι → E`, the families `u : ι → H^s` whose continuous
representatives take their joint values `x ↦ (u i x)ᵢ` in `U` form an open set. -/
theorem isOpen_setOf_forall_toContinuousMap_pi_mem (hs : 1 / 2 < s) {ι : Type*}
    {U : Set (ι → E)} (hU : IsOpen U) :
    IsOpen {u : ι → CircleSobolev s E | ∀ x, (fun i ↦ toContinuousMap T hs (u i) x) ∈ U} := by
  let Φ : (ι → CircleSobolev s E) → C(AddCircle T, ι → E) :=
    fun u ↦ ContinuousMap.pi fun i ↦ toContinuousMap T hs (u i)
  have hΦ : Continuous Φ := ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_pi fun i ↦ continuous_eval.comp
      (((toContinuousMap T hs).continuous.comp ((continuous_apply i).comp
        continuous_fst)).prodMk continuous_snd)
  simpa [Set.MapsTo, Φ] using (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU).preimage hΦ

end Continuous

/-! ### Complex-linear functoriality and product spaces -/

section Functorial

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem weight_mul_norm_apply_le (L : E →L[ℂ] F) (a : CircleSobolev s E) (n : ℤ) :
    weight s n * ‖L (a.coeff n)‖ ≤ ‖L‖ * (weight s n * ‖a.coeff n‖) := by
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (L.le_opNorm _) (weight_nonneg s n)

/-- Functorial action of a continuous complex-linear map `L : E →L[ℂ] F` on the Fourier
coefficients of `H^s`, bundled as a continuous bilinear map. -/
def mapCLM : (E →L[ℂ] F) →L[ℂ] CircleSobolev s E →L[ℂ] CircleSobolev s F :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun L a ↦ ⟨fun n ↦ L (a.coeff n), memℓp_of_forall_le (weight_mul_norm_apply_le L a)⟩)
      (fun _ _ _ ↦ CircleSobolev.ext rfl) (fun _ _ _ ↦ CircleSobolev.ext rfl)
      (fun L _ _ ↦ CircleSobolev.ext <| funext fun _ ↦ L.map_add _ _)
      (fun c L _ ↦ CircleSobolev.ext <| funext fun _ ↦ L.map_smul c _))
    1 fun L a ↦ by simpa using norm_le_of_forall_le (weight_mul_norm_apply_le L a)

@[simp] theorem coeff_mapCLM (L : E →L[ℂ] F) (a : CircleSobolev s E) (n : ℤ) :
    (mapCLM L a).coeff n = L (a.coeff n) := (rfl)

theorem norm_mapCLM_le (L : E →L[ℂ] F) (a : CircleSobolev s E) : ‖mapCLM L a‖ ≤ ‖L‖ * ‖a‖ :=
  norm_le_of_forall_le (weight_mul_norm_apply_le L a)

@[simp] theorem mapCLM_id (a : CircleSobolev s E) : mapCLM (.id ℂ E) a = a :=
  CircleSobolev.ext <| funext fun _ ↦ by simp

@[simp] theorem mapCLM_comp (L : F →L[ℂ] G) (M : E →L[ℂ] F) (a : CircleSobolev s E) :
    mapCLM (L.comp M) a = mapCLM L (mapCLM M a) := CircleSobolev.ext <| funext fun _ ↦ by simp

@[simp] theorem mapCLM_single (L : E →L[ℂ] F) (n : ℤ) (v : E) :
    mapCLM L (single (s := s) n v) = single n (L v) :=
  CircleSobolev.ext <| funext fun m ↦ by rcases eq_or_ne m n with rfl | hm <;> simp [*]

@[simp] theorem mapCLM_inclusion (h : t ≤ s) (L : E →L[ℂ] F) (a : CircleSobolev s E) :
    mapCLM L (inclusion h a) = inclusion h (mapCLM L a) :=
  CircleSobolev.ext <| funext fun _ ↦ by simp

/-- On continuous representatives (`s > 1/2`), `mapCLM L` acts pointwise as `x ↦ L (a x)`. -/
@[simp] theorem toContinuousMap_mapCLM_apply (T : ℝ) [Fact (0 < T)] [CompleteSpace E]
    [CompleteSpace F] (hs : 1 / 2 < s) (L : E →L[ℂ] F) (a : CircleSobolev s E) (x : AddCircle T) :
    toContinuousMap T hs (mapCLM L a) x = L (toContinuousMap T hs a x) := by
  have h := ((hasSum_toContinuousMap T hs a).mapL (ContinuousMap.evalCLM ℂ x)).mapL L
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply', ContinuousMap.const_apply] at h
  refine ((hasSum_toContinuousMap T hs (mapCLM L a)).mapL (ContinuousMap.evalCLM ℂ x)).unique ?_
  convert h using 1; ext n; simp [ContinuousMap.smul_apply']

/-- The canonical continuous linear equivalence `H^s(E × F) ≃L[ℂ] H^s(E) × H^s(F)` splitting
Fourier coefficients componentwise. -/
def prodEquiv : CircleSobolev s (E × F) ≃L[ℂ] CircleSobolev s E × CircleSobolev s F :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((mapCLM (.fst ℂ E F)).prod (mapCLM (.snd ℂ E F)))
    ((mapCLM (.inl ℂ E F)).coprod (mapCLM (.inr ℂ E F)))
    (ContinuousLinearMap.ext fun _ ↦ Prod.ext (CircleSobolev.ext <| funext fun _ ↦ by simp)
      (CircleSobolev.ext <| funext fun _ ↦ by simp))
    (ContinuousLinearMap.ext fun _ ↦ CircleSobolev.ext <| funext fun _ ↦ Prod.ext (by simp)
      (by simp))

@[simp] theorem coeff_prodEquiv_fst (u : CircleSobolev s (E × F)) (n : ℤ) :
    (prodEquiv u).1.coeff n = (u.coeff n).1 := by simp [prodEquiv]

@[simp] theorem coeff_prodEquiv_snd (u : CircleSobolev s (E × F)) (n : ℤ) :
    (prodEquiv u).2.coeff n = (u.coeff n).2 := by simp [prodEquiv]

@[simp] theorem coeff_prodEquiv_symm (p : CircleSobolev s E × CircleSobolev s F) (n : ℤ) :
    (prodEquiv.symm p).coeff n = (p.1.coeff n, p.2.coeff n) := by simp [prodEquiv]

@[simp] theorem prodEquiv_single (k : ℤ) (p : E × F) :
    prodEquiv (single (s := s) k p) = (single k p.1, single k p.2) :=
  Prod.ext (CircleSobolev.ext <| funext fun n ↦ by rcases eq_or_ne n k with rfl | hn <;> simp [*])
    (CircleSobolev.ext <| funext fun n ↦ by rcases eq_or_ne n k with rfl | hn <;> simp [*])

@[simp] theorem prodEquiv_symm_single (k : ℤ) (v : E) (w : F) :
    prodEquiv.symm (single (s := s) k v, single (s := s) k w) = single k (v, w) :=
  CircleSobolev.ext <| funext fun n ↦ by rcases eq_or_ne n k with rfl | hn <;> simp [*]

/-- The first factor of `prodEquiv u` evaluates pointwise to the first coordinate of `u`. -/
@[simp] theorem toContinuousMap_prodEquiv_fst (T : ℝ) [Fact (0 < T)] [CompleteSpace E]
    [CompleteSpace F] (hs : 1 / 2 < s) (u : CircleSobolev s (E × F)) (x : AddCircle T) :
    toContinuousMap T hs (prodEquiv u).1 x = (toContinuousMap T hs u x).1 := by simp [prodEquiv]

/-- The second factor of `prodEquiv u` evaluates pointwise to the second coordinate of `u`. -/
@[simp] theorem toContinuousMap_prodEquiv_snd (T : ℝ) [Fact (0 < T)] [CompleteSpace E]
    [CompleteSpace F] (hs : 1 / 2 < s) (u : CircleSobolev s (E × F)) (x : AddCircle T) :
    toContinuousMap T hs (prodEquiv u).2 x = (toContinuousMap T hs u x).2 := by simp [prodEquiv]

/-- On continuous representatives (`s > 1/2`), `prodEquiv.symm (p.1, p.2)` evaluates pointwise to
`x ↦ (p.1 x, p.2 x)`. -/
@[simp] theorem toContinuousMap_prodEquiv_symm_apply (T : ℝ) [Fact (0 < T)] [CompleteSpace E]
    [CompleteSpace F] (hs : 1 / 2 < s) (p : CircleSobolev s E × CircleSobolev s F)
    (x : AddCircle T) : toContinuousMap T hs (prodEquiv.symm p) x =
      (toContinuousMap T hs p.1 x, toContinuousMap T hs p.2 x) :=
  Prod.ext (by simpa using (toContinuousMap_prodEquiv_fst T hs (prodEquiv.symm p) x).symm)
    (by simpa using (toContinuousMap_prodEquiv_snd T hs (prodEquiv.symm p) x).symm)

end Functorial
end CircleSobolev
end TauCeti
