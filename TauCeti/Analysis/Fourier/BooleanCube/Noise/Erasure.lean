/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Coordinate
import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Boolean noise as random erasure of coordinates

For a finite set `s` of coordinates, `coordinateAverage s f x` averages a vector-valued function
`f` on the cube `ι → ZMod 2` over all values of the coordinates in `s`, keeping the coordinates of
`x` outside `s`. It is the conditional expectation onto the functions of the coordinates outside
`s`: its range consists of the functions that do not depend on `s`, it fixes them, and it
preserves the mean. On the Walsh side it keeps exactly the characters disjoint from `s`.
These averages are commuting idempotents, and they contract the supremum norm and every finite
uniform `Lᵖ` norm with `1 ≤ p`.

The main identity `cubeNoise_eq_sum_coordinateAverage` writes Boolean noise as an average of
these projections:
`cubeNoise ρ f = ∑ s, ((1 - ρ) ^ #s * ρ ^ (card ι - #s)) • coordinateAverage s f`.
For `0 ≤ ρ ≤ 1` the weights are the probabilities of erasing exactly the coordinates of `s` when
each coordinate is erased independently with probability `1 - ρ`; they sum to one by
`Fintype.sum_pow_mul_eq_add_pow`. With `ρ = exp (-t)` the operator `cubeNoise ρ` multiplies the
Walsh coefficients of degree `k` by `exp (-t * k)`, so the heat semigroup of the Walsh degree
operator is a convex combination of commuting contractive projections. This is the form in which
type `p` estimates for such convex combinations apply to the Walsh semigroup.

The identities hold for every real parameter and for functions with values in any real module,
complex spaces included by restriction of scalars. The norm estimates need only a real
seminormed space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, 7.4.26–7.4.27, pp. 127–128.
* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. (2)
  115 (1982), 375–392.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

section Algebra

variable [AddCommMonoid E] [Module ℝ E]

/-- The **coordinate average** over a finite set `s` of coordinates: the uniform average of `f`
over all points that agree with `x` outside `s`. It is the conditional expectation onto the
functions of the coordinates outside `s`. -/
noncomputable def coordinateAverage (s : Finset ι) :
    ((ι → ZMod 2) → E) →ₗ[ℝ] (ι → ZMod 2) → E where
  toFun f x := (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ • ∑ y, f (s.piecewise y x)
  map_add' f g := by ext x; simp [smul_add, sum_add_distrib]
  map_smul' c f := by ext x; simp [smul_sum, smul_comm c]

/-- The averaging formula for the coordinate average. -/
theorem coordinateAverage_apply (s : Finset ι) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    coordinateAverage s f x =
      (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ • ∑ y, f (s.piecewise y x) := (rfl)

/-- Linear maps commute with coordinate averages. -/
theorem _root_.LinearMap.map_coordinateAverage {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (s : Finset ι) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    L (coordinateAverage s f x) = coordinateAverage s (fun y ↦ L (f y)) x := by
  simp [coordinateAverage_apply]

/-- A coordinate average does not depend on the averaged coordinates. -/
theorem dependsOn_coordinateAverage (s : Finset ι) (f : (ι → ZMod 2) → E) :
    DependsOn (coordinateAverage s f) (↑s)ᶜ := by
  intro x x' h
  simp only [coordinateAverage_apply]
  congr 2 with y
  congr 1 with i
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi, h i hi]

/-- A coordinate average fixes every function that does not depend on the averaged
coordinates. -/
theorem coordinateAverage_eq_self_of_dependsOn {s : Finset ι} {f : (ι → ZMod 2) → E}
    (hf : DependsOn f (↑s)ᶜ) : coordinateAverage s f = f := by
  ext x
  have hx (y : ι → ZMod 2) : f (s.piecewise y x) = f x :=
    hf fun i hi ↦ s.piecewise_eq_of_notMem _ _ hi
  simp only [coordinateAverage_apply, hx, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

/-- A coordinate average fixes constant functions. -/
@[simp] theorem coordinateAverage_const (s : Finset ι) (v : E) :
    coordinateAverage s (fun _ : ι → ZMod 2 ↦ v) = fun _ ↦ v :=
  coordinateAverage_eq_self_of_dependsOn ((dependsOn_const v).mono (Set.empty_subset _))

/-- A coordinate average keeps a Walsh term whose character avoids the averaged coordinates and
annihilates every other Walsh term. -/
@[simp] theorem coordinateAverage_walsh_smul (s T : Finset ι) (v : E) :
    coordinateAverage s (fun x ↦ walsh T x • v) =
      if Disjoint s T then fun x ↦ walsh T x • v else 0 := by
  have hsum (S : Finset ι) : ∑ y : ι → ZMod 2, walsh S y =
      if S = ∅ then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
    simp_rw [← coe_walshAddChar, AddChar.sum_eq_ite, walshAddChar_eq_zero_iff]
  ext x
  simp only [coordinateAverage_apply, walsh_piecewise, mul_smul, ← sum_smul, hsum]
  by_cases h : Disjoint s T
  · have h' : T ∩ s = ∅ := disjoint_iff_inter_eq_empty.1 h.symm
    simp only [h, h', ↓reduceIte, sdiff_eq_self_of_disjoint h.symm]
    exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _
  · have h' : T ∩ s ≠ ∅ := fun h' ↦ h (disjoint_iff_inter_eq_empty.2 h').symm
    simp [h, h']

/-- The Walsh expansion of a coordinate average retains the characters disjoint from the
averaged coordinates. -/
theorem coordinateAverage_eq_sum_walshCoeff (s : Finset ι) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    coordinateAverage s f x = ∑ S with Disjoint s S, walsh S x • walshCoeff f S := by
  have hf : f = ∑ S, fun y ↦ walsh S y • walshCoeff f S := by
    ext y
    simp [Finset.sum_apply]
  conv_lhs => rw [hf]
  simp only [map_sum, coordinateAverage_walsh_smul, Finset.sum_apply, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> rfl

/-- **The Walsh multiplier of a coordinate average.** It keeps the coefficients at characters
disjoint from the averaged coordinates and annihilates the others. -/
@[simp] theorem walshCoeff_coordinateAverage (s : Finset ι) (f : (ι → ZMod 2) → E)
    (S : Finset ι) :
    walshCoeff (coordinateAverage s f) S = if Disjoint s S then walshCoeff f S else 0 := by
  rw [funext (coordinateAverage_eq_sum_walshCoeff s f), walshCoeff_sum_walsh_smul_finset]
  simp

/-- A coordinate average preserves the mean. -/
@[simp] theorem expect_coordinateAverage [Module ℚ≥0 E] (s : Finset ι) (f : (ι → ZMod 2) → E) :
    𝔼 x, coordinateAverage s f x = 𝔼 x, f x := by
  rw [← walshCoeff_empty, ← walshCoeff_empty, walshCoeff_coordinateAverage,
    ite_eq_left (disjoint_empty_right s)]

/-- Averaging over no coordinates is the identity. -/
@[simp] theorem coordinateAverage_empty : coordinateAverage (E := E) (∅ : Finset ι) = 1 := by
  refine LinearMap.ext fun f ↦ walshCoeff_injective ?_
  ext S
  simp

/-- Averaging over all coordinates gives the constant function equal to the mean, written as
the empty Walsh coefficient. -/
@[simp] theorem coordinateAverage_univ (f : (ι → ZMod 2) → E) :
    coordinateAverage univ f = fun _ ↦ walshCoeff f ∅ := by
  apply walshCoeff_injective
  ext S
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [walshCoeff_coordinateAverage, walshCoeff_const, hS, ↓reduceIte, ite_eq_right_iff]
    exact fun h ↦ (hS ((disjoint_self_iff_empty S).1 (h.mono_left (subset_univ S)))).elim

/-- Averaging over one coordinate is one-coordinate noise with parameter zero. -/
theorem coordinateAverage_singleton (i : ι) :
    coordinateAverage (E := E) {i} = coordinateNoise 0 i := by
  refine LinearMap.ext fun f ↦ walshCoeff_injective ?_
  ext S
  by_cases hi : i ∈ S <;> simp [hi]

/-- Successive coordinate averages average over the union of the coordinate sets. -/
@[simp] theorem coordinateAverage_coordinateAverage (s t : Finset ι) (f : (ι → ZMod 2) → E) :
    coordinateAverage s (coordinateAverage t f) = coordinateAverage (s ∪ t) f := by
  apply walshCoeff_injective
  ext S
  simp only [walshCoeff_coordinateAverage, disjoint_union_left]
  by_cases hs : Disjoint s S <;> by_cases ht : Disjoint t S <;> simp [hs, ht]

/-- Each coordinate average is idempotent. -/
theorem isIdempotentElem_coordinateAverage (s : Finset ι) :
    IsIdempotentElem (coordinateAverage (E := E) s) := by
  refine LinearMap.ext fun f ↦ ?_
  simp [mul_apply_eq_comp]

/-- Any two coordinate averages commute. -/
theorem coordinateAverage_commute (s t : Finset ι) :
    Commute (coordinateAverage (E := E) s) (coordinateAverage t) := by
  refine LinearMap.ext fun f ↦ ?_
  simp [mul_apply_eq_comp, union_comm]

/-- **Boolean noise as random coordinate erasure.** Noise with parameter `ρ` is the average of
the coordinate averages over all sets `s`, with the weight `(1 - ρ) ^ #s * ρ ^ (card ι - #s)` of
erasing exactly the coordinates in `s`. The identity holds for every real `ρ`; for
`0 ≤ ρ ≤ 1` the weights are nonnegative and sum to one. -/
theorem cubeNoise_eq_sum_coordinateAverage (ρ : ℝ) (f : (ι → ZMod 2) → E) :
    cubeNoise ρ f =
      ∑ s, ((1 - ρ) ^ #s * ρ ^ (Fintype.card ι - #s)) • coordinateAverage s f := by
  apply walshCoeff_injective
  ext S
  simp only [walshCoeff_cubeNoise, walshCoeff_sum, walshCoeff_smul, walshCoeff_coordinateAverage,
    smul_ite, smul_zero]
  rw [← sum_filter, ← sum_smul]
  -- The erasure sets avoiding `S` are the subsets of `Sᶜ`; their total weight is `ρ ^ #S`.
  have hfilter : ({s | Disjoint s S} : Finset (Finset ι)) = Sᶜ.powerset := by
    ext s
    simp [subset_compl_iff_disjoint_right]
  have hcard : #Sᶜ = Fintype.card ι - #S := card_compl S
  have hweight : ∑ s ∈ Sᶜ.powerset, (1 - ρ) ^ #s * ρ ^ (Fintype.card ι - #s) =
      ∑ s ∈ Sᶜ.powerset, ρ ^ #S * ((1 - ρ) ^ #s * ρ ^ (#Sᶜ - #s)) := by
    refine sum_congr rfl fun s hs ↦ ?_
    have hsS : #s ≤ #Sᶜ := card_le_card (mem_powerset.1 hs)
    have hS : #S ≤ Fintype.card ι := card_le_univ S
    rw [mul_left_comm, ← pow_add, hcard]
    congr 2
    omega
  rw [hfilter, hweight, ← mul_sum, sum_pow_mul_eq_add_pow, sub_add_cancel, one_pow, mul_one]

end Algebra

section Norm

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of a coordinate average is at most the coordinate average of the norms. -/
theorem norm_coordinateAverage_le (s : Finset ι) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    ‖coordinateAverage s f x‖ ≤ coordinateAverage s (fun y ↦ ‖f y‖) x := by
  simp only [coordinateAverage_apply, norm_smul, smul_eq_mul, norm_inv, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- A coordinate average contracts the supremum norm. -/
theorem norm_coordinateAverage_le_norm (s : Finset ι) (f : (ι → ZMod 2) → E) :
    ‖coordinateAverage s f‖ ≤ ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun x ↦ ?_
  refine (norm_coordinateAverage_le s f x).trans ?_
  calc coordinateAverage s (fun y ↦ ‖f y‖) x ≤ coordinateAverage s (fun _ ↦ ‖f‖) x := by
        simp only [coordinateAverage_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ norm_le_pi_norm f _)
          (by positivity)
    _ = ‖f‖ := by rw [coordinateAverage_const]

/-- Jensen's inequality for a coordinate average of a real function. -/
private theorem abs_coordinateAverage_rpow_le (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (g : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    |coordinateAverage s g x| ^ p ≤ coordinateAverage s (fun y ↦ |g y| ^ p) x := by
  simpa only [coordinateAverage_apply, ← finiteMean_eq_inv_smul_sum, Real.norm_eq_abs,
    Function.comp_def] using (convexOn_norm_rpow (E := ℝ) hp).map_finiteMean_le
      (z := fun y ↦ g (s.piecewise y x)) (fun _ ↦ Set.mem_univ _)

/-- A coordinate average contracts every finite uniform `Lᵖ` norm of real functions with
`1 ≤ p`. -/
theorem cubeNorm_coordinateAverage_le (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (g : (ι → ZMod 2) → ℝ) :
    cubeNorm p (coordinateAverage s g) ≤ cubeNorm p g := by
  exact cubeNorm_le_cubeNorm_of_expect_rpow_le (zero_le_one.trans hp)
    ((expect_le_expect fun x _ ↦ abs_coordinateAverage_rpow_le s hp g x).trans_eq
      (expect_coordinateAverage s _))

/-- A coordinate average contracts every finite uniform `Lᵖ` norm with `1 ≤ p` of functions
with values in a real seminormed space. -/
theorem cubeNorm_norm_coordinateAverage_le (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (f : (ι → ZMod 2) → E) :
    cubeNorm p (fun x ↦ ‖coordinateAverage s f x‖) ≤ cubeNorm p (fun x ↦ ‖f x‖) := by
  refine (cubeNorm_mono (zero_le_one.trans hp) fun x ↦ ?_).trans
    (cubeNorm_coordinateAverage_le s hp fun x ↦ ‖f x‖)
  exact (abs_of_nonneg (norm_nonneg _)).le.trans
    ((norm_coordinateAverage_le s f x).trans (le_abs_self _))

end Norm

end TauCeti
