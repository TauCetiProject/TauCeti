/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.GroupAlgebra
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Combinatorics.Enumerative.Stirling.Cycles
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.OrbitCount.Option
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
import TauCeti.RingTheory.Semisimple.Regular

/-!
# The Weingarten function of the unitary group

Let `α` be a finite type with `d` elements, let `c(σ)` be the number of cycles of a permutation `σ`
of `α`, fixed points included, and let `x` be a scalar. The **Weingarten function** `Wg` with
parameter `x` is the inverse, in the group algebra of `Equiv.Perm α`, of the cycle-count element
`G = ∑ σ, x ^ c(σ) σ` (`TauCeti.orbitCountSum`). At `x = n`, for `n ≥ d`, its values are the
coefficients in the formula for the moments of order `d` of the entries of a Haar distributed
`n × n` unitary matrix.

The element `G` is invertible as soon as `‖x‖ > d - 1`. Adjoining one point `none` to `α`
multiplies `G` by `x + J`, where `J = ∑ a, (none a)` is a sum of transpositions. Weight the
coefficient of `σ` by `r ^ |σ|`, where `|σ| = d - c(σ)` and `r ≥ 1`. A transposition changes `|σ|`
by at most one, so in the weighted `ℓ¹` norm multiplication by `x + J` is bounded below by
`‖x‖ - (d - 1) r`, where `d` counts the enlarged set. This gives invertibility and a bound for the
weighted norm of the inverse. The choice `r = ‖x‖ / (2 d)` then shows that `Wg(σ)` is of order at
most `x ^ (-d - |σ|)`.

When `‖x‖ ≤ d - 1` the element `G` can fail to be invertible. Over a field in which `d!` is not
zero, in particular in characteristic zero, it always has a generalized inverse `w`, with
`G w G = G`.

## Main definitions

* `TauCeti.weingarten α x`: the Weingarten function, as an element of the group algebra.

## Main results

* `TauCeti.isUnit_orbitCountSum`: the cycle-count element is invertible for `‖x‖ > d - 1`.
* `TauCeti.exists_orbitCountSum_mul_mul_eq`: over a field in which `d!` is not zero, it has a
  generalized inverse at every parameter.
* `Equiv.mapDomain_permCongr_weingarten`, `Equiv.coeff_weingarten_permCongr`: the Weingarten
  function is invariant under relabelling the points.
* `TauCeti.commute_weingarten`, `TauCeti.coeff_weingarten_eq_of_isConj`: the Weingarten function is
  central, that is, a class function.
* `TauCeti.sum_coeff_weingarten_mul_prod_eq_one`: if the cycle-count element is invertible, the
  values of the Weingarten function sum to `1 / (x (x + 1) ⋯ (x + d - 1))`.
* `TauCeti.sum_norm_coeff_weingarten_mul_pow_le`, `TauCeti.norm_coeff_weingarten_le`: bounds for a
  large parameter.
* `TauCeti.norm_pow_mul_coeff_weingarten_one_sub_one_le`: `x ^ d Wg(1) = 1 + O(x⁻²)`.
* `TauCeti.weingarten_of_unique`, `TauCeti.weingarten_fin_two`: the values for one and two points.

## References

* D. Weingarten, *Asymptotic behavior of group integrals in the limit of infinite rank*, J. Math.
  Phys. 19 (1978), 999–1001.
* B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the
  Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. 2003, 953–982.
* B. Collins, P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal and
  symplectic group*, Comm. Math. Phys. 264 (2006), 773–795.
* S. Matsumoto, J. Novak, *Jucys–Murphy elements and unitary matrix integrals*, Int. Math. Res. Not.
  2013, 362–397.
-/

public section

open Equiv Equiv.Perm MonoidAlgebra Finset

namespace TauCeti

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

section Semiring

variable {R : Type*} [Semiring R]

variable (α) in
/-- The **Weingarten function** of the unitary group with parameter `x`: the inverse of the
cycle-count element `∑ σ, x ^ c(σ) σ` in the group algebra of `Equiv.Perm α`. If that element is not
invertible, the value is `0`. -/
noncomputable def weingarten (x : R) : MonoidAlgebra R (Perm α) :=
  Ring.inverse (orbitCountSum α x)

variable (α) in
/-- The defining formula of the Weingarten function. -/
theorem weingarten_def (x : R) : weingarten α x = Ring.inverse (orbitCountSum α x) := (rfl)

/-- The Weingarten function is a left inverse of an invertible cycle-count element. -/
theorem weingarten_mul_orbitCountSum {x : R} (h : IsUnit (orbitCountSum α x)) :
    weingarten α x * orbitCountSum α x = 1 :=
  Ring.inverse_mul_cancel _ h

/-- The Weingarten function is a right inverse of an invertible cycle-count element. -/
theorem orbitCountSum_mul_weingarten {x : R} (h : IsUnit (orbitCountSum α x)) :
    orbitCountSum α x * weingarten α x = 1 :=
  Ring.mul_inverse_cancel _ h

/-- An invertible cycle-count element has the Weingarten function as a generalized inverse. -/
theorem orbitCountSum_mul_weingarten_mul_orbitCountSum {x : R} (h : IsUnit (orbitCountSum α x)) :
    orbitCountSum α x * weingarten α x * orbitCountSum α x = orbitCountSum α x := by
  rw [orbitCountSum_mul_weingarten h, one_mul]

/-- Relabelling the points carries the Weingarten function to the Weingarten function. -/
theorem _root_.Equiv.mapDomain_permCongr_weingarten (e : α ≃ β) (x : R) :
    mapDomain e.permCongr (weingarten α x) = weingarten β x := by
  have h (y : MonoidAlgebra R (Perm α)) :
      mapDomainRingEquiv R e.permCongrHom y = mapDomain e.permCongr y := by
    ext σ
    simp
  rw [weingarten_def, weingarten_def, ← h, map_ringInverse, h, e.mapDomain_permCongr_orbitCountSum]

/-- The Weingarten function takes the same value at a permutation and at its relabelling. -/
@[simp]
theorem _root_.Equiv.coeff_weingarten_permCongr (e : α ≃ β) (x : R) (σ : Perm α) :
    (weingarten β x).coeff (e.permCongr σ) = (weingarten α x).coeff σ := by
  simp [← e.mapDomain_permCongr_weingarten, MonoidAlgebra.mapDomain,
    Finsupp.mapDomain_apply_of_injective e.permCongr.injective]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A left inverse of the cycle-count element is the Weingarten function. -/
theorem eq_weingarten_of_mul_eq_one {x : R} {w : MonoidAlgebra R (Perm α)}
    (h : w * orbitCountSum α x = 1) : w = weingarten α x := by
  have hu : IsUnit (orbitCountSum α x) :=
    ⟨⟨_, w, by rw [(commute_orbitCountSum x w).eq, h], h⟩, rfl⟩
  rw [← mul_one w, ← orbitCountSum_mul_weingarten hu, ← mul_assoc, h, one_mul]

/-- The Weingarten function is central in the group algebra. -/
theorem commute_weingarten (x : R) (y : MonoidAlgebra R (Perm α)) :
    Commute (weingarten α x) y := by
  rw [weingarten_def]
  exact (commute_orbitCountSum x y).symm.ringInverse_right.symm

/-- The Weingarten function is a class function. -/
theorem coeff_weingarten_eq_of_isConj (x : R) {σ τ : Perm α} (h : IsConj σ τ) :
    (weingarten α x).coeff σ = (weingarten α x).coeff τ :=
  center_coeff_eq_of_isConj
    ⟨_, Subalgebra.mem_center_iff.2 fun y ↦ (commute_weingarten x y).symm.eq⟩ h

/-- The Weingarten function takes the same value at `σ * τ` and `τ * σ`. -/
theorem coeff_weingarten_mul_comm (x : R) (σ τ : Perm α) :
    (weingarten α x).coeff (σ * τ) = (weingarten α x).coeff (τ * σ) :=
  coeff_weingarten_eq_of_isConj x (isConj_iff.2 ⟨τ, by simp [mul_assoc]⟩)

/-- The Weingarten function takes the same value at a permutation and its inverse. -/
@[simp]
theorem coeff_weingarten_inv (x : R) (σ : Perm α) :
    (weingarten α x).coeff σ⁻¹ = (weingarten α x).coeff σ :=
  coeff_weingarten_eq_of_isConj x (isConj_iff_cycleType_eq.2 σ.cycleType_inv)

/-- If the cycle-count element is invertible, the sum of the values of the Weingarten function is
the inverse of the rising factorial `x (x + 1) ⋯ (x + |α| - 1)`. -/
theorem sum_coeff_weingarten_mul_prod_eq_one {x : R} (h : IsUnit (orbitCountSum α x)) :
    (∑ σ, (weingarten α x).coeff σ) * ∏ j ∈ range (Fintype.card α), (x + j) = 1 := by
  have h1 := congrArg (augmentation R (Perm α)) (weingarten_mul_orbitCountSum h)
  simpa [augmentation_eq_sum_coeff_of_fintype R (weingarten α x),
    augmentation_eq_sum_coeff_of_fintype R (orbitCountSum α x), sum_pow_orbitCount] using h1

/-- The coefficients of a generalized inverse of the cycle-count element sum to the inverse of the
rising factorial `x (x + 1) ⋯ (x + |α| - 1)`, if the latter does not vanish. -/
theorem sum_coeff_mul_prod_eq_one_of_orbitCountSum_mul_mul_eq [IsDomain R] {x : R}
    {w : MonoidAlgebra R (Perm α)}
    (hw : orbitCountSum α x * w * orbitCountSum α x = orbitCountSum α x)
    (hx : ∏ j ∈ range (Fintype.card α), (x + j) ≠ 0) :
    (∑ σ, w.coeff σ) * ∏ j ∈ range (Fintype.card α), (x + j) = 1 := by
  have h1 := congrArg (augmentation R (Perm α)) hw
  simp only [map_mul, augmentation_eq_sum_coeff_of_fintype R w,
    augmentation_eq_sum_coeff_of_fintype R (orbitCountSum α x), coeff_orbitCountSum,
    sum_pow_orbitCount] at h1
  exact mul_left_cancel₀ hx (by rw [← mul_assoc, h1, mul_one])

end CommSemiring

/-- Over a field in which `|α|!` is not zero, the cycle-count element has a generalized inverse at
every parameter, also when it is not invertible. -/
theorem exists_orbitCountSum_mul_mul_eq {K : Type*} [Field K]
    [NeZero ((Fintype.card α).factorial : K)] (x : K) :
    ∃ w, orbitCountSum α x * w * orbitCountSum α x = orbitCountSum α x := by
  have : NeZero (Nat.card (Perm α) : K) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    infer_instance
  exact IsSemisimpleRing.exists_mul_mul_eq_self _

section Norm

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The `ℓ¹` norm weighted by `r` to the length of the permutation. -/
private noncomputable def lengthNorm (r : ℝ) (f : MonoidAlgebra 𝕜 (Perm α)) : ℝ :=
  ∑ σ, ‖f.coeff σ‖ * r ^ (Fintype.card α - orbitCount σ)

private theorem lengthNorm_nonneg {r : ℝ} (hr : 0 ≤ r) (f : MonoidAlgebra 𝕜 (Perm α)) :
    0 ≤ lengthNorm r f :=
  sum_nonneg fun _ _ ↦ by positivity

private theorem eq_zero_of_lengthNorm_le_zero {r : ℝ} (hr : 0 < r) {f : MonoidAlgebra 𝕜 (Perm α)}
    (h : lengthNorm r f ≤ 0) : f = 0 := by
  have h0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).1
    (h.antisymm (lengthNorm_nonneg hr.le f))
  ext σ
  simpa [hr.ne'] using h0 σ (mem_univ σ)

private theorem lengthNorm_sum_le {r : ℝ} (hr : 0 ≤ r) {κ : Type*} (s : Finset κ)
    (f : κ → MonoidAlgebra 𝕜 (Perm α)) :
    lengthNorm r (∑ k ∈ s, f k) ≤ ∑ k ∈ s, lengthNorm r (f k) := by
  simp only [lengthNorm]
  rw [sum_comm]
  gcongr with σ
  rw [← sum_mul, coeff_sum, sum_apply]
  gcongr
  exact norm_sum_le _ _

/-- Multiplication by a transposition changes the length by at most one. -/
private theorem lengthNorm_mul_single_swap_le {r : ℝ} (hr : 1 ≤ r)
    (f : MonoidAlgebra 𝕜 (Perm α)) (a b : α) :
    lengthNorm r (f * single (swap a b) 1) ≤ r * lengthNorm r f := by
  rw [lengthNorm, lengthNorm, ← Equiv.sum_comp (Equiv.mulRight (swap a b)), mul_sum]
  refine sum_le_sum fun σ _ ↦ ?_
  have h : Fintype.card α - orbitCount (σ * swap a b) ≤ Fintype.card α - orbitCount σ + 1 := by
    have := σ.orbitCount_le_orbitCount_mul_swap_add_one a b
    omega
  simp only [coe_mulRight, coeff_mul_single_apply, mul_inv_cancel_right, mul_one]
  calc _ ≤ ‖f.coeff σ‖ * r ^ (Fintype.card α - orbitCount σ + 1) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- Multiplication by `x + ∑ a, (none a)` is bounded below in the weighted norm. -/
private theorem mul_lengthNorm_le {r : ℝ} (hr : 1 ≤ r) (x : 𝕜)
    (f : MonoidAlgebra 𝕜 (Perm (Option α))) :
    (‖x‖ - Fintype.card α * r) * lengthNorm r f ≤
      lengthNorm r (f * (single 1 x + ∑ a : α, single (swap none (some a)) 1)) := by
  set J : MonoidAlgebra 𝕜 (Perm (Option α)) := ∑ a : α, single (swap none (some a)) 1 with hJ
  have h1 : ‖x‖ * lengthNorm r f = lengthNorm r (f * single 1 x) := by
    simp [lengthNorm, mul_sum, mul_comm, mul_left_comm]
  have h2 : lengthNorm r (f * J) ≤ Fintype.card α * (r * lengthNorm r f) := by
    rw [hJ, mul_sum]
    refine (lengthNorm_sum_le (by positivity) _ _).trans ?_
    refine (sum_le_sum fun a _ ↦ lengthNorm_mul_single_swap_le hr f none (some a)).trans ?_
    simp
  have h3 : lengthNorm r (f * single 1 x) ≤
      lengthNorm r (f * (single 1 x + J)) + lengthNorm r (f * J) := by
    simp only [lengthNorm, ← sum_add_distrib, ← add_mul]
    refine sum_le_sum fun σ _ ↦ ?_
    gcongr
    rw [mul_add, coeff_add, add_apply]
    exact norm_le_add_norm_add _ _
  linarith

/-- An injection of symmetric groups that preserves lengths preserves the weighted norm. -/
private theorem lengthNorm_mapDomain (r : ℝ) {φ : Perm α → Perm β} (hφ : Function.Injective φ)
    (h : ∀ σ, Fintype.card β - orbitCount (φ σ) = Fintype.card α - orbitCount σ)
    (f : MonoidAlgebra 𝕜 (Perm α)) : lengthNorm r (mapDomain φ f) = lengthNorm r f := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun σ hσ ↦ ?_) fun σ ↦ ?_).symm
  · simp [MonoidAlgebra.mapDomain, Finsupp.mapDomain_of_notMem_range _ _ hσ]
  · simp [MonoidAlgebra.mapDomain, Finsupp.mapDomain_apply_of_injective hφ, h]

/-- The scalar plus Jucys–Murphy factor of `orbitCountSum_option` has a left inverse. -/
private theorem exists_mul_add_sum_swap_eq_one {x : 𝕜} (hx : Fintype.card α < ‖x‖) :
    ∃ v : MonoidAlgebra 𝕜 (Perm (Option α)),
      v * (single 1 x + ∑ a : α, single (swap none (some a)) 1) = 1 := by
  set y : MonoidAlgebra 𝕜 (Perm (Option α)) := single 1 x + ∑ a : α, single (swap none (some a)) 1
  have hinj : Function.Injective (LinearMap.mulRight 𝕜 y) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
    have h := mul_lengthNorm_le le_rfl x f
    rw [LinearMap.mulRight_apply] at hf
    rw [hf, mul_one] at h
    refine eq_zero_of_lengthNorm_le_zero one_pos (le_of_mul_le_mul_left ?_ (sub_pos.2 hx))
    simpa [lengthNorm] using h
  exact (LinearMap.injective_iff_surjective.1 hinj) 1

/-- The cycle-count element has a left inverse whose weighted norm is controlled, by adjoining one
point at a time. -/
private theorem exists_mul_orbitCountSum_eq_one (α : Type*) [Fintype α] [DecidableEq α] {r : ℝ}
    (hr : 1 ≤ r) {x : 𝕜} (hx : (Fintype.card α - 1) * r < ‖x‖) :
    ∃ w : MonoidAlgebra 𝕜 (Perm α), w * orbitCountSum α x = 1 ∧
      (∏ j ∈ range (Fintype.card α), (‖x‖ - j * r)) * lengthNorm r w ≤ 1 := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ _ : DecidableEq α,
    (Fintype.card α - 1) * r < ‖x‖ → ∃ w : MonoidAlgebra 𝕜 (Perm α), w * orbitCountSum α x = 1 ∧
      (∏ j ∈ range (Fintype.card α), (‖x‖ - j * r)) * lengthNorm r w ≤ 1)
    (fun α β _ e ih _ hx ↦ ?_) (fun _ _ ↦ ?_) (fun α _ ih hd hx ↦ ?_) α inferInstance hx
  · classical
    let := Fintype.ofEquiv β e.symm
    rw [← Fintype.card_congr e] at hx ⊢
    obtain ⟨w, hw, hn⟩ := ih inferInstance hx
    refine ⟨mapDomain e.permCongr w, ?_, ?_⟩
    · rw [← e.mapDomain_permCongr_orbitCountSum, ← e.permCongrHom_coe, ← mapDomain_mul, hw,
        mapDomain_one]
    · rwa [lengthNorm_mapDomain r e.permCongr.injective fun σ ↦ by
        rw [← Fintype.card_congr e, e.orbitCount_permCongr]]
  · refine ⟨1, ?_, ?_⟩
    · simp [orbitCountSum_def, MonoidAlgebra.one_def]
    · simp [lengthNorm]
  · let := Classical.decEq α
    obtain rfl : hd = Option.instDecidableEq := Subsingleton.elim _ _
    rw [Fintype.card_option, Nat.cast_add_one, add_sub_cancel_right] at hx
    obtain ⟨w, hw, hn⟩ := ih inferInstance (lt_of_le_of_lt (by nlinarith) hx)
    obtain ⟨v, hv⟩ := exists_mul_add_sum_swap_eq_one (α := α) (x := x) (by
      refine lt_of_le_of_lt ?_ hx
      exact le_mul_of_one_le_right (by positivity) hr)
    let φ : Perm α →* Perm (Option α) := MonoidHom.mk' optionCongr fun σ τ ↦ by ext; simp
    have hφ : ⇑φ = optionCongr := MonoidHom.mk'_apply _ _
    have hw' : mapDomain optionCongr w * mapDomain optionCongr (orbitCountSum α x) = 1 := by
      rw [← hφ, ← mapDomain_mul, hw, mapDomain_one]
    refine ⟨mapDomain optionCongr w * v, ?_, ?_⟩
    · rw [orbitCountSum_option, mul_assoc, ← mul_assoc v, hv, one_mul, hw']
    · have h := mul_lengthNorm_le hr x (mapDomain optionCongr w * v)
      rw [mul_assoc, hv, mul_one, lengthNorm_mapDomain r Equiv.optionCongr_injective
        fun σ ↦ by simp] at h
      rw [Fintype.card_option, prod_range_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left h (prod_nonneg fun j hj ↦ ?_)).trans hn
      have : (j : ℝ) ≤ Fintype.card α := by exact_mod_cast (mem_range.1 hj).le
      nlinarith

/-- **Invertibility of the cycle-count element.** The element `∑ σ, x ^ c(σ) σ` is a unit as soon
as `‖x‖ > |α| - 1`. -/
theorem isUnit_orbitCountSum {x : 𝕜} (hx : (Fintype.card α : ℝ) - 1 < ‖x‖) :
    IsUnit (orbitCountSum α x) := by
  obtain ⟨w, hw, -⟩ := exists_mul_orbitCountSum_eq_one α le_rfl (x := x) (by simpa using hx)
  exact ⟨⟨_, w, by rw [(commute_orbitCountSum x w).eq, hw], hw⟩, rfl⟩

/-- **Weighted norm bound for the Weingarten function.** For `r ≥ 1` and `‖x‖ > (|α| - 1) r`, the
sum of `‖Wg(σ)‖ r ^ (|α| - c(σ))` over all permutations is at most the inverse of the product of
`‖x‖ - j r` over `j < |α|`. -/
theorem sum_norm_coeff_weingarten_mul_pow_le {r : ℝ} (hr : 1 ≤ r) {x : 𝕜}
    (hx : (Fintype.card α - 1) * r < ‖x‖) :
    ∑ σ, ‖(weingarten α x).coeff σ‖ * r ^ (Fintype.card α - orbitCount σ) ≤
      (∏ j ∈ range (Fintype.card α), (‖x‖ - j * r))⁻¹ := by
  obtain ⟨w, hw, hn⟩ := exists_mul_orbitCountSum_eq_one α hr hx
  rw [← eq_weingarten_of_mul_eq_one hw]
  refine (le_inv_mul_iff₀ (prod_pos fun j hj ↦ ?_)).2 hn |>.trans_eq (mul_one _)
  have : (j : ℝ) + 1 ≤ Fintype.card α := by exact_mod_cast mem_range.1 hj
  nlinarith

/-- **Decay of the Weingarten function.** For `d = |α|` and `‖x‖ ≥ 2 d`, the value at a permutation
of length `l = d - c(σ)` is at most `2 ^ d (2 d) ^ l / ‖x‖ ^ (d + l)` in norm. -/
theorem norm_coeff_weingarten_le {x : 𝕜} (hx : 2 * (Fintype.card α : ℝ) ≤ ‖x‖) (σ : Perm α) :
    ‖(weingarten α x).coeff σ‖ ≤
      2 ^ Fintype.card α * (2 * Fintype.card α) ^ (Fintype.card α - orbitCount σ) /
        ‖x‖ ^ (Fintype.card α + (Fintype.card α - orbitCount σ)) := by
  set d := Fintype.card α with hd
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have h := sum_norm_coeff_weingarten_mul_pow_le (α := α) le_rfl (x := x) (by
      rw [← hd, h0]; simpa using neg_one_lt_zero.trans_le (norm_nonneg x))
    have h1 := (single_le_sum (fun _ _ ↦ by positivity) (mem_univ σ)).trans h
    simpa [← hd, h0] using h1
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hpos
    have hx0 : 0 < ‖x‖ := by linarith
    set r : ℝ := ‖x‖ / (2 * d) with hrdef
    have hr : 1 ≤ r := by rwa [hrdef, one_le_div (by positivity)]
    have hrd : d * r = ‖x‖ / 2 := by rw [hrdef]; field_simp
    have h := sum_norm_coeff_weingarten_mul_pow_le (α := α) hr (x := x) (by rw [← hd]; nlinarith)
    have h1 := (single_le_sum (fun _ _ ↦ by positivity) (mem_univ σ)).trans h
    rw [← hd] at h1
    have h2 : (‖x‖ / 2) ^ d ≤ ∏ j ∈ range d, (‖x‖ - j * r) := by
      rw [← card_range d, ← prod_const, card_range]
      gcongr with j hj
      have : (j : ℝ) ≤ d := by exact_mod_cast (mem_range.1 hj).le
      nlinarith
    have h3 := h1.trans (inv_anti₀ (by positivity) h2)
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans_eq ?_
    rw [hrdef, div_pow, div_pow, pow_add]
    field_simp

/-- For `‖x‖ ≥ 2 |α|`, every value of the Weingarten function is at most `(2 / ‖x‖) ^ |α|` in
norm. -/
theorem norm_coeff_weingarten_le_pow {x : 𝕜} (hx : 2 * (Fintype.card α : ℝ) ≤ ‖x‖) (σ : Perm α) :
    ‖(weingarten α x).coeff σ‖ ≤ (2 / ‖x‖) ^ Fintype.card α := by
  refine (norm_coeff_weingarten_le hx σ).trans ?_
  rw [pow_add, mul_div_mul_comm, ← div_pow, ← div_pow]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hx (norm_nonneg x)))

/-- **Leading order of the Weingarten function at the identity.** For `d = |α|` and `‖x‖ ≥ 2 d`,
the number `x ^ d Wg(1)` differs from `1` by at most `d! 2 ^ (d + 1) d / ‖x‖ ^ 2`. -/
theorem norm_pow_mul_coeff_weingarten_one_sub_one_le {x : 𝕜}
    (hx : 2 * (Fintype.card α : ℝ) ≤ ‖x‖) :
    ‖x ^ Fintype.card α * (weingarten α x).coeff 1 - 1‖ ≤
      (Fintype.card α).factorial * 2 ^ (Fintype.card α + 1) * Fintype.card α / ‖x‖ ^ 2 := by
  set d := Fintype.card α with hd
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have := Fintype.card_eq_zero_iff.1 (hd ▸ h0)
    have h := sum_coeff_weingarten_mul_prod_eq_one (α := α) (x := x)
      (isUnit_orbitCountSum (by
        rw [← hd, h0]
        simpa using neg_one_lt_zero.trans_le (norm_nonneg x)))
    rw [Fintype.sum_unique, Subsingleton.elim default (1 : Perm α), ← hd, h0] at h
    simp_all
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hpos
  have hx2 : 2 ≤ ‖x‖ := by linarith
  -- The coefficient at the identity of `Wg * ∑ σ, x ^ c(σ) σ = 1`.
  have h := congrArg (fun y ↦ y.coeff 1) (weingarten_mul_orbitCountSum
    (isUnit_orbitCountSum (α := α) (x := x) (by rw [← hd]; linarith)))
  simp only [coeff_mul_eq_sum, coeff_orbitCountSum, mul_one, orbitCount_inv, coeff_one_one] at h
  rw [← add_sum_erase _ _ (mem_univ 1), orbitCount_one, Nat.card_eq_fintype_card, ← hd,
    mul_comm] at h
  rw [← h, sub_add_cancel_left, norm_neg]
  have hterm (σ : Perm α) (hσ : σ ∈ univ.erase 1) :
      ‖(weingarten α x).coeff σ * x ^ orbitCount σ‖ ≤ 2 ^ (d + 1) * d / ‖x‖ ^ 2 := by
    have hlt : orbitCount σ < d := by
      simpa [hd] using orbitCount_lt_card_of_ne_one (ne_of_mem_erase hσ)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hb := norm_coeff_weingarten_le hx σ
    rw [← hd, show d - orbitCount σ = k + 1 by omega] at hb
    have hq : 2 * d / ‖x‖ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    calc ‖(weingarten α x).coeff σ * x ^ orbitCount σ‖
        ≤ 2 ^ d * (2 * d) ^ (k + 1) / ‖x‖ ^ (d + (k + 1)) * ‖x‖ ^ orbitCount σ := by
          rw [norm_mul, norm_pow]
          gcongr
      _ = 2 ^ d * (2 * d / ‖x‖ ^ 2) ^ (k + 1) := by
          rw [show d + (k + 1) = orbitCount σ + 2 * (k + 1) by omega, pow_add, div_pow, ← pow_mul]
          field_simp
          ring
      _ ≤ 2 ^ d * (2 * d / ‖x‖ ^ 2) := by
          gcongr
          exact pow_le_of_le_one (by positivity) hq k.succ_ne_zero
      _ = 2 ^ (d + 1) * d / ‖x‖ ^ 2 := by rw [pow_succ]; ring
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc, ← mul_div_assoc]
  gcongr
  calc #(univ.erase (1 : Perm α)) ≤ #(univ : Finset (Perm α)) := card_le_card (erase_subset _ _)
    _ = d.factorial := by rw [card_univ, Fintype.card_perm]

end Norm

/-- At a natural number `n ≥ |α|` the cycle-count element is invertible, over every `ℚ`-algebra and
in particular over every field of characteristic zero. -/
theorem isUnit_orbitCountSum_natCast {R : Type*} [Semiring R] [Algebra ℚ R] {n : ℕ}
    (h : Fintype.card α ≤ n) : IsUnit (orbitCountSum α (n : R)) := by
  have hq : IsUnit (orbitCountSum α (n : ℚ)) := isUnit_orbitCountSum <| by
    rw [← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]
    linarith [(Nat.cast_le (α := ℝ)).2 h]
  have hmap : MonoidAlgebra.mapRingHom (Perm α) (algebraMap ℚ R) (orbitCountSum α (n : ℚ)) =
      orbitCountSum α (n : R) := by
    ext σ
    simp
  exact hmap ▸ hq.map (MonoidAlgebra.mapRingHom (Perm α) (algebraMap ℚ R))

/-- For one point the only value of the Weingarten function is `x⁻¹`. -/
theorem weingarten_of_unique {K : Type*} [DivisionSemiring K] [Unique α] (x : K) :
    weingarten α x = single 1 x⁻¹ := by
  have h : orbitCountSum α x = singleOneRingHom x := by
    simp [orbitCountSum_def, Subsingleton.elim default (1 : Perm α)]
  rw [weingarten_def, h, ← map_ringInverse, Ring.inverse_eq_inv]
  simp

/-- For two points and `x ≠ 0`, the values of the Weingarten function are `1 / (x ^ 2 - 1)` at the
identity and `-1 / (x (x ^ 2 - 1))` at the transposition. For `x ^ 2 = 1` the cycle-count element is
not invertible, and all these values are `0`. For `x = 0` the cycle-count element is `0`, so both
values of the Weingarten function are `0`, and the formula fails at the identity. -/
theorem weingarten_fin_two {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    weingarten (Fin 2) x =
      single 1 (x ^ 2 - 1)⁻¹ - single (swap 0 1) (x * (x ^ 2 - 1))⁻¹ := by
  have hs : orbitCount (swap (0 : Fin 2) 1) = 1 := by
    simpa using orbitCount_swap_add_one (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hG : orbitCountSum (Fin 2) x = single 1 (x ^ 2) + single (swap 0 1) x := by
    rw [orbitCountSum_def, Perm.sum_univ_fin_two, hs, orbitCount_one]
    simp
  rcases eq_or_ne (x ^ 2) 1 with h1 | h1
  · -- The nonzero element `x - (0 1)` annihilates the cycle-count element.
    have h0 : orbitCountSum (Fin 2) x * (single 1 x - single (swap 0 1) 1) = 0 := by
      simp only [hG, mul_sub, add_mul, single_mul_single, one_mul, mul_one, swap_mul_self]
      rw [← pow_two, h1, one_mul]
      abel
    have hn : ¬IsUnit (orbitCountSum (Fin 2) x) := fun hu ↦ hx <| by
      have h := congrArg (fun y ↦ y.coeff 1) (hu.mul_right_eq_zero.1 h0)
      simpa [show swap (0 : Fin 2) 1 ≠ 1 by decide] using h
    simp [weingarten_def, Ring.inverse_non_unit _ hn, h1]
  · have h2 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
    refine (eq_weingarten_of_mul_eq_one ?_).symm
    simp only [hG, sub_mul, mul_add, single_mul_single, one_mul, mul_one, swap_mul_self]
    have ha : (x * (x ^ 2 - 1))⁻¹ * x ^ 2 = (x ^ 2 - 1)⁻¹ * x := by field_simp
    have hb : (x ^ 2 - 1)⁻¹ * x ^ 2 = (x * (x ^ 2 - 1))⁻¹ * x + 1 := by field_simp; ring
    rw [ha, hb, single_add, MonoidAlgebra.one_def]
    abel

end TauCeti
