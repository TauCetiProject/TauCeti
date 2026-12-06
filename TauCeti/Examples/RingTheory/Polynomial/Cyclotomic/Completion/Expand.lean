/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Expand
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

/-!
# Power maps of cyclotomic completions: reference values

On the full integral completion the power maps `q ↦ q ^ a` act on polynomials by substitution:
`q ↦ q` retains `q ^ 2`, `q ↦ q ^ 2` sends `q ^ 2` to `q ^ 4`, and `q ↦ q ^ 3` sends `1 - q` to
`1 - q ^ 3`. Squaring sends a root of `Φ_6` to a root of `Φ_3`, the order `6 / gcd(6, 2)`. By the
evaluation equation, Kontsevich's element `F = ∑ P_n` composed with `q ↦ q ^ 2` takes at `q = -1`
the value `F(1) = 1`, and at `q = i` the value of `F` at `i ^ 2 = -1`.

The order condition cannot be dropped. Every ring map from the integral order-two completion
`ℤ[q]^{2}` to `ℤ` sends `q` to `-1`, since `q` and `q + 2 = 1 + (q + 1)` are units there. So
neither `q ↦ q ^ 2` nor the exponent-zero substitution `q ↦ 1` extends to an endomorphism of
`ℤ[q]^{2}`, continuous or not: after evaluation at `-1` both would send `q` to `1`.

Complex conjugation, an automorphism exchanging the primitive fourth roots of unity, carries the
value of an integral completed element at `i` to its value at `-i`. Coefficient change from `ℤ`
to `ℚ` carries the Taylor expansion at the integral root `-1` to the expansion at its image.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Every order condition holds on the full set of positive orders. -/
private theorem forall_div_gcd_mem_pos (a : ℕ) :
    ∀ m ∈ {n : ℕ | 0 < n}, 0 < m → m / m.gcd a ∈ {n : ℕ | 0 < n} :=
  fun _ _ hm ↦ Nat.div_gcd_pos_of_pos_left a hm

/-- `q ↦ q` retains `q ^ 2`. -/
example : expand ℤ 1 (forall_div_gcd_mem_pos 1) (fromPoly ℤ {n | 0 < n} (X ^ 2)) =
    fromPoly ℤ {n | 0 < n} (X ^ 2) := by
  simp

/-- `q ↦ q ^ 2` sends `q ^ 2` to `q ^ 4`. -/
example : expand ℤ 2 (forall_div_gcd_mem_pos 2) (fromPoly ℤ {n | 0 < n} (X ^ 2)) =
    fromPoly ℤ {n | 0 < n} (X ^ 4) := by
  simp [← pow_mul]

/-- `q ↦ q ^ 3` sends `1 - q` to `1 - q ^ 3`. -/
example : expand ℤ 3 (forall_div_gcd_mem_pos 3) (fromPoly ℤ {n | 0 < n} (1 - X)) =
    fromPoly ℤ {n | 0 < n} (1 - X ^ 3) := by
  simp

/-- The exponent-one power map of a completion to itself is the identity. -/
example (S : Set ℕ) :
    expand ℤ 1 (S := S) (fun m hm _ ↦ by rwa [Nat.gcd_one_right, Nat.div_one]) =
      AlgHom.id ℤ (CycloCompletion ℤ S) := by
  rw [CycloCompletion.expand_one subset_rfl, restrict_rfl]

/-- Squaring sends a root of `Φ_6` to a root of `Φ_3`, in every algebra. -/
example {B : Type*} [Semiring B] [Algebra ℤ B] {ζ : B} (hζ : aeval ζ (cyclotomic 6 ℤ) = 0) :
    aeval (ζ ^ 2) (cyclotomic 3 ℤ) = 0 :=
  aeval_pow_cyclotomic_div_gcd_eq_zero hζ 2

/-- Kontsevich's element takes the value `1` at `q = 1`. -/
private theorem evalRoot_one_kontsevich :
    evalRoot (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ) = 1 := by
  have hp := proj_factorialIndex_factorialSeries (fun _ ↦ (1 : ℤ[X])) 2
  rw [← kontsevich_def] at hp
  have hdvd : cyclotomic 1 ℤ ∣ (factorialIndex ℤ 2 : ℤ[X]) := by
    rw [coe_factorialIndex]
    exact dvd_mul_of_dvd_right ((cyclotomic_dvd_factorialPoly_iff (R := ℤ)).mpr one_le_two) _
  rw [evalRoot_eq_aeval_of_proj_eq_mk (by simp) 1 (by simp) hdvd hp]
  norm_num [Finset.sum_range_succ]

/-- The evaluation equation: `F(q ^ 2)` takes at `q = -1` the value `F(1) = 1`. -/
example : evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp)
    (expand ℤ 2 (forall_div_gcd_mem_pos 2) (kontsevich ℤ)) = 1 := by
  rw [evalRoot_expand _ _ _ (n := 1) (by simp) (by simp)]
  simpa using evalRoot_one_kontsevich

/-- `i` is a root of `Φ_4`. -/
private theorem aeval_I_cyclotomic_four : aeval Complex.I (cyclotomic 4 ℤ) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact Complex.isPrimitiveRoot_I.isRoot_cyclotomic (by norm_num)

/-- The evaluation equation at `q = i`, a root of order four, uses the root `i ^ 2 = -1` of
order two. -/
example (x : CycloCompletion ℤ {n | 0 < n}) :
    evalRoot (n := 4) (by simp) Complex.I aeval_I_cyclotomic_four
        (expand ℤ 2 (forall_div_gcd_mem_pos 2) x) =
      evalRoot (n := 2) (by simp) (-1 : ℂ) (by simp) x := by
  rw [evalRoot_expand _ _ _ (n := 2) (by simp) (by simp [Complex.I_sq])]
  simp only [Complex.I_sq]

/-- `-i` is a root of `Φ_4`. -/
private theorem aeval_neg_I_cyclotomic_four : aeval (-Complex.I) (cyclotomic 4 ℤ) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← Complex.inv_I]
  exact Complex.isPrimitiveRoot_I.inv.isRoot_cyclotomic (by norm_num)

/-- Complex conjugation exchanges the values at the primitive fourth roots of unity `i`, `-i`. -/
example {S : Set ℕ} (h4 : 4 ∈ S) (x : CycloCompletion ℤ S) :
    starRingEnd ℂ (evalRoot h4 Complex.I aeval_I_cyclotomic_four x) =
      evalRoot h4 (-Complex.I) aeval_neg_I_cyclotomic_four x := by
  simpa using (evalRoot_algHom_apply h4 aeval_I_cyclotomic_four
    (starRingEnd ℂ).toIntAlgHom x).symm

/-- In the order-two completion `q + 2 = 1 + (q + 1)` is a unit: modulo every index, a power of
`Φ_2 = q + 1`, the class of `q + 1` is nilpotent. -/
private theorem isUnit_fromPoly_X_add_two : IsUnit (fromPoly ℤ {2} (X + 2)) := by
  have hpow (g : ℤ[X]) (hg : g ∈ cycloIndex ℤ {2}) : ∃ k, g = (X + 1) ^ k := by
    induction hg using cycloIndex_induction with
    | one => exact ⟨0, (pow_zero _).symm⟩
    | gen n hn => exact ⟨1, by rw [Set.mem_singleton_iff.mp hn, cyclotomic_two, pow_one]⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, rfl⟩ := ih₁
      obtain ⟨k₂, rfl⟩ := ih₂
      exact ⟨k₁ + k₂, (pow_add _ _ _).symm⟩
  refine PolyFamilyLimit.isUnit_iff_forall_isUnit_proj.mpr fun f ↦ ?_
  obtain ⟨k, hk⟩ := hpow f f.property
  have hnil : IsNilpotent (AdjoinRoot.mk (f : ℤ[X]) (X + 1)) :=
    ⟨k, by rw [← map_pow, ← hk, AdjoinRoot.mk_self]⟩
  have h21 : (X + 2 : ℤ[X]) = 1 + (X + 1) := by ring
  rw [PolyFamilyLimit.proj_fromPoly, h21, map_add, map_one]
  exact hnil.isUnit_one_add

/-- Every ring map from the order-two completion `ℤ[q]^{2}` to `ℤ` sends `q` to `-1`. -/
theorem eq_neg_one (φ : CycloCompletion ℤ {2} →+* ℤ) : φ (fromPoly ℤ {2} X) = -1 := by
  have h₁ := Int.isUnit_iff.mp (isUnit_fromPoly_X.map φ)
  have h₂ := Int.isUnit_iff.mp (isUnit_fromPoly_X_add_two.map φ)
  rw [map_add, map_add, map_ofNat, map_ofNat] at h₂
  omega

/-- The squaring map does not extend to an endomorphism of the integral order-two completion:
followed by evaluation at `-1` it would send `q` to `1`. -/
example : ¬∃ ψ : CycloCompletion ℤ {2} →ₐ[ℤ] CycloCompletion ℤ {2},
    ψ (fromPoly ℤ {2} X) = fromPoly ℤ {2} (X ^ 2) := by
  rintro ⟨ψ, hX⟩
  have h := eq_neg_one ((evalRoot (Set.mem_singleton 2) (-1 : ℤ) (by simp)).comp ψ).toRingHom
  simp [hX] at h

/-- Exponent zero needs order one: `q ↦ 1` does not extend to an endomorphism of the integral
order-two completion. -/
example : ¬∃ ψ : CycloCompletion ℤ {2} →ₐ[ℤ] CycloCompletion ℤ {2},
    ψ (fromPoly ℤ {2} X) = fromPoly ℤ {2} (X ^ 0) := by
  rintro ⟨ψ, hX⟩
  have h := eq_neg_one ((evalRoot (Set.mem_singleton 2) (-1 : ℤ) (by simp)).comp ψ).toRingHom
  simp [hX] at h

/-- Order restriction keeps the Taylor expansion of `F` at `q = 1`. -/
example (h : ({1} : Set ℕ) ⊆ {n | 0 < n}) :
    taylorAt (Set.mem_singleton 1) (1 : ℤ) (by simp) (restrict ℤ h (kontsevich ℤ)) =
      taylorAt (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ) := by
  simp

/-- Coefficient change from `ℤ` to `ℚ` carries the Taylor expansion at the integral root `-1` to
the expansion at its image, coefficient by coefficient. -/
example (x : CycloCompletion ℤ {n | 0 < n}) :
    taylorAt (n := 2) (by simp) (-1 : ℚ) (by simp) (map (algebraMap ℤ ℚ) _ x) =
      PowerSeries.map (algebraMap ℤ ℚ) (taylorAt (n := 2) (by simp) (-1 : ℤ) (by simp) x) := by
  rw [taylorAt_map_algebraMap]
  simpa using taylorAt_algHom_apply (S := {n | 0 < n}) (by simp) (ζ := (-1 : ℤ)) (by simp)
    (Algebra.ofId ℤ ℚ) x

end TauCeti.Examples
