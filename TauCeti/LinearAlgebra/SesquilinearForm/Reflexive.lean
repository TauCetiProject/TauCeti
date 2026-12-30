/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Classification of reflexive sesquilinear forms

A sesquilinear form `B : M →ₛₗ[σ] M →ₗ[R] R` is reflexive (`LinearMap.IsRefl`) when
`B x y = 0 → B y x = 0` for all `x` and `y`. This file proves the Birkhoff–von Neumann
classification of reflexive forms:

* `LinearMap.IsRefl.map_mul_eq`: for any `x, y, z`, `σ (B x y) * B z x = σ (B x z) * B y x`.
* `LinearMap.IsRefl.isSymm_or_isAlt`: over a commutative ring without zero divisors, every
  reflexive bilinear form is either symmetric or alternating.
* `LinearMap.IsRefl.exists_mul_map_eq`: over a field of characteristic different from two, with
  an involutive ring endomorphism `σ`, every reflexive `σ`-sesquilinear form satisfies
  `B y x = c * σ (B x y)` for a nonzero scalar `c` with `c * σ c = 1`.
* `LinearMap.IsRefl.exists_smul_isSymm`: when in addition `σ ≠ RingHom.id K`, some nonzero
  scalar multiple of `B` is `σ`-Hermitian (`LinearMap.IsSymm`).

These results turn the polarity-induced orthogonality relation `h x y = 0 ↔ h y x = 0` into a
symmetric or Hermitian form in the proofs of the real and complex Kakutani–Mackey theorems.

## References

* E. Artin, *Geometric Algebra*, Chapter III, §1 (orthogonality and reflexive forms).
* G. Birkhoff, J. von Neumann, *The logic of quantum mechanics*, Ann. of Math. 37 (1936),
  823–843.
* M. Pankov, *Wigner-type theorems for Hilbert Grassmannians*, London Mathematical Society
  Lecture Note Series 460, Cambridge University Press, 2020, §3.3.
-/

public section

namespace LinearMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R}
  {B : M →ₛₗ[σ] M →ₗ[R] R}

/-- A reflexive `σ`-sesquilinear form satisfies the identity
`σ (B x y) * B z x = σ (B x z) * B y x` for all `x, y, z`. -/
theorem IsRefl.map_mul_eq (hB : B.IsRefl) (x y z : M) :
    σ (B x y) * B z x = σ (B x z) * B y x := by
  have h : B x (B x y • z - B x z • y) = 0 := by
    simp [map_sub, map_smul, smul_eq_mul, mul_comm]
  have h' := hB x _ h
  simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h'
  exact sub_eq_zero.mp h'

/-- Over a commutative ring without zero divisors, every reflexive bilinear form is either
symmetric or alternating. -/
theorem IsRefl.isSymm_or_isAlt [NoZeroDivisors R] {B : M →ₗ[R] M →ₗ[R] R} (hB : B.IsRefl) :
    B.IsSymm ∨ B.IsAlt := by
  by_cases halt : B.IsAlt
  · exact Or.inr halt
  refine Or.inl ⟨fun u v ↦ ?_⟩
  have hsymm {x : M} (hx : B x x ≠ 0) (y : M) : B x y = B y x :=
    mul_right_cancel₀ hx (by simpa [mul_comm] using hB.map_mul_eq x y x)
  by_cases hu : B u u ≠ 0
  · exact hsymm hu v
  push Not at hu
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, B x₀ x₀ ≠ 0 := by by_contra! h; exact halt h
  have hx₀v : B x₀ v = B v x₀ := hsymm hx₀ v
  have hadd : B (x₀ + u) (x₀ + u) = B x₀ x₀ + (B x₀ u + B x₀ u) := by
    simp [map_add, LinearMap.add_apply, hu, ← hsymm hx₀ u]; ring
  have hsub : B (x₀ - u) (x₀ - u) = B x₀ x₀ - (B x₀ u + B x₀ u) := by
    simp [map_sub, LinearMap.sub_apply, hu, ← hsymm hx₀ u]; ring
  by_cases hdiag : B (x₀ + u) (x₀ + u) ≠ 0
  · have h := hsymm hdiag v; simp only [map_add, LinearMap.add_apply, hx₀v] at h
    exact add_left_cancel h
  push Not at hdiag
  have h2 : (2 : R) ≠ 0 := fun h2z ↦ hx₀ <| by
    have h0 : B x₀ u + B x₀ u = 0 := by rw [← two_mul, h2z, zero_mul]
    rw [h0, add_zero] at hadd; exact hadd.symm.trans hdiag
  have hdiag' : B (x₀ - u) (x₀ - u) ≠ 0 := fun hz ↦ mul_ne_zero h2 hx₀ <| by
    linear_combination hdiag + hz - hadd - hsub
  have h := hsymm hdiag' v; simp only [map_sub, LinearMap.sub_apply, hx₀v] at h
  exact sub_right_inj.mp h

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K}

/-- For a non-identity ring endomorphism `σ` of a field of characteristic different from two,
some nonzero scalar `b` satisfies `σ b * b ≠ 1`. -/
private lemma exists_ne_zero_map_mul_ne_one (hσne : σ ≠ RingHom.id K) (h2 : (2 : K) ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ σ b * b ≠ 1 := by
  by_contra! h
  obtain ⟨a, ha⟩ : ∃ a : K, σ a ≠ a := by
    by_contra! ha
    exact hσne (RingHom.ext ha)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have ha1 : a + 1 ≠ 0 := by
    intro h1
    have : a = -1 := eq_neg_of_add_eq_zero_left h1
    exact ha (by simp [this])
  have ham1 : a - 1 ≠ 0 := by
    intro h1
    have : a = 1 := sub_eq_zero.mp h1
    exact ha (by simp [this])
  have e0 := h a ha0
  have e1 := h (a + 1) ha1
  have e2 := h (a - 1) ham1
  simp only [map_add, map_sub, map_one] at e1 e2
  exact h2 (by linear_combination e1 + e2 - 2 * e0)

private lemma apply_swap_of_apply_self_ne_zero (hσ : Function.Involutive σ) (hB : B.IsRefl)
    {x : V} (hx : B x x ≠ 0) (y : V) :
    B y x = (B x x / σ (B x x)) * σ (B x y) := by
  have hσx : σ (B x x) ≠ 0 := (map_ne_zero_iff σ hσ.injective).mpr hx
  have h := hB.map_mul_eq x y x
  have h' : B y x * σ (B x x) = B x x * σ (B x y) := by
    calc B y x * σ (B x x) = σ (B x x) * B y x := mul_comm _ _
      _ = σ (B x y) * B x x := h.symm
      _ = B x x * σ (B x y) := mul_comm _ _
  field_simp [hσx]
  exact h'

private lemma div_map_eq_of_apply_ne_zero (hσ : Function.Involutive σ) (hB : B.IsRefl)
    {x y : V} (hx : B x x ≠ 0) (hy : B y y ≠ 0) (hxy : B x y ≠ 0) :
    B x x / σ (B x x) = B y y / σ (B y y) := by
  have hyx : B y x ≠ 0 := fun h ↦ hxy (hB y x h)
  have h1 := apply_swap_of_apply_self_ne_zero hσ hB hx y
  have h2 := apply_swap_of_apply_self_ne_zero hσ hB hy x
  have h2' := congrArg σ h2
  simp only [map_mul, map_div₀, hσ _] at h2'
  have hσy : σ (B y y) ≠ 0 := (map_ne_zero_iff σ hσ.injective).mpr hy
  have hσx : σ (B x x) ≠ 0 := (map_ne_zero_iff σ hσ.injective).mpr hx
  rw [h2'] at h1
  have hmul : B y x = (B x x / σ (B x x)) * (σ (B y y) / B y y) * B y x := by
    calc B y x = (B x x / σ (B x x)) * ((σ (B y y) / B y y) * B y x) := h1
      _ = (B x x / σ (B x x)) * (σ (B y y) / B y y) * B y x := (mul_assoc _ _ _).symm
  have hunit : (B x x / σ (B x x)) * (σ (B y y) / B y y) = 1 :=
    mul_right_cancel₀ hyx (by simpa [one_mul] using hmul.symm)
  field_simp [hσx, hσy, hy] at hunit ⊢
  linear_combination hunit

private lemma div_map_eq (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) (h2 : (2 : K) ≠ 0)
    (hB : B.IsRefl) {x y : V} (hx : B x x ≠ 0) (hy : B y y ≠ 0) :
    B x x / σ (B x x) = B y y / σ (B y y) := by
  by_cases hxy : B x y ≠ 0
  · exact div_map_eq_of_apply_ne_zero hσ hB hx hy hxy
  push Not at hxy
  have hyx : B y x = 0 := hB x y hxy
  obtain ⟨b, hb0, hb1⟩ := exists_ne_zero_map_mul_ne_one hσne h2
  have hadd_x : B x (x + y) ≠ 0 := by simp [map_add, hxy, hx]
  have hadd_y : B y (x + y) ≠ 0 := by simp [map_add, hyx, hy]
  by_cases h1 : B (x + y) (x + y) ≠ 0
  · exact (div_map_eq_of_apply_ne_zero hσ hB hx h1 hadd_x).trans
      (div_map_eq_of_apply_ne_zero hσ hB hy h1 hadd_y).symm
  push Not at h1
  have hsum : B x x + B y y = 0 := by simpa [map_add, LinearMap.add_apply, hxy, hyx] using h1
  have hbx : B x (x + b • y) ≠ 0 := by simp [map_add, map_smul, hxy, hx]
  have hby : B y (x + b • y) ≠ 0 := by simp [map_add, map_smul, hyx, hb0, hy]
  have hbdiag : B (x + b • y) (x + b • y) ≠ 0 := by
    have : B (x + b • y) (x + b • y) = (1 - σ b * b) * B x x := by
      simp [map_add, LinearMap.add_apply, map_smulₛₗ, map_smul, smul_eq_mul, hxy, hyx,
        eq_neg_of_add_eq_zero_right hsum]
      ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hb1.symm) hx
  exact (div_map_eq_of_apply_ne_zero hσ hB hx hbdiag hbx).trans
    (div_map_eq_of_apply_ne_zero hσ hB hy hbdiag hby).symm

/-- **Birkhoff–von Neumann reflexive-form lemma.** Over a field of characteristic different from
two with an involutive ring endomorphism `σ`, every reflexive `σ`-sesquilinear form satisfies
`B y x = c * σ (B x y)` for a nonzero scalar `c` with `c * σ c = 1`. -/
theorem IsRefl.exists_mul_map_eq (hσ : Function.Involutive σ) (h2 : (2 : K) ≠ 0) (hB : B.IsRefl) :
    ∃ c : K, c ≠ 0 ∧ c * σ c = 1 ∧ ∀ x y, B y x = c * σ (B x y) := by
  by_cases hσid : σ = RingHom.id K
  · subst hσid
    rcases hB.isSymm_or_isAlt with hS | hA
    · exact ⟨1, one_ne_zero, by simp, fun x y ↦ by simpa using (hS.eq x y).symm⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp, fun x y ↦ by simpa using (hA.neg x y).symm⟩
  by_cases hB0 : B = 0
  · exact ⟨1, one_ne_zero, by simp, fun x y ↦ by simp [hB0]⟩
  obtain ⟨z, hz⟩ : ∃ z : K, σ z ≠ z := by
    by_contra! hz; exact hσid (RingHom.ext hz)
  have hz' : z - σ z ∈ nonZeroDivisors K :=
    mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hz.symm)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, B x₀ x₀ ≠ 0 := by
    by_contra! h
    exact hB0 (eq_zero_of_forall_apply_self_eq_zero hz' h)
  set c : K := B x₀ x₀ / σ (B x₀ x₀)
  have hσx₀ : σ (B x₀ x₀) ≠ 0 := (map_ne_zero_iff σ hσ.injective).mpr hx₀
  have hc0 : c ≠ 0 := div_ne_zero hx₀ hσx₀
  have hc1 : c * σ c = 1 := by
    simp only [c, map_div₀, hσ _]
    field_simp [hx₀, hσx₀]
  have hrow {x : V} (hx : B x x ≠ 0) (y : V) : B y x = c * σ (B x y) := by
    rw [apply_swap_of_apply_self_ne_zero hσ hB hx y, div_map_eq hσ hσid h2 hB hx hx₀]
  refine ⟨c, hc0, hc1, fun x y ↦ ?_⟩
  by_cases hx : B x x ≠ 0
  · exact hrow hx y
  push Not at hx
  have hadd : B (x₀ + x) (x₀ + x) = B x₀ x₀ + (B x₀ x + c * σ (B x₀ x)) := by
    simp [map_add, LinearMap.add_apply, hx, hrow hx₀ x]; ring
  have hsub : B (x₀ - x) (x₀ - x) = B x₀ x₀ - (B x₀ x + c * σ (B x₀ x)) := by
    simp [map_sub, LinearMap.sub_apply, hx, hrow hx₀ x]; ring
  by_cases hdiag : B (x₀ + x) (x₀ + x) ≠ 0
  · have h := hrow hdiag y
    simp only [map_add, LinearMap.add_apply, hrow hx₀ y, mul_add] at h
    exact add_left_cancel h
  push Not at hdiag
  have hdiag' : B (x₀ - x) (x₀ - x) ≠ 0 := by
    intro hzero
    have hsum : B (x₀ + x) (x₀ + x) + B (x₀ - x) (x₀ - x) = (2 : K) * B x₀ x₀ := by
      rw [hadd, hsub]; ring
    rw [hdiag, hzero, add_zero] at hsum
    exact mul_ne_zero h2 hx₀ hsum.symm
  have h := hrow hdiag' y
  simp only [map_sub, LinearMap.sub_apply, hrow hx₀ y, mul_sub] at h
  exact sub_right_inj.mp h

/-- Over a field of characteristic different from two with a non-identity involutive ring
endomorphism `σ`, every reflexive `σ`-sesquilinear form becomes `σ`-Hermitian after scaling by a
nonzero scalar. -/
theorem IsRefl.exists_smul_isSymm (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K)
    (h2 : (2 : K) ≠ 0) (hB : B.IsRefl) :
    ∃ α : K, α ≠ 0 ∧ (α • B).IsSymm := by
  obtain ⟨c, -, hc1, hswap⟩ := hB.exists_mul_map_eq hσ h2
  by_cases hcm1 : c = -1
  · obtain ⟨a, ha⟩ : ∃ a : K, σ a ≠ a := by
      by_contra! ha; exact hσne (RingHom.ext ha)
    refine ⟨a - σ a, sub_ne_zero.mpr ha.symm, ⟨fun x y ↦ ?_⟩⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, map_sub, hσ _, hswap x y, hcm1]
    ring
  · have hα0 : 1 + σ c ≠ 0 := fun h ↦ hcm1 <| by
      have h' : σ c = -1 := eq_neg_of_add_eq_zero_right h
      simpa [hσ _] using congrArg σ h'
    refine ⟨1 + σ c, hα0, ⟨fun x y ↦ ?_⟩⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, map_add, map_one, hσ _, hswap x y]
    linear_combination -hc1 * σ (B x y)

end Field

end LinearMap
