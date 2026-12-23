/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.RingTheory.Norm.Quadratic
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.NumberTheory.LocalField.Henselian

/-!
# Unit norms of a quadratic extension in an integral basis

Let `L/K` be a quadratic extension of nonarchimedean local fields, and let `(1, ω)` be a basis
of the ring of integers `𝒪[L]` over `𝒪[K]`. Put `T = Tr(ω)` and `N = N(ω)`. Both lie in
`𝒪[K]`, and the norm of `X + Y ω` is the binary form `X² + T X Y + N Y²`. This file shows that
the elements of `K` of valuation zero that are norms from `L` are exactly the elements

```text
u² (1 + T t + N t²)    and    u² (N + T t + t²),    u ∈ 𝒪[K]ˣ, t ∈ 𝒪[K]
```

of valuation zero: they are the norms of `u + u t ω` and of `u t + u ω`, and every norm of
valuation zero is the norm of a unit of `𝒪[L]` one of whose two coordinates is a unit.

The basis must be a basis of the maximal order `𝒪[L]`, not of a suborder such as
`𝒪[K][√a]`, which in residue characteristic two is in general strictly smaller. The theorem
holds in every residue characteristic and for ramified and unramified `L/K` alike. It reduces
the unit part of the norm group of `L/K` to the unit values of one binary quadratic form over
`𝒪[K]`, which is how the norm index of a quadratic extension is computed by hand. For a
uniformizer `a` the Eisenstein basis `(1, √a)` has `T = 0` and `N = -a`, and the first family is
the description `u² (1 - a t²)` of `TauCeti.mem_quadraticNormSubgroup_iff_of_isUniformizer`.

The generators of such bases are typically of the form `(x - b)/s` for a square root `x ∉ K`
of `a ∈ K`. When `2b = s t` and `b² - a = s² c` with `t, c ∈ 𝒪[K]`, this element is integral,
with trace `-t` and norm `c`.

## Main results

* `TauCeti.exists_integerRing_eq_div_of_sq_eq`: the element `(x - b)/s` above lies in `𝒪[L]`,
  with trace `-t` and norm `c`.
* `Module.Basis.exists_norm_eq_iff_of_integerRing`: the unit norms are exactly the two
  families above.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §63A.
* J.-P. Serre, *Local Fields*, Chapter V, §3.
-/

public section

open ValuativeRel IsLocalRing TauCeti

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L] [Algebra.IsQuadraticExtension K L]

open Polynomial in
/-- If `x ∉ K` is a square root of `a`, `2b = s t` and `b² - a = s² c` with `t, c ∈ 𝒪[K]`, then
`(x - b)/s` lies in `𝒪[L]`, with trace `-t` and norm `c`. -/
theorem exists_integerRing_eq_div_of_sq_eq {x : L} {a b s : K} {t c : 𝒪[K]}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L a)
    (ht : 2 * b = s * t) (hbc : b ^ 2 - a = s ^ 2 * c) :
    ∃ ω : 𝒪[L], (ω : L) = (x - algebraMap K L b) / algebraMap K L s ∧
      Algebra.trace K L (ω : L) = -(t : K) ∧ Algebra.norm K (ω : L) = c := by
  have hs : s ≠ 0 := by
    rintro rfl
    have hab : a = b ^ 2 := by linear_combination -hbc
    rw [hab, map_pow] at hx2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx2 with h | h
    · exact hx ⟨b, h.symm⟩
    · exact hx ⟨-b, by rw [map_neg, h]⟩
  set y := (x - algebraMap K L b) / algebraMap K L s
  have hy : y = algebraMap K L (-b / s) + algebraMap K L s⁻¹ * x := by
    simp only [y, map_div₀, map_neg, map_inv₀]
    ring
  have htr : Algebra.trace K L y = -(t : K) := by
    rw [hy, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2]
    field_simp
    linear_combination -ht
  have hn : Algebra.norm K y = c := by
    rw [hy, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2]
    field_simp
    linear_combination hbc
  -- `y` is a root of the monic polynomial `X² + t X + c` over `𝒪[K]`.
  have hint : IsIntegral 𝒪[K] y := by
    refine ⟨X ^ 2 + C t * X + C c, ?_, ?_⟩
    · rw [add_assoc]
      exact monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))
    · have hsq := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm K y
      rw [htr, hn, Algebra.smul_def] at hsq
      simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X,
        IsScalarTower.algebraMap_apply 𝒪[K] K L, Algebra.algebraMap_ofSubsemiring_apply]
      rw [map_neg] at hsq
      linear_combination hsq
  exact ⟨⟨y, (Valuation.integer.integers (valuation L)).mem_of_integral hint.tower_top⟩,
    rfl, htr, hn⟩

end TauCeti

namespace Module.Basis

/-- Dividing a binary form by the square of a unit coordinate `u`: the value
`p u² + T u y + q y²` is `u² (p + T t + q t²)` for `t = y u⁻¹`. -/
private lemma unit_sq_mul {R : Type*} [CommRing R] (u : Rˣ) (p q T y : R) :
    p * u ^ 2 + T * u * y + q * y ^ 2 = u ^ 2 * (p + T * (y * ↑u⁻¹) + q * (y * ↑u⁻¹) ^ 2) := by
  linear_combination (-(T * u * y) - q * y ^ 2 * (u * ↑u⁻¹ + 1)) * u.mul_inv

/-- A unit value of the binary form `x² + x y T + y² N` over a local ring lies in one of the
families `u² (1 + T t + N t²)` and `u² (N + T t + t²)`. One of `x` and `y` is a unit, since
otherwise the value lies in the maximal ideal, and dividing by its square gives the family. -/
private lemma exists_eq_of_isUnit_normForm {R : Type*} [CommRing R] [IsLocalRing R] {x y : R}
    (T N : R) (h : IsUnit (x ^ 2 + x * y * T + y ^ 2 * N)) :
    ∃ (u : Rˣ) (t : R), x ^ 2 + x * y * T + y ^ 2 * N = u ^ 2 * (1 + T * t + N * t ^ 2) ∨
      x ^ 2 + x * y * T + y ^ 2 * N = u ^ 2 * (N + T * t + t ^ 2) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    exact ⟨u, y * ↑u⁻¹, Or.inl (by linear_combination unit_sq_mul u 1 N T y)⟩
  by_cases hy : IsUnit y
  · obtain ⟨u, rfl⟩ := hy
    exact ⟨u, x * ↑u⁻¹, Or.inr (by linear_combination unit_sq_mul u N 1 T x)⟩
  refine absurd h ((mem_maximalIdeal _).mp ?_)
  rw [show x ^ 2 + x * y * T + y ^ 2 * N = x * (x + y * T) + y * (y * N) by ring]
  exact add_mem (Ideal.mul_mem_right _ _ ((mem_maximalIdeal x).mpr hx))
    (Ideal.mul_mem_right _ _ ((mem_maximalIdeal y).mpr hy))

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- **Unit norms in an integral basis** (O'Meara §63A). Let `B` be a basis of `𝒪[L]` over
`𝒪[K]` with `B 0 = 1`, and write `ω = B 1`, `T = Tr(ω)` and `N = N(ω)`. An element `b` of `K`
of valuation zero is a norm from `L` exactly when `b = u² (1 + T t + N t²)` or
`b = u² (N + T t + t²)` for a unit `u` and an element `t` of `𝒪[K]`. -/
theorem exists_norm_eq_iff_of_integerRing (B : Module.Basis (Fin 2) 𝒪[K] 𝒪[L])
    (hB : B 0 = 1) {b : K} (hb : valuation K b = 1) :
    (∃ z : L, Algebra.norm K z = b) ↔
      ∃ (u : 𝒪[K]ˣ) (t : 𝒪[K]),
        b = (u : K) ^ 2 * (1 + Algebra.trace K L (B 1 : L) * t +
          Algebra.norm K (B 1 : L) * (t : K) ^ 2) ∨
        b = (u : K) ^ 2 * (Algebra.norm K (B 1 : L) + Algebra.trace K L (B 1 : L) * t +
          (t : K) ^ 2) := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  -- Work with the trace `T` and norm `N` of `ω` in `𝒪[K]`.
  simp only [← coe_trace_integerRing, ← coe_norm_integerRing]
  set T := Algebra.trace 𝒪[K] 𝒪[L] (B 1)
  set N := Algebra.norm 𝒪[K] (B 1)
  constructor
  · rintro ⟨z, rfl⟩
    -- A norm of valuation zero is the norm of a unit `w` of `𝒪[L]`.
    obtain ⟨w, rfl, hunit⟩ := exists_integerRing_eq_and_isUnit_norm hb
    rw [← coe_norm_integerRing]
    rw [B.norm_eq_of_apply_zero_eq_one hB w] at hunit ⊢
    obtain ⟨u, t, h | h⟩ := exists_eq_of_isUnit_normForm T N hunit
    exacts [⟨u, t, Or.inl (by exact_mod_cast h)⟩, ⟨u, t, Or.inr (by exact_mod_cast h)⟩]
  · -- The norms of `u + u t ω` and of `u t + u ω`.
    have hnorm (v : Fin 2 → 𝒪[K]) : Algebra.norm K (B.equivFun.symm v : L) =
        ((v 0 ^ 2 + v 0 * v 1 * T + v 1 ^ 2 * N : 𝒪[K]) : K) := by
      rw [← coe_norm_integerRing, B.norm_eq_of_apply_zero_eq_one hB]
      simp only [← B.equivFun_apply, LinearEquiv.apply_symm_apply, T, N]
    rintro ⟨u, t, rfl | rfl⟩
    exacts [⟨B.equivFun.symm ![(u : 𝒪[K]), u * t], by rw [hnorm]; push_cast; ring⟩,
      ⟨B.equivFun.symm ![u * t, (u : 𝒪[K])], by rw [hnorm]; push_cast; ring⟩]

end Module.Basis

/-- In characteristic two, for a uniformizer `t`, every unit of depth two is a norm
from the quadratic algebra defined by `y² + y = 1/t`. -/
theorem TauCeti.IsUniformizer.unitFiltration_two_le_normGroup_quadraticAlgebra_inv_one
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CharP K 2] {t : Kˣ} (ht : IsUniformizer K t) :
    unitFiltration K 2 ≤ normGroup K (QuadraticAlgebra K (t : K)⁻¹ 1) := by
  obtain ⟨π, hπ, he⟩ := (isUniformizer_iff_exists_irreducible K t).mp ht
  intro a ha
  obtain ⟨u, hu, hua⟩ := mem_unitFiltration_iff_exists.mp ha
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
  obtain ⟨c, hc⟩ := hu
  obtain ⟨b, -, hb⟩ := HenselianRing.exists_sq_add_eq_of_mem
    (Ideal.mul_mem_right c _ ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit))
  have hu' : (u : 𝒪[K]) = 1 + π * (b ^ 2 + b) := by rw [hb]; linear_combination hc
  refine mem_normGroup_of_norm_eq (x := ⟨1, (t : K) * (b : K)⟩) ?_
  rw [QuadraticAlgebra.norm_one_add_mul_omega_of_charP_two, ← hua, hu']
  simp [he]
