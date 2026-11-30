/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# The coefficient ideal of a binary quadratic form

Let `K = ℚ(√d)` be a quadratic field, `d` squarefree, presented by an algebraic integer `θ` with
`θ² = d`, and let `Q = [a, b, c]` be an integral binary quadratic form whose discriminant is the
fundamental discriminant `D` of `K`. For a square root `ω` of `D` in `K`, the element
`β = (-b + ω)/2` is an algebraic integer, a root of `X² + bX + ac`, and `1, β` is a `ℤ`-basis of
`𝓞 K`. The integral combinations of `a` and `β` form the *coefficient ideal* `𝔞 = aℤ + βℤ` of
`Q`, an integral ideal of absolute norm `|a|`, and `N(ua + vβ) = a Q(u, -v)` for integers `u, v`.

## Main definitions

* `TauCeti.NumberField.coeffGen`: the algebraic integer `(-b + ω)/2` attached to `Q` and `ω`.

## Main results

* `TauCeti.NumberField.exists_eq_intCast_add_mul_coeffGen` and
  `TauCeti.NumberField.eq_zero_of_intCast_add_mul_coeffGen_eq_zero`: `1, β` is a `ℤ`-basis of
  `𝓞 K`.
* `TauCeti.NumberField.norm_intCast_mul_add_mul_coeffGen`: `N(ua + vβ) = a Q(u, -v)`.
* `TauCeti.NumberField.absNorm_eq_natAbs_of_forall_mem_iff`: an ideal `aℤ + βℤ` with `a ≠ 0`, for a
  `ℤ`-basis `1, β` of `𝓞 K`, has absolute norm `|a|`.
* `TauCeti.NumberField.exists_fractionalIdeal_forall_mem_iff`: the coefficient ideal of `Q` is an
  invertible fractional ideal.
* `TauCeti.NumberField.exists_span_singleton_eq_mul`: an element `xa - yβ` of norm `am` generates
  `𝔞 𝔟` for an integral ideal `𝔟` of absolute norm `m`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), 949–990: §2, pp. 951–952.
-/

public section

open Polynomial NumberField
open scoped NumberField nonZeroDivisors

namespace TauCeti.NumberField

open BinaryQuadraticForm Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-! ### The coefficient generator `(-b + ω)/2` -/

omit [NumberField K] in
/-- A square root of the fundamental discriminant of `ℚ(√d)` is an integer multiple of `θ`. -/
private theorem exists_eq_intCast_mul_gen (hmin : minpoly ℤ θ = X ^ 2 - C d) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) :
    ∃ m : ℤ, m ^ 2 * d = fundamentalDiscriminant d ∧ ω = m * θ := by
  obtain ⟨k, -, hk⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hsq : ω ^ 2 = ((k : K) * θ) ^ 2 := by
    rw [hω, mul_pow, coe_gen_sq hmin, ← hk, eq_intCast]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact ⟨k, hk, h⟩
  · exact ⟨-k, by rw [neg_sq, hk], by rw [h]; push_cast; ring⟩

/-- The element `(-b + ω)/2` attached to a form `Q = [a, b, c]` of discriminant `ω²` is an
algebraic integer: it is a root of `X² + bX + ac`. -/
theorem isIntegral_neg_add_div_two {Q : BinaryQuadraticForm ℤ} {ω : K}
    (hω : ω ^ 2 = (Q.discrim : K)) : IsIntegral ℤ ((-(Q.b : K) + ω) / 2) := by
  refine ⟨X ^ 2 + C Q.b * X + C (Q.a * Q.c), by monicity!, ?_⟩
  rw [discrim_def, _root_.discrim] at hω
  push_cast at hω
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
  simp only [eq_intCast]
  push_cast
  linear_combination hω / 4

/-- The **coefficient generator** `(-b + ω)/2` of a form `Q = [a, b, c]` of discriminant `ω²`, as
an algebraic integer of `K`. -/
@[expose] noncomputable def coeffGen {Q : BinaryQuadraticForm ℤ} {ω : K}
    (hω : ω ^ 2 = (Q.discrim : K)) : 𝓞 K :=
  ⟨(-(Q.b : K) + ω) / 2, isIntegral_neg_add_div_two hω⟩

/-- The coefficient generator is `(-b + ω)/2` in `K`. -/
@[simp] theorem coe_coeffGen {Q : BinaryQuadraticForm ℤ} {ω : K} (hω : ω ^ 2 = (Q.discrim : K)) :
    (coeffGen hω : K) = (-(Q.b : K) + ω) / 2 :=
  rfl

/-- The coefficient generator `β` of `Q = [a, b, c]` satisfies `β² + bβ + ac = 0`. -/
theorem coeffGen_sq_add_mul_add_mul {Q : BinaryQuadraticForm ℤ} {ω : K}
    (hω : ω ^ 2 = (Q.discrim : K)) :
    coeffGen hω ^ 2 + Q.b * coeffGen hω + Q.a * Q.c = 0 := by
  refine RingOfIntegers.ext ?_
  rw [discrim_def, _root_.discrim] at hω
  push_cast at hω
  simp only [map_add, map_mul, map_pow, map_intCast, map_zero, coe_coeffGen]
  linear_combination hω / 4

omit [NumberField K] in
/-- A form whose discriminant is the fundamental discriminant of `ℚ(√d)` has nonzero leading
coefficient. -/
theorem a_ne_zero_of_discrim_eq_fundamentalDiscriminant (hmin : minpoly ℤ θ = X ^ 2 - C d)
    {Q : BinaryQuadraticForm ℤ} (hD : Q.discrim = fundamentalDiscriminant d) : Q.a ≠ 0 := by
  refine a_ne_zero_of_not_isSquare_discrim fun ⟨r, hr⟩ => not_isSquare_radicand hmin ?_
  obtain ⟨k, hk, hkd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hk0 : (k : ℚ) ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have hkr : (k : ℚ) ^ 2 * d = r * r := by exact_mod_cast hkd.trans (hD.symm.trans hr)
  refine ⟨r / k, ?_⟩
  field_simp
  linear_combination hkr

/-- The algebraic integers `1` and `(-b + ω)/2` are linearly independent over `ℤ`, for a form of
discriminant `ω²` equal to the fundamental discriminant of `ℚ(√d)`. -/
theorem eq_zero_of_intCast_add_mul_coeffGen_eq_zero (hmin : minpoly ℤ θ = X ^ 2 - C d)
    {Q : BinaryQuadraticForm ℤ} (hD : Q.discrim = fundamentalDiscriminant d) {ω : K}
    (hω : ω ^ 2 = (Q.discrim : K)) {u v : ℤ} (h : (u : 𝓞 K) + v * coeffGen hω = 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨m, hm, hωm⟩ := exists_eq_intCast_mul_gen hmin (hω.trans (by rw [hD]))
  have hd0 : d ≠ 0 := fun h0 => not_isSquare_radicand hmin (by simp [h0])
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact fundamentalDiscriminant_ne_zero hd0 (by rw [← hm]; ring)
  replace h : (u : K) + v * ((-(Q.b : K) + m * θ) / 2) = 0 := by
    simpa [hωm] using congrArg ((↑) : 𝓞 K → K) h
  have hv : v = 0 := by
    by_contra hv
    -- Otherwise `θ = (v b - 2 u) / (v m)` would be rational.
    refine gen_notMem_range hmin ⟨((v * Q.b - 2 * u : ℤ) : ℚ) / ((v * m : ℤ) : ℚ), ?_⟩
    have hvm : ((v * m : ℤ) : K) ≠ 0 := by exact_mod_cast mul_ne_zero hv hm0
    rw [map_div₀, map_intCast, map_intCast, div_eq_iff hvm]
    push_cast at h ⊢
    linear_combination -2 * h
  subst hv
  simpa using h

/-- Every algebraic integer of `ℚ(√d)` is an integral combination of `1` and `(-b + ω)/2`, for a
form of discriminant `ω²` equal to the fundamental discriminant of `ℚ(√d)`. -/
theorem exists_eq_intCast_add_mul_coeffGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) {ω : K} (hω : ω ^ 2 = (Q.discrim : K))
    (z : 𝓞 K) : ∃ u v : ℤ, z = u + v * coeffGen hω := by
  obtain ⟨m, hm, hωm⟩ := exists_eq_intCast_mul_gen hmin (hω.trans (by rw [hD]))
  suffices ∃ u v : ℤ, (z : K) = u + v * ((-(Q.b : K) + ω) / 2) by
    obtain ⟨u, v, h⟩ := this
    exact ⟨u, v, RingOfIntegers.ext (by simp [h])⟩
  have hd0 : d ≠ 0 := hsf.ne_zero
  have hb2 := Q.discrim_emod_two
  by_cases h4 : d % 4 = 1
  · rw [fundamentalDiscriminant_of_mod_four_eq_one h4] at hm hD
    have hm1 : m ^ 2 = 1 ^ 2 := by
      rw [one_pow]
      exact (mul_eq_right₀ hd0).mp hm
    obtain ⟨r, hr⟩ : ∃ r : ℤ, 2 * r = 1 + m * Q.b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm1 with rfl | rfl
      · exact ⟨(1 + Q.b) / 2, by omega⟩
      · exact ⟨(1 - Q.b) / 2, by omega⟩
    set e := ringOfIntegersAlgEquivHalfGen hmin hgen hsf h4
    refine ⟨(e z).re + (e z).im * r, (e z).im * m, ?_⟩
    have hz : (z : K) = (e z).re + (e z).im * ((1 + (θ : K)) / 2) := by
      conv_lhs => rw [← e.symm_apply_apply z, ringOfIntegersAlgEquivHalfGen_symm_apply]
      simp [zsmul_eq_mul]
    have hm1K : (m : K) ^ 2 = 1 := by exact_mod_cast hm1.trans (one_pow 2)
    have hrK : 2 * (r : K) = 1 + m * Q.b := by exact_mod_cast hr
    rw [hz, hωm]
    push_cast
    linear_combination (-((e z).im : K) * θ / 2) * hm1K - ((e z).im / 2 : K) * hrK
  · rw [fundamentalDiscriminant_of_mod_four_ne_one h4] at hm hD
    have hm2 : m ^ 2 = 2 ^ 2 := by
      have : m ^ 2 * d = 4 * d := hm
      exact (mul_left_inj' hd0).mp (this.trans (by ring))
    obtain ⟨n, hn, hmn⟩ : ∃ n : ℤ, n ^ 2 = 1 ∧ m = 2 * n := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm2 with rfl | rfl
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨-1, by norm_num, by norm_num⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℤ, Q.b = 2 * b' := ⟨Q.b / 2, by omega⟩
    set e := ringOfIntegersAlgEquivGen hmin hgen hsf h4
    refine ⟨(e z).re + (e z).im * n * b', (e z).im * n, ?_⟩
    have hz : (z : K) = (e z).re + (e z).im * (θ : K) := by
      conv_lhs => rw [← e.symm_apply_apply z, ringOfIntegersAlgEquivGen_symm_apply]
      simp [zsmul_eq_mul]
    have hnK : (n : K) ^ 2 = 1 := by exact_mod_cast hn
    rw [hz, hωm, hmn, hb']
    push_cast
    linear_combination (-((e z).im : K) * θ) * hnK

/-- The norm of an integral combination of `a` and the coefficient generator `β = (-b + ω)/2` of
`Q = [a, b, c]` is `N(ua + vβ) = a Q(u, -v)`. -/
theorem norm_intCast_mul_add_mul_coeffGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) {ω : K} (hω : ω ^ 2 = (Q.discrim : K))
    (u v : ℤ) : Algebra.norm ℤ ((u : 𝓞 K) * Q.a + v * coeffGen hω) = Q.a * Q.eval u (-v) := by
  obtain ⟨m, hm, hωm⟩ := exists_eq_intCast_mul_gen hmin (hω.trans (by rw [hD]))
  have hcoord : (((u : 𝓞 K) * Q.a + v * coeffGen hω : 𝓞 K) : K) =
      (((u * Q.a - v * Q.b / 2 : ℚ)) : K) + ((v * m / 2 : ℚ) : K) * θ := by
    simp only [map_add, map_mul, map_intCast, coe_coeffGen, hωm]
    push_cast
    ring
  have hmQ : (m : ℚ) ^ 2 * d = (Q.b : ℚ) ^ 2 - 4 * Q.a * Q.c := by
    rw [← hD, discrim_def, _root_.discrim] at hm
    exact_mod_cast hm
  have h := norm_add_mul_gen hmin hgen (v * m / 2) (u * Q.a - v * Q.b / 2)
  rw [← hcoord, ← Algebra.coe_norm_int] at h
  have hval : ((Q.a * Q.eval u (-v) : ℤ) : ℚ) =
      (u * Q.a - v * Q.b / 2 : ℚ) ^ 2 - d * (v * m / 2) ^ 2 := by
    rw [eval_def]
    push_cast
    linear_combination ((v : ℚ) ^ 2 / 4) * hmQ
  exact_mod_cast h.trans hval.symm

/-! ### The coefficient ideal -/

/-- An ideal of `𝓞 K` whose elements are the integral combinations of `a ≠ 0` and `β`, where
`1, β` is a `ℤ`-basis of `𝓞 K`, has absolute norm `|a|`. -/
theorem absNorm_eq_natAbs_of_forall_mem_iff {β : 𝓞 K}
    (hspan : ∀ z : 𝓞 K, ∃ u v : ℤ, z = u + v * β)
    (hli : ∀ u v : ℤ, (u : 𝓞 K) + v * β = 0 → u = 0 ∧ v = 0)
    {I : Ideal (𝓞 K)} {a : ℤ} (ha : a ≠ 0) (hI : ∀ z, z ∈ I ↔ ∃ u v : ℤ, z = u * a + v * β) :
    Ideal.absNorm I = a.natAbs := by
  have haI : (a : 𝓞 K) ∈ I := (hI _).mpr ⟨1, 0, by simp⟩
  have hβI : β ∈ I := (hI _).mpr ⟨0, 1, by simp⟩
  let b₀ : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.mk (v := ![1, β])
    (LinearIndependent.pair_iff.mpr fun s t hst => hli s t (by simpa [zsmul_eq_mul] using hst))
    (fun z _ => by
      obtain ⟨u, v, rfl⟩ := hspan z
      exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
        ⟨![u, v], by simp [Fin.sum_univ_two, zsmul_eq_mul]⟩)
  let bI : Module.Basis (Fin 2) ℤ I := Module.Basis.mk (v := ![⟨a, haI⟩, ⟨β, hβI⟩])
    (LinearIndependent.pair_iff.mpr fun s t hst => by
      have h : (s : 𝓞 K) * a + t * β = 0 := by simpa [zsmul_eq_mul] using congrArg Subtype.val hst
      obtain ⟨hs, ht⟩ := hli (s * a) t (by push_cast; exact h)
      exact ⟨(mul_eq_zero.mp hs).resolve_right ha, ht⟩)
    (fun z _ => by
      obtain ⟨u, v, hz⟩ := (hI z).mp z.property
      exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
        ⟨![u, v], Subtype.ext (by simp [Fin.sum_univ_two, zsmul_eq_mul, hz])⟩)
  have hr₀ : b₀.repr ((bI 0 : I) : 𝓞 K) = Finsupp.single 0 a := by
    have hv₀ : ((bI 0 : I) : 𝓞 K) = a • b₀ 0 := by simp [bI, b₀, zsmul_eq_mul]
    rw [hv₀, map_zsmul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hr₁ : b₀.repr ((bI 1 : I) : 𝓞 K) = Finsupp.single 1 1 := by
    have hv₁ : ((bI 1 : I) : 𝓞 K) = b₀ 1 := by simp [bI, b₀]
    rw [hv₁, Module.Basis.repr_self]
  rw [← Ideal.natAbs_det_basis_change b₀ I bI]
  have hmat : b₀.toMatrix ((↑) ∘ bI) = !![a, 0; 0, 1] := by
    ext i j
    fin_cases j <;> fin_cases i <;> simp [Module.Basis.toMatrix_apply, hr₀, hr₁]
  rw [Module.Basis.det_apply, hmat, Matrix.det_fin_two]
  simp

omit [NumberField K] in
/-- A fractional ideal whose elements are the integral combinations of `a` and an algebraic integer
`β` is the fractional ideal of an integral ideal, with the same description of its elements. -/
theorem exists_coeIdeal_eq_and_forall_mem_iff {β : 𝓞 K} {a : ℤ}
    {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h𝔞 : ∀ z : K, z ∈ 𝔞 ↔ ∃ u v : ℤ, z = u * a + v * (β : K)) :
    ∃ I : Ideal (𝓞 K), (I : FractionalIdeal (𝓞 K)⁰ K) = 𝔞 ∧
      ∀ z : 𝓞 K, z ∈ I ↔ ∃ u v : ℤ, z = u * a + v * β := by
  have hle : 𝔞 ≤ 1 := fun z hz => by
    obtain ⟨u, v, rfl⟩ := (h𝔞 z).mp hz
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨u * a + v * β, by simp⟩
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  refine ⟨I, hI, fun z => ?_⟩
  have hz : z ∈ I ↔ (z : K) ∈ 𝔞 := by
    rw [← hI, FractionalIdeal.mem_coeIdeal]
    refine ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨z', hz', h⟩ => ?_⟩
    rwa [← RingOfIntegers.ext h]
  rw [hz, h𝔞]
  refine exists₂_congr fun u v => ⟨fun h => RingOfIntegers.ext ?_, fun h => ?_⟩
  · simpa using h
  · simp [h]

/-- **The coefficient ideal of a form.** For a form `Q = [a, b, c]` whose discriminant is the
fundamental discriminant `D = ω²` of `ℚ(√d)`, the integral combinations of `a` and `(-b + ω)/2`
form an invertible fractional ideal of `𝓞 K`. -/
theorem exists_fractionalIdeal_forall_mem_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) :
    ∃ 𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2) := by
  have hωD : ω ^ 2 = (Q.discrim : K) := by rw [hω, hD]
  -- The span of `a` and `β` is `aℤ + βℤ`, since `𝓞 K = ℤ + βℤ` and `β² = -bβ - ac`.
  have hmem (z : 𝓞 K) :
      z ∈ Ideal.span {(Q.a : 𝓞 K), coeffGen hωD} ↔ ∃ u v : ℤ, z = u * Q.a + v * coeffGen hωD := by
    refine ⟨fun hz => ?_, fun ⟨u, v, hz⟩ => Ideal.mem_span_pair.mpr ⟨u, v, hz.symm⟩⟩
    obtain ⟨r, r', rfl⟩ := Ideal.mem_span_pair.mp hz
    obtain ⟨u, v, rfl⟩ := exists_eq_intCast_add_mul_coeffGen hmin hgen hsf hD hωD r
    obtain ⟨u', v', rfl⟩ := exists_eq_intCast_add_mul_coeffGen hmin hgen hsf hD hωD r'
    refine ⟨u - v' * Q.c, v * Q.a + u' - v' * Q.b, ?_⟩
    push_cast
    linear_combination (v' : 𝓞 K) * coeffGen_sq_add_mul_add_mul hωD
  have h0 : Ideal.span {(Q.a : 𝓞 K), coeffGen hωD} ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.zero_eq_bot, Submodule.eq_bot_iff]
    intro h
    exact a_ne_zero_of_discrim_eq_fundamentalDiscriminant hmin hD
      (by exact_mod_cast h (Q.a : 𝓞 K) ((hmem _).mpr ⟨1, 0, by simp⟩))
  refine ⟨FractionalIdeal.mk0 K ⟨_, h0⟩, fun z => ?_⟩
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨z', hz', rfl⟩
    obtain ⟨u, v, rfl⟩ := (hmem z').mp hz'
    exact ⟨u, v, by simp⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u * Q.a + v * coeffGen hωD, (hmem _).mpr ⟨u, v, rfl⟩, by simp⟩

/-- **Factoring a principal ideal through the coefficient ideal.** Let `I = aℤ + βℤ`, `a ≠ 0`, have
absolute norm `|a|`, and let `α = xa - yβ` have norm `a m` with `m > 0`. Then `α ≠ 0` and
`(α) = I J` for an integral ideal `J` of absolute norm `m`. -/
theorem exists_span_singleton_eq_mul {β : 𝓞 K} {a m x y : ℤ} {I : Ideal (𝓞 K)}
    (hI : ∀ z : 𝓞 K, z ∈ I ↔ ∃ u v : ℤ, z = u * a + v * β) (ha : a ≠ 0)
    (hnormI : Ideal.absNorm I = a.natAbs) (hm : 0 < m)
    (hnorm : Algebra.norm ℤ ((x : 𝓞 K) * a - y * β) = a * m) :
    (x : 𝓞 K) * a - y * β ≠ 0 ∧ ∃ J : Ideal (𝓞 K),
      Ideal.span {(x : 𝓞 K) * a - y * β} = I * J ∧ (Ideal.absNorm J : ℤ) = m := by
  have hα0 : (x : 𝓞 K) * a - y * β ≠ 0 := fun h0 => by
    rw [h0, Algebra.norm_zero] at hnorm
    exact mul_ne_zero ha hm.ne' hnorm.symm
  refine ⟨hα0, ?_⟩
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem I).mpr
      ((hI ((x : 𝓞 K) * a - y * β)).mpr ⟨x, -y, by push_cast; ring⟩))
  refine ⟨J, hJ, ?_⟩
  have h := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, hnorm, map_mul, hnormI, Int.natAbs_mul] at h
  rw [← Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr ha) h, Int.natCast_natAbs, abs_of_pos hm]

end TauCeti.NumberField
