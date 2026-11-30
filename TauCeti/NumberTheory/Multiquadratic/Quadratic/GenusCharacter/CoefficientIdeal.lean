/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.BinaryForm
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.NarrowClassGroup
import TauCeti.NumberTheory.BinaryQuadraticForm.PositiveRepresentative
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Form genus characters as narrow ideal genus characters

Let `K = ℚ(√d)` be a real quadratic field, `d > 0` squarefree, with fundamental discriminant
`D = ∏ P ∈ s, P` written as a product of prime discriminants, and let `t ⊆ s`. To an integral
binary quadratic form `Q = [a, b, c]` of discriminant `D` and a square root `ω` of `D` in `K` is
attached the coefficient ideal `𝔞 = aℤ + ((-b + ω)/2)ℤ` of `𝓞 K`. This file proves that the
total form genus character `binaryFormGenusChar t Q` is the narrow ideal genus character
`genusCharFunNarrowClassGroupHom` of the *oriented* class of `𝔞`: the narrow class `[𝔞]⁺` when
`a > 0`, and `J [𝔞]⁺` when `a < 0`, where `J = [θ]⁺` is the narrow class of `(θ)`, `θ² = d`.
For `D = 12` the forms `x² - 3y²` and `-x² + 3y²` have the same coefficient ideal `𝓞 K` but form
characters `1` and `-1` at `t = {-4}`; the factor `J` accounts for the difference.

The proof follows Duke–Imamoglu–Tóth. The element `β = (-b + ω)/2` is a root of
`X² + bX + ac`, and the two quadratic integral bases of `𝓞 K` give `𝓞 K = ℤ + βℤ`. Hence `𝔞` is
an integral ideal of absolute norm `|a|`, and `N(ua + vβ) = a Q(u, -v)` for integers `u, v`.
Choose a positive integer `m = Q(x, y)` coprime to `δ = ∏ P ∈ t, P`; it exists because `Q` is
primitive and indefinite. The element `α = xa - yβ ∈ 𝔞` has norm `am`, so `(α) = 𝔞 𝔟` with
`𝔟` integral of absolute norm `m`. A generator of positive norm has trivial narrow class and one
of negative norm has class `J`, so in both cases the oriented class of `𝔞` is `[𝔟]⁺⁻¹`. The genus
character of `𝔟` is the arithmetic genus character at `m`, which is also the form character.

## Main results

* `TauCeti.Multiquadratic.binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom`: the form
  genus character is the narrow ideal genus character of the oriented coefficient-ideal class.
* `TauCeti.Multiquadratic.binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mk_of_pos` and
  `TauCeti.Multiquadratic.binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mul_mk_of_neg`:
  its two sign cases.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), 949–990: §2, pp. 951–952, for the narrow class attached to a form, and §9,
  p. 978, the sentence before Proposition 5, for the comparison of genus characters.
* B. Gross, W. Kohnen and D. Zagier, *Heegner points and derivatives of L-series. II*, Math. Ann.
  278 (1987), 497–562: Ch. I §2, pp. 508–509, for the genus character of a form.
-/

public section

open Polynomial NumberField
open scoped NumberField nonZeroDivisors

namespace TauCeti.Multiquadratic

open BinaryQuadraticForm

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-! ### The coefficient generator `(-b + ω)/2` -/

omit [NumberField K] in
/-- A square root of the fundamental discriminant of `ℚ(√d)` is an integer multiple of `θ`. -/
private theorem exists_eq_intCast_mul_gen (hmin : minpoly ℤ θ = X ^ 2 - C d) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) :
    ∃ m : ℤ, m ^ 2 * d = fundamentalDiscriminant d ∧ ω = m * θ := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k ^ 2 * d = fundamentalDiscriminant d := by
    by_cases h4 : d % 4 = 1
    · exact ⟨1, by rw [fundamentalDiscriminant_of_mod_four_eq_one h4]; ring⟩
    · exact ⟨2, by rw [fundamentalDiscriminant_of_mod_four_ne_one h4]; ring⟩
  have hsq : ω ^ 2 = ((k : K) * θ) ^ 2 := by
    rw [hω, mul_pow, coe_gen_sq hmin, ← hk, eq_intCast]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact ⟨k, hk, h⟩
  · exact ⟨-k, by rw [neg_sq, hk], by rw [h]; push_cast; ring⟩

/-- The coefficient generator `(-b + ω)/2` of a form of discriminant `ω²` is an algebraic integer:
it is a root of `X² + bX + ac`. -/
private theorem isIntegral_coeffGen {Q : BinaryQuadraticForm ℤ} {ω : K}
    (hω : ω ^ 2 = (Q.discrim : K)) : IsIntegral ℤ ((-(Q.b : K) + ω) / 2) := by
  refine ⟨X ^ 2 + C Q.b * X + C (Q.a * Q.c), by monicity!, ?_⟩
  rw [discrim_def, _root_.discrim] at hω
  push_cast at hω
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
  simp only [eq_intCast]
  push_cast
  linear_combination hω / 4

/-- The norm of an integral combination of `a` and `(-b + ω)/2` is `a Q(u, -v)`. -/
private theorem norm_coeffIdeal (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {Q : BinaryQuadraticForm ℤ} {ω : K} {m : ℤ}
    (hm : m ^ 2 * d = Q.discrim) (hωm : ω = m * θ) (u v : ℤ) :
    Algebra.norm ℚ ((u : K) * Q.a + v * ((-(Q.b : K) + ω) / 2)) =
      ((Q.a * Q.eval u (-v) : ℤ) : ℚ) := by
  have hcoord : (u : K) * Q.a + v * ((-(Q.b : K) + ω) / 2) =
      (((u * Q.a - v * Q.b / 2 : ℚ)) : K) + ((v * m / 2 : ℚ) : K) * θ := by
    rw [hωm]
    push_cast
    ring
  have hmQ : (m : ℚ) ^ 2 * d = (Q.b : ℚ) ^ 2 - 4 * Q.a * Q.c := by
    rw [discrim_def, _root_.discrim] at hm
    exact_mod_cast hm
  rw [hcoord, norm_add_mul_gen hmin hgen, eval_def]
  push_cast
  linear_combination (-(v : ℚ) ^ 2 / 4) * hmQ

/-- Every algebraic integer of `ℚ(√d)` is an integral combination of `1` and `(-b + ω)/2`, for a
form of discriminant `D = ω²`. -/
private theorem exists_eq_intCast_add_mul_coeffGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) {ω : K} {m : ℤ}
    (hm : m ^ 2 * d = fundamentalDiscriminant d) (hωm : ω = m * θ) (z : 𝓞 K) :
    ∃ u v : ℤ, (z : K) = u + v * ((-(Q.b : K) + ω) / 2) := by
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
    set e := TauCeti.NumberField.ringOfIntegersAlgEquivHalfGen hmin hgen hsf h4
    refine ⟨(e z).re + (e z).im * r, (e z).im * m, ?_⟩
    have hz : (z : K) = (e z).re + (e z).im * ((1 + (θ : K)) / 2) := by
      conv_lhs => rw [← e.symm_apply_apply z,
        TauCeti.NumberField.ringOfIntegersAlgEquivHalfGen_symm_apply]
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
    set e := TauCeti.NumberField.ringOfIntegersAlgEquivGen hmin hgen hsf h4
    refine ⟨(e z).re + (e z).im * n * b', (e z).im * n, ?_⟩
    have hz : (z : K) = (e z).re + (e z).im * (θ : K) := by
      conv_lhs => rw [← e.symm_apply_apply z,
        TauCeti.NumberField.ringOfIntegersAlgEquivGen_symm_apply]
      simp [zsmul_eq_mul]
    have hnK : (n : K) ^ 2 = 1 := by exact_mod_cast hn
    rw [hz, hωm, hmn, hb']
    push_cast
    linear_combination (-((e z).im : K) * θ) * hnK

/-- The algebraic integers `1` and `(-b + ω)/2` are linearly independent over `ℤ`, since `ω` is a
nonzero integer multiple of the irrational `θ`. -/
private theorem eq_zero_of_intCast_add_mul_coeffGen_eq_zero (hmin : minpoly ℤ θ = X ^ 2 - C d)
    {b : ℤ} {ω : K} {m : ℤ} (hm0 : m ≠ 0) (hωm : ω = m * θ) {u v : ℤ}
    (h : (u : K) + v * ((-(b : K) + ω) / 2) = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv
    refine gen_notMem_range hmin ⟨((v * b - 2 * u : ℤ) : ℚ) / ((v * m : ℤ) : ℚ), ?_⟩
    have hvm : ((v * m : ℤ) : K) ≠ 0 := by exact_mod_cast mul_ne_zero hv hm0
    rw [map_div₀, map_intCast, map_intCast, div_eq_iff hvm, hωm] at *
    push_cast at h ⊢
    linear_combination -2 * h
  subst hv
  simpa using h

/-- **The coefficient generator.** For a form `Q` of discriminant `D = ω²`, the element
`β = (-b + ω)/2` is an algebraic integer with `β² + bβ + ac = 0`, `1, β` is a `ℤ`-basis of `𝓞 K`,
`N(ua + vβ) = a Q(u, -v)` for integers `u, v`, and `a ≠ 0` because `D` is not a square. -/
private theorem exists_coeffGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) :
    ∃ β : 𝓞 K, (β : K) = (-(Q.b : K) + ω) / 2 ∧ β ^ 2 + Q.b * β + Q.a * Q.c = 0 ∧
      (∀ z : 𝓞 K, ∃ u v : ℤ, z = u + v * β) ∧
      (∀ u v : ℤ, (u : 𝓞 K) + v * β = 0 → u = 0 ∧ v = 0) ∧
      (∀ u v : ℤ, Algebra.norm ℤ ((u : 𝓞 K) * Q.a + v * β) = Q.a * Q.eval u (-v)) ∧
      Q.a ≠ 0 := by
  obtain ⟨m, hm, hωm⟩ := exists_eq_intCast_mul_gen hmin hω
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (isFundamentalDiscr_fundamentalDiscriminant hsf).ne_zero (by rw [← hm]; ring)
  have hωD : ω ^ 2 = (Q.discrim : K) := by rw [hω, hD]
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 K, (β : K) = (-(Q.b : K) + ω) / 2 :=
    ⟨⟨_, isIntegral_coeffGen hωD⟩, rfl⟩
  have hli (u v : ℤ) (h : (u : 𝓞 K) + v * β = 0) : u = 0 ∧ v = 0 :=
    eq_zero_of_intCast_add_mul_coeffGen_eq_zero hmin hm0 hωm (by
      simpa [hβ] using congrArg ((↑) : 𝓞 K → K) h)
  refine ⟨β, hβ, RingOfIntegers.ext ?_, fun z => ?_, hli, fun u v => ?_, fun ha => ?_⟩
  · rw [discrim_def, _root_.discrim] at hωD
    push_cast at hωD
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero, hβ]
    linear_combination hωD / 4
  · obtain ⟨u, v, h⟩ := exists_eq_intCast_add_mul_coeffGen hmin hgen hsf hD hm hωm z
    exact ⟨u, v, RingOfIntegers.ext (by simp [h, hβ])⟩
  · have h := norm_coeffIdeal hmin hgen (hm.trans hD.symm) hωm u v
    rw [show (u : K) * Q.a + v * ((-(Q.b : K) + ω) / 2) = (((u : 𝓞 K) * Q.a + v * β : 𝓞 K) : K) by
      simp [hβ]] at h
    exact_mod_cast (Algebra.coe_norm_int _).trans h
  · have hsq : ω ^ 2 = (Q.b : K) ^ 2 := by
      rw [hωD, discrim_def, _root_.discrim, ha]
      push_cast
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact one_ne_zero (hli 0 1 (RingOfIntegers.ext (by simp [hβ, h]))).2
    · exact one_ne_zero (hli Q.b 1 (RingOfIntegers.ext (by simp [hβ, h]))).2

/-! ### The coefficient ideal -/

/-- An ideal of `𝓞 K` whose elements are the integral combinations of `a ≠ 0` and `β`, where
`1, β` is a `ℤ`-basis of `𝓞 K`, has absolute norm `|a|`. -/
private theorem absNorm_eq_natAbs_of_forall_mem_iff {β : 𝓞 K}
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
private theorem exists_coeIdeal_eq_and_forall_mem_iff {β : 𝓞 K} {a : ℤ}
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

/-- **The coefficient ideal of a form.** For a form `Q = [a, b, c]` of discriminant `D = ω²` in
`ℚ(√d)`, the integral combinations of `a` and `(-b + ω)/2` form an invertible fractional ideal of
`𝓞 K`. It is the ideal of `𝓞 K` generated by these two elements, since `𝓞 K = ℤ + ((-b + ω)/2)ℤ`
and `((-b + ω)/2)² = -b (-b + ω)/2 - ac`. -/
theorem exists_fractionalIdeal_forall_mem_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) :
    ∃ 𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2) := by
  obtain ⟨β, hβ, hβsq, hspan, -, -, ha⟩ := exists_coeffGen hmin hgen hsf hω hD
  have hmem (z : 𝓞 K) : z ∈ Ideal.span {(Q.a : 𝓞 K), β} ↔ ∃ u v : ℤ, z = u * Q.a + v * β := by
    refine ⟨fun hz => ?_, fun ⟨u, v, hz⟩ => Ideal.mem_span_pair.mpr ⟨u, v, hz.symm⟩⟩
    obtain ⟨r, r', rfl⟩ := Ideal.mem_span_pair.mp hz
    obtain ⟨u, v, rfl⟩ := hspan r
    obtain ⟨u', v', rfl⟩ := hspan r'
    refine ⟨u - v' * Q.c, v * Q.a + u' - v' * Q.b, ?_⟩
    push_cast
    linear_combination (v' : 𝓞 K) * hβsq
  have h0 : Ideal.span {(Q.a : 𝓞 K), β} ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.zero_eq_bot, Submodule.eq_bot_iff]
    intro h
    exact ha (by exact_mod_cast h (Q.a : 𝓞 K) ((hmem _).mpr ⟨1, 0, by simp⟩))
  refine ⟨FractionalIdeal.mk0 K ⟨_, h0⟩, fun z => ?_⟩
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨z', hz', rfl⟩
    obtain ⟨u, v, rfl⟩ := (hmem z').mp hz'
    exact ⟨u, v, by simp [hβ]⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u * Q.a + v * β, (hmem _).mpr ⟨u, v, rfl⟩, by simp [hβ]⟩

/-- **Factoring a principal ideal through the coefficient ideal.** Let `I = aℤ + βℤ`, `a ≠ 0`, have
absolute norm `|a|`, and let `α = xa - yβ` have norm `a m` with `m > 0`. Then `α ≠ 0` and
`(α) = I J` for an integral ideal `J` of absolute norm `m`. -/
private theorem exists_span_singleton_eq_mul {β : 𝓞 K} {a m x y : ℤ} {I : Ideal (𝓞 K)}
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

/-- **The oriented class of a factor of a principal ideal.** If `(α) = I J` for nonzero integral
ideals `I, J` of `ℚ(√d)` and `N(α) = a m` with `a ≠ 0` and `m > 0`, then the narrow class of `I`
for `a > 0`, and `J = [θ]⁺` times it for `a < 0`, is the inverse of the narrow class of `J`. -/
private theorem ite_mk0_eq_inv_mk0 (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {α : 𝓞 K} (hα0 : α ≠ 0) {I J : (Ideal (𝓞 K))⁰}
    (hIJ : Ideal.span {α} = (I : Ideal (𝓞 K)) * J) {a m : ℤ} (ha : a ≠ 0) (hm : 0 < m)
    (hnorm : Algebra.norm ℤ α = a * m) :
    (if 0 < a then NarrowClassGroup.mk0 I
      else NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) *
        NarrowClassGroup.mk0 I) = (NarrowClassGroup.mk0 J)⁻¹ := by
  have hprin : NarrowClassGroup.mkPrincipal
      (Units.mk0 (α : K) (RingOfIntegers.coe_ne_zero_iff.mpr hα0)) =
      NarrowClassGroup.mk0 I * NarrowClassGroup.mk0 J := by
    rw [NarrowClassGroup.mkPrincipal_coe_eq_mk0 hα0 (I := I * J) (by rw [Submonoid.coe_mul, hIJ]),
      map_mul]
  have hnormQ : Algebra.norm ℚ (α : K) = ((a * m : ℤ) : ℚ) := by
    rw [← Algebra.coe_norm_int, hnorm]
  refine eq_inv_of_mul_eq_one_left ?_
  split_ifs with hapos
  · rw [← hprin, NarrowClassGroup.mkPrincipal_eq_one_iff]
    refine exists_unit_isTotallyPositive_smul_of_norm_pos hmin hgen ?_
    rw [Units.val_mk0, hnormQ]
    exact_mod_cast mul_pos hapos hm
  · have hneg : Algebra.norm ℚ (α : K) < 0 := by
      rw [hnormQ]
      exact_mod_cast mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hapos) ha) hm
    rw [mul_assoc, ← hprin, mkPrincipal_eq_mkPrincipal_gen_of_norm_neg hmin hgen
      (x := Units.mk0 _ (RingOfIntegers.coe_ne_zero_iff.mpr hα0)) (by rwa [Units.val_mk0]), ← sq,
      NarrowClassGroup.mkPrincipal_sq]

/-- The narrow genus character at `t` of a nonzero integral ideal of absolute norm `m` coprime to
`∏ P ∈ t, P` is `genusCharFun t m`, and so is its value on the inverse class. -/
private theorem genusCharFunNarrowClassGroupHom_inv_mk0 {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hts : t ⊆ s) {J : (Ideal (𝓞 K))⁰} {m : ℤ}
    (hJ : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℤ) = m) (hcop : IsCoprime m (∏ P ∈ t, P)) :
    ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
      (NarrowClassGroup.mk0 J)⁻¹ : ℤˣ) : ℤ) = genusCharFun t m := by
  have hJcop : J ∈ genusCharFunCoprimeIdealSubmonoid (K := K) t := by
    rw [mem_genusCharFunCoprimeIdealSubmonoid_iff, hJ]
    exact hcop
  rw [map_inv, Int.units_inv_eq_self,
    genusCharFunNarrowClassGroupHom_mk0 hs heven hprod hmin hgen hsf hts ⟨J, hJcop⟩,
    genusCharFunCoprimeIdealHom_apply, hJ]

/-! ### Comparison of the form and ideal genus characters -/

/-- **The form genus character is the narrow ideal genus character of the oriented coefficient
ideal.** Let `K = ℚ(√d)`, `d > 0` squarefree, with prime-discriminant factorization `s` of its
fundamental discriminant `D`, let `t ⊆ s`, and let `ω ∈ K` with `ω² = D`. If `Q = [a, b, c]` has
discriminant `D` and `𝔞` is an invertible fractional ideal whose elements are exactly the integral
combinations of `a` and `(-b + ω)/2`, then `binaryFormGenusChar t Q` is the genus character at `t`
of the narrow class of `𝔞` when `a > 0`, and of `J` times that class otherwise, where `J` is the
narrow class of `(θ)`. Since `D` is fundamental and greater than one, `a ≠ 0`, so the second case
is `a < 0`. -/
theorem binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) (hts : t ⊆ s) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h𝔞 : ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2)) :
    binaryFormGenusChar t Q =
      ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
        (if 0 < Q.a then NarrowClassGroup.mk 𝔞
          else NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) *
            NarrowClassGroup.mk 𝔞) : ℤˣ) : ℤ) := by
  -- `𝓞 K = ℤ + βℤ` for the algebraic integer `β = (-b + ω)/2`, and `𝔞` is an integral ideal `I`
  -- of absolute norm `|a|`.
  obtain ⟨β, hβ, -, hspan, hli, hnorm, ha⟩ := exists_coeffGen hmin hgen hsf hω hD
  obtain ⟨I, hI, hmemI⟩ := exists_coeIdeal_eq_and_forall_mem_iff (β := β) (by simpa [hβ] using h𝔞)
  have hnormI := absNorm_eq_natAbs_of_forall_mem_iff hspan hli ha hmemI
  have hI0 : I ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff,
      hnormI]
    exact Int.natAbs_ne_zero.mpr ha
  have hmk : NarrowClassGroup.mk 𝔞 = NarrowClassGroup.mk0 ⟨I, hI0⟩ := by
    rw [← NarrowClassGroup.mk_mk0]
    exact congrArg _ (Units.ext (by rw [FractionalIdeal.coe_mk0, hI]))
  -- A positive value `Q(x, y)` coprime to `δ = ∏ P ∈ t, P`, and the element `α = xa - yβ`.
  have hδ0 := prod_ne_zero_of_forall_isPrimeDiscriminant fun P hP => hs P (hts hP)
  obtain ⟨x₀, y₀, -, hcop₀⟩ := (isPrimitive_of_isFundamentalDiscr
    (hD ▸ isFundamentalDiscr_fundamentalDiscriminant hsf)).exists_isCoprime_eval hδ0
  obtain ⟨x, y, hpos, hcop⟩ := Q.exists_eval_pos_and_isCoprime
    (by rw [hD, fundamentalDiscriminant_def]; split_ifs <;> omega) hδ0 hcop₀
  have hnormα : Algebra.norm ℤ ((x : 𝓞 K) * Q.a - y * β) = Q.a * Q.eval x y := by
    simpa [sub_eq_add_neg] using hnorm x (-y)
  obtain ⟨hα0, J, hJ, hnormJ⟩ := exists_span_singleton_eq_mul hmemI ha hnormI hpos hnormα
  have hJ0 : J ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff]
    omega
  -- Both characters are the arithmetic genus character at `Q(x, y)`.
  have hδ' : (∏ P ∈ s \ t, P) % 4 = 0 ∨ (∏ P ∈ s \ t, P) % 4 = 1 :=
    (isFundamentalDiscr_prod (D := id) (fun P hP => hs P (Finset.sdiff_subset hP))
    (Set.injOn_id _) fun P hP P' hP' => heven P (Finset.sdiff_subset hP) P'
      (Finset.sdiff_subset hP')).emod_four_eq_zero_or_one
  rw [binaryFormGenusChar_eq_of_represents (fun P hP => hs P (hts hP))
      (fun P hP P' hP' => heven P (hts hP) P' (hts hP')) hδ'
      (by rw [hD, ← hprod, mul_comm]; exact (Finset.prod_sdiff hts).symm) hcop, hmk,
    ite_mk0_eq_inv_mk0 hmin hgen hα0 (I := ⟨I, hI0⟩) (J := ⟨J, hJ0⟩) hJ ha hpos hnormα,
    genusCharFunNarrowClassGroupHom_inv_mk0 hs heven hprod hmin hgen hsf hts hnormJ hcop]

/-- **The positive case of the form-ideal character comparison.** If `a > 0`, the form genus
character of `Q` is the genus character of the narrow class of its coefficient ideal `𝔞`. -/
theorem binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mk_of_pos {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) (hts : t ⊆ s) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) (ha : 0 < Q.a)
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h𝔞 : ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2)) :
    binaryFormGenusChar t Q =
      ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
        (NarrowClassGroup.mk 𝔞) : ℤˣ) : ℤ) := by
  simpa only [ha, ↓reduceIte] using binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom hs
    heven hprod hmin hgen hsf hd hts hω hD 𝔞 h𝔞

/-- **The negative case of the form-ideal character comparison.** If `a < 0`, the form genus
character of `Q` is the genus character of `J` times the narrow class of its coefficient ideal
`𝔞`, where `J` is the narrow class of `(θ)`. -/
theorem binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mul_mk_of_neg {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) (hts : t ⊆ s) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) (ha : Q.a < 0)
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h𝔞 : ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2)) :
    binaryFormGenusChar t Q =
      ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
        (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) *
          NarrowClassGroup.mk 𝔞) : ℤˣ) : ℤ) := by
  simpa only [ha.not_gt, ↓reduceIte] using binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom
    hs heven hprod hmin hgen hsf hd hts hω hD 𝔞 h𝔞

end TauCeti.Multiquadratic
