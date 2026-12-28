/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.RingClassField.CMPoint
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.QuadraticConjugate
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import TauCeti.NumberTheory.ModularForms.SiegelFunction.GeneralLinear
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Integral
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Products of conjugate values at `τ_D` when the class number is one

Let `K` be an imaginary quadratic field of discriminant `D` with class number one, and let
`τ_D = TauCeti.BinaryQuadraticForm.cmPoint D` be its CM point, a root of `X² + B X + C`. Then
`j(τ_D)` is a rational integer (`exists_intCast_eq_j_cmPoint_of_classNumber_eq_one`), so the field
`K(j(τ_D))` is `K`. Hence an algebraic integer lying in every subfield of `ℂ` containing `τ_D` and
`j(τ_D)` is the image of an algebraic integer of `K`
(`TauCeti.NumberField.exists_map_eq_of_classNumber_eq_one`).

By `finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`, the product
`∏_M F^M(τ_D)` over the multiplication matrices `M ∈ periodMatrixGroup (-C) (-B)` modulo `N`, of the
values at `τ_D` of the conjugates `F^M` of a function `F` of level `N`, all assumed finite at
`τ_D`, lies in every such subfield. So, when the factors are algebraic integers, it is the image
of an algebraic integer of `K` (`TauCeti.NumberField.exists_map_eq_finprod_of_classNumber_eq_one`).
The argument needs neither the ray class field nor the identification of the multiplication
matrices with Artin symbols.

For the Siegel modular unit `g_{(0, 1/N)}^m`, with `m` a multiple of `12 N / gcd(6, N)`, the
conjugate by `M` is `g_{r/N}^m` for `r` the bottom row of `M`. So the product of the values
`g_{r/N}(τ_D)^m` over the multiplication matrices lies in every such subfield
(`TauCeti.NumberField.finprod_siegelFunction_pow_mem`), and is the image of an algebraic integer of
`K` when the class number is one
(`TauCeti.NumberField.exists_map_eq_finprod_siegelFunction_pow_of_classNumber_eq_one`). The image
of a nonzero algebraic integer of `K` has absolute value at least one, so it is not the `n`-th
power of a complex number of absolute value less than one
(`TauCeti.NumberField.one_le_norm_of_map_eq_pow`); this is how small products of Siegel values
exclude class number one.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Theorem 4.6.
-/

public section

open CongruenceSubgroup Module MulOpposite NumberField OnePoint QuadraticAlgebra
open Subgroup.CompactifiedQuotient TauCeti.BinaryQuadraticForm TauCeti.RiemannSurface
open scoped Matrix

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] (hK : finrank ℚ K = 2)
include hK

/-- **Descent to `𝓞 K` when the class number is one.** Let `K` be an imaginary quadratic field of
class number one, with CM point `τ_D`, and let `φ` be a complex embedding of `K`. An algebraic
integer `z ∈ ℂ` lying in every subfield of `ℂ` containing `τ_D` and `j(τ_D)` is the image under `φ`
of an algebraic integer of `K`, since `j(τ_D)` is a rational integer and `τ_D ∈ φ(K)`. -/
theorem exists_map_eq_of_classNumber_eq_one (h : classNumber K = 1) (φ : K →+* ℂ) {z : ℂ}
    (hz : ∀ k : Subfield ℂ,
      (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k →
        ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k → z ∈ k)
    (hint : IsIntegral ℤ z) : ∃ x : 𝓞 K, φ x = z := by
  obtain ⟨n, hn⟩ := exists_intCast_eq_j_cmPoint_of_classNumber_eq_one hK h
  obtain ⟨y₀, hy₀⟩ := (exists_map_ringOfIntegers_eq_iff hK (IsTotallyComplex.discr_lt_zero hK) φ
    (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))).mpr ⟨1, 0, by simp⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp
    (hz φ.fieldRange ⟨(y₀ : K), hy₀⟩ (by rw [hn]; exact intCast_mem _ n))
  exact ⟨⟨y, (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp hint⟩, rfl⟩

/-- **Products of conjugate values at `τ_D` lie in `K` when the class number is one.** Let `K` be
an imaginary quadratic field of discriminant `D` and class number one, with CM point `τ_D`, a root
of `X² + B X + C`, and let `φ` be a complex embedding of `K`. Let `F ∈ F_N` be such that each
conjugate `F^M` by a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` is finite at `τ_D`,
with algebraic integer values `v M = F^M(τ_D)`. Then `∏_M v M` is the image under `φ` of an
algebraic integer of `K`. -/
theorem exists_map_eq_finprod_of_classNumber_eq_one (h : classNumber K = 1) (φ : K →+* ℂ)
    {N : ℕ} [NeZero N] {F : modularFunctionField N}
    {v : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod N) → ℂ}
    (hv : ∀ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod N),
      (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
          v M)
    (hint : ∀ M, IsIntegral ℤ (v M)) :
    ∃ x : 𝓞 K, φ x = ∏ᶠ M, v M :=
  exists_map_eq_of_classNumber_eq_one hK h φ
    (fun _ hτk hjk ↦ finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
      (cmPoint_quadratic _ (discr_emod_four_eq_zero_or_one K)) hτk hjk hv)
    (finprod_induction _ isIntegral_one (fun _ _ ↦ IsIntegral.mul) hint)

/-- **Powers of images of algebraic integers.** Let `K` be an imaginary quadratic field, `φ` a
complex embedding and `n ≠ 0`. If the image of an algebraic integer of `K` is `z ^ n` with
`z ≠ 0`, then `1 ≤ ‖z‖`, since a nonzero algebraic integer of `K` has image of absolute value at
least one. -/
theorem one_le_norm_of_map_eq_pow {φ : K →+* ℂ} {x : 𝓞 K} {z : ℂ} {n : ℕ} (hx : φ x = z ^ n)
    (hz : z ≠ 0) (hn : n ≠ 0) : 1 ≤ ‖z‖ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hz (by simp [← hx])
  have h1 := one_le_norm_of_card_infinitePlace_eq_one (by
    have := IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace K
    omega) φ hx0
  rw [hx, norm_pow] at h1
  by_contra! hz1
  exact h1.not_gt (pow_lt_one₀ (norm_nonneg _) hz1 hn)

/-! ### Products of conjugate Siegel values -/

open TauCeti.ModularForm in
/-- **Products of conjugate Siegel values at `τ_D`.** Let `K` be an imaginary quadratic field with
CM point `τ_D`, a root of `X² + B X + C`, and let `m` be a multiple of `12 N / gcd(6, N)`. The
product over the multiplication matrices `M ∈ periodMatrixGroup (-C) (-B)` modulo `N` of
`g_{r/N}(τ_D)^m`, where `r` is the bottom row of `M` with entries in `[0, N)`, lies in every
subfield of `ℂ` containing `τ_D` and `j(τ_D)`. Its factors are the values at `τ_D` of the
conjugates of the Siegel modular unit `g_{(0, 1/N)}^m`. -/
theorem finprod_siegelFunction_pow_mem {N m : ℕ}
    (hm : ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m) {k : Subfield ℂ}
    (hτk : (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k) :
    ∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod N),
      siegelFunction (fun j ↦
          ((((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j).val : ℝ) / N)
        (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ m ∈ k := by
  rcases le_or_gt N 1 with hN | hN
  · -- At levels `0` and `1` every vector `r / N` is `0`, and `g_0 = 0`.
    refine finprod_induction (· ∈ k) k.one_mem (fun _ _ ↦ k.mul_mem) fun M ↦ ?_
    have h0 : (fun j ↦ ((((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j).val :
        ℝ) / N) = 0 := by
      funext j
      rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl
      · simp
      · simp [Subsingleton.elim (_ : ZMod 1) 0]
    rw [h0, siegelFunction_zero]
    exact pow_mem (zero_mem k) m
  have : NeZero N := ⟨by omega⟩
  -- `g_{(0, 1/N)}^m` is a Siegel modular unit of level `N`.
  have hm' : ∀ i ∈ (Finset.univ : Finset Unit), ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣
      (fun _ ↦ (m : ℤ)) i := fun _ _ ↦ hm
  have hsd : IsSiegelUnitData N Finset.univ (fun _ : Unit ↦ ![0, 1]) fun _ ↦ (m : ℤ) :=
    (isSiegelUnitData_iff_of_forall_dvd hm').mpr fun _ _ h ↦ by
      have := Int.eq_one_of_dvd_one (by positivity) (h 1)
      omega
  -- Its conjugate by `M` is the unit with numerator the bottom row of `M`.
  have hb (M : GL (Fin 2) (ZMod N)) : ∀ i ∈ (Finset.univ : Finset Unit),
      (fun j ↦ ((((M : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j).val : ℤ) : ZMod N)) =
        (fun j ↦ (((fun _ : Unit ↦ ![(0 : ℤ), 1]) i j : ℤ) : ZMod N)) ᵥ*
          (M : Matrix (Fin 2) (Fin 2) (ZMod N)) := fun _ _ ↦ by
    funext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hval (M : GL (Fin 2) (ZMod N)) (τ : UpperHalfPlane) :=
    unop_modularFunctionFieldGLAction_siegelMeromorphicFunction_apply_ofQuotient hsd hm' M (hb M) τ
  exact finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    (cmPoint_quadratic _ (discr_emod_four_eq_zero_or_one K)) hτk hjk
    (F := ⟨_, siegelMeromorphicFunction_mem_modularFunctionField hm'⟩) (fun M ↦ by rw [hval]; simp)

open TauCeti.ModularForm in
/-- **Products of conjugate Siegel values at `τ_D` lie in `K` when the class number is one.** Let
`K` be an imaginary quadratic field of class number one, with CM point `τ_D`, a root of
`X² + B X + C`, let `φ` be a complex embedding of `K`, and let `m` be a multiple of
`12 N / gcd(6, N)`. The product over the multiplication matrices `M ∈ periodMatrixGroup (-C) (-B)`
modulo `N` of `g_{r/N}(τ_D)^m`, where `r` is the bottom row of `M` with entries in `[0, N)`, is
the image under `φ` of an algebraic integer of `K`. -/
theorem exists_map_eq_finprod_siegelFunction_pow_of_classNumber_eq_one {N m : ℕ}
    (hm : ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m) (h : classNumber K = 1) (φ : K →+* ℂ) :
    ∃ x : 𝓞 K, φ x =
      ∏ᶠ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
          ((-cmTraceCoeff (discr K) : ℤ) : ZMod N),
        siegelFunction (fun j ↦
            ((((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j).val : ℝ) / N)
          (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ^ m :=
  exists_map_eq_of_classNumber_eq_one hK h φ (fun _ hτk hjk ↦ finprod_siegelFunction_pow_mem hK hm
    hτk hjk) <| finprod_induction _ isIntegral_one (fun _ _ ↦ IsIntegral.mul) fun M ↦ by
      have hτ := cmPoint_quadratic (IsTotallyComplex.discr_lt_zero hK)
        (discr_emod_four_eq_zero_or_one K)
      simpa using (isIntegral_siegelFunction_div_of_quadratic (N := N) one_ne_zero
        (by simpa using hτ) fun j ↦
          ((((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j).val : ℤ)).pow m

end TauCeti.NumberField
