/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Data.Finsupp.Single
import TauCeti.Data.Int.Cast.Divisibility
import TauCeti.Data.Nat.GCD
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.RationalVector
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Siegel modular units on `X(N)`

Let `(aᵢ, mᵢ)` be a finite family of integral numerators `aᵢ ∈ ℤ²` and integral exponents `mᵢ`,
with no `aᵢ` in `N ℤ²`, satisfying the Kubert–Lang conditions of level `N`: `gcd(2, N) N` divides
`∑ mᵢ aᵢ₁²` and `∑ mᵢ aᵢ₂²`, `N` divides `∑ mᵢ aᵢ₁ aᵢ₂`, and `12` divides `gcd(12, N) ∑ mᵢ`. Then
the product `∏ g_{aᵢ/N}^{mᵢ}` of Siegel functions is invariant under `Γ(N)`
(`TauCeti.ModularForm.prod_siegelFunction_div_zpow_smul_of_mem_Gamma`). It is holomorphic and
nowhere zero on the upper half-plane, and after composition with any `γ ∈ SL(2, ℤ)` it is a
product of the same shape up to a root of unity, so it has at most exponential growth at every
cusp (`TauCeti.ModularForm.isBigO_siegelFunction_zpow`). Hence it is a nonzero meromorphic function
on the compactified modular curve `X(N)` (`TauCeti.ModularForm.siegelMeromorphicFunction`), a
modular unit of level `N`: its zeros and poles lie at the cusps.

The action of `γ ∈ SL(2, ℤ)` on the function field of `X(N)` sends the unit of `(aᵢ, mᵢ)` to a
twelfth root of unity times the unit of `(aᵢ γ, mᵢ)`, with the row vectors `aᵢ` multiplied on the
right by `γ`; the conditions are preserved by this substitution. The root of unity is a power
`ε ^ ∑ mᵢ`, so it disappears when `12` divides `∑ mᵢ`.

When every exponent is a multiple of `12 N / gcd(6, N)`, the Kubert–Lang conditions reduce to
asking that no numerator lie in `N ℤ²`, and the unit depends only on the numerators modulo `N`.

The conditions are linear in the exponents, so the units of a fixed family of numerators form a
group: adding the exponents multiplies the units, and negating them inverts the unit. Collecting
the exponents of equal numerators, every unit is `∏_r g_{r/N}^{m(r)}` for a finitely supported
`m : ℤ² →₀ ℤ`, and these families form a subgroup on which `m ↦ ∏_r g_{r/N}^{m(r)}` is a
homomorphism to the units of the function field of `X(N)`. Since `g_{a/M} = g_{k a/(M k)}`, the
pullback of a unit of level `M` to `X(M k)` is again a Siegel modular unit, and the conditions of
level `M k` are weaker than those of level `M`.

## Main declarations

* `TauCeti.ModularForm.IsSiegelUnitData`: the Kubert–Lang conditions of level `N` on `(aᵢ, mᵢ)`,
  preserved by `aᵢ ↦ aᵢ γ` (`TauCeti.ModularForm.isSiegelUnitData_vecMul_iff`) and, for `d` prime
  to `N`, by `aᵢ ↦ aᵢ diag(1, d)` (`TauCeti.ModularForm.isSiegelUnitData_diag_iff`).
* `TauCeti.ModularForm.siegelMeromorphicFunction`: the product `∏ g_{aᵢ/N}^{mᵢ}` as a meromorphic
  function on `X(N)`, under the Kubert–Lang conditions (and `0` otherwise).
* `TauCeti.ModularForm.siegelMeromorphicFunction_ofQuotient_mk`: its value at the orbit of `τ`.
* `TauCeti.ModularForm.siegelMeromorphicFunction_ne_zero_iff`: it is not the zero function
  exactly when the conditions hold.
* `TauCeti.ModularForm.exists_unop_modularFunctionAction_siegelMeromorphicFunction`: `γ` sends the
  unit of `(aᵢ, mᵢ)` to a twelfth root of unity times the unit of `(aᵢ γ, mᵢ)`;
  `TauCeti.ModularForm.unop_modularFunctionAction_siegelMeromorphicFunction_of_twelve_dvd`: when
  `12` divides `∑ mᵢ`, exactly to the unit of `(aᵢ γ, mᵢ)`.
* `TauCeti.ModularForm.isSiegelUnitData_iff_of_forall_dvd`,
  `TauCeti.ModularForm.siegelMeromorphicFunction_eq_of_intCast_eq`: for exponents divisible by
  `12 N / gcd(6, N)`, the conditions say only that no `aᵢ` lies in `N ℤ²`, and the unit depends
  only on the `aᵢ` modulo `N`.
* `TauCeti.ModularForm.siegelMeromorphicFunction_add`,
  `TauCeti.ModularForm.siegelMeromorphicFunction_zsmul`,
  `TauCeti.ModularForm.siegelMeromorphicFunction_neg`: adding the exponents multiplies the units,
  multiplying them by `k` raises the unit to the power `k`, and negating them inverts the unit.
* `TauCeti.ModularForm.siegelMeromorphicFunction_disjSum`: concatenating two families multiplies
  their units.
* `TauCeti.ModularForm.compactifiedQuotientComap_siegelMeromorphicFunction`: for `M ∣ N`, the
  pullback along `X(N) → X(M)` of the unit of `(aᵢ, mᵢ)` of level `M` is the unit of
  `((N / M) aᵢ, mᵢ)` of level `N`.
* `TauCeti.ModularForm.siegelUnitExponents`, `TauCeti.ModularForm.siegelUnitHom`: the subgroup
  of the finitely supported families `m : ℤ² →₀ ℤ` satisfying the Kubert–Lang conditions, and the
  homomorphism `m ↦ ∏_r g_{r/N}^{m(r)}` from it to the units of the function field of `X(N)`,
  whose range contains every unit of a family `(aᵢ, mᵢ)`
  (`TauCeti.ModularForm.coe_siegelUnitHom_ofAdd_sum_single`).

## References

* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1, and Chapter 3, §5.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
-/

public noncomputable section

open Asymptotics CongruenceSubgroup Filter Matrix MulOpposite UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace TauCeti.ModularForm

variable {N : ℕ} {ι : Type*} {s : Finset ι} {a : ι → Fin 2 → ℤ} {m : ι → ℤ}

/-! ### The product on the upper half-plane -/

/-- Right multiplication by `γ ∈ SL(2, ℤ)` keeps a numerator outside `N ℤ²`. -/
private theorem not_forall_dvd_vecMul {a : Fin 2 → ℤ} (ha : ¬ ∀ j, (N : ℤ) ∣ a j)
    (γ : SL(2, ℤ)) : ¬ ∀ j, (N : ℤ) ∣ (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) j :=
  fun h ↦ ha (dvd_of_forall_dvd_vecMul (by simp) h)

/-- The product `∏ g_{aᵢ/N}^{mᵢ}` is holomorphic on the upper half-plane. -/
private theorem mdifferentiable_prod_siegelFunction [NeZero N]
    (ha : ∀ i ∈ s, ¬ ∀ j, (N : ℤ) ∣ a i j) :
    MDiff fun τ : ℍ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr
    (f := fun z : ℂ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) z ^ m i)
    (DifferentiableOn.fun_finsetProd fun i hi ↦ (differentiableOn_siegelFunction _).zpow
      (.inl fun z hz ↦ siegelFunction_ne_zero
        (Int.fun_cast_div_natCast_ne_fun_cast (ha i hi)) hz)) fun z hz ↦ ?_
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- The product `∏ g_{aᵢ/N}^{mᵢ}` is `O(exp (c Im τ))` at `i∞` for some real `c`. -/
private theorem exists_isBigO_prod_siegelFunction [NeZero N]
    (ha : ∀ i ∈ s, ¬ ∀ j, (N : ℤ) ∣ a i j) :
    ∃ c : ℝ, (fun τ : ℍ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i)
      =O[atImInfty] fun τ ↦ Real.exp (c * τ.im) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using isBigO_refl (fun _ : ℍ ↦ (1 : ℝ)) atImInfty⟩
  | insert i s hi ih =>
    obtain ⟨c, hc⟩ := ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)
    refine ⟨-(Real.pi * m i * bernoulliFun 2 (Int.fract ((a i 0 : ℝ) / N))) + c,
      ((isBigO_siegelFunction_zpow (Int.fun_cast_div_natCast_ne_fun_cast
      (ha i (Finset.mem_insert_self i s))) (m i)).mul hc).congr (fun τ ↦ ?_) fun τ ↦ ?_⟩
    · rw [Finset.prod_insert hi]
    · rw [← Real.exp_add, add_mul]

/-- **The transformation law of the product.** For `γ ∈ SL(2, ℤ)` there is a twelfth root of
unity `ε` with `∏ g_{aᵢ/N}^{mᵢ}(γ τ) = ε ^ ∑ mᵢ ∏ g_{(aᵢ γ)/N}^{mᵢ}(τ)` for every `τ`, namely the
multiplier with `g_r(γ τ) = ε g_{r γ}(τ)` for every `r`. -/
private theorem exists_prod_siegelFunction_div_zpow_smul (γ : SL(2, ℤ)) :
    ∃ ε : ℂ, ε ^ 12 = 1 ∧ ∀ τ : ℍ,
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i =
        ε ^ (∑ i ∈ s, m i) * ∏ i ∈ s, siegelFunction
          (fun j ↦ ((a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) j : ℝ) / N) τ ^ m i := by
  obtain ⟨ε, hε12, hε⟩ := exists_siegelFunction_smul_eq_mul γ
  have hε₀ : ε ≠ 0 := by rintro rfl; norm_num at hε12
  refine ⟨ε, hε12, fun τ ↦ ?_⟩
  simp_rw [hε, vecMul_div_eq_intCast_vecMul_div, mul_zpow, Finset.prod_mul_distrib]
  rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit s (IsUnit.mk0 ε hε₀)]

/-! ### The Kubert–Lang conditions under `SL(2, ℤ)` -/

/-- The sums `∑ mᵢ aᵢⱼ aᵢₖ` after the substitution `aᵢ ↦ aᵢ γ`. -/
private theorem sum_mul_vecMul_mul_vecMul (γ : Matrix (Fin 2) (Fin 2) ℤ) (j k : Fin 2) :
    ∑ i ∈ s, m i * ((a i ᵥ* γ) j * (a i ᵥ* γ) k) =
      γ 0 j * γ 0 k * ∑ i ∈ s, m i * a i 0 ^ 2 +
        (γ 0 j * γ 1 k + γ 1 j * γ 0 k) * ∑ i ∈ s, m i * (a i 0 * a i 1) +
          γ 1 j * γ 1 k * ∑ i ∈ s, m i * a i 1 ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- The divisibility of `∑ mᵢ (aᵢ γ)ⱼ²` by `gcd(2, N) N`. -/
private theorem dvd_sum_mul_vecMul_sq (γ : Matrix (Fin 2) (Fin 2) ℤ)
    (h₀ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 0 ^ 2)
    (h₁ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 1 ^ 2)
    (h₀₁ : (N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)) (j : Fin 2) :
    ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * (a i ᵥ* γ) j ^ 2 := by
  have h2 : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ 2 * N := by
    exact_mod_cast Nat.mul_dvd_mul_right (Nat.gcd_dvd_left 2 N) N
  have h := sum_mul_vecMul_mul_vecMul (s := s) (m := m) (a := a) γ j j
  simp only [← sq] at h
  rw [h, show γ 0 j * γ 1 j + γ 1 j * γ 0 j = 2 * (γ 0 j * γ 1 j) by ring]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_right h₀ _) ?_) (dvd_mul_of_dvd_right h₁ _)
  obtain ⟨t, ht⟩ := h₀₁
  rw [ht]
  exact (h2.mul_right (γ 0 j * γ 1 j * t)).trans (dvd_of_eq (by ring))

/-- The divisibility of `∑ mᵢ (aᵢ γ)₁ (aᵢ γ)₂` by `N`. -/
private theorem dvd_sum_mul_vecMul_mul_vecMul (γ : Matrix (Fin 2) (Fin 2) ℤ)
    (h₀ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 0 ^ 2)
    (h₁ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 1 ^ 2)
    (h₀₁ : (N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)) :
    (N : ℤ) ∣ ∑ i ∈ s, m i * ((a i ᵥ* γ) 0 * (a i ᵥ* γ) 1) := by
  have hN : (N : ℤ) ∣ ((Nat.gcd 2 N * N : ℕ) : ℤ) := by
    exact_mod_cast Nat.dvd_mul_left N _
  rw [sum_mul_vecMul_mul_vecMul]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hN.trans h₀) _) (dvd_mul_of_dvd_right h₀₁ _))
    (dvd_mul_of_dvd_right (hN.trans h₁) _)

/-! ### The modular unit on `X(N)` -/

/-- **The Kubert–Lang conditions** of level `N` on a family `(aᵢ, mᵢ)` of numerators
`aᵢ ∈ ℤ²` and exponents `mᵢ ∈ ℤ`, indexed by `s`: no `aᵢ` lies in `N ℤ²` (so the parameters
`aᵢ / N` are not in `ℤ²`), `gcd(2, N) N` divides `∑ mᵢ aᵢ₁²` and `∑ mᵢ aᵢ₂²`, `N` divides
`∑ mᵢ aᵢ₁ aᵢ₂`, and `12` divides `gcd(12, N) ∑ mᵢ`. Under these conditions `∏ g_{aᵢ/N}^{mᵢ}` is a
modular unit of level `N` (`TauCeti.ModularForm.siegelMeromorphicFunction`). -/
structure IsSiegelUnitData (N : ℕ) (s : Finset ι) (a : ι → Fin 2 → ℤ) (m : ι → ℤ) : Prop where
  /-- No numerator `aᵢ` lies in `N ℤ²`. -/
  not_dvd : ∀ i ∈ s, ¬ ∀ j, (N : ℤ) ∣ a i j
  /-- `gcd(2, N) N` divides `∑ mᵢ aᵢ₁²`. -/
  dvd_sum_sq₀ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 0 ^ 2
  /-- `gcd(2, N) N` divides `∑ mᵢ aᵢ₂²`. -/
  dvd_sum_sq₁ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i 1 ^ 2
  /-- `N` divides `∑ mᵢ aᵢ₁ aᵢ₂`. -/
  dvd_sum_mul : (N : ℤ) ∣ ∑ i ∈ s, m i * (a i 0 * a i 1)
  /-- `12` divides `gcd(12, N) ∑ mᵢ`. -/
  twelve_dvd : (12 : ℤ) ∣ Nat.gcd 12 N * ∑ i ∈ s, m i

/-- The Kubert–Lang conditions are preserved by the substitution `aᵢ ↦ aᵢ γ`, `γ ∈ SL(2, ℤ)`. -/
theorem IsSiegelUnitData.vecMul (h : IsSiegelUnitData N s a m) (γ : SL(2, ℤ)) :
    IsSiegelUnitData N s (fun i ↦ a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) m :=
  ⟨fun i hi ↦ not_forall_dvd_vecMul (h.not_dvd i hi) γ,
    dvd_sum_mul_vecMul_sq _ h.dvd_sum_sq₀ h.dvd_sum_sq₁ h.dvd_sum_mul 0,
    dvd_sum_mul_vecMul_sq _ h.dvd_sum_sq₀ h.dvd_sum_sq₁ h.dvd_sum_mul 1,
    dvd_sum_mul_vecMul_mul_vecMul _ h.dvd_sum_sq₀ h.dvd_sum_sq₁ h.dvd_sum_mul, h.twelve_dvd⟩

/-- The family `(aᵢ γ, mᵢ)` satisfies the Kubert–Lang conditions exactly when `(aᵢ, mᵢ)` does,
since `γ⁻¹` carries it back. -/
theorem isSiegelUnitData_vecMul_iff (γ : SL(2, ℤ)) :
    IsSiegelUnitData N s (fun i ↦ a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) m ↔
      IsSiegelUnitData N s a m :=
  ⟨fun h ↦ by
    have hinv : (fun i ↦ (a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ*
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) = a :=
      funext fun i ↦ ((SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv γ (a i) _).mp rfl).symm
    simpa only [hinv] using h.vecMul γ⁻¹, fun h ↦ h.vecMul γ⟩

/-- For `d` prime to `N`, the family `((aᵢ₁, d aᵢ₂), mᵢ)`, whose numerators are the row vectors
`aᵢ diag(1, d)`, satisfies the Kubert–Lang conditions exactly when `(aᵢ, mᵢ)` does. -/
theorem isSiegelUnitData_diag_iff {d : ℤ} (hd : IsCoprime d N) :
    IsSiegelUnitData N s (fun i ↦ ![a i 0, d * a i 1]) m ↔ IsSiegelUnitData N s a m := by
  -- `d` is also prime to `gcd(2, N) N`, which has the same prime factors as `N`.
  have hG : IsCoprime (((Nat.gcd 2 N * N : ℕ) : ℤ)) (d ^ 2) := by
    refine IsCoprime.pow_right (IsCoprime.symm ?_)
    push_cast
    exact (hd.of_isCoprime_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_right 2 N)).mul_right hd
  have hn (i : ι) : (∀ j, (N : ℤ) ∣ ![a i 0, d * a i 1] j) ↔ ∀ j, (N : ℤ) ∣ a i j := by
    simp [Fin.forall_fin_two, hd.symm.dvd_mul_left_iff]
  have h₁ : ∑ i ∈ s, m i * ![a i 0, d * a i 1] 1 ^ 2 = d ^ 2 * ∑ i ∈ s, m i * a i 1 ^ 2 := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h₀₁ : ∑ i ∈ s, m i * (![a i 0, d * a i 1] 0 * ![a i 0, d * a i 1] 1) =
      d * ∑ i ∈ s, m i * (a i 0 * a i 1) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  constructor <;> rintro ⟨hnd, hs₀, hs₁, hm, ht⟩
  · exact ⟨fun i hi ↦ (hn i).not.mp (hnd i hi), by simpa using hs₀,
      hG.dvd_mul_left_iff.mp (h₁ ▸ hs₁), hd.symm.dvd_mul_left_iff.mp (h₀₁ ▸ hm), ht⟩
  · exact ⟨fun i hi ↦ (hn i).not.mpr (hnd i hi), by simpa using hs₀,
      h₁ ▸ dvd_mul_of_dvd_right hs₁ _, h₀₁ ▸ dvd_mul_of_dvd_right hm _, ht⟩

/-! ### The Kubert–Lang conditions under products, powers and changes of level -/

/-- The empty family satisfies the Kubert–Lang conditions for any numerators and exponents. -/
@[simp]
theorem isSiegelUnitData_empty : IsSiegelUnitData N ∅ a m :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- With no exponents, the Kubert–Lang conditions reduce to the numerators lying outside
`N ℤ²`. -/
@[simp]
theorem isSiegelUnitData_zero_iff :
    IsSiegelUnitData N s a 0 ↔ ∀ i ∈ s, ¬ ∀ j, (N : ℤ) ∣ a i j :=
  ⟨IsSiegelUnitData.not_dvd, fun h ↦ ⟨h, by simp, by simp, by simp, by simp⟩⟩

/-- The Kubert–Lang conditions are linear in the exponents: they hold for `mᵢ + m'ᵢ` when they
hold for `mᵢ` and for `m'ᵢ`. -/
theorem IsSiegelUnitData.add {m' : ι → ℤ} (h : IsSiegelUnitData N s a m)
    (h' : IsSiegelUnitData N s a m') : IsSiegelUnitData N s a (m + m') := by
  refine ⟨h.not_dvd, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  exacts [dvd_add h.dvd_sum_sq₀ h'.dvd_sum_sq₀, dvd_add h.dvd_sum_sq₁ h'.dvd_sum_sq₁,
    dvd_add h.dvd_sum_mul h'.dvd_sum_mul, dvd_add h.twelve_dvd h'.twelve_dvd]

/-- The Kubert–Lang conditions for `mᵢ` give those for the multiples `k mᵢ`, `k ∈ ℤ`. -/
theorem IsSiegelUnitData.zsmul (h : IsSiegelUnitData N s a m) (k : ℤ) :
    IsSiegelUnitData N s a (k • m) := by
  refine ⟨h.not_dvd, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ k]
  exacts [dvd_mul_of_dvd_right h.dvd_sum_sq₀ k, dvd_mul_of_dvd_right h.dvd_sum_sq₁ k,
    dvd_mul_of_dvd_right h.dvd_sum_mul k, dvd_mul_of_dvd_right h.twelve_dvd k]

/-- The Kubert–Lang conditions for `-mᵢ` are those for `mᵢ`. -/
@[simp]
theorem isSiegelUnitData_neg_iff : IsSiegelUnitData N s a (-m) ↔ IsSiegelUnitData N s a m :=
  ⟨fun h ↦ by simpa using h.zsmul (-1), fun h ↦ by simpa using h.zsmul (-1)⟩

/-- **Concatenation of families.** The Kubert–Lang conditions for `(aᵢ, mᵢ)` and `(bₖ, nₖ)` give
those for the family indexed by the disjoint union, whose product is the product of the two. -/
theorem IsSiegelUnitData.disjSum {κ : Type*} {t : Finset κ} {b : κ → Fin 2 → ℤ} {n : κ → ℤ}
    (h : IsSiegelUnitData N s a m) (h' : IsSiegelUnitData N t b n) :
    IsSiegelUnitData N (s.disjSum t) (Sum.elim a b) (Sum.elim m n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | k) hi
    exacts [h.not_dvd i (Finset.inl_mem_disjSum.mp hi),
      h'.not_dvd k (Finset.inr_mem_disjSum.mp hi)]
  all_goals simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, mul_add]
  exacts [dvd_add h.dvd_sum_sq₀ h'.dvd_sum_sq₀, dvd_add h.dvd_sum_sq₁ h'.dvd_sum_sq₁,
    dvd_add h.dvd_sum_mul h'.dvd_sum_mul, dvd_add h.twelve_dvd h'.twelve_dvd]

/-- Given the Kubert–Lang conditions for `(aᵢ, mᵢ)`, those for its concatenation with
`(bₖ, nₖ)` are those for `(bₖ, nₖ)`. -/
theorem IsSiegelUnitData.disjSum_iff {κ : Type*} {t : Finset κ} {b : κ → Fin 2 → ℤ}
    {n : κ → ℤ} (h : IsSiegelUnitData N s a m) :
    IsSiegelUnitData N (s.disjSum t) (Sum.elim a b) (Sum.elim m n) ↔ IsSiegelUnitData N t b n := by
  refine ⟨fun h' ↦ ⟨fun k hk ↦ h'.not_dvd (.inr k) (Finset.inr_mem_disjSum.mpr hk), ?_, ?_, ?_,
    ?_⟩, h.disjSum⟩
  · exact (dvd_add_right h.dvd_sum_sq₀).mp (by
      simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] using h'.dvd_sum_sq₀)
  · exact (dvd_add_right h.dvd_sum_sq₁).mp (by
      simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] using h'.dvd_sum_sq₁)
  · exact (dvd_add_right h.dvd_sum_mul).mp (by
      simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] using h'.dvd_sum_mul)
  · exact (dvd_add_right h.twelve_dvd).mp (by
      simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, mul_add] using h'.twelve_dvd)

/-- **Indices with exponent zero do not matter.** Enlarging the index set `s` to `t` by indices
whose exponent is `0` and whose numerator lies outside `N ℤ²` does not change the Kubert–Lang
conditions. -/
theorem isSiegelUnitData_iff_of_subset {t : Finset ι} (hst : s ⊆ t)
    (hm : ∀ i ∈ t, i ∉ s → m i = 0) (ha : ∀ i ∈ t, i ∉ s → ¬ ∀ j, (N : ℤ) ∣ a i j) :
    IsSiegelUnitData N s a m ↔ IsSiegelUnitData N t a m := by
  have hsum (f : ι → ℤ) : ∑ i ∈ s, m i * f i = ∑ i ∈ t, m i * f i :=
    Finset.sum_subset hst fun i hit his ↦ by rw [hm i hit his, zero_mul]
  have hsum' : ∑ i ∈ s, m i = ∑ i ∈ t, m i := Finset.sum_subset hst fun i hit his ↦ hm i hit his
  refine ⟨fun h ↦ ⟨fun i hit ↦ ?_, ?_, ?_, ?_, ?_⟩,
    fun h ↦ ⟨fun i hi ↦ h.not_dvd i (hst hi), ?_, ?_, ?_, ?_⟩⟩
  · by_cases his : i ∈ s
    exacts [h.not_dvd i his, ha i hit his]
  · exact hsum (fun i ↦ a i 0 ^ 2) ▸ h.dvd_sum_sq₀
  · exact hsum (fun i ↦ a i 1 ^ 2) ▸ h.dvd_sum_sq₁
  · exact hsum (fun i ↦ a i 0 * a i 1) ▸ h.dvd_sum_mul
  · exact hsum' ▸ h.twelve_dvd
  · exact (hsum fun i ↦ a i 0 ^ 2) ▸ h.dvd_sum_sq₀
  · exact (hsum fun i ↦ a i 1 ^ 2) ▸ h.dvd_sum_sq₁
  · exact (hsum fun i ↦ a i 0 * a i 1) ▸ h.dvd_sum_mul
  · exact hsum' ▸ h.twelve_dvd

/-- **The Kubert–Lang conditions under a change of level.** A family of level `M` is a family of
level `M k` after multiplying its numerators by `k ≠ 0`: the parameters `aᵢ / M = k aᵢ / (M k)`
do not change, and the conditions of level `M k` are weaker. -/
theorem IsSiegelUnitData.natCast_smul {M k : ℕ} (hk : k ≠ 0) (h : IsSiegelUnitData M s a m) :
    IsSiegelUnitData (M * k) s (fun i ↦ (k : ℤ) • a i) m := by
  have hk' : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hgcd : ((Nat.gcd 2 (M * k) * (M * k) : ℕ) : ℤ) ∣
      (k : ℤ) ^ 2 * ((Nat.gcd 2 M * M : ℕ) : ℤ) := by
    exact_mod_cast Nat.gcd_mul_mul_dvd_sq_mul 2 M k
  refine ⟨fun i hi hdvd ↦ h.not_dvd i hi fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have := hdvd j
    rwa [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_comm (k : ℤ), mul_dvd_mul_iff_right hk']
      at this
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm _ ((k : ℤ) ^ 2), ← Finset.mul_sum]
    exact hgcd.trans (mul_dvd_mul_left _ h.dvd_sum_sq₀)
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm _ ((k : ℤ) ^ 2), ← Finset.mul_sum]
    exact hgcd.trans (mul_dvd_mul_left _ h.dvd_sum_sq₁)
  · have hsum : ∑ i ∈ s, m i * ((k : ℤ) • a i 0 * ((k : ℤ) • a i 1)) =
        k * (k * ∑ i ∈ s, m i * (a i 0 * a i 1)) := by
      simp only [Finset.mul_sum, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Pi.smul_apply, hsum, Nat.cast_mul, mul_comm (M : ℤ)]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h.dvd_sum_mul _)
  · obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_gcd_mul_right_right 12 M k)
    rw [hc, mul_comm _ c, mul_assoc]
    exact dvd_mul_of_dvd_right h.twelve_dvd _

/-- **The Kubert–Lang conditions for exponents divisible by `12 N / gcd(6, N)`.** When every
exponent `mᵢ` is a multiple of `12 N / gcd(6, N) = 2 N (6 / gcd(6, N))`, which `gcd(2, N) N`, `N`
and `12` all divide, the quadratic and degree conditions hold automatically, and the family
satisfies the Kubert–Lang conditions exactly when no numerator `aᵢ` lies in `N ℤ²`. -/
theorem isSiegelUnitData_iff_of_forall_dvd
    (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i) :
    IsSiegelUnitData N s a m ↔ ∀ i ∈ s, ¬ ∀ j, (N : ℤ) ∣ a i j := by
  refine ⟨IsSiegelUnitData.not_dvd, fun ha ↦ ?_⟩
  have h2N : 12 * N / Nat.gcd 6 N = 2 * N * (6 / Nat.gcd 6 N) := by
    rw [show 12 * N = 2 * N * 6 by ring, Nat.mul_div_assoc _ (Nat.gcd_dvd_left 6 N)]
  have hdvd {c : ℕ} (hc : c ∣ 12 * N / Nat.gcd 6 N) (f : ι → ℤ) :
      (c : ℤ) ∣ ∑ i ∈ s, m i * f i :=
    Finset.dvd_sum fun i hi ↦ ((Int.natCast_dvd_natCast.mpr hc).trans (hm i hi)).mul_right _
  have hsq : Nat.gcd 2 N * N ∣ 12 * N / Nat.gcd 6 N :=
    h2N ▸ (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left 2 N) N).trans (dvd_mul_right _ _)
  refine ⟨ha, hdvd hsq _, hdvd hsq _, hdvd (h2N ▸ (dvd_mul_left N 2).mul_right _) _,
    dvd_mul_of_dvd_right ?_ _⟩
  have h12 := hdvd (Nat.mul_div_assoc 12 (Nat.gcd_dvd_right 6 N) ▸ dvd_mul_right 12 _) fun _ ↦ 1
  simp only [mul_one] at h12
  exact_mod_cast h12

/-! ### The exponent group of level `N` -/

/-- For a family indexed by points of `ℤ²`, the Kubert–Lang conditions on its support are those
on any finite superset avoiding `N ℤ²`. -/
private theorem isSiegelUnitData_support_iff {m : (Fin 2 → ℤ) →₀ ℤ} {u : Finset (Fin 2 → ℤ)}
    (hu : m.support ⊆ u) (ha : ∀ r ∈ u, ¬ ∀ j, (N : ℤ) ∣ id r j) :
    IsSiegelUnitData N m.support id m ↔ IsSiegelUnitData N u id m :=
  isSiegelUnitData_iff_of_subset hu (fun _ _ hr ↦ Finsupp.notMem_support_iff.mp hr)
    fun r hr _ ↦ ha r hr

/-- The union of the supports of two families satisfying the Kubert–Lang conditions avoids
`N ℤ²`. -/
private theorem forall_mem_union_support_not_dvd [DecidableEq (Fin 2 → ℤ)]
    {m m' : (Fin 2 → ℤ) →₀ ℤ} (hm : IsSiegelUnitData N m.support id m)
    (hm' : IsSiegelUnitData N m'.support id m') :
    ∀ r ∈ m.support ∪ m'.support, ¬ ∀ j, (N : ℤ) ∣ id r j := by
  simp only [Finset.mem_union]
  rintro r (hr | hr)
  exacts [hm.not_dvd r hr, hm'.not_dvd r hr]

variable (N) in
/-- **The exponent group of the Siegel modular units of level `N`**: the finitely supported
families `m : ℤ² →₀ ℤ` whose support avoids `N ℤ²` and which satisfy the Kubert–Lang conditions
of level `N` with the points `r` of their support as numerators, so that `∏_r g_{r/N}^{m(r)}` is a
modular unit of level `N` (`TauCeti.ModularForm.siegelUnitHom`). The conditions are linear in
`m`, so these families form a subgroup. -/
def siegelUnitExponents : AddSubgroup ((Fin 2 → ℤ) →₀ ℤ) where
  carrier := {m | IsSiegelUnitData N m.support id m}
  zero_mem' := isSiegelUnitData_zero_iff.mpr (by simp)
  add_mem' {m m'} hm hm' := by
    classical
    have ha := forall_mem_union_support_not_dvd hm hm'
    have h := ((isSiegelUnitData_support_iff Finset.subset_union_left ha).mp hm).add
      ((isSiegelUnitData_support_iff Finset.subset_union_right ha).mp hm')
    rw [← FunLike.coe_add] at h
    exact (isSiegelUnitData_support_iff Finsupp.support_add ha).mpr h
  neg_mem' {m} hm := by
    rw [Set.mem_ofPred_eq, Finsupp.support_neg, FunLike.coe_neg, isSiegelUnitData_neg_iff]
    exact hm

/-- A family `m : ℤ² →₀ ℤ` lies in the exponent group of level `N` exactly when it satisfies the
Kubert–Lang conditions of level `N` on its support, with the points of the support as
numerators. -/
@[simp]
theorem mem_siegelUnitExponents {m : (Fin 2 → ℤ) →₀ ℤ} :
    m ∈ siegelUnitExponents N ↔ IsSiegelUnitData N m.support id m :=
  Iff.rfl

/-- **Collecting equal numerators.** If `(aᵢ, mᵢ)` satisfies the Kubert–Lang conditions of level
`N`, then the family `∑ᵢ mᵢ [aᵢ] : ℤ² →₀ ℤ`, which adds up the exponents of equal numerators, lies
in the exponent group of level `N`. -/
theorem sum_single_mem_siegelUnitExponents (h : IsSiegelUnitData N s a m) :
    ∑ i ∈ s, Finsupp.single (a i) (m i) ∈ siegelUnitExponents N := by
  classical
  have hsum (f : (Fin 2 → ℤ) → ℤ) : ∑ r ∈ (∑ i ∈ s, Finsupp.single (a i) (m i)).support,
      (∑ i ∈ s, Finsupp.single (a i) (m i)) r * f r = ∑ i ∈ s, m i * f (a i) :=
    Finsupp.sum_finsetSum_single_index (g := fun r e ↦ e * f r) (fun _ ↦ zero_mul _)
      fun _ _ _ ↦ add_mul _ _ _
  refine ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.support_finsetSum_single_subset s a m hr)
    exact h.not_dvd i hi
  · simpa only [id, hsum fun r ↦ r 0 ^ 2] using h.dvd_sum_sq₀
  · simpa only [id, hsum fun r ↦ r 1 ^ 2] using h.dvd_sum_sq₁
  · simpa only [id, hsum fun r ↦ r 0 * r 1] using h.dvd_sum_mul
  · have h1 := hsum 1
    simp only [Pi.one_apply, mul_one] at h1
    rw [h1]
    exact h.twelve_dvd

/-- Every `SL(2, ℤ)`-translate of the product has at most exponential growth at `i∞`. -/
private theorem exists_isBigO_prod_siegelFunction_smul [NeZero N]
    (ha : ∀ i ∈ s, ¬ ∀ j, (N : ℤ) ∣ a i j) (γ : SL(2, ℤ)) :
    ∃ c : ℝ, (fun τ : ℍ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i)
      =O[atImInfty] fun τ ↦ Real.exp (c * τ.im) := by
  obtain ⟨ε, -, hε⟩ := exists_prod_siegelFunction_div_zpow_smul (N := N) (s := s) (a := a)
    (m := m) γ
  obtain ⟨c, hc⟩ := exists_isBigO_prod_siegelFunction (m := m)
    fun i hi ↦ not_forall_dvd_vecMul (ha i hi) γ
  exact ⟨c, (hc.const_mul_left (ε ^ ∑ i ∈ s, m i)).congr_left fun τ ↦ (hε τ).symm⟩

open Classical in
/-- **The Siegel modular unit** `∏ g_{aᵢ/N}^{mᵢ}` as a meromorphic function on `X(N)`. When no
`aᵢ` lies in `N ℤ²` and the family satisfies the Kubert–Lang conditions (`gcd(2, N) N` divides
`∑ mᵢ aᵢ₁²` and `∑ mᵢ aᵢ₂²`, `N` divides `∑ mᵢ aᵢ₁ aᵢ₂` and `12` divides `gcd(12, N) ∑ mᵢ`;
`TauCeti.ModularForm.IsSiegelUnitData`), its value at the orbit of `τ` is `∏ g_{aᵢ/N}(τ)^{mᵢ}`
(`TauCeti.ModularForm.siegelMeromorphicFunction_ofQuotient_mk`); otherwise it is `0`
(`TauCeti.ModularForm.siegelMeromorphicFunction_of_not`). -/
def siegelMeromorphicFunction (N : ℕ) [NeZero N] (s : Finset ι) (a : ι → Fin 2 → ℤ)
    (m : ι → ℤ) : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  if h : IsSiegelUnitData N s a m then
    (Gamma N).meromorphicFunctionOfInvariant
      (fun τ ↦ ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i)
      (mdifferentiable_prod_siegelFunction h.not_dvd)
      (fun _ hγ τ ↦ prod_siegelFunction_div_zpow_smul_of_mem_Gamma s a m h.dvd_sum_sq₀
        h.dvd_sum_sq₁ h.dvd_sum_mul h.twelve_dvd hγ τ)
      (exists_isBigO_prod_siegelFunction_smul h.not_dvd)
  else 0

variable [NeZero N]

/-- The value of the Siegel modular unit at the orbit of `τ` is `∏ g_{aᵢ/N}(τ)^{mᵢ}`. -/
@[simp]
theorem siegelMeromorphicFunction_ofQuotient_mk (h : IsSiegelUnitData N s a m) (τ : ℍ) :
    siegelMeromorphicFunction N s a m (ofQuotient (Quotient.mk _ τ)) =
      (∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i : ℂ) := by
  rw [siegelMeromorphicFunction, dite_eq_left_of_eq_true (eq_true h),
    Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk]

/-- The finite part of the Siegel modular unit at the orbit of `τ` is
`∏ g_{aᵢ/N}(τ)^{mᵢ}`. -/
@[simp]
theorem finitePart_siegelMeromorphicFunction_ofQuotient_mk (h : IsSiegelUnitData N s a m)
    (τ : ℍ) :
    (siegelMeromorphicFunction N s a m).finitePart (ofQuotient (Quotient.mk _ τ)) =
      ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i :=
  MeromorphicFunction.finitePart_of_eq_coe (siegelMeromorphicFunction_ofQuotient_mk h τ)

/-- Outside the Kubert–Lang conditions the Siegel modular unit is defined to be `0`. -/
theorem siegelMeromorphicFunction_of_not (h : ¬ IsSiegelUnitData N s a m) :
    siegelMeromorphicFunction N s a m = 0 := by
  rw [siegelMeromorphicFunction, dite_eq_right_of_eq_false (eq_false h)]

/-- **The Siegel modular unit is not zero**: its values on the open modular curve are products of
nonzero Siegel function values. -/
theorem siegelMeromorphicFunction_ne_zero (h : IsSiegelUnitData N s a m) :
    siegelMeromorphicFunction N s a m ≠ 0 := by
  intro h0
  have hτ := finitePart_siegelMeromorphicFunction_ofQuotient_mk h UpperHalfPlane.I
  rw [h0, MeromorphicFunction.finitePart_zero, Pi.zero_apply] at hτ
  refine (Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ <|
    siegelFunction_ne_zero (Int.fun_cast_div_natCast_ne_fun_cast (h.not_dvd i hi))
      UpperHalfPlane.I.im_pos) hτ.symm

/-- The Siegel modular unit is not zero exactly when the Kubert–Lang conditions hold. -/
theorem siegelMeromorphicFunction_ne_zero_iff :
    siegelMeromorphicFunction N s a m ≠ 0 ↔ IsSiegelUnitData N s a m :=
  ⟨fun h0 ↦ of_not_not fun h ↦ h0 (siegelMeromorphicFunction_of_not h),
    siegelMeromorphicFunction_ne_zero⟩

/-- The action of `γ ∈ SL(2, ℤ)` sends the unit of `(aᵢ, mᵢ)` to `ε ^ ∑ mᵢ` times the unit of
`(aᵢ γ, mᵢ)`, where `ε` is the twelfth root of unity with `g_r(γ τ) = ε g_{r γ}(τ)`. -/
private theorem exists_unop_modularFunctionAction_siegelMeromorphicFunction_eq_zpow_mul
    (γ : SL(2, ℤ)) :
    ∃ ε : ℂ, ε ^ 12 = 1 ∧ unop (modularFunctionAction N γ) (siegelMeromorphicFunction N s a m) =
      algebraMap ℂ _ (ε ^ ∑ i ∈ s, m i) *
        siegelMeromorphicFunction N s (fun i ↦ a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) m := by
  obtain ⟨ε, hε12, hprod⟩ := exists_prod_siegelFunction_div_zpow_smul (N := N) (s := s) (a := a)
    (m := m) γ
  refine ⟨ε, hε12, ?_⟩
  by_cases h : IsSiegelUnitData N s a m
  · refine meromorphicFunction_ext fun τ ↦ ?_
    rw [modularFunctionAction_apply_ofQuotient, siegelMeromorphicFunction_ofQuotient_mk h,
      MeromorphicFunction.mul_apply_of_eq_coe (congrFun (MeromorphicFunction.coe_algebraMap _) _)
      (siegelMeromorphicFunction_ofQuotient_mk (h.vecMul γ) τ), hprod τ]
  · rw [siegelMeromorphicFunction_of_not h,
      siegelMeromorphicFunction_of_not (mt (isSiegelUnitData_vecMul_iff γ).mp h), map_zero,
      mul_zero]

/-- **`SL(2, ℤ)` permutes the Siegel modular units up to roots of unity.** The action of
`γ ∈ SL(2, ℤ)` on the function field of `X(N)` sends the unit of `(aᵢ, mᵢ)` to a twelfth root of
unity times the unit of `(aᵢ γ, mᵢ)`. The family `(aᵢ γ, mᵢ)` satisfies the Kubert–Lang
conditions exactly when `(aᵢ, mᵢ)` does (`TauCeti.ModularForm.isSiegelUnitData_vecMul_iff`), so
no hypothesis is needed: otherwise both sides are `0`. -/
theorem exists_unop_modularFunctionAction_siegelMeromorphicFunction (γ : SL(2, ℤ)) :
    ∃ ζ : ℂ, ζ ^ 12 = 1 ∧ unop (modularFunctionAction N γ) (siegelMeromorphicFunction N s a m) =
      algebraMap ℂ _ ζ *
        siegelMeromorphicFunction N s (fun i ↦ a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) m := by
  obtain ⟨ε, hε12, hε⟩ := exists_unop_modularFunctionAction_siegelMeromorphicFunction_eq_zpow_mul
    (N := N) (s := s) (a := a) (m := m) γ
  exact ⟨ε ^ ∑ i ∈ s, m i, by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
    zpow_natCast, hε12, _root_.one_zpow], hε⟩

/-- **`SL(2, ℤ)` permutes the Siegel modular units with exponent sum divisible by `12`.** When
`12` divides `∑ mᵢ`, the action of `γ ∈ SL(2, ℤ)` on the function field of `X(N)` sends the unit
of `(aᵢ, mᵢ)` exactly to the unit of `(aᵢ γ, mᵢ)`, with no root of unity. This applies for instance
when every exponent is a multiple of `12 N / gcd(6, N)`. -/
theorem unop_modularFunctionAction_siegelMeromorphicFunction_of_twelve_dvd
    (hm : (12 : ℤ) ∣ ∑ i ∈ s, m i) (γ : SL(2, ℤ)) :
    unop (modularFunctionAction N γ) (siegelMeromorphicFunction N s a m) =
      siegelMeromorphicFunction N s (fun i ↦ a i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) m := by
  obtain ⟨ε, hε12, hε⟩ := exists_unop_modularFunctionAction_siegelMeromorphicFunction_eq_zpow_mul
    (N := N) (s := s) (a := a) (m := m) γ
  obtain ⟨k, hk⟩ := hm
  rw [hε, hk, _root_.zpow_mul, zpow_ofNat, hε12, _root_.one_zpow, map_one, one_mul]

/-! ### Products, powers and changes of level of Siegel modular units -/

/-- Under the Kubert–Lang conditions the factors of the product are nonzero. -/
private theorem siegelFunction_div_ne_zero (h : IsSiegelUnitData N s a m) {i : ι} (hi : i ∈ s)
    (τ : ℍ) : siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ≠ 0 :=
  siegelFunction_ne_zero (Int.fun_cast_div_natCast_ne_fun_cast (h.not_dvd i hi)) τ.im_pos

/-- Under the Kubert–Lang conditions the product `∏ g_{aᵢ/N}(τ)^{mᵢ}` is nonzero. -/
private theorem prod_siegelFunction_div_zpow_ne_zero (h : IsSiegelUnitData N s a m) (τ : ℍ) :
    ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hi ↦ zpow_ne_zero _ (siegelFunction_div_ne_zero h hi τ)

/-- The Siegel modular unit of the empty family is `1`, for any numerators and exponents. -/
@[simp]
theorem siegelMeromorphicFunction_empty : siegelMeromorphicFunction N ∅ a m = 1 :=
  meromorphicFunction_ext fun τ ↦ by
    rw [siegelMeromorphicFunction_ofQuotient_mk isSiegelUnitData_empty,
      MeromorphicFunction.coe_one]
    simp

/-- With no exponents the Siegel modular unit is `1`. -/
theorem siegelMeromorphicFunction_zero (h : ∀ i ∈ s, ¬ ∀ j, (N : ℤ) ∣ a i j) :
    siegelMeromorphicFunction N s a 0 = 1 :=
  meromorphicFunction_ext fun τ ↦ by
    rw [siegelMeromorphicFunction_ofQuotient_mk (isSiegelUnitData_zero_iff.mpr h),
      MeromorphicFunction.coe_one]
    simp

/-- **Products of Siegel modular units.** Adding the exponents multiplies the units. Only the
conditions for `mᵢ` are needed: when those for `m'ᵢ` fail, so do those for `mᵢ + m'ᵢ`, and both
sides are `0`. -/
theorem siegelMeromorphicFunction_add {m' : ι → ℤ} (h : IsSiegelUnitData N s a m) :
    siegelMeromorphicFunction N s a (m + m') =
      siegelMeromorphicFunction N s a m * siegelMeromorphicFunction N s a m' := by
  by_cases h' : IsSiegelUnitData N s a m'
  · refine meromorphicFunction_ext fun τ ↦ ?_
    rw [siegelMeromorphicFunction_ofQuotient_mk (h.add h'),
      MeromorphicFunction.mul_apply_of_eq_coe (siegelMeromorphicFunction_ofQuotient_mk h τ)
        (siegelMeromorphicFunction_ofQuotient_mk h' τ), ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦
      zpow_add₀ (siegelFunction_div_ne_zero h hi τ) _ _)
  · have h'' : ¬ IsSiegelUnitData N s a (m + m') := fun h'' ↦ h' <| by
      simpa only [add_neg_cancel_comm] using h''.add (isSiegelUnitData_neg_iff.mpr h)
    rw [siegelMeromorphicFunction_of_not h'', siegelMeromorphicFunction_of_not h', mul_zero]

/-- **Powers of Siegel modular units.** Multiplying the exponents by `k ∈ ℤ` raises the unit to
the power `k`. -/
theorem siegelMeromorphicFunction_zsmul (h : IsSiegelUnitData N s a m) (k : ℤ) :
    siegelMeromorphicFunction N s a (k • m) = siegelMeromorphicFunction N s a m ^ k :=
  meromorphicFunction_ext fun τ ↦ by
    rw [siegelMeromorphicFunction_ofQuotient_mk (h.zsmul k),
      MeromorphicFunction.zpow_apply_of_eq_coe (siegelMeromorphicFunction_ofQuotient_mk h τ)
        (prod_siegelFunction_div_zpow_ne_zero h τ), ← Finset.prod_zpow]
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm k, _root_.zpow_mul]

/-- **Inverses of Siegel modular units.** Negating the exponents inverts the unit. Outside the
Kubert–Lang conditions both sides are `0`. -/
@[simp]
theorem siegelMeromorphicFunction_neg :
    siegelMeromorphicFunction N s a (-m) = (siegelMeromorphicFunction N s a m)⁻¹ := by
  by_cases h : IsSiegelUnitData N s a m
  · simpa using siegelMeromorphicFunction_zsmul h (-1)
  · rw [siegelMeromorphicFunction_of_not h,
      siegelMeromorphicFunction_of_not (mt isSiegelUnitData_neg_iff.mp h), _root_.inv_zero]

/-- Subtracting the exponents divides the units. -/
theorem siegelMeromorphicFunction_sub {m' : ι → ℤ} (h : IsSiegelUnitData N s a m) :
    siegelMeromorphicFunction N s a (m - m') =
      siegelMeromorphicFunction N s a m / siegelMeromorphicFunction N s a m' := by
  rw [sub_eq_add_neg, siegelMeromorphicFunction_add h, siegelMeromorphicFunction_neg,
    div_eq_mul_inv]

/-- **Concatenation of Siegel modular units.** The unit of the family indexed by the disjoint
union of `s` and `t` is the product of the units of the two families. Only the conditions for
`(aᵢ, mᵢ)` are needed: when those for `(bₖ, nₖ)` fail, so do those for the concatenation, and both
sides are `0`. -/
theorem siegelMeromorphicFunction_disjSum {κ : Type*} {t : Finset κ} {b : κ → Fin 2 → ℤ}
    {n : κ → ℤ} (h : IsSiegelUnitData N s a m) :
    siegelMeromorphicFunction N (s.disjSum t) (Sum.elim a b) (Sum.elim m n) =
      siegelMeromorphicFunction N s a m * siegelMeromorphicFunction N t b n := by
  by_cases h' : IsSiegelUnitData N t b n
  · refine meromorphicFunction_ext fun τ ↦ ?_
    rw [siegelMeromorphicFunction_ofQuotient_mk (h.disjSum h'),
      MeromorphicFunction.mul_apply_of_eq_coe (siegelMeromorphicFunction_ofQuotient_mk h τ)
        (siegelMeromorphicFunction_ofQuotient_mk h' τ), Finset.prod_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [siegelMeromorphicFunction_of_not (mt h.disjSum_iff.mp h'),
      siegelMeromorphicFunction_of_not h', mul_zero]

/-- Enlarging the index set by indices whose exponent is `0` and whose numerator lies outside
`N ℤ²` does not change the Siegel modular unit. -/
theorem siegelMeromorphicFunction_eq_of_subset {t : Finset ι} (hst : s ⊆ t)
    (hm : ∀ i ∈ t, i ∉ s → m i = 0) (ha : ∀ i ∈ t, i ∉ s → ¬ ∀ j, (N : ℤ) ∣ a i j) :
    siegelMeromorphicFunction N s a m = siegelMeromorphicFunction N t a m := by
  by_cases h : IsSiegelUnitData N s a m
  · have h' := (isSiegelUnitData_iff_of_subset hst hm ha).mp h
    refine meromorphicFunction_ext fun τ ↦ ?_
    rw [siegelMeromorphicFunction_ofQuotient_mk h, siegelMeromorphicFunction_ofQuotient_mk h']
    exact congrArg _ (Finset.prod_subset hst fun i hit his ↦ by rw [hm i hit his, zpow_zero])
  · rw [siegelMeromorphicFunction_of_not h, siegelMeromorphicFunction_of_not
      (mt (isSiegelUnitData_iff_of_subset hst hm ha).mpr h)]

/-- Enlarging the support to a finite set avoiding `N ℤ²` does not change the Siegel unit. -/
private theorem siegelMeromorphicFunction_support_eq {m : (Fin 2 → ℤ) →₀ ℤ}
    {u : Finset (Fin 2 → ℤ)} (hu : m.support ⊆ u)
    (ha : ∀ r ∈ u, ¬ ∀ j, (N : ℤ) ∣ id r j) :
    siegelMeromorphicFunction N m.support id m = siegelMeromorphicFunction N u id m :=
  siegelMeromorphicFunction_eq_of_subset hu (fun _ _ hr ↦ Finsupp.notMem_support_iff.mp hr)
    fun r hr _ ↦ ha r hr

/-- **Siegel modular units under the level maps.** For `M ∣ N`, the pullback along
`X(N) → X(M)` of the unit `∏ g_{aᵢ/M}^{mᵢ}` of level `M` is the unit of level `N` with numerators
`(N / M) aᵢ`, since `(N / M) aᵢ / N = aᵢ / M`. -/
theorem compactifiedQuotientComap_siegelMeromorphicFunction {M : ℕ} [NeZero M] (hMN : M ∣ N)
    (h : IsSiegelUnitData M s a m) :
    Subgroup.compactifiedQuotientComap (Subgroup.map_mono (Gamma_le_Gamma_of_dvd hMN))
        (siegelMeromorphicFunction M s a m) =
      siegelMeromorphicFunction N s (fun i ↦ ((N / M : ℕ) : ℤ) • a i) m := by
  obtain ⟨k, rfl⟩ := hMN
  have hk : k ≠ 0 := right_ne_zero_of_mul (NeZero.ne (M * k))
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero (NeZero.ne M))]
  have h' := h.natCast_smul hk
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
    TauCeti.Setoid.map_of_le_mk, siegelMeromorphicFunction_ofQuotient_mk h,
    siegelMeromorphicFunction_ofQuotient_mk h']
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  congr 2
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- **Siegel modular units with exponents divisible by `12 N / gcd(6, N)` depend only on the
numerators modulo `N`.** If every exponent `mᵢ` is a multiple of `12 N / gcd(6, N)` and `aᵢ ≡ bᵢ`
modulo `N` for every `i ∈ s`, then the units of `(aᵢ, mᵢ)` and `(bᵢ, mᵢ)` agree. -/
theorem siegelMeromorphicFunction_eq_of_intCast_eq {b : ι → Fin 2 → ℤ}
    (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i)
    (hab : ∀ i ∈ s, ∀ j, (a i j : ZMod N) = b i j) :
    siegelMeromorphicFunction N s a m = siegelMeromorphicFunction N s b m := by
  have hiff : IsSiegelUnitData N s a m ↔ IsSiegelUnitData N s b m := by
    rw [isSiegelUnitData_iff_of_forall_dvd hm, isSiegelUnitData_iff_of_forall_dvd hm]
    refine forall₂_congr fun i hi ↦ not_congr (forall_congr' fun j ↦ ?_)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hab i hi j]
  by_cases h : IsSiegelUnitData N s a m
  · refine meromorphicFunction_ext fun τ ↦ ?_
    rw [siegelMeromorphicFunction_ofQuotient_mk h,
      siegelMeromorphicFunction_ofQuotient_mk (hiff.mp h)]
    refine congrArg _ (Finset.prod_congr rfl fun i hi ↦ ?_)
    obtain ⟨k, hk⟩ := hm i hi
    rw [hk, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast, zpow_natCast,
      siegelFunction_div_pow_eq_of_intCast_eq (hab i hi) τ]
  · rw [siegelMeromorphicFunction_of_not h, siegelMeromorphicFunction_of_not (hiff.not.mp h)]

/-! ### The group of Siegel modular units of level `N` -/

variable (N) in
/-- **The Siegel modular units of level `N`**, as a homomorphism from the exponent group
`TauCeti.ModularForm.siegelUnitExponents N` to the units of the function field of `X(N)`: the
family `m` goes to `∏_r g_{r/N}^{m(r)}` (`TauCeti.ModularForm.siegelUnitHom_ofAdd_ofQuotient_mk`).
Every Siegel modular unit `∏ᵢ g_{aᵢ/N}^{mᵢ}` is in its range
(`TauCeti.ModularForm.coe_siegelUnitHom_ofAdd_sum_single`). -/
def siegelUnitHom : Multiplicative (siegelUnitExponents N) →*
    (MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)ˣ where
  toFun m := Units.mk0 (siegelMeromorphicFunction N (m.toAdd : (Fin 2 → ℤ) →₀ ℤ).support id
    m.toAdd) (siegelMeromorphicFunction_ne_zero (mem_siegelUnitExponents.mp m.toAdd.property))
  map_one' := Units.ext <| by
    simpa only [Units.val_mk0, toAdd_one, ZeroMemClass.coe_zero, Finsupp.support_zero,
      FunLike.coe_zero, Units.val_one] using siegelMeromorphicFunction_zero (by simp)
  map_mul' m m' := Units.ext <| by
    classical
    have hm := mem_siegelUnitExponents.mp m.toAdd.property
    have hm' := mem_siegelUnitExponents.mp m'.toAdd.property
    have ha := forall_mem_union_support_not_dvd hm hm'
    simp only [Units.val_mk0, Units.val_mul, toAdd_mul, AddSubgroup.coe_add]
    rw [siegelMeromorphicFunction_support_eq Finsupp.support_add ha, FunLike.coe_add,
      siegelMeromorphicFunction_add
        ((isSiegelUnitData_support_iff Finset.subset_union_left ha).mp hm),
      ← siegelMeromorphicFunction_support_eq Finset.subset_union_left ha,
      ← siegelMeromorphicFunction_support_eq Finset.subset_union_right ha]

/-- The Siegel modular unit of the family `m` is `∏_{r ∈ supp m} g_{r/N}^{m(r)}`. -/
@[simp]
theorem coe_siegelUnitHom_ofAdd (m : siegelUnitExponents N) :
    (siegelUnitHom N (.ofAdd m) :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      siegelMeromorphicFunction N (m : (Fin 2 → ℤ) →₀ ℤ).support id m :=
  Units.val_mk0 (siegelMeromorphicFunction_ne_zero (mem_siegelUnitExponents.mp m.property))

/-- The value of the Siegel modular unit of the family `m` at the orbit of `τ` is
`∏_r g_{r/N}(τ)^{m(r)}`. -/
theorem siegelUnitHom_ofAdd_ofQuotient_mk (m : siegelUnitExponents N) (τ : ℍ) :
    (siegelUnitHom N (.ofAdd m) :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      ((m : (Fin 2 → ℤ) →₀ ℤ).prod fun r e ↦ siegelFunction (fun j ↦ (r j : ℝ) / N) τ ^ e :
        ℂ) := by
  rw [coe_siegelUnitHom_ofAdd,
    siegelMeromorphicFunction_ofQuotient_mk (mem_siegelUnitExponents.mp m.property), Finsupp.prod]
  simp only [id_eq]

/-- **Every Siegel modular unit comes from the exponent group.** The unit `∏ᵢ g_{aᵢ/N}^{mᵢ}` of a
family satisfying the Kubert–Lang conditions is the image of `∑ᵢ mᵢ [aᵢ]`, which collects the
exponents of equal numerators. -/
theorem coe_siegelUnitHom_ofAdd_sum_single (h : IsSiegelUnitData N s a m) :
    (siegelUnitHom N (.ofAdd ⟨_, sum_single_mem_siegelUnitExponents h⟩) :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      siegelMeromorphicFunction N s a m := by
  classical
  set M := ∑ i ∈ s, Finsupp.single (a i) (m i)
  have hM (r : Fin 2 → ℤ) : M r = ∑ i ∈ s with a i = r, m i := by
    simp only [M, sum_apply, Finsupp.single_apply, Finset.sum_filter, eq_comm]
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [siegelUnitHom_ofAdd_ofQuotient_mk, siegelMeromorphicFunction_ofQuotient_mk h, Finsupp.prod]
  refine congrArg _ ?_
  calc ∏ r ∈ M.support, siegelFunction (fun j ↦ (r j : ℝ) / N) τ ^ M r
      = ∏ r ∈ s.image a, siegelFunction (fun j ↦ (r j : ℝ) / N) τ ^ M r :=
        Finset.prod_subset (Finsupp.support_finsetSum_single_subset s a m) fun r _ hr ↦ by
          rw [Finsupp.notMem_support_iff.mp hr, zpow_zero]
    _ = ∏ r ∈ s.image a, ∏ i ∈ s with a i = r,
          siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i :=
        Finset.prod_congr rfl fun r hr ↦ by
          obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hr
          rw [hM, ← Finset.prod_zpow_eq_zpow_sum_of_isUnit _
            (isUnit_iff_ne_zero.mpr (siegelFunction_div_ne_zero h hi₀ τ))]
          exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) τ ^ m i :=
        Finset.prod_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem a hi) _

end TauCeti.ModularForm
