/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Regular
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import Mathlib.Data.ZMod.Units
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Regular
import TauCeti.Data.Int.GCD
import TauCeti.Data.ZMod.Units
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-!
# The cusps of `Γ₁(N)`

Away from the levels `1`, `2` and `4`, the number `ε∞` of cusps of `Γ₁(N)` satisfies
`2 ε∞ = ∑_{g ∣ N} φ(g) φ(N / g)`. This is the cusp count in the dimension formulas for `Γ₁(N)`.
Cusps are counted as the cusp orbits of the effective image of `Γ₁(N)` in `PSL(2, ℝ)`, the
boundary orbits adjoined to its analytic quotient.

Every cusp is `γ • ∞` for some `γ ∈ SL(2, ℤ)`. Take `γ` and `γ'` with bottom rows `(c, d)` and
`(c', d')`. The cusps `γ • ∞` and `γ' • ∞` are `Γ₁(N)`-equivalent exactly when
`(c', d') ≡ ±(c, d + j c)` modulo `N` for some integer `j`. Without the sign, this congruence is
detected by the *label* of `γ`. The label is the divisor `g = gcd(c, N)` of `N`, the unit `c / g`
modulo `N / g`, and the unit `d` modulo `g`. Every label occurs. When `N ∉ {1, 2, 4}`, the
matrices `γ` and `-γ` have different labels. So each cusp then has exactly two labels.

At the three exceptional levels the criterion is a finite check modulo `N`. Every cusp of `Γ₁(1)`
is `∞`, and every cusp of `Γ₁(2)` is `∞` or `0`. Every cusp of `Γ₁(4)` is `∞`, `0`, or one with
`c ≡ 2` modulo `4`, and the last ones are all equivalent (to `1/2`), so `Γ₁(4)` has three cusps,
as many as `Γ₀(4)`, whose effective image is the same.
The cusp `1/2` is irregular: `Γ₁(4)` contains `γ (-T) γ⁻¹`, the matrix `-T` being the negative of
the translation `T`. The cusps `∞` and `0` are regular, since `Γ₁(4)` contains no
`γ (-T ^ j) γ⁻¹` for them (`Subgroup.isRegular_cuspOrbitOfSL2Z_iff`). So in odd weight
`c_reg = 2` and `c_irr = 1` for `Γ₁(4)`.

## Main definitions

* `TauCeti.gamma1CuspLabel`: the label `(g, u, v)` of `γ ∈ SL(2, ℤ)`.

## Main results

* `TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff`: the congruence criterion for equivalence of cusps.
* `TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel`: two matrices represent the same cusp
  exactly when one has the label of the other or of its negative.
* `TauCeti.card_cuspOrbit_Gamma1`: the cusp count `2 ε∞ = ∑_{g ∣ N} φ(g) φ(N / g)` for
  `N ∉ {1, 2, 4}`.
* `TauCeti.isRegular_cuspOrbit_Gamma1`: every cusp is regular when `N ≠ 4`.
* `TauCeti.card_cuspOrbit_Gamma1_of_prime`: `Γ₁(p)` has `p - 1` cusps for an odd prime `p`.
* `TauCeti.cuspOrbitOfSL2Z_Gamma1_one`, `TauCeti.cuspOrbitOfSL2Z_Gamma1_two`,
  `TauCeti.cuspOrbitOfSL2Z_Gamma1_four`: cusp representatives at the levels `1`, `2` and `4`.
* `Matrix.SpecialLinearGroup.exists_cuspOrbitOfSL2Z_Gamma1_four_eq`: every cusp of `Γ₁(4)` is
  represented by `∞`, `0` or `1/2`.
* `TauCeti.cuspOrbitOfSL2Z_Gamma1_four_eq_of_intCast_eq_two`,
  `TauCeti.mul_neg_T_mul_inv_mem_Gamma1_four`: the cusps of `Γ₁(4)` with `c ≡ 2` modulo `4` form
  one irregular cusp.
* `Matrix.SpecialLinearGroup.isRegular_cuspOrbitOfSL2Z_Gamma1_four_iff`: the cusp `γ • ∞` of
  `Γ₁(4)` is regular exactly when `c ≢ 2` modulo `4`.
* `TauCeti.card_cuspOrbit_Gamma1_four`, `TauCeti.card_isRegular_cuspOrbit_Gamma1_four`,
  `TauCeti.card_not_isRegular_cuspOrbit_Gamma1_four`: `Γ₁(4)` has three cusps, two of them
  regular and one irregular.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §3.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-! ### Equivalence of cusps -/

/-- Without the sign: `(c', d') ≡ (δ₁₀, δ₁₁ + j δ₁₀)` modulo `N` makes `δ • ∞` and `γ' • ∞`
equivalent cusps of `Γ₁(N)`, via `δ T^j γ'⁻¹ ∈ Γ₁(N)`. -/
private theorem cuspOrbitOfSL2Z_Gamma1_eq_of_intCast_eq {δ γ' : SL(2, ℤ)} (j : ℤ)
    (hc : ((γ' 1 0 : ℤ) : ZMod N) = δ 1 0)
    (hd : ((γ' 1 1 : ℤ) : ZMod N) = δ 1 1 + j * δ 1 0) :
    (Gamma1 N).cuspOrbitOfSL2Z δ = (Gamma1 N).cuspOrbitOfSL2Z γ' := by
  have h10 : (δ * T ^ j) 1 0 = δ 1 0 := ModularGroup.mul_T_zpow_apply_apply_zero δ j 1
  have h11 : (δ * T ^ j) 1 1 = δ 1 1 + j * δ 1 0 := by
    rw [ModularGroup.mul_T_zpow_apply_apply_one]
    ring
  refine (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr
    ⟨δ * T ^ j * γ'⁻¹, mul_inv_mem_Gamma1_iff_dvd_sub.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [h10, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hc.symm
  · rw [h11, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hd.symm
  · have hT : δ⁻¹ * (δ * T ^ j * γ'⁻¹) * γ' = T ^ j := by group
    rw [hT, coe_T_zpow]
    rfl

/-- **The criterion for equivalence of cusps of `Γ₁(N)`.** For `γ` and `γ'` with bottom rows
`(c, d)` and `(c', d')`, the cusps `γ • ∞` and `γ' • ∞` are `Γ₁(N)`-equivalent exactly when
`(c', d') ≡ ±(c, d + j c)` modulo `N` for some integer `j`. -/
theorem cuspOrbitOfSL2Z_Gamma1_eq_iff (γ γ' : SL(2, ℤ)) :
    (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z γ' ↔
      ∃ j : ℤ, (((γ' 1 0 : ℤ) : ZMod N) = γ 1 0 ∧
          ((γ' 1 1 : ℤ) : ZMod N) = γ 1 1 + j * γ 1 0) ∨
        (((γ' 1 0 : ℤ) : ZMod N) = -γ 1 0 ∧
          ((γ' 1 1 : ℤ) : ZMod N) = -γ 1 1 - j * γ 1 0) := by
  constructor
  · rw [Subgroup.cuspOrbitOfSL2Z_eq_iff]
    rintro ⟨h, hh, hM⟩
    -- `γ⁻¹ h γ' = ±T^m`, and comparing bottom rows of `h γ' = γ (±T^m)` modulo `N` gives the
    -- congruence, since `h` has bottom row `(0, 1)` modulo `N`.
    obtain ⟨M, hMdef⟩ : ∃ M, γ⁻¹ * h * γ' = M := ⟨_, rfl⟩
    have hhM : h * γ' = γ * M := by rw [← hMdef]; group
    rw [hMdef] at hM
    have hdet := M.det_coe
    rw [det_fin_two, hM, mul_zero, sub_zero] at hdet
    obtain ⟨h0, h1⟩ := mem_Gamma1_iff.mp hh
    rw [Gamma0_mem] at h0
    have e10 := congrArg (fun A : SL(2, ℤ) ↦ ((A 1 0 : ℤ) : ZMod N)) hhM
    have e11 := congrArg (fun A : SL(2, ℤ) ↦ ((A 1 1 : ℤ) : ZMod N)) hhM
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, h0, h1,
      hM] at e10 e11
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩
    · refine ⟨M 0 1, Or.inl ⟨?_, ?_⟩⟩
      · simp only [hm0] at e10
        linear_combination e10
      · simp only [hm1] at e11
        linear_combination e11
    · refine ⟨-M 0 1, Or.inr ⟨?_, ?_⟩⟩
      · simp only [hm0] at e10
        push_cast at e10
        linear_combination e10
      · simp only [hm1] at e11
        push_cast at e11 ⊢
        linear_combination e11
  · rintro ⟨j, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩
    · exact cuspOrbitOfSL2Z_Gamma1_eq_of_intCast_eq j hc hd
    · rw [← Subgroup.cuspOrbitOfSL2Z_neg]
      refine cuspOrbitOfSL2Z_Gamma1_eq_of_intCast_eq (δ := -γ) j ?_ ?_ <;>
        simp only [coe_neg, Matrix.neg_apply, Int.cast_neg]
      · exact hc
      · linear_combination hd

/-! ### Labels of cusps -/

omit [NeZero N] in
private theorem isCoprime_gcd (γ : SL(2, ℤ)) : IsCoprime (γ 1 1) (Int.gcd (γ 1 0) N : ℤ) :=
  (bottom_row_coprime γ).symm.of_isCoprime_of_dvd_right (Int.gcd_dvd_left ..)

variable (N) in
/-- **The label of the cusp `γ • ∞` of `Γ₁(N)`, up to sign.** For `γ ∈ SL(2, ℤ)` with bottom
row `(c, d)`, it is the divisor `g = gcd(c, N)` of `N` together with the unit `c / g` modulo
`N / g` and the unit `d` modulo `g`. Two matrices have the same label exactly when their bottom
rows are congruent modulo `N` up to adding a multiple of `c` to `d`
(`gamma1CuspLabel_eq_iff`); the cusps of `Γ₁(N)` are the labels up to the sign of `γ`
(`cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel`). -/
noncomputable def gamma1CuspLabel (γ : SL(2, ℤ)) :
    Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ :=
  ⟨⟨Int.gcd (γ 1 0) N,
      Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ..), NeZero.ne N⟩⟩,
    ZMod.unitOfIsCoprime _ (Int.isCoprime_div_gcd_div_gcd (NeZero.ne N) (γ 1 0)),
    ZMod.unitOfIsCoprime _ (isCoprime_gcd γ)⟩

/-- The divisor in the label of `γ` is `gcd(c, N)`, for `c` the lower-left entry of `γ`. -/
@[simp]
theorem coe_gamma1CuspLabel_fst (γ : SL(2, ℤ)) :
    ((gamma1CuspLabel N γ).1 : ℕ) = Int.gcd (γ 1 0) N :=
  (rfl)

/-- The first unit in the label of `γ` is `c / g` modulo `N / g`, for `c` the lower-left entry
of `γ` and `g = gcd(c, N)`. -/
@[simp]
theorem coe_gamma1CuspLabel_snd_fst (γ : SL(2, ℤ)) :
    ((gamma1CuspLabel N γ).2.1 : ZMod (N / (gamma1CuspLabel N γ).1)) =
      (γ 1 0 / Int.gcd (γ 1 0) N : ℤ) :=
  ZMod.coe_unitOfIsCoprime _ (Int.isCoprime_div_gcd_div_gcd (NeZero.ne N) (γ 1 0))

/-- The second unit in the label of `γ` is `d` modulo `gcd(c, N)`, for `(c, d)` the bottom row
of `γ`. -/
@[simp]
theorem coe_gamma1CuspLabel_snd_snd (γ : SL(2, ℤ)) :
    ((gamma1CuspLabel N γ).2.2 : ZMod (gamma1CuspLabel N γ).1) = (γ 1 1 : ℤ) :=
  ZMod.coe_unitOfIsCoprime _ (isCoprime_gcd γ)

/-- The label of `γ` is `(g, u, v)` as soon as `gcd(c, N) = g`, `c / g` reduces to `u` and `d`
reduces to `v`. -/
theorem gamma1CuspLabel_eq_mk {γ : SL(2, ℤ)} {g : ℕ} (hg : g ∈ N.divisors)
    {u : (ZMod (N / g))ˣ} {v : (ZMod g)ˣ} (h₁ : Int.gcd (γ 1 0) N = g)
    (h₂ : ((γ 1 0 / g : ℤ) : ZMod (N / g)) = u) (h₃ : ((γ 1 1 : ℤ) : ZMod g) = v) :
    gamma1CuspLabel N γ = ⟨⟨g, hg⟩, u, v⟩ := by
  subst h₁
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Units.ext ?_) (Units.ext ?_)))
  · exact (coe_gamma1CuspLabel_snd_fst γ).trans h₂
  · exact (coe_gamma1CuspLabel_snd_snd γ).trans h₃

/-- For divisors `g = g'` of `N`, the pairs of units `(a mod N / g, b mod g)` and
`(a' mod N / g', b' mod g')` built from coprime integers, which live in the propositionally equal
types `(ZMod (N / g))ˣ × (ZMod g)ˣ` and `(ZMod (N / g'))ˣ × (ZMod g')ˣ`, are `HEq` exactly when
`N / g ∣ a' - a` and `g ∣ b' - b`. This is the comparison of the units in two labels. -/
private theorem prodMk_unitOfIsCoprime_heq_iff {N g g' : ℕ} (hg : g = g') {a b a' b' : ℤ}
    (ha : IsCoprime a (N / g : ℕ)) (hb : IsCoprime b g) (ha' : IsCoprime a' (N / g' : ℕ))
    (hb' : IsCoprime b' g') :
    HEq (ZMod.unitOfIsCoprime a ha, ZMod.unitOfIsCoprime b hb)
        (ZMod.unitOfIsCoprime a' ha', ZMod.unitOfIsCoprime b' hb') ↔
      ((N / g : ℕ) : ℤ) ∣ a' - a ∧ (g : ℤ) ∣ b' - b := by
  subst hg
  rw [heq_iff_eq, Prod.ext_iff, Units.ext_iff, Units.ext_iff, ZMod.coe_unitOfIsCoprime,
    ZMod.coe_unitOfIsCoprime, ZMod.coe_unitOfIsCoprime, ZMod.coe_unitOfIsCoprime,
    ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- **Equality of labels.** Two matrices with bottom rows `(c, d)` and `(c', d')` have the same
label exactly when `c' ≡ c` and `d' ≡ d + j c` modulo `N` for some integer `j`. -/
theorem gamma1CuspLabel_eq_iff (γ γ' : SL(2, ℤ)) :
    gamma1CuspLabel N γ = gamma1CuspLabel N γ' ↔
      ((γ' 1 0 : ℤ) : ZMod N) = γ 1 0 ∧ ∃ j : ℤ, ((γ' 1 1 : ℤ) : ZMod N) = γ 1 1 + j * γ 1 0 := by
  have hN : (N : ℤ) = Int.gcd (γ 1 0) N * (N / Int.gcd (γ 1 0) N : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ..))).symm
  have hc (c : ℤ) : c = Int.gcd c N * (c / Int.gcd c N) :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
  have hg0 : (Int.gcd (γ 1 0) N : ℤ) ≠ 0 := by
    have := Int.gcd_pos_of_ne_zero_right (γ 1 0) (show (N : ℤ) ≠ 0 by exact_mod_cast NeZero.ne N)
    omega
  rw [gamma1CuspLabel, gamma1CuspLabel, Sigma.mk.inj_iff, Subtype.mk.injEq,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [← Int.cast_mul, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨hg, hx'⟩
    obtain ⟨hu, k, hk⟩ := (prodMk_unitOfIsCoprime_heq_iff hg ..).mp hx'
    rw [← hg] at hu
    refine ⟨?_, k * Int.gcdA (γ 1 0) N, -(k * Int.gcdB (γ 1 0) N), ?_⟩
    · have h₁ := hc (γ 1 0)
      have h₂ := hc (γ' 1 0)
      rw [← hg] at h₂
      have e : γ 1 0 - γ' 1 0 = Int.gcd (γ 1 0) N *
          (γ 1 0 / Int.gcd (γ 1 0) N - γ' 1 0 / Int.gcd (γ 1 0) N) := by
        linear_combination h₁ - h₂
      rw [e]
      exact (dvd_of_eq hN).trans (mul_dvd_mul_left _ (dvd_sub_comm.mp hu))
    · linear_combination -hk - k * Int.gcd_eq_gcd_ab (γ 1 0) N
  · rintro ⟨⟨t, ht⟩, j, s, hs⟩
    have hg : Int.gcd (γ 1 0) N = Int.gcd (γ' 1 0) N := by
      rw [show γ' 1 0 = γ 1 0 + (-t) * N by linear_combination -ht, Int.gcd_add_mul_right_left]
    refine ⟨hg, (prodMk_unitOfIsCoprime_heq_iff hg ..).mpr ⟨⟨-t, mul_left_cancel₀ hg0 ?_⟩,
      ⟨j * (γ 1 0 / Int.gcd (γ 1 0) N) - (N / Int.gcd (γ 1 0) N : ℕ) * s, ?_⟩⟩⟩
    · have h₂ := hc (γ' 1 0)
      rw [← hg] at h₂ ⊢
      linear_combination -h₂ + hc (γ 1 0) - ht - t * hN
    · linear_combination -hs + j * hc (γ 1 0) - s * hN

/-- Every divisor `g` of `N`, unit modulo `N / g` and unit modulo `g` form a label. -/
theorem gamma1CuspLabel_surjective : Function.Surjective (gamma1CuspLabel N) := by
  rintro ⟨⟨g, hg⟩, u, v⟩
  have hgN : g ∣ N := Nat.dvd_of_mem_divisors hg
  have hg0 : g ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hg)
  have : NeZero g := ⟨hg0⟩
  have : NeZero (N / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hgN) (NeZero.pos g)).ne'⟩
  have hN : (N : ℤ) = g * (N / g : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hgN).symm
  -- Lift `u` to an integer `u₀` and `v` to a unit `v'` modulo `N`; the residues `(g u₀, v')`
  -- modulo `N` lift to the bottom row of a matrix in `SL(2, ℤ)`.
  set u₀ : ℤ := ((u : ZMod (N / g)).val : ℤ) with hu₀
  have hu : IsCoprime u₀ (N / g : ℕ) :=
    Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u)
  obtain ⟨v', rfl⟩ := ZMod.unitsMap_surjective hgN v
  have hcop : IsCoprime ((g * u₀ : ℤ) : ZMod N) (v' : ZMod N) := ⟨0, ↑v'⁻¹, by simp⟩
  obtain ⟨c, d, hc, hd, hcd⟩ := IsCoprime.exists_int_lifts hcop
  obtain ⟨γ, -, hγ⟩ := bottom_row_surj (show ![c, d] ∈
    {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from hcd)
  have hγc : γ 1 0 = c := congrFun hγ 0
  have hγd : γ 1 1 = d := congrFun hγ 1
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc.symm
  have hck : γ 1 0 = g * (u₀ + (N / g : ℕ) * k) := by linear_combination hγc + hk + k * hN
  refine ⟨γ, gamma1CuspLabel_eq_mk hg ?_ ?_ ?_⟩
  · rw [hck, show (N : ℤ) = g * (N / g : ℕ) from hN, Int.gcd_mul_left, Int.natAbs_natCast,
      Int.gcd_add_mul_left_left, Int.isCoprime_iff_gcd_eq_one.mp hu, mul_one]
  · rw [hck, Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0)]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast (N / g), ZMod.natCast_self, zero_mul,
      add_zero, hu₀, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [hγd, ← ZMod.cast_intCast hgN, hd, ZMod.unitsMap_val]

/-- **The criterion for equivalence of cusps of `Γ₁(N)` in terms of labels.** The cusps `γ • ∞`
and `γ' • ∞` of `Γ₁(N)` agree exactly when `γ'` has the label of `γ` or of `-γ`. -/
theorem cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel (γ γ' : SL(2, ℤ)) :
    (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z γ' ↔
      gamma1CuspLabel N γ = gamma1CuspLabel N γ' ∨
        gamma1CuspLabel N (-γ) = gamma1CuspLabel N γ' := by
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff, gamma1CuspLabel_eq_iff, gamma1CuspLabel_eq_iff]
  simp only [coe_neg, Matrix.neg_apply, Int.cast_neg]
  constructor
  · rintro ⟨j, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact Or.inl ⟨h₁, j, h₂⟩
    · exact Or.inr ⟨h₁, j, by rw [h₂]; ring⟩
  · rintro (⟨h₁, j, h₂⟩ | ⟨h₁, j, h₂⟩)
    · exact ⟨j, Or.inl ⟨h₁, h₂⟩⟩
    · exact ⟨j, Or.inr ⟨h₁, by rw [h₂]; ring⟩⟩

/-- **The label of `-γ`.** It has the divisor of the label of `γ` and the negatives of its two
units. -/
theorem gamma1CuspLabel_neg (γ : SL(2, ℤ)) :
    gamma1CuspLabel N (-γ) =
      ⟨(gamma1CuspLabel N γ).1, -(gamma1CuspLabel N γ).2.1, -(gamma1CuspLabel N γ).2.2⟩ := by
  refine gamma1CuspLabel_eq_mk (gamma1CuspLabel N γ).1.property ?_ ?_ ?_
  · simp
  · rw [Units.val_neg, coe_gamma1CuspLabel_snd_fst, coe_neg, Matrix.neg_apply,
      Int.neg_ediv_of_dvd (show ((gamma1CuspLabel N γ).1 : ℤ) ∣ γ 1 0 from Int.gcd_dvd_left ..),
      Int.cast_neg]
    rfl
  · rw [Units.val_neg, coe_gamma1CuspLabel_snd_snd, coe_neg, Matrix.neg_apply, Int.cast_neg]

/-- Away from the levels `1`, `2` and `4`, the matrices `γ` and `-γ` have different labels. -/
theorem gamma1CuspLabel_neg_ne (hN : 2 < N) (hN4 : N ≠ 4) (γ : SL(2, ℤ)) :
    gamma1CuspLabel N (-γ) ≠ gamma1CuspLabel N γ := by
  rw [Ne, gamma1CuspLabel_eq_iff]
  simp only [coe_neg, Matrix.neg_apply, Int.cast_neg]
  rintro ⟨hc, j, hd⟩
  have hc' : (N : ℤ) ∣ 2 * γ 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination hc
  have hd' : (N : ℤ) ∣ 2 * γ 1 1 + j * γ 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination hd
  set g := Int.gcd (γ 1 0) N
  have hgc : (g : ℤ) ∣ γ 1 0 := Int.gcd_dvd_left ..
  have hgN : (g : ℤ) ∣ N := Int.gcd_dvd_right ..
  have hg0 : (g : ℤ) ≠ 0 := by
    have := Int.gcd_pos_of_ne_zero_right (γ 1 0) (show (N : ℤ) ≠ 0 by exact_mod_cast NeZero.ne N)
    omega
  -- `g` divides `2 d`, hence `2`.
  have hg2 : (g : ℤ) ∣ 2 := by
    refine (isCoprime_gcd γ).symm.dvd_of_dvd_mul_right ?_
    have := dvd_sub (hgN.trans hd') (hgc.mul_left j)
    rwa [add_sub_cancel_right] at this
  -- `N / g` divides `2 (c / g)`, hence `2`.
  have hm2 : ((N / g : ℕ) : ℤ) ∣ 2 := by
    refine (Int.isCoprime_div_gcd_div_gcd (NeZero.ne N) (γ 1 0)).symm.dvd_of_dvd_mul_right ?_
    refine Int.dvd_of_mul_dvd_mul_left hg0 ?_
    have hN' : (N : ℤ) = g * (N / g : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp hgN)).symm
    rw [← hN', mul_left_comm, Int.mul_ediv_cancel' hgc]
    exact hc'
  have h4 : (N : ℤ) ∣ 4 := by
    have hN' : (N : ℤ) = g * (N / g : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp hgN)).symm
    rw [hN', show (4 : ℤ) = 2 * 2 by norm_num]
    exact mul_dvd_mul hg2 hm2
  have h4' : N ∣ 4 := by exact_mod_cast h4
  have := Nat.le_of_dvd (by norm_num) h4'
  interval_cases N <;> omega

/-! ### The cusp count -/

variable (N) in
/-- **The cusp count `ε∞` of `Γ₁(N)`**: away from the levels `1`, `2` and `4`, twice the number
of cusps of `Γ₁(N)` is `∑_{g ∣ N} φ(g) φ(N / g)`. -/
theorem card_cuspOrbit_Gamma1 (hN : 2 < N) (hN4 : N ≠ 4) :
    2 * Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit =
      ∑ g ∈ N.divisors, Nat.totient g * Nat.totient (N / g) := by
  have hfin (g : N.divisors) : Finite ((ZMod (N / g))ˣ × (ZMod g)ˣ) := by
    have : NeZero (g : ℕ) := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors g.property)⟩
    have : NeZero (N / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N)
      (Nat.dvd_of_mem_divisors g.property)) (NeZero.pos (g : ℕ))).ne'⟩
    infer_instance
  -- Send a label to the cusp of any matrix carrying it; every fibre is `{λ(γ), λ(-γ)}`.
  let f (x : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
      ((Gamma1 N).map sl2zToPSL2R).CuspOrbit :=
    (Gamma1 N).cuspOrbitOfSL2Z (Function.surjInv gamma1CuspLabel_surjective x)
  have hfib (C : ((Gamma1 N).map sl2zToPSL2R).CuspOrbit) : Nat.card {x // f x = C} = 2 := by
    obtain ⟨γ, rfl⟩ := (Gamma1 N).cuspOrbitOfSL2Z_surjective C
    have h : {x | f x = (Gamma1 N).cuspOrbitOfSL2Z γ} =
        {gamma1CuspLabel N γ, gamma1CuspLabel N (-γ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, f]
      rw [eq_comm, cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel,
        Function.surjInv_eq gamma1CuspLabel_surjective x, Set.mem_insert_iff,
        Set.mem_singleton_iff, eq_comm, eq_comm (b := x)]
    rw [← Set.coe_ofPred, Nat.card_coe_set_eq, h,
      Set.ncard_pair (gamma1CuspLabel_neg_ne hN hN4 γ).symm]
  have := Fintype.ofFinite ((Gamma1 N).map sl2zToPSL2R).CuspOrbit
  calc 2 * Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit
      = ∑ C, Nat.card {x // f x = C} := by
        simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Nat.card_eq_fintype_card, mul_comm]
    _ = Nat.card (Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) := by
        rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]
    _ = ∑ g ∈ N.divisors, Nat.totient g * Nat.totient (N / g) := by
        rw [Nat.card_sigma, ← Finset.sum_coe_sort N.divisors]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have : NeZero (g : ℕ) := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors g.property)⟩
        have : NeZero (N / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N)
          (Nat.dvd_of_mem_divisors g.property)) (NeZero.pos (g : ℕ))).ne'⟩
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, mul_comm]

/-- `Γ₁(p)` has `p - 1` cusps for an odd prime `p`. -/
theorem card_cuspOrbit_Gamma1_of_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card ((Gamma1 p).map sl2zToPSL2R).CuspOrbit = p - 1 := by
  have hp' := (Fact.out : p.Prime)
  have h := card_cuspOrbit_Gamma1 p (lt_of_le_of_ne hp'.two_le (Ne.symm hp))
    (by rintro rfl; exact absurd hp' (by decide))
  rw [hp'.divisors, Finset.sum_pair hp'.one_lt.ne, Nat.div_self hp'.pos, Nat.div_one,
    Nat.totient_one, Nat.totient_prime hp'] at h
  omega

/-! ### The cusps at the levels `1`, `2` and `4` -/

/-- The criterion `cuspOrbitOfSL2Z_Gamma1_eq_iff` with the translation `j` read modulo `N`, which
makes it decidable on residues. -/
private theorem cuspOrbitOfSL2Z_Gamma1_eq_iff_zmod {γ γ' : SL(2, ℤ)} :
    (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z γ' ↔
      ∃ x : ZMod N, (((γ' 1 0 : ℤ) : ZMod N) = γ 1 0 ∧
          ((γ' 1 1 : ℤ) : ZMod N) = γ 1 1 + x * γ 1 0) ∨
        (((γ' 1 0 : ℤ) : ZMod N) = -γ 1 0 ∧
          ((γ' 1 1 : ℤ) : ZMod N) = -γ 1 1 - x * γ 1 0) := by
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨x, hx⟩ ↦ ⟨x.val, by simpa using hx⟩⟩

/-- `Γ₁(1) = SL(2, ℤ)` has the single cusp `∞`. -/
theorem cuspOrbitOfSL2Z_Gamma1_one (γ : SL(2, ℤ)) :
    (Gamma1 1).cuspOrbitOfSL2Z 1 = (Gamma1 1).cuspOrbitOfSL2Z γ :=
  (cuspOrbitOfSL2Z_Gamma1_eq_iff _ _).mpr ⟨0, .inl ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Every cusp of `Γ₁(2)` is `∞ = 1 • ∞` or `0 = S • ∞`. -/
theorem cuspOrbitOfSL2Z_Gamma1_two (γ : SL(2, ℤ)) :
    (Gamma1 2).cuspOrbitOfSL2Z 1 = (Gamma1 2).cuspOrbitOfSL2Z γ ∨
      (Gamma1 2).cuspOrbitOfSL2Z S = (Gamma1 2).cuspOrbitOfSL2Z γ := by
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 2) γ
  simp only [cuspOrbitOfSL2Z_Gamma1_eq_iff_zmod, coe_S, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, Int.cast_zero, Int.cast_one]
  generalize ((γ 0 0 : ℤ) : ZMod 2) = a, ((γ 0 1 : ℤ) : ZMod 2) = b,
    ((γ 1 0 : ℤ) : ZMod 2) = c, ((γ 1 1 : ℤ) : ZMod 2) = d at hdet ⊢
  revert a b c d
  decide

/-- Every cusp of `Γ₁(4)` is `∞ = 1 • ∞`, or `0 = S • ∞`, or `γ • ∞` with `c ≡ 2` modulo `4`
for the lower-left entry `c` of `γ`. -/
theorem cuspOrbitOfSL2Z_Gamma1_four (γ : SL(2, ℤ)) :
    (Gamma1 4).cuspOrbitOfSL2Z 1 = (Gamma1 4).cuspOrbitOfSL2Z γ ∨
      (Gamma1 4).cuspOrbitOfSL2Z S = (Gamma1 4).cuspOrbitOfSL2Z γ ∨
        ((γ 1 0 : ℤ) : ZMod 4) = 2 := by
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 4) γ
  simp only [cuspOrbitOfSL2Z_Gamma1_eq_iff_zmod, coe_S, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, Int.cast_zero, Int.cast_one]
  generalize ((γ 0 0 : ℤ) : ZMod 4) = a, ((γ 0 1 : ℤ) : ZMod 4) = b,
    ((γ 1 0 : ℤ) : ZMod 4) = c, ((γ 1 1 : ℤ) : ZMod 4) = d at hdet ⊢
  revert a b c d
  decide

/-- The cusps `γ • ∞` of `Γ₁(4)` whose lower-left entry is `2` modulo `4` are all equivalent. -/
theorem cuspOrbitOfSL2Z_Gamma1_four_eq_of_intCast_eq_two {γ γ' : SL(2, ℤ)}
    (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) (hγ' : ((γ' 1 0 : ℤ) : ZMod 4) = 2) :
    (Gamma1 4).cuspOrbitOfSL2Z γ = (Gamma1 4).cuspOrbitOfSL2Z γ' := by
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 4) γ
  have hdet' := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 4) γ'
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff_zmod]
  generalize ((γ 0 0 : ℤ) : ZMod 4) = a, ((γ 0 1 : ℤ) : ZMod 4) = b,
    ((γ 1 0 : ℤ) : ZMod 4) = c, ((γ 1 1 : ℤ) : ZMod 4) = d at hdet hγ ⊢
  generalize ((γ' 0 0 : ℤ) : ZMod 4) = a', ((γ' 0 1 : ℤ) : ZMod 4) = b',
    ((γ' 1 0 : ℤ) : ZMod 4) = c', ((γ' 1 1 : ℤ) : ZMod 4) = d' at hdet' hγ' ⊢
  subst hγ hγ'
  revert a b d a' b' d'
  decide

/-- Every cusp of `Γ₁(4)` is `∞ = 1 • ∞`, `0 = S • ∞` or `1/2 = α • ∞`, where `α = !![1, 0; 2, 1]`
is the lower transvection by `2`. -/
theorem _root_.Matrix.SpecialLinearGroup.exists_cuspOrbitOfSL2Z_Gamma1_four_eq (γ : SL(2, ℤ)) :
    ∃ i, (Gamma1 4).cuspOrbitOfSL2Z
        (![1, S, SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 2] i) =
      (Gamma1 4).cuspOrbitOfSL2Z γ := by
  obtain h | h | h := cuspOrbitOfSL2Z_Gamma1_four γ
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, cuspOrbitOfSL2Z_Gamma1_four_eq_of_intCast_eq_two (by simp) h⟩

/-- **The cusp of `Γ₁(4)` with `c ≡ 2` modulo `4` is irregular**: if the lower-left entry of `γ`
is `2` modulo `4`, then `Γ₁(4)` contains the conjugate `γ (-T) γ⁻¹` of the negative translation. -/
theorem mul_neg_T_mul_inv_mem_Gamma1_four {γ : SL(2, ℤ)} (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) :
    γ * -T * γ⁻¹ ∈ Gamma1 4 := by
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 4) γ
  refine mem_Gamma1_iff.mpr ⟨Gamma0_mem.mpr ?_, ?_⟩ <;>
  · simp only [coe_mul, coe_inv, coe_neg, coe_T, adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.neg_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
        empty_val',
      cons_val_fin_one]
    push_cast
    generalize ((γ 0 0 : ℤ) : ZMod 4) = a, ((γ 0 1 : ℤ) : ZMod 4) = b,
      ((γ 1 0 : ℤ) : ZMod 4) = c, ((γ 1 1 : ℤ) : ZMod 4) = d at hdet hγ ⊢
    subst hγ
    revert a b d
    decide

/-! ### The regular cusps of `Γ₁(4)` -/

/-- **The regular cusps of `Γ₁(4)`**: the cusp `γ • ∞` is regular exactly when the lower-left entry
`c` of `γ` is not `2` modulo `4`. So `∞` and `0` are regular and `1/2` is irregular. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.isRegular_cuspOrbitOfSL2Z_Gamma1_four_iff
    (γ : SL(2, ℤ)) :
    ((Gamma1 4).cuspOrbitOfSL2Z γ).IsRegular
        ((Gamma1 4).map (SpecialLinearGroup.map (Int.castRingHom ℝ))) ↔
      ((γ 1 0 : ℤ) : ZMod 4) ≠ 2 := by
  -- For `c ≡ 2`, `Γ₁(4)` contains `γ (-T) γ⁻¹`; otherwise the bottom row `(j c², -1 - j a c)` of
  -- `γ (-T ^ j) γ⁻¹` is never `(0, 1)` modulo `4`.
  rw [Subgroup.isRegular_cuspOrbitOfSL2Z_iff _ (neg_one_notMem_Gamma1 (by norm_num))]
  refine ⟨fun h hγ ↦ h 1 (by simpa using mul_neg_T_mul_inv_mem_Gamma1_four hγ), fun hγ j hj ↦ ?_⟩
  obtain ⟨-, h11, h10⟩ := (Gamma1_mem _ _).mp hj
  simp only [mul_neg, neg_mul, coe_neg, coe_conj_T_zpow, Matrix.neg_apply, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] at h10 h11
  push_cast at h10 h11
  generalize ((γ 0 0 : ℤ) : ZMod 4) = a, ((γ 1 0 : ℤ) : ZMod 4) = c, ((j : ℤ) : ZMod 4) = x
    at hγ h10 h11
  revert a c x
  decide

/-- **`Γ₁(4)` has three cusps**: `∞`, `0` and `1/2`. -/
@[simp]
theorem card_cuspOrbit_Gamma1_four : Nat.card ((Gamma1 4).map sl2zToPSL2R).CuspOrbit = 3 := by
  -- the effective images of `Γ₁(4)` and `Γ₀(4)` agree, and `Γ₀(4)` has `φ(1) + φ(2) + φ(1)` cusps
  rw [Gamma1_map_eq_Gamma0_map (N := 4) (by decide), card_cuspOrbit_Gamma0]
  decide

/-- **`Γ₁(4)` has one irregular cusp**, `1/2`: `c_irr = 1`. -/
@[simp]
theorem card_not_isRegular_cuspOrbit_Gamma1_four :
    Nat.card {C : ((Gamma1 4).map sl2zToPSL2R).CuspOrbit //
      ¬C.IsRegular ((Gamma1 4).map (SpecialLinearGroup.map (Int.castRingHom ℝ)))} = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨⟨(Gamma1 4).cuspOrbitOfSL2Z
    (SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 2), ?_⟩⟩⟩
  · rintro ⟨C, hC⟩ ⟨C', hC'⟩
    obtain ⟨γ, rfl⟩ := (Gamma1 4).cuspOrbitOfSL2Z_surjective C
    obtain ⟨γ', rfl⟩ := (Gamma1 4).cuspOrbitOfSL2Z_surjective C'
    rw [isRegular_cuspOrbitOfSL2Z_Gamma1_four_iff, not_not] at hC hC'
    exact Subtype.ext (cuspOrbitOfSL2Z_Gamma1_four_eq_of_intCast_eq_two hC hC')
  · rw [isRegular_cuspOrbitOfSL2Z_Gamma1_four_iff, not_not]
    simp

/-- **`Γ₁(4)` has two regular cusps**, `∞` and `0`: `c_reg = 2`. -/
@[simp]
theorem card_isRegular_cuspOrbit_Gamma1_four :
    Nat.card {C : ((Gamma1 4).map sl2zToPSL2R).CuspOrbit //
      C.IsRegular ((Gamma1 4).map (SpecialLinearGroup.map (Int.castRingHom ℝ)))} = 2 := by
  have h := Subgroup.CuspOrbit.card_isRegular_add_card_not_isRegular
    (Γ := (Gamma1 4).map sl2zToPSL2R) ((Gamma1 4).map (SpecialLinearGroup.map (Int.castRingHom ℝ)))
  rw [card_not_isRegular_cuspOrbit_Gamma1_four, card_cuspOrbit_Gamma1_four] at h
  omega

/-! ### Regularity at the other levels -/

omit [NeZero N] in
/-- Every cusp of `Γ₁(N)` is regular away from level four. A negative translation
has trace `-2`, whereas elements of `Γ₁(N)` have trace congruent to `2` modulo `N`. -/
@[simp]
theorem isRegular_cuspOrbit_Gamma1 (hN : N ≠ 4) (C : ((Gamma1 N).map sl2zToPSL2R).CuspOrbit) :
    C.IsRegular ((Gamma1 N).map (SpecialLinearGroup.map (Int.castRingHom ℝ))) := by
  by_cases h : -1 ∈ Gamma1 N
  · exact Subgroup.CuspOrbit.isRegular_of_neg_one_mem (Gamma1 N).map_mk'_map_specialLinearGroupMap
      (Subgroup.mem_map.mpr ⟨-1, h, SpecialLinearGroup.map_neg_one _⟩) C
  refine Subgroup.CuspOrbit.isRegular_of_forall_trace_ne_neg_two
    (Gamma1 N).map_mk'_map_specialLinearGroupMap (fun g hg htr ↦ ?_) C
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  rw [SpecialLinearGroup.map_apply_coe, ← AddMonoidHom.map_trace, eq_intCast] at htr
  have hd := dvd_two_sub_trace_of_mem_Gamma1 hγ
  rw [show (γ : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 by exact_mod_cast htr] at hd
  norm_num at hd
  rw [neg_one_mem_Gamma1_iff] at h
  have hd : N ∣ 4 := by exact_mod_cast hd
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  interval_cases N <;> norm_num at *

omit [NeZero N] in
/-- Away from level four the regular cusp count of `Γ₁(N)` is the full cusp count. -/
theorem card_isRegular_cuspOrbit_Gamma1 (hN : N ≠ 4) :
    Nat.card {C : ((Gamma1 N).map sl2zToPSL2R).CuspOrbit //
        C.IsRegular ((Gamma1 N).map (SpecialLinearGroup.map (Int.castRingHom ℝ)))} =
      Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit :=
  Nat.card_congr (Equiv.subtypeUnivEquiv (isRegular_cuspOrbit_Gamma1 hN))

omit [NeZero N] in
/-- There are no irregular cusps of `Γ₁(N)` away from level four. -/
theorem card_not_isRegular_cuspOrbit_Gamma1 (hN : N ≠ 4) :
    Nat.card {C : ((Gamma1 N).map sl2zToPSL2R).CuspOrbit //
      ¬C.IsRegular ((Gamma1 N).map (SpecialLinearGroup.map (Int.castRingHom ℝ)))} = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun C ↦ C.property (isRegular_cuspOrbit_Gamma1 hN C.val)⟩)

end TauCeti
