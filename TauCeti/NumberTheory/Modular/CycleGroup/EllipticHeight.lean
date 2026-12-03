/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.CycleGroup
import Mathlib.NumberTheory.Modular
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.NumberTheory.Modular.Orbits

/-!
# Highest elliptic points of subgroups of `PSL(2, ℤ)`

Every elliptic fixed point of `PSL(2, ℤ)` lies at height at most `1`, and the elliptic points at
height exactly `1` are the points `c + i` with `c ∈ ℤ`, each fixed by the half-turn
`halfTurn c = Tᶜ S T⁻ᶜ` alone. This normalizes the elliptic points of a subgroup `H ≤ PSL(2, ℤ)`:
their maximal height is `1` as soon as `H` contains a half-turn, and the elliptic points of `H`
attaining it are the centres `c + i` of the half-turns in `H`. For the cycle group `Γ(n)` of a
nonempty digit list these include the points `N_k + j m + i`, where `N_k` are the prefix sums and
`m` is the digit sum (`TauCeti.ModularGroup.halfTurn_mem_cycleGroup_of_mem_cycleCenters`).
Comparing these highest points is how a conjugacy `z ↦ a z + b` between two
cycle groups is forced to have `a = 1`, so that it carries the cyclic gaps of one digit list to
those of the other.

The computation behind both statements is the height formula
`Im (γ • (c + i)) = 1 / ((γ₁₀ c + γ₁₁)² + γ₁₀²)` for `γ ∈ SL(2, ℤ)`: the denominator is a positive
integer, and it is `1` only when `γ₁₀ = 0`, making `γ` a translation, or `γ₁₀ c + γ₁₁ = 0`,
making `γ` a translation after the half-turn about `c + i`. At a fixed point `z` of `γ` the
same quantity `|γ₁₀ z + γ₁₁|²` equals `1`, which bounds `γ₁₀² (Im z)²` by `1`.

## Main declarations

* `TauCeti.ModularGroup.coe_mem_zpowers_T_of_apply_one_zero_eq_zero`: an integral matrix with
  vanishing lower-left entry is a power of `T` in `PSL(2, ℤ)`.
* `TauCeti.ModularGroup.im_smul_vadd_I`: the height formula at `c + i`.
* `TauCeti.ModularGroup.im_smul_vadd_I_le_one`, `TauCeti.ModularGroup.im_smul_vadd_I_eq_one_iff`:
  `Im (g • (c + i)) ≤ 1`, with equality exactly when `g` or `g * halfTurn c` is a power of `T`.
* `TauCeti.ModularGroup.smul_vadd_I_eq_self_iff`: the stabilizer of `c + i` in `PSL(2, ℤ)` is
  `{1, halfTurn c}`.
* `TauCeti.ModularGroup.im_le_one_of_smul_eq_self`,
  `TauCeti.ModularGroup.im_eq_one_iff_of_smul_eq_self`: a point fixed by a nontrivial element `g`
  of `PSL(2, ℤ)` has height at most `1`, with equality exactly when it is `c + i` and
  `g = halfTurn c`.
* `TauCeti.ModularGroup.isGreatest_im_setOf_exists_smul_eq_self`,
  `TauCeti.ModularGroup.isGreatest_im_setOf_exists_smul_eq_self_cycleGroup`: a subgroup containing
  a half-turn, in particular the cycle group of a nonempty list, has elliptic points of maximal
  height `1`;
  `TauCeti.ModularGroup.exists_smul_eq_self_and_im_eq_one_iff` identifies the elliptic points
  attaining it as the centres of the half-turns in the subgroup.

## References

* [W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. 184 (2016), 949–990](https://doi.org/10.4007/annals.2016.184.3.8), §3, the last
  paragraph of the proof of Theorem 1 (p. 959), which compares the elliptic fixed points of two
  conjugate cycle groups; the highest points are a normalization for that comparison.
-/

public section

open UpperHalfPlane
open _root_.UpperHalfPlane (I)
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-- The translation `Tⁿ`, as an element of `PSL(2, ℤ)`, acts on `ℍ` by `z ↦ z + n`. -/
theorem coe_T_zpow_smul (n : ℤ) (z : ℍ) : (T : PSL(2, ℤ)) ^ n • z = (n : ℝ) +ᵥ z := by
  rw [← QuotientGroup.mk_zpow, pslMk_smul, modular_T_zpow_smul]

/-- A translation `Tⁿ` of `PSL(2, ℤ)` fixing a point of `ℍ` is the identity. -/
theorem eq_zero_of_coe_T_zpow_smul_eq_self {n : ℤ} {z : ℍ}
    (h : (T : PSL(2, ℤ)) ^ n • z = z) : n = 0 := by
  have h' := congrArg UpperHalfPlane.re h
  rw [coe_T_zpow_smul, vadd_re, add_eq_right] at h'
  exact_mod_cast h'

/-- The class in `PSL(2, ℤ)` of an integral matrix with vanishing lower-left entry is a power of
`T`: the matrix is `± Tⁿ`. -/
theorem coe_mem_zpowers_T_of_apply_one_zero_eq_zero {γ : SL(2, ℤ)} (hγ : γ 1 0 = 0) :
    (γ : PSL(2, ℤ)) ∈ Subgroup.zpowers (T : PSL(2, ℤ)) := by
  obtain ⟨n, hn⟩ := exists_eq_T_zpow_of_c_eq_zero hγ
  refine Subgroup.mem_zpowers_iff.mpr ⟨n, eq_of_smul_eq_smul fun z : ℍ ↦ ?_⟩
  rw [coe_T_zpow_smul, pslMk_smul, hn, modular_T_zpow_smul]

/-! ### Heights of the translates of `c + i` -/

/-- The height formula at `c + i`: for `γ ∈ SL(2, ℤ)` with lower row `(γ₁₀, γ₁₁)`,
`Im (γ • (c + i)) = 1 / ((γ₁₀ c + γ₁₁)² + γ₁₀²)`. -/
theorem im_smul_vadd_I (γ : SL(2, ℤ)) (c : ℤ) :
    (γ • ((c : ℝ) +ᵥ I)).im = 1 / (((γ 1 0 : ℝ) * c + γ 1 1) ^ 2 + (γ 1 0 : ℝ) ^ 2) := by
  rw [_root_.ModularGroup.im_smul_eq_div_normSq, denom_apply, Complex.normSq_apply]
  simp only [vadd_im, I_im, coe_vadd, coe_I, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring_nf

/-- Every translate of a point `c + i` by `PSL(2, ℤ)` has height at most `1`. -/
theorem im_smul_vadd_I_le_one (g : PSL(2, ℤ)) (c : ℤ) : (g • ((c : ℝ) +ᵥ I)).im ≤ 1 := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pslMk_smul]
  rcases _root_.ModularGroup.im_smul_eq_or_le_inv γ ((c : ℝ) +ᵥ I) with h | h
  · rw [h]
    simp
  · simpa using h

/-- A translate `g • (c + i)` by `PSL(2, ℤ)` has height exactly `1` if and only if `g` is a power
of `T`, or `g` becomes one after the half-turn about `c + i`. -/
theorem im_smul_vadd_I_eq_one_iff (g : PSL(2, ℤ)) (c : ℤ) :
    (g • ((c : ℝ) +ᵥ I)).im = 1 ↔
      g ∈ Subgroup.zpowers (T : PSL(2, ℤ)) ∨ g * halfTurn c ∈ Subgroup.zpowers (T : PSL(2, ℤ)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [pslMk_smul, im_smul_vadd_I, one_div, inv_eq_one] at h
    -- the integer `(γ₁₀ c + γ₁₁)² + γ₁₀²` is `1`, so `γ₁₀ = 0` or `γ₁₀ c + γ₁₁ = 0`
    have h' : (γ 1 0 * c + γ 1 1) ^ 2 + γ 1 0 ^ 2 = 1 := by exact_mod_cast h
    by_cases hc : γ 1 0 = 0
    · exact Or.inl (coe_mem_zpowers_T_of_apply_one_zero_eq_zero hc)
    · have hd : γ 1 0 * c + γ 1 1 = 0 := by
        have : 0 < γ 1 0 ^ 2 := by positivity
        nlinarith [sq_nonneg (γ 1 0 * c + γ 1 1)]
      right
      have hmul : ((γ * T ^ c * S * T ^ (-c) : SL(2, ℤ)) : PSL(2, ℤ)) = γ * halfTurn c := by
        simp only [halfTurn_def, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, mul_assoc]
      rw [← hmul]
      refine coe_mem_zpowers_T_of_apply_one_zero_eq_zero ?_
      simp only [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, coe_S, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      linear_combination hd
  · rintro (h | h)
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
      simp [coe_T_zpow_smul]
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
      have hg : g = (T : PSL(2, ℤ)) ^ j * halfTurn c := by
        rw [hj, mul_assoc, halfTurn_mul_self, mul_one]
      rw [hg, mul_smul, halfTurn_smul_vadd_I]
      simp [coe_T_zpow_smul]

/-- The stabilizer of `c + i` in `PSL(2, ℤ)` consists of the identity and the half-turn about
`c + i`. -/
theorem smul_vadd_I_eq_self_iff (g : PSL(2, ℤ)) (c : ℤ) :
    g • ((c : ℝ) +ᵥ I) = (c : ℝ) +ᵥ I ↔ g = 1 ∨ g = halfTurn c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have him : (g • ((c : ℝ) +ᵥ I)).im = 1 := by simp [h]
    rcases (im_smul_vadd_I_eq_one_iff g c).1 him with hT | hT
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hT
      rw [eq_zero_of_coe_T_zpow_smul_eq_self h, zpow_zero]
      exact Or.inl rfl
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hT
      have hg : g = (T : PSL(2, ℤ)) ^ j * halfTurn c := by
        rw [hj, mul_assoc, halfTurn_mul_self, mul_one]
      rw [hg, mul_smul, halfTurn_smul_vadd_I] at h
      rw [hg, eq_zero_of_coe_T_zpow_smul_eq_self h, zpow_zero, one_mul]
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact one_smul _ _
    · exact halfTurn_smul_vadd_I c

/-! ### Heights of elliptic fixed points -/

/-- At a point `z` fixed by `γ ∈ SL(2, ℤ)`, the automorphy factor has modulus `1`
(`Matrix.SpecialLinearGroup.normSq_denom_eq_one_of_smul_eq_self`), in coordinates
`(γ₁₀ Re z + γ₁₁)² + (γ₁₀ Im z)² = 1`. -/
private theorem sq_add_sq_eq_one_of_smul_eq_self {γ : SL(2, ℤ)} {z : ℍ} (h : γ • z = z) :
    ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + ((γ 1 0 : ℝ) * z.im) ^ 2 = 1 := by
  have h1 := Matrix.SpecialLinearGroup.normSq_denom_eq_one_of_smul_eq_self
    (g := γ.map (Int.castRingHom ℝ)) (z := z) (by simpa using h)
  simp [denom, Complex.normSq_apply] at h1
  linear_combination h1

/-- A nontrivial element of `PSL(2, ℤ)` with a fixed point in `ℍ` has a representative with
nonzero lower-left entry: a representative `± Tⁿ` fixing a point is trivial. -/
private theorem one_le_sq_apply_one_zero_of_smul_eq_self {γ : SL(2, ℤ)} {z : ℍ}
    (hγ : (γ : PSL(2, ℤ)) ≠ 1) (h : (γ : PSL(2, ℤ)) • z = z) : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
  have hc : γ 1 0 ≠ 0 := by
    intro hc
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (coe_mem_zpowers_T_of_apply_one_zero_eq_zero hc)
    rw [← hn] at hγ h
    rw [eq_zero_of_coe_T_zpow_smul_eq_self h, zpow_zero] at hγ
    exact hγ rfl
  have : (1 : ℤ) ≤ γ 1 0 ^ 2 := by
    have := sq_pos_of_ne_zero hc
    omega
  exact_mod_cast this

/-- A point of `ℍ` fixed by a nontrivial element of `PSL(2, ℤ)` has height at most `1`. -/
theorem im_le_one_of_smul_eq_self {g : PSL(2, ℤ)} {z : ℍ} (hg : g ≠ 1) (h : g • z = z) :
    z.im ≤ 1 := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hsq := sq_add_sq_eq_one_of_smul_eq_self (by rwa [pslMk_smul] at h)
  have hc1 := one_le_sq_apply_one_zero_of_smul_eq_self hg h
  have hy : z.im ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg z.im),
      sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1)]
  exact (pow_le_one_iff_of_nonneg z.im_pos.le two_ne_zero).1 hy

/-- A point of `ℍ` fixed by a nontrivial element `g` of `PSL(2, ℤ)` has height exactly `1` if and
only if it is a point `c + i` with `c ∈ ℤ` and `g` is the half-turn about it. -/
theorem im_eq_one_iff_of_smul_eq_self {g : PSL(2, ℤ)} {z : ℍ} (hg : g ≠ 1) (h : g • z = z) :
    z.im = 1 ↔ ∃ c : ℤ, z = (c : ℝ) +ᵥ I ∧ g = halfTurn c := by
  refine ⟨fun hz ↦ ?_, fun ⟨c, hc, _⟩ ↦ by simp [hc]⟩
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hsq := sq_add_sq_eq_one_of_smul_eq_self (by rwa [pslMk_smul] at h)
  have hc1 := one_le_sq_apply_one_zero_of_smul_eq_self hg h
  rw [hz, mul_one] at hsq
  -- at height `1`, `γ₁₀ = ± 1` and `γ₁₀ Re z + γ₁₁ = 0`, so `Re z = -γ₁₀ γ₁₁` is an integer
  have hc : (γ 1 0 : ℝ) ^ 2 = 1 := by nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1)]
  have hd : (γ 1 0 : ℝ) * z.re + γ 1 1 = 0 := by
    nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1)]
  have hz' : z = ((-(γ 1 0 * γ 1 1) : ℤ) : ℝ) +ᵥ I := by
    refine ext_re_im ?_ (by simp [hz])
    rw [vadd_re, I_re, add_zero]
    push_cast
    linear_combination (γ 1 0 : ℝ) * hd - z.re * hc
  refine ⟨_, hz', ?_⟩
  rw [hz'] at h
  exact ((smul_vadd_I_eq_self_iff _ _).1 h).resolve_left hg

/-! ### Highest elliptic points of a subgroup -/

/-- The elliptic points of a subgroup `H ≤ PSL(2, ℤ)` at height `1` are exactly the centres
`c + i` of the half-turns in `H`. -/
theorem exists_smul_eq_self_and_im_eq_one_iff {H : Subgroup PSL(2, ℤ)} {z : ℍ} :
    ((∃ g ∈ H, g ≠ 1 ∧ g • z = z) ∧ z.im = 1) ↔
      ∃ c : ℤ, halfTurn c ∈ H ∧ z = (c : ℝ) +ᵥ I := by
  constructor
  · rintro ⟨⟨g, hgH, hg, h⟩, hz⟩
    obtain ⟨c, rfl, rfl⟩ := (im_eq_one_iff_of_smul_eq_self hg h).1 hz
    exact ⟨c, hgH, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨halfTurn c, hc, halfTurn_ne_one c, halfTurn_smul_vadd_I c⟩, by simp⟩

/-- If a subgroup `H ≤ PSL(2, ℤ)` contains a half-turn, then the heights of the elliptic points of
`H` (the points of `ℍ` fixed by a nontrivial element of `H`) have greatest element `1`. -/
theorem isGreatest_im_setOf_exists_smul_eq_self {H : Subgroup PSL(2, ℤ)} {c : ℤ}
    (hc : halfTurn c ∈ H) : IsGreatest (im '' {z : ℍ | ∃ g ∈ H, g ≠ 1 ∧ g • z = z}) 1 := by
  refine ⟨⟨(c : ℝ) +ᵥ I, ⟨halfTurn c, hc, halfTurn_ne_one c, halfTurn_smul_vadd_I c⟩, by simp⟩,
    ?_⟩
  rintro _ ⟨z, ⟨g, -, hg, h⟩, rfl⟩
  exact im_le_one_of_smul_eq_self hg h

/-- The elliptic points of the cycle group of a nonempty list have maximal height `1`, attained
for instance at `i`. -/
theorem isGreatest_im_setOf_exists_smul_eq_self_cycleGroup {n : List ℕ} (hn : n ≠ []) :
    IsGreatest (im '' {z : ℍ | ∃ g ∈ cycleGroup n, g ≠ 1 ∧ g • z = z}) 1 :=
  isGreatest_im_setOf_exists_smul_eq_self (halfTurn_mem_cycleGroup (List.length_pos_iff.mpr hn))

end TauCeti.ModularGroup
